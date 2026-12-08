{
  description = "Aeneas";

  inputs = {
    # Remark: when adding inputs here, don't forget to also add them in the
    # arguments to `outputs` below!
    charon.url = "github:aeneasverif/charon";
    flake-utils.follows = "charon/flake-utils";
    # We pin a specific commit because charon-ml requires a relatively recent
    # version of some OCaml packages (e.g. ppx_deriving_hash).
    nixpkgs.url = "github:NixOS/nixpkgs/02c087f3fe673c9e317f206a627cb6b910336dbe";
    # Newer nixpkgs revisions ship HOL4 Trindemossen, which our HOL4 backend
    # isn't compatible with: we keep HOL4 Kananaskis-14 from an older revision.
    nixpkgs-hol4.url = "github:NixOS/nixpkgs/b3d51a0365f6695e7dd5cdf3e180604530ed33b4";
    fstar.url = "github:FStarLang/fstar";
  };

  # Remark: keep the list of outputs in sync with the list of inputs above
  # (see above remark)
  outputs = inputs @ { self, flake-utils, nixpkgs, nixpkgs-hol4, fstar, ... }:
    flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import nixpkgs {
          inherit system;
          overlays = [
            (final: prev: {
              pkgsStatic = prev.pkgsStatic.appendOverlays [
                (sFinal: sPrev: {
                  # Use the native version of `opaline` as a build tool, as it
                  # avoids bootstrapping issues in the static environment.
                  opaline = prev.opaline;

                  ocamlPackages = sPrev.ocamlPackages.overrideScope (oFinal: oPrev: {
                    # The compiler's tests don't work when dynamic linking is disabled
                    ocaml = oPrev.ocaml.overrideAttrs (_: { doCheck = false; });

                    buildDunePackage = args: oPrev.buildDunePackage (finalAttrs:
                      let attrs = sPrev.lib.toFunction args finalAttrs; in attrs // {
                        # Disable tests globally for static OCaml packages, as
                        # many test suites assume a dynamic environment or
                        # non-musl features that are unavailable here.
                        doCheck = false;

                        # Ensure `as` and other basic binutils are available in
                        # the static build environment.
                        nativeBuildInputs = (attrs.nativeBuildInputs or [ ]) ++ [ sFinal.stdenv.cc.bintools ];

                        # Remove `dynlink` as it is incompatible with the
                        # static compiler.
                        propagatedBuildInputs = builtins.filter (p: (p.pname or "") != "dynlink") (attrs.propagatedBuildInputs or [ ]);
                      });

                    ppx_deriving = oPrev.ppx_deriving.overrideAttrs (old: {
                      postPatch = (old.postPatch or "") + ''
                        # Remove `findlib.dynload` from the build
                        # dependencies.
                        substituteInPlace src/dune --replace "findlib.dynload" "findlib"

                        # Stub out dynamic loading calls in the source, as
                        # they will fail to link or run otherwise.
                        substituteInPlace src/ppx_deriving_main.cppo.ml \
                          --replace "Dynlink.adapt_filename filename" "filename" \
                          --replace "Dynlink.loadfile filename" "()" \
                          --replace "Dynlink.Error error" "Failure _" \
                          --replace "Dynlink.error_message error" "\"\"" \
                          --replace "Fl_dynload.load_packages [pkg]" "()"
                      '';
                    });
                  });
                })
              ];
            })
          ];
        };

        ocamlPackages = pkgs.ocamlPackages;
        ocamlPackagesStatic = pkgs.pkgsStatic.ocamlPackages;
        # nixpkgs marks ocamlformat broken for OCaml 5.4+, so build it with 5.3 instead
        ocamlformat = pkgs.ocaml-ng.ocamlPackages_5_3.ocamlformat_0_27_0;
        coqPackages = pkgs.coqPackages_8_18;
        charon = inputs.charon.packages.${system}.charon;
        charon-release = inputs.charon.packages.${system}.charon-release;
        charon-ml = inputs.charon.packages.${system}.charon-ml.override { inherit ocamlPackages; };

        # The version embedded into the `aeneas` binary (reported by `aeneas -version`).
        commitSha = self.shortRev or self.dirtyShortRev or "unknown";
        releaseVersion = builtins.getEnv "AENEAS_RELEASE_VERSION";
        aeneasVersion = if releaseVersion != "" then releaseVersion else commitSha;

        easy_logging = pkgs.callPackage
          ({ fetchFromGitHub, ocamlPackages }:
            ocamlPackages.buildDunePackage rec {
              pname = "easy_logging";
              version = "0.8.2";
              src = fetchFromGitHub {
                owner = "sapristi";
                repo = "easy_logging";
                rev = "v${version}";
                sha256 = "sha256-Xy6Rfef7r2K8DTok7AYa/9m3ZEV07LlUeMQSRayLBco=";
              };
              buildInputs = [ ocamlPackages.calendar ];
            }
          )
          { inherit ocamlPackages; };

        aeneas = pkgs.callPackage
          (
            { lib
            , ocamlPackages
            , easy_logging
            , charon
            , charon-ml
            }:
            ocamlPackages.buildDunePackage {
              pname = "aeneas";
              version = "0.1.0";
              duneVersion = "3";
              src = ./src;
              OCAMLPARAM = "_,warn-error=+A"; # Turn all warnings into errors.
              AENEAS_VERSION = aeneasVersion;
              propagatedBuildInputs = [
                easy_logging
                charon-ml
              ] ++ (with ocamlPackages; [
                calendar
                ppx_deriving
                ppx_deriving_yojson
                visitors
                yojson
                zarith
                ocamlgraph
                progress
                domainslib
              ]);
              postInstall = ''
                ln -s ${charon}/bin/charon $out/bin
              '';
            }
          )
          {
            inherit ocamlPackages easy_logging charon charon-ml;
          };

        # With statically-linked glibc.
        aeneas-static =
          let ocamlPackages = ocamlPackagesStatic; in
          aeneas.override {
            inherit ocamlPackages charon;
            easy_logging = easy_logging.override
              { inherit ocamlPackages; };
            charon-ml = charon-ml.override { inherit ocamlPackages; };
          };

        mk-aeneas-release = { aeneas, charon-release }: pkgs.runCommand "aeneas-release"
          {
            buildInputs = pkgs.lib.optionals pkgs.stdenv.isDarwin [ pkgs.macdylibbundler ];
          } ''
          mkdir $out
          cd $out
          cp -r ${charon-release}/. .
          cp ${aeneas}/bin/aeneas .
          cp -r ${./backends} backends

          ${pkgs.lib.optionalString pkgs.stdenv.isDarwin ''
            # Make the binary writable so macdylibbundler can modify its load paths
            chmod +w aeneas
            # -od: Overwrite directories
            # -b: fix dependencies of the bundled libraries themselves
            # -x: executable to act upon
            # -d: directory where to put the libraries
            # -p: prefix for the path in the load command
            dylibbundler -od -b -x ./aeneas -d ./libs -p @executable_path/libs
          ''}

        '';

        aeneas-release = mk-aeneas-release { inherit charon-release aeneas; };
        aeneas-static-release = mk-aeneas-release { inherit charon-release; aeneas = aeneas-static; };

        aeneas-check-tidiness = pkgs.stdenv.mkDerivation rec {
          name = "aeneas-check-tidiness";
          src = ./.;
          buildInputs = [
            ocamlPackages.dune_3
            ocamlPackages.ocaml
            ocamlformat
            inputs.charon.packages.${system}.rustToolchain
          ];
          buildPhase = ''
            # Check that the OCaml code is formatted
            make format
            rm -rf ./src/_build
            rm -rf ./tests/test_runner/_build
            if ! diff --no-dereference -ru ${src} .; then
              echo 'ERROR: Code is not formatted. Run `make format` to format the project files.'
              exit 1
            fi
            # Check that `tests/lean/lakefile.lean` is up to date.
            make -C tests/lean lakefile.lean
            if ! diff --no-dereference -u ${src}/tests/lean/lakefile.lean tests/lean/lakefile.lean; then
              echo 'ERROR: tests/lean/lakefile.lean is out of date. Run `make -C tests/lean lakefile.lean`.'
              exit 1
            fi
          '';
          installPhase = "touch $out";
        };

        test_runner = ocamlPackages.buildDunePackage {
          pname = "aeneas_test_runner";
          version = "0.1.0";
          duneVersion = "3";
          src = ./tests/test_runner;
          OCAMLPARAM = "_,warn-error=+A"; # Turn all warnings into errors.
          propagatedBuildInputs = (with ocamlPackages; [
            ppx_deriving
            re
          ]);
        };

        # Run the translation on various files.
        # Make sure we don't need to recompile the package whenever we make
        # unnecessary changes - we list the exact files and folders the package
        # depends upon.
        # The dependencies of the test crates which have some (the sandbox has
        # no network access): the crates listed in their `Cargo.lock`, laid
        # out like a directory of vendored sources.
        tests-cargo-vendor = pkgs.rustPlatform.importCargoLock {
          lockFile = ./tests/src/random_draws/Cargo.lock;
        };

        aeneas-tests = pkgs.stdenv.mkDerivation {
          name = "aeneas_tests";
          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter = path: type:
              path == toString ./Makefile
              || pkgs.lib.hasPrefix (toString ./src) path
              || pkgs.lib.hasPrefix (toString ./backends) path
              || (pkgs.lib.hasPrefix (toString ./tests) path
              && !pkgs.lib.hasSuffix ".llbc" path);
          };
          buildInputs = [ inputs.charon.packages.${system}.rustToolchain ];
          buildPhase = ''
            export AENEAS_EXE=${aeneas}/bin/aeneas
            export CHARON_EXE=${aeneas}/bin/charon
            export TEST_RUNNER_EXE=${test_runner}/bin/test_runner

            # In Nix, the Rust toolchain is already nightly — no need for +nightly
            export RUSTC_CMD=rustc
            export CARGO_CMD=cargo

            # Make cargo use the vendored dependencies. We put them where cargo
            # unpacks the crates of crates.io: Charon replaces the prefix
            # `$CARGO_HOME` of the paths with `/cargo`, so the source locations
            # in the generated files are the same as outside of Nix.
            export CARGO_HOME=$(mktemp -d)
            vendor_dir=$CARGO_HOME/registry/src/index.crates.io-1949cf8c6b5b557f
            mkdir -p $CARGO_HOME/registry/src
            cp -rL ${tests-cargo-vendor} $vendor_dir
            chmod -R u+w $vendor_dir
            cat > $CARGO_HOME/config.toml <<EOF
            [source.crates-io]
            replace-with = "vendored-sources"
            [source.vendored-sources]
            directory = "$vendor_dir"
            [net]
            offline = true
            EOF

            # Copy the tests
            cp -r tests tests-copy
            make clean-generated-aeneas

            mkdir tests/llbc
            export LLBC_DIR=tests/llbc

            # Extract the tests with extra sanity checks enabled
            IN_CI=1 make extract-tests -j $NIX_BUILD_CORES
            # Run the Rust unit tests
            make cargo-test
            # Clean generated llbc files so we don't compare them.
            rm -r tests/llbc
            # Remove the `target` cache folder generated by cargo
            rm -rf tests/src/*/target

            # Check that there are no differences between the generated tests
            # and the original tests
            if diff -rq tests tests-copy; then
              echo "Ok: the regenerated test files are the same as the checked out files"
            else
              echo "Error: the regenerated test files differ from the checked out files"
              diff -ru tests tests-copy
              exit 1
            fi
          '';
          # Tests don't generate anything new as the generated files are
          # versionned, but the installation phase still needs to produce
          # something, otherwise Nix will consider the build has failed.
          installPhase = "touch $out";
        };

        # Replay the F* proofs.
        aeneas-verify-fstar = pkgs.stdenv.mkDerivation {
          name = "aeneas_verify_fstar";
          src = ./tests/fstar;
          FSTAR_EXE = "${fstar.packages.${system}.fstar}/bin/fstar.exe";
          buildPhase = ''
            make prepare-projects
            make verify -j $NIX_BUILD_CORES
          '';
          # The tests don't generate anything - TODO: actually they do
          installPhase = "touch $out";
        };
        # Replay the Coq proofs.
        aeneas-verify-coq = pkgs.stdenv.mkDerivation {
          name = "aeneas_verify_coq";
          src = ./tests/coq;
          buildInputs = [ coqPackages.coq ];
          buildPhase = ''
            make prepare-projects
            make verify -j $NIX_BUILD_CORES
          '';
          # The tests don't generate anything - TODO: actually they do
          installPhase = "touch $out";
        };
        # Replay the HOL4 proofs
        #
        # Remark: we tried to have two targets, one for ./backends/hol4 and
        # one for ./tests/hol4 but we didn't manage to make ./tests/hol4
        # reuse the build of ./backends/hol4.
        aeneas-verify-hol4 = pkgs.stdenv.mkDerivation {
          name = "aeneas_verify_hol4";
          src = pkgs.lib.cleanSourceWith {
            src = ./.;
            filter = path: type:
              # If we exclude these, the filter won't recurse into them.
              path == toString ./backends || path == toString ./tests
              || pkgs.lib.hasPrefix (toString ./backends/hol4) path
              || pkgs.lib.hasPrefix (toString ./tests/hol4) path
            ;
          };
          buildInputs = [ nixpkgs-hol4.legacyPackages.${system}.hol ];
          buildPhase = ''
            cd ./tests/hol4
            make prepare-projects
            make verify -j $NIX_BUILD_CORES
          '';
          # The build doesn't generate anything
          installPhase = "touch $out";
        };

        check-charon-pin = pkgs.runCommand "aeneas-check-charon-pin"
          {
            buildInputs = [ pkgs.jq ];
          } ''
          CHARON_REV_FROM_FLAKE="$(jq -r .nodes.charon.locked.rev ${./flake.lock})"
          CHARON_REV_FROM_PIN="$(tail -1 ${./charon-pin})"
          if [[ "$CHARON_REV_FROM_FLAKE" != "$CHARON_REV_FROM_PIN" ]]; then
            echo 'ERROR: The charon version in `flacke.lock` differs from the one in `charon-pin`.'
            echo '  In `flake.lock`: '"$CHARON_REV_FROM_FLAKE"
            echo '  In `charon-pin`: '"$CHARON_REV_FROM_PIN"
            echo 'Use `make charon-pin` to update the `./charon-pin` file.'
            exit 1
          fi
          touch $out
        '';
      in
      {
        packages = {
          inherit aeneas aeneas-static aeneas-release aeneas-static-release;
          inherit charon charon-ml;
          default = aeneas;
        };
        devShells.default = pkgs.mkShell {
          packages = [
            pkgs.curl
            pkgs.elan
            ocamlPackages.ocaml
            ocamlformat
            ocamlPackages.menhir
            ocamlPackages.odoc
            # ocaml-lsp's version must match the ocaml version used. Pinning
            # this here to save everyone a headache.
            ocamlPackages.ocaml-lsp
            pkgs.jq
            pkgs.rustup
            pkgs.rlwrap
            fstar.packages.${system}.fstar
            coqPackages.coq
          ];

          inputsFrom = [
            self.packages.${system}.aeneas
          ];
        };
        checks = {
          default = pkgs.runCommand "aeneas-checks" { } ''
            echo ${aeneas-tests}
            echo ${aeneas-verify-coq}
            echo ${aeneas-verify-fstar}
            echo ${aeneas-verify-hol4}
            touch $out
          '';
          inherit
            aeneas-tests
            aeneas-verify-coq
            aeneas-verify-fstar
            aeneas-verify-hol4
            aeneas-check-tidiness
            check-charon-pin;
        };
      });
}
