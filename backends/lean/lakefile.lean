import Lake
open Lake DSL

-- Important: mathlib imports std4 and quote4: we mustn't add a `require std4` line
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

private def matchesToolchain : Bool := run_io do
  try
    let tc := (← IO.FS.readFile (__dir__ / "lean-toolchain")).trimAscii.toString
    let expected := if tc.startsWith "leanprover/lean4:" then (tc.drop 17).toString else tc
    let expected := if expected.startsWith "v" then (expected.drop 1).toString else expected
    return expected == Lean.versionString
  catch _ =>
    return false

package «aeneas» where
  preferReleaseBuild := matchesToolchain
  buildArchive := s!"lean-build-aeneas-{System.Platform.target}.tar.gz"
  -- Models of the Rust standard library mirror Rust paths (e.g. `core.clone.Clone.clone`)
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]

@[default_target] lean_lib «Aeneas» {}

private def notCI : Bool := run_io
  return (← IO.getEnv "CI").isNone

@[default_target] lean_lib «AeneasMeta» {
  -- Precompiling modules triggers issues in CI so we deactivate this.
  precompileModules := notCI
}

/-- Generate the `.ml` file listing the definitions supported by the standard library. -/
lean_exe extract where
  root := `AeneasExtract
  supportInterpreter := true
  needs := #[`@/Aeneas]

/-- Extract the Lean tokens that are not permitted as standalone identifiers. -/
lean_exe extract_lean_keywords where
  root := `ExtractLeanKeywords
  supportInterpreter := true
  needs := #[`@/Aeneas]
