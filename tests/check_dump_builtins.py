#!/usr/bin/env python3
"""Sanity-check the JSON produced by `aeneas -backend lean -dump-builtins`.

Checks that the file parses, has the expected top-level shape, and lists more
functions than the Lean-attribute entries alone (so the OCaml-table builtins
such as `wrapping_add` are included too).
"""

import json
import sys
from typing import NoReturn

# The Lean `@[rust_fun]` attributes alone define ~316 functions. The OCaml table
# adds more (wrapping_add, saturating_*, ... for every integer type), so the
# total must exceed this.
MIN_FUNCTIONS = 316

REQUIRED_KEYS = [
    "aeneas_version",
    "backend",
    "functions",
    "types",
    "trait_decls",
    "trait_impls",
    "globals",
]

SECTION_KEYS = {
    "functions": {
        "pattern",
        "lean_name",
        "can_fail",
        "lift",
        "keep_params",
        "keep_trait_clauses",
        "has_default",
    },
    "types": {"pattern", "lean_name", "keep_params"},
    "trait_decls": {"pattern", "lean_name"},
    "trait_impls": {"pattern", "lean_name", "keep_params", "keep_trait_clauses"},
    "globals": {"pattern", "lean_name", "can_fail"},
}

# A few OCaml-table families that must show up (they live only in OCaml, not in
# the Lean attributes).
REQUIRED_PATTERNS = [
    "core::num::{u8}::wrapping_add",
    "core::num::{u8}::saturating_add",
    "core::num::{u8}::rotate_left",
]


def fail(msg: str) -> NoReturn:
    print(f"check_dump_builtins: FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def main() -> None:
    if len(sys.argv) != 2:
        fail("usage: check_dump_builtins.py <file.json>")
    path = sys.argv[1]
    with open(path) as f:
        data = json.load(f)

    for key in REQUIRED_KEYS:
        if key not in data:
            fail(f"missing top-level key {key!r}")

    if not isinstance(data["aeneas_version"], str) or not data["aeneas_version"]:
        fail(f"expected non-empty aeneas_version, got {data['aeneas_version']!r}")

    if data["backend"] != "Lean":
        fail(f"expected backend 'Lean', got {data['backend']!r}")

    funs = data["functions"]
    if len(funs) <= MIN_FUNCTIONS:
        fail(f"expected more than {MIN_FUNCTIONS} functions, got {len(funs)}")

    patterns = {f["pattern"] for f in funs}
    for pat in REQUIRED_PATTERNS:
        if pat not in patterns:
            fail(f"missing expected OCaml-table pattern {pat!r}")

    # Every section must be non-empty, have unique non-empty patterns, non-empty
    # lean_names, and the expected keys.
    for section, expected_keys in SECTION_KEYS.items():
        entries = data[section]
        if not isinstance(entries, list) or not entries:
            fail(f"expected non-empty list for {section}")
        seen: set[str] = set()
        for entry in entries:
            if set(entry.keys()) != expected_keys:
                fail(
                    f"unexpected keys in {section}: "
                    f"got {sorted(entry.keys())}, expected {sorted(expected_keys)}"
                )
            pat = entry["pattern"]
            if not isinstance(pat, str) or not pat:
                fail(f"empty pattern in {section}: {entry!r}")
            if pat in seen:
                fail(f"duplicate pattern in {section}: {pat!r}")
            seen.add(pat)
            if not isinstance(entry["lean_name"], str) or not entry["lean_name"]:
                fail(f"empty lean_name in {section}: {entry!r}")

    print(
        f"check_dump_builtins: OK "
        f"(functions={len(funs)}, types={len(data['types'])}, "
        f"trait_decls={len(data['trait_decls'])}, "
        f"trait_impls={len(data['trait_impls'])}, globals={len(data['globals'])})"
    )


if __name__ == "__main__":
    main()
