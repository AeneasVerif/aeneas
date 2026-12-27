#!/usr/bin/env python3
"""Check the `translation.json` produced by `aeneas -backend lean -emit-json`.

Verifies that builtin function and trait impl resolutions are recorded with the
expected schema and values, and that single-file and `-split-files` modes report
identical builtin entries.
"""

import json
import sys
from typing import Any, NoReturn

REQUIRED_KEYS = {
    "aeneas_version",
    "charon_version",
    "crate",
    "functions",
    "types",
    "globals",
    "trait_decls",
    "trait_impls",
    "builtin_functions",
    "builtin_trait_impls",
}

BUILTIN_FUN_KEYS = {
    "def_id",
    "rust_name",
    "pattern",
    "lean_name",
    "can_fail",
    "lift",
    "keep_params",
    "keep_trait_clauses",
}

BUILTIN_TRAIT_IMPL_KEYS = {
    "def_id",
    "rust_name",
    "pattern",
    "lean_name",
    "keep_params",
    "keep_trait_clauses",
}

EXPECTED_BUILTIN_FUNS: dict[str, dict[str, Any]] = {
    "core::num::{u8}::wrapping_add": {
        "lean_name": "core.num.U8.wrapping_add",
        "can_fail": False,
        "lift": True,
        "keep_params": None,
        "keep_trait_clauses": None,
    },
    "alloc::vec::{alloc::vec::Vec<@T>}::push": {
        "lean_name": "alloc.vec.Vec.push",
        "can_fail": True,
        "lift": True,
        "keep_params": [True, False],
        "keep_trait_clauses": None,
    },
    "core::mem::swap": {
        "lean_name": "core.mem.swap",
        "can_fail": False,
        "lift": False,
        "keep_params": None,
        "keep_trait_clauses": None,
    },
    "core::cmp::min": {
        "lean_name": "core.cmp.min",
        "can_fail": True,
        "lift": True,
        "keep_params": None,
        "keep_trait_clauses": None,
    },
}

EXPECTED_BUILTIN_TRAIT_IMPLS: dict[str, dict[str, Any]] = {
    "core::cmp::Ord<u16>": {
        "lean_name": "core.cmp.OrdU16",
        "keep_params": None,
        "keep_trait_clauses": None,
    },
    "core::cmp::Eq<u16>": {
        "lean_name": "core.cmp.EqU16",
        "keep_params": None,
        "keep_trait_clauses": None,
    },
    "core::cmp::PartialOrd<u16, u16>": {
        "lean_name": "core.cmp.PartialOrdU16",
        "keep_params": None,
        "keep_trait_clauses": None,
    },
    "core::cmp::PartialEq<u16, u16>": {
        "lean_name": "core.cmp.PartialEqU16",
        "keep_params": None,
        "keep_trait_clauses": None,
    },
}


def fail(msg: str) -> NoReturn:
    print(f"check_emit_json: FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def check_entries(
    section: str,
    entries: Any,
    expected_keys: set[str],
    expected_by_pattern: dict[str, dict[str, Any]],
) -> None:
    if not isinstance(entries, list) or not entries:
        fail(f"expected non-empty list for {section}")

    def_ids: list[int] = []
    by_pattern: dict[str, dict[str, Any]] = {}
    for entry in entries:
        if set(entry.keys()) != expected_keys:
            fail(
                f"unexpected keys in {section}: "
                f"got {sorted(entry.keys())}, expected {sorted(expected_keys)}"
            )
        def_id = entry["def_id"]
        if not isinstance(def_id, int):
            fail(f"non-int def_id in {section}: {entry!r}")
        def_ids.append(def_id)
        for field in ("rust_name", "pattern", "lean_name"):
            if not isinstance(entry[field], str) or not entry[field]:
                fail(f"empty {field} in {section}: {entry!r}")
        by_pattern[entry["pattern"]] = entry

    if def_ids != sorted(set(def_ids)):
        fail(f"{section} is not strictly sorted by unique def_id: {def_ids}")

    for pat, expected in expected_by_pattern.items():
        if pat not in by_pattern:
            fail(f"missing expected pattern {pat!r} in {section}")
        actual = by_pattern[pat]
        for k, v in expected.items():
            if actual[k] != v:
                fail(
                    f"{section}[{pat!r}].{k}: expected {v!r}, got {actual[k]!r}"
                )


def load_and_check(path: str) -> dict[str, Any]:
    with open(path) as f:
        data = json.load(f)

    missing = REQUIRED_KEYS - set(data.keys())
    if missing:
        fail(f"{path}: missing top-level keys {sorted(missing)}")

    if data["crate"] != "builtins_json":
        fail(f"{path}: expected crate 'builtins_json', got {data['crate']!r}")

    for field in ("aeneas_version", "charon_version"):
        if not isinstance(data[field], str) or not data[field]:
            fail(f"{path}: expected non-empty {field}, got {data[field]!r}")

    check_entries(
        "builtin_functions",
        data["builtin_functions"],
        BUILTIN_FUN_KEYS,
        EXPECTED_BUILTIN_FUNS,
    )
    check_entries(
        "builtin_trait_impls",
        data["builtin_trait_impls"],
        BUILTIN_TRAIT_IMPL_KEYS,
        EXPECTED_BUILTIN_TRAIT_IMPLS,
    )
    return data


def main() -> None:
    if len(sys.argv) != 3:
        fail("usage: check_emit_json.py <single.json> <split.json>")

    single = load_and_check(sys.argv[1])
    split = load_and_check(sys.argv[2])

    for key in ("builtin_functions", "builtin_trait_impls"):
        if split[key] != single[key]:
            fail(f"-split-files mismatch in {key}")

    print(
        f"check_emit_json: OK "
        f"(builtin_functions={len(single['builtin_functions'])}, "
        f"builtin_trait_impls={len(single['builtin_trait_impls'])})"
    )


if __name__ == "__main__":
    main()
