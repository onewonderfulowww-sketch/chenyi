#!/usr/bin/env python3
"""
Cross-Platform CAP Certificate Value Comparator.

Compares committed JSON certificates (`certificates/*.json`) against freshly
regenerated certificates after recursively stripping ONLY the `metadata`
section (platform/OS/machine, Python/library versions, script provenance,
optional timestamps), while strictly verifying 100% of mathematical, rational,
interval, structural, and schema fields.

Resolves `documentation/REVERIFY_2026-12-15.md` §4 #3 so CI / nightly jobs
immediately detect any cross-platform numerical or structural drift without
false positives from platform/version metadata differences.

Usage:
  Single-file mode:
    python scripts/compare_certificates.py <committed.json> <fresh.json>

  Batch directory mode:
    python scripts/compare_certificates.py --dir-committed <dir1> --dir-fresh <dir2>

Stdlib-only; compatible with Python 3.11+ and Python 3.14+.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

# Only the dedicated `metadata` block holds platform/environment fields
# (`platform_system`, `platform_machine`, `python_version`, `python_major_minor`,
# `mpmath_version`, `numpy_version`, `scipy_version`, `sympy_version`,
# `script_name`, `script_sha256`, `seed`, or optional `timestamp_utc` /
# `elapsed_seconds`). Everything outside `metadata` (`schema_version`,
# `certificate`, all rationals/intervals/bounds/lists) is compared strictly.
METADATA_KEYS: frozenset[str] = frozenset({"metadata"})


def strip_metadata(obj: Any) -> Any:
    """Recursively remove `metadata` sections while keeping all mathematical fields."""
    if isinstance(obj, dict):
        return {
            key: strip_metadata(val)
            for key, val in obj.items()
            if key not in METADATA_KEYS
        }
    if isinstance(obj, list):
        return [strip_metadata(item) for item in obj]
    return obj


def canonical_sha256(obj: Any) -> str:
    """Return lowercase SHA-256 hex digest of canonical compact sorted-key JSON."""
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


def _format_key_path(parent: str, key: str) -> str:
    if key.isidentifier():
        return f"{parent}.{key}"
    return f"{parent}[{key!r}]"


def diff_json(committed: Any, fresh: Any, path: str = "$") -> list[str]:
    """
    Recursively compare two JSON values with strict type and value equality.

    Note: Checks `type(a) is not type(b)` explicitly so Python's `True == 1`
    or `1 == 1.0` cannot mask JSON type mismatches.
    """
    diffs: list[str] = []
    if type(committed) is not type(fresh):
        diffs.append(
            f"{path}: type mismatch: committed={type(committed).__name__}({committed!r}) "
            f"vs fresh={type(fresh).__name__}({fresh!r})"
        )
        return diffs

    if isinstance(committed, dict):
        all_keys = sorted(set(committed.keys()) | set(fresh.keys()))
        for key in all_keys:
            child_path = _format_key_path(path, key)
            if key not in fresh:
                diffs.append(f"{child_path}: missing in fresh (committed={committed[key]!r})")
            elif key not in committed:
                diffs.append(f"{child_path}: unexpected key in fresh (fresh={fresh[key]!r})")
            else:
                diffs.extend(diff_json(committed[key], fresh[key], child_path))
        return diffs

    if isinstance(committed, list):
        if len(committed) != len(fresh):
            diffs.append(
                f"{path}: list length mismatch: committed={len(committed)} vs fresh={len(fresh)}"
            )
        for idx in range(min(len(committed), len(fresh))):
            diffs.extend(diff_json(committed[idx], fresh[idx], f"{path}[{idx}]"))
        return diffs

    if committed != fresh:
        diffs.append(f"{path}: value mismatch: committed={committed!r} vs fresh={fresh!r}")
    return diffs


def _load_json_file(path: Path) -> Any:
    if not path.exists():
        raise FileNotFoundError(f"Certificate file not found: {path}")
    if not path.is_file():
        raise ValueError(f"Certificate path is not a regular file: {path}")
    return json.loads(path.read_text(encoding="utf-8"))


def compare_certificate_files(
    committed_path: Path,
    fresh_path: Path,
) -> tuple[bool, list[str], str]:
    """
    Compare two JSON certificate files after stripping metadata.

    Returns `(passed, diffs, fresh_math_sha256)`.
    """
    try:
        committed_raw = _load_json_file(committed_path)
    except Exception as exc:
        return False, [f"Failed to read committed certificate {committed_path}: {exc}"], ""

    try:
        fresh_raw = _load_json_file(fresh_path)
    except Exception as exc:
        return False, [f"Failed to read fresh certificate {fresh_path}: {exc}"], ""

    if not isinstance(committed_raw, dict):
        return (
            False,
            [f"Committed certificate {committed_path} root must be a JSON object, got {type(committed_raw).__name__}"],
            "",
        )
    if not isinstance(fresh_raw, dict):
        return (
            False,
            [f"Fresh certificate {fresh_path} root must be a JSON object, got {type(fresh_raw).__name__}"],
            "",
        )

    stripped_committed = strip_metadata(committed_raw)
    stripped_fresh = strip_metadata(fresh_raw)

    if not stripped_committed and not stripped_fresh:
        return False, ["No non-metadata fields found to compare in either certificate"], ""

    diffs = diff_json(stripped_committed, stripped_fresh, path="$")
    math_hash = canonical_sha256(stripped_fresh)
    return len(diffs) == 0, diffs, math_hash


def _print_diffs(diffs: list[str], max_diffs: int) -> None:
    limit = len(diffs) if max_diffs <= 0 else min(len(diffs), max_diffs)
    for line in diffs[:limit]:
        print(f"  DIFF {line}", file=sys.stderr)
    if len(diffs) > limit:
        remaining = len(diffs) - limit
        print(f"  ... ({remaining} additional diff(s) omitted; use --max-diffs 0 to show all)", file=sys.stderr)


def run_single_comparison(committed_path: Path, fresh_path: Path, max_diffs: int) -> int:
    passed, diffs, math_hash = compare_certificate_files(committed_path, fresh_path)
    if passed:
        print(
            f"[PASS] Certificate mathematical payload matches identically "
            f"(metadata stripped): {committed_path.name} == {fresh_path.name} "
            f"(math_sha256={math_hash})"
        )
        return 0

    print(
        f"[FAIL] Certificate mismatch detected between {committed_path} and {fresh_path} "
        f"({len(diffs)} diff(s)):",
        file=sys.stderr,
    )
    _print_diffs(diffs, max_diffs)
    return 1


def run_directory_comparison(dir_committed: Path, dir_fresh: Path, max_diffs: int) -> int:
    if not dir_committed.is_dir():
        print(f"[FAIL] Committed directory does not exist: {dir_committed}", file=sys.stderr)
        return 1
    if not dir_fresh.is_dir():
        print(f"[FAIL] Fresh directory does not exist: {dir_fresh}", file=sys.stderr)
        return 1

    committed_map = {p.name: p for p in sorted(dir_committed.glob("*.json"))}
    fresh_map = {p.name: p for p in sorted(dir_fresh.glob("*.json"))}

    if not committed_map:
        print(f"[FAIL] No *.json certificates found in {dir_committed}", file=sys.stderr)
        return 1

    passed_count = 0
    failed_count = 0

    for fname, c_path in committed_map.items():
        if fname not in fresh_map:
            print(f"[FAIL] Missing fresh certificate for {fname} in {dir_fresh}", file=sys.stderr)
            failed_count += 1
            continue
        f_path = fresh_map[fname]
        ok, diffs, math_hash = compare_certificate_files(c_path, f_path)
        if ok:
            print(f"[PASS] {fname}: mathematical payload matches (math_sha256={math_hash})")
            passed_count += 1
        else:
            print(
                f"[FAIL] {fname}: {len(diffs)} diff(s) between {c_path} and {f_path}:",
                file=sys.stderr,
            )
            _print_diffs(diffs, max_diffs)
            failed_count += 1

    extra_fresh = sorted(set(fresh_map.keys()) - set(committed_map.keys()))
    if extra_fresh:
        print(f"[INFO] Extra *.json file(s) in {dir_fresh} not in {dir_committed}: {', '.join(extra_fresh)}")

    total = len(committed_map)
    if failed_count > 0:
        print(
            f"CERTIFICATE DIRECTORY COMPARISON: FAILED ({passed_count}/{total} matched, {failed_count} failed)",
            file=sys.stderr,
        )
        return 1

    print(f"CERTIFICATE DIRECTORY COMPARISON: PASSED ({passed_count}/{total} certificates matched)")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Compare CAP JSON certificates after stripping platform/environment "
            "`metadata` while verifying 100% of mathematical/structural fields."
        )
    )
    parser.add_argument(
        "committed",
        nargs="?",
        type=str,
        help="Path to committed reference certificate JSON (single-file mode).",
    )
    parser.add_argument(
        "fresh",
        nargs="?",
        type=str,
        help="Path to freshly generated certificate JSON (single-file mode).",
    )
    parser.add_argument(
        "--dir-committed",
        type=str,
        default=None,
        help="Directory of committed reference *.json certificates (batch mode).",
    )
    parser.add_argument(
        "--dir-fresh",
        type=str,
        default=None,
        help="Directory of freshly generated *.json certificates (batch mode).",
    )
    parser.add_argument(
        "--max-diffs",
        type=int,
        default=50,
        help="Maximum diff lines to print per file (0 = unlimited, default: 50).",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    has_pos = args.committed is not None or args.fresh is not None
    has_dir = args.dir_committed is not None or args.dir_fresh is not None

    if has_pos and has_dir:
        parser.error("Cannot combine positional file arguments with --dir-committed / --dir-fresh.")

    if has_dir:
        if not args.dir_committed or not args.dir_fresh:
            parser.error("Batch mode requires both --dir-committed and --dir-fresh.")
        return run_directory_comparison(
            Path(args.dir_committed),
            Path(args.dir_fresh),
            max_diffs=args.max_diffs,
        )

    if args.committed and args.fresh:
        return run_single_comparison(
            Path(args.committed),
            Path(args.fresh),
            max_diffs=args.max_diffs,
        )

    parser.error(
        "Specify either `<committed.json> <fresh.json>` or `--dir-committed <dir1> --dir-fresh <dir2>`."
    )
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
