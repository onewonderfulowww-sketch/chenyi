#!/usr/bin/env python3
"""
Negative Verification Test Suite for CAP Certifiers & Certificate Sync (C4).

Verifies that real mathematical assertions inside the CAP certifiers genuinely
REJECT invalid / perturbed inputs with a non-zero exit code (proving assertions
are live rather than hardcoded or skipped):

  1. G5 Negative Test:
     Raises the exact rectangle spectral floor by ~9% (`48/35` instead of
     `44/35`). The real rectangle eigenvalue scan in `g5_spectral_floors_verify.py`
     must fail with non-zero exit code.
  2. CAP-3 Negative Test:
     Forces a Weyl potential perturbation `--perturbation-override 0.5`
     (far larger than the certified relative spectral gap `~0.015`). The real
     `mpmath.iv` Gershgorin/Weyl certification in `cap3_d10_rigorous_certifier.py`
     must fail on sector `q=0+` with non-zero exit code.
  3. CAP-5 Negative Test:
     Raises the curvature target to `--curvature-target 0.50` (above the real
     certified boundary curvature floor `~0.350255`) while running the real
     Step 0 + 2048-subinterval `mpmath.iv` Stage 4 curvature enclosure in
     `cap5_convex_2d_rigorous_certifier.py --curvature-only`. Must fail with
     non-zero exit code (and we also sanity-check that `--curvature-target 0.345`
     passes in the same mode!).
  4. Certificate Sync Negative Test:
     Copies `certificates/` to a temporary directory, tampers with a rational
     bound in `cap5_certificate.json`, and confirms
     `scripts/generate_lean_certificates.py --check` detects the drift and exits
     non-zero.
  5. Certificate Value Comparison Test (Cross-Platform Metadata Invariance + Drift Rejection):
     - Positive sub-check: copies `certificates/cap5_certificate.json`, mutates ONLY
       `metadata` fields (`python_version`, `platform`, `platform_system`, `timestamp_utc`,
       etc.), and asserts `scripts/compare_certificates.py` exits 0.
     - Negative sub-check: copies `certificates/cap5_certificate.json`, mutates a
       rational numerator by `+1`, and asserts `scripts/compare_certificates.py`
       exits non-zero with a JSON-path diff.

Runnable directly via: `python tests/test_negative.py`
Compatible with Python 3.11+ and Python 3.14+.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CAP_DIR = ROOT / "cap_certifiers"
CERT_DIR = ROOT / "certificates"
GEN_SCRIPT = ROOT / "scripts" / "generate_lean_certificates.py"
COMPARE_SCRIPT = ROOT / "scripts" / "compare_certificates.py"
GENERATED_LEAN = (
    ROOT / "mathlib_formalization" / "PompeiuMathlib" / "GeneratedCertificates.lean"
)


def _run(cmd: list[str], timeout_sec: int) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        timeout=timeout_sec,
        check=False,
    )


def test_g5_negative() -> None:
    t0 = time.time()
    cmd = [
        sys.executable,
        str(CAP_DIR / "g5_spectral_floors_verify.py"),
        "--rectangle-floor-override",
        "48/35",
    ]
    res = _run(cmd, timeout_sec=120)
    elapsed = time.time() - t0
    if res.returncode == 0:
        raise AssertionError("G5 negative test UNEXPECTEDLY PASSED with floor 48/35!")
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    if "Rectangle floor violation" not in combined and "AssertionError" not in combined:
        raise AssertionError(
            f"G5 failed for unexpected reason (rc={res.returncode}):\n{combined[-800:]}"
        )
    print(f"[PASS] Negative Test 1 (G5 rectangle floor 48/35): rejected as expected (rc={res.returncode}, {elapsed:.1f}s)")


def test_cap3_negative() -> None:
    t0 = time.time()
    cmd = [
        sys.executable,
        str(CAP_DIR / "cap3_d10_rigorous_certifier.py"),
        "--perturbation-override",
        "0.5",
    ]
    res = _run(cmd, timeout_sec=360)
    elapsed = time.time() - t0
    if res.returncode == 0:
        raise AssertionError("CAP-3 negative test UNEXPECTEDLY PASSED with perturbation 0.5!")
    combined = (res.stdout or "") + "\n" + (res.stderr or "")
    if "Weyl stability failed" not in combined and "AssertionError" not in combined:
        raise AssertionError(
            f"CAP-3 failed for unexpected reason (rc={res.returncode}):\n{combined[-800:]}"
        )
    print(f"[PASS] Negative Test 2 (CAP-3 Weyl perturbation 0.5): rejected as expected (rc={res.returncode}, {elapsed:.1f}s)")


def test_cap5_negative() -> None:
    t0 = time.time()
    # First confirm the exact same real 2048-interval Stage 4 path PASSES at default target 0.345
    cmd_ok = [
        sys.executable,
        str(CAP_DIR / "cap5_convex_2d_rigorous_certifier.py"),
        "--curvature-only",
        "--curvature-target",
        "0.345",
    ]
    res_ok = _run(cmd_ok, timeout_sec=300)
    if res_ok.returncode != 0:
        combined_ok = (res_ok.stdout or "") + "\n" + (res_ok.stderr or "")
        raise AssertionError(
            f"CAP-5 curvature-only baseline (0.345) failed unexpectedly (rc={res_ok.returncode}):\n{combined_ok[-800:]}"
        )

    # Now raise curvature target to 0.50 (> certified min_kap ~ 0.350255) -> MUST FAIL!
    cmd_bad = [
        sys.executable,
        str(CAP_DIR / "cap5_convex_2d_rigorous_certifier.py"),
        "--curvature-only",
        "--curvature-target",
        "0.50",
    ]
    res_bad = _run(cmd_bad, timeout_sec=300)
    elapsed = time.time() - t0
    if res_bad.returncode == 0:
        raise AssertionError("CAP-5 negative test UNEXPECTEDLY PASSED with curvature target 0.50!")
    combined = (res_bad.stdout or "") + "\n" + (res_bad.stderr or "")
    if "Strict convexity failed" not in combined and "AssertionError" not in combined:
        raise AssertionError(
            f"CAP-5 failed for unexpected reason (rc={res_bad.returncode}):\n{combined[-800:]}"
        )
    print(f"[PASS] Negative Test 3 (CAP-5 2048-interval curvature target 0.50): rejected as expected (rc={res_bad.returncode}, {elapsed:.1f}s)")


def test_certificate_sync_negative() -> None:
    t0 = time.time()
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_cert_dir = Path(tmpdir) / "certificates"
        shutil.copytree(CERT_DIR, tmp_cert_dir)
        cap5_copy = tmp_cert_dir / "cap5_certificate.json"
        data = json.loads(cap5_copy.read_text(encoding="utf-8"))
        # Tamper kappa_floor_rat numerator by +1 (still mathematically valid, so sync drift is tested directly)
        data["certificate"]["kappa_floor_rat"]["num"] -= 1
        cap5_copy.write_text(
            json.dumps(data, sort_keys=True, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        cmd = [
            sys.executable,
            str(GEN_SCRIPT),
            "--cert-dir",
            str(tmp_cert_dir),
            "--out",
            str(GENERATED_LEAN),
            "--check",
        ]
        res = _run(cmd, timeout_sec=30)
        elapsed = time.time() - t0
        if res.returncode == 0:
            raise AssertionError("Certificate sync --check UNEXPECTEDLY PASSED on tampered cap5_certificate.json!")
        combined = (res.stdout or "") + "\n" + (res.stderr or "")
        if "OUT OF SYNC" not in combined and "ERROR:" not in combined:
            raise AssertionError(
                f"Sync check failed for unexpected reason (rc={res.returncode}):\n{combined[-800:]}"
            )
    print(f"[PASS] Negative Test 4 (Tampered cap5_certificate.json drift check): rejected as expected (rc={res.returncode}, {elapsed:.2f}s)")


def test_certificate_value_comparison() -> None:
    t0 = time.time()
    cap5_ref = CERT_DIR / "cap5_certificate.json"
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_path = Path(tmpdir)

        # Positive sub-check: mutate ONLY metadata fields (simulating cross-platform CI run)
        meta_copy = tmp_path / "cap5_meta_mutated.json"
        meta_data = json.loads(cap5_ref.read_text(encoding="utf-8"))
        meta_data["metadata"]["python_version"] = "3.11.9"
        meta_data["metadata"]["python_major_minor"] = "3.11"
        meta_data["metadata"]["platform_system"] = "Linux"
        meta_data["metadata"]["platform_machine"] = "x86_64"
        meta_data["metadata"]["platform"] = "Linux-6.8.0-x86_64"
        meta_data["metadata"]["timestamp_utc"] = "2026-12-15T03:00:00Z"
        meta_data["metadata"]["numpy_version"] = "2.3.5"
        meta_copy.write_text(
            json.dumps(meta_data, sort_keys=True, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        res_pos = _run(
            [sys.executable, str(COMPARE_SCRIPT), str(cap5_ref), str(meta_copy)],
            timeout_sec=30,
        )
        if res_pos.returncode != 0:
            combined_pos = (res_pos.stdout or "") + "\n" + (res_pos.stderr or "")
            raise AssertionError(
                f"compare_certificates.py FAILED on metadata-only mutation (rc={res_pos.returncode}):\n"
                f"{combined_pos[-800:]}"
            )

        # Negative sub-check: mutate a rational numerator by +1 -> MUST FAIL!
        num_copy = tmp_path / "cap5_num_mutated.json"
        num_data = json.loads(cap5_ref.read_text(encoding="utf-8"))
        num_data["certificate"]["kappa_floor_rat"]["num"] += 1
        num_copy.write_text(
            json.dumps(num_data, sort_keys=True, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        res_neg = _run(
            [sys.executable, str(COMPARE_SCRIPT), str(cap5_ref), str(num_copy)],
            timeout_sec=30,
        )
        elapsed = time.time() - t0
        if res_neg.returncode == 0:
            raise AssertionError(
                "compare_certificates.py UNEXPECTEDLY PASSED on +1 rational numerator mutation!"
            )
        combined_neg = (res_neg.stdout or "") + "\n" + (res_neg.stderr or "")
        if "kappa_floor_rat" not in combined_neg or "mismatch" not in combined_neg.lower():
            raise AssertionError(
                f"compare_certificates.py failed for unexpected reason (rc={res_neg.returncode}):\n"
                f"{combined_neg[-800:]}"
            )
    print(
        f"[PASS] Negative Test 5 (Certificate value comparison: metadata invariance rc=0, "
        f"+1 numerator drift rc={res_neg.returncode}, {elapsed:.2f}s)"
    )


def main() -> int:
    t_all = time.time()
    print("=" * 80)
    print("  NEGATIVE VERIFICATION TEST SUITE (C4)")
    print("=" * 80)
    tests = [
        test_g5_negative,
        test_cap3_negative,
        test_cap5_negative,
        test_certificate_sync_negative,
        test_certificate_value_comparison,
    ]
    for fn in tests:
        fn()
    print("=" * 80)
    print(f"  ALL {len(tests)} NEGATIVE TESTS PASSED (every perturbed run failed as expected; elapsed {time.time() - t_all:.1f}s)")
    print("=" * 80)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
