"""
Shared deterministic reproducibility, environment logging, conservative outward
rational interval conversion, and canonical JSON certificate utilities for all
CAP verification scripts (Batch C: C3 / C5).

Compatible with Python 3.11+ and Python 3.14+.
"""

from __future__ import annotations

import hashlib
import importlib.metadata as importlib_metadata
import json
import math
import platform
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp


def _pkg_version(name: str) -> str:
    try:
        return importlib_metadata.version(name)
    except importlib_metadata.PackageNotFoundError:
        return "not-installed"


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of a file's raw bytes."""
    h = hashlib.sha256()
    with Path(path).open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def get_env_metadata(script_path: Path | None = None, seed: int | None = None) -> dict[str, Any]:
    """Collect deterministic environment metadata (zero wall-clock timestamps)."""
    meta: dict[str, Any] = {
        "mpmath_version": _pkg_version("mpmath"),
        "numpy_version": _pkg_version("numpy"),
        "platform_machine": platform.machine(),
        "platform_system": platform.system(),
        "python_major_minor": f"{sys.version_info.major}.{sys.version_info.minor}",
        "python_version": platform.python_version(),
        "scipy_version": _pkg_version("scipy"),
        "sympy_version": _pkg_version("sympy"),
    }
    if seed is not None:
        meta["seed"] = int(seed)
    if script_path is not None:
        p = Path(script_path).resolve()
        meta["script_name"] = p.name
        meta["script_sha256"] = sha256_file(p)
    return meta


def print_env_header(script_name: str, seed: int | None = None) -> dict[str, Any]:
    """Print deterministic platform/CPU/library/seed header (no timestamps)."""
    meta = get_env_metadata(seed=seed)
    seed_str = str(seed) if seed is not None else "none"
    print(
        f"[ENV] script={script_name} | python={meta['python_version']} "
        f"| platform={meta['platform_system']}/{meta['platform_machine']} "
        f"| mpmath={meta['mpmath_version']} numpy={meta['numpy_version']} "
        f"scipy={meta['scipy_version']} sympy={meta['sympy_version']} "
        f"| seed={seed_str}",
        flush=True,
    )
    return meta


def _to_mpf_pair(val: Any) -> tuple[mp.mpf, mp.mpf]:
    """Extract conservative (lo, hi) mp.mpf endpoints from iv.mpf, Fraction, int, float, or mpf."""
    if hasattr(val, "a") and hasattr(val, "b"):
        return mp.mpf(val.a), mp.mpf(val.b)
    if isinstance(val, Fraction):
        with mp.workdps(max(mp.mp.dps, 120)):
            x = mp.mpf(val.numerator) / mp.mpf(val.denominator)
        return x, x
    x = mp.mpf(val)
    return x, x


def _scale_for_digits(abs_val: mp.mpf, digits: int) -> int:
    """Compute power-of-10 scaling exponent k such that 10^k gives `digits` significant digits."""
    if abs_val == 0:
        return digits
    exp10 = int(mp.floor(mp.log10(abs_val)))
    return (digits - 1) - exp10


def _conservative_floor_int(val: mp.mpf, scale_pow10: int) -> tuple[int, int]:
    """Return exact (num, den) with num / den <= val guaranteed via high-precision verification."""
    work_dps = max(mp.mp.dps, abs(scale_pow10) + 60, 120)
    with mp.workdps(work_dps):
        v = mp.mpf(val)
        if scale_pow10 >= 0:
            den = 10 ** scale_pow10
            num = int(mp.floor(v * mp.mpf(den)))
            while mp.mpf(num) / mp.mpf(den) > v:
                num -= 1
            return num, den
        else:
            step = 10 ** (-scale_pow10)
            q = int(mp.floor(v / mp.mpf(step)))
            while mp.mpf(q * step) > v:
                q -= 1
            return q * step, 1


def _conservative_ceil_int(val: mp.mpf, scale_pow10: int) -> tuple[int, int]:
    """Return exact (num, den) with num / den >= val guaranteed via high-precision verification."""
    work_dps = max(mp.mp.dps, abs(scale_pow10) + 60, 120)
    with mp.workdps(work_dps):
        v = mp.mpf(val)
        if scale_pow10 >= 0:
            den = 10 ** scale_pow10
            num = int(mp.ceil(v * mp.mpf(den)))
            while mp.mpf(num) / mp.mpf(den) < v:
                num += 1
            return num, den
        else:
            step = 10 ** (-scale_pow10)
            q = int(mp.ceil(v / mp.mpf(step)))
            while mp.mpf(q * step) < v:
                q += 1
            return q * step, 1


def rat_bound_floor(
    val: Any,
    scale_pow10: int | None = None,
    digits: int = 10,
    reduce: bool = False,
) -> dict[str, int]:
    """Return exact rational {'num': n, 'den': d} guaranteed <= val (using lower endpoint if interval)."""
    if isinstance(val, Fraction):
        return {"num": int(val.numerator), "den": int(val.denominator)}
    lo_val, _ = _to_mpf_pair(val)
    k = scale_pow10 if scale_pow10 is not None else _scale_for_digits(abs(lo_val), digits)
    num, den = _conservative_floor_int(lo_val, k)
    if reduce and den > 1:
        g = math.gcd(abs(num), den)
        num //= g
        den //= g
    return {"num": int(num), "den": int(den)}


def rat_bound_ceil(
    val: Any,
    scale_pow10: int | None = None,
    digits: int = 10,
    reduce: bool = False,
) -> dict[str, int]:
    """Return exact rational {'num': n, 'den': d} guaranteed >= val (using upper endpoint if interval)."""
    if isinstance(val, Fraction):
        return {"num": int(val.numerator), "den": int(val.denominator)}
    _, hi_val = _to_mpf_pair(val)
    k = scale_pow10 if scale_pow10 is not None else _scale_for_digits(abs(hi_val), digits)
    num, den = _conservative_ceil_int(hi_val, k)
    if reduce and den > 1:
        g = math.gcd(abs(num), den)
        num //= g
        den //= g
    return {"num": int(num), "den": int(den)}


def mpf_to_rational_bounds(val: Any, digits: int = 12) -> dict[str, int]:
    """
    Convert an mpf / iv.mpf / float / Fraction to outward-rounded exact rational bounds:
      {'lo_num': ..., 'lo_den': ..., 'hi_num': ..., 'hi_den': ...}
    guaranteeing lo_num / lo_den <= lo(val) <= hi(val) <= hi_num / hi_den.
    """
    if isinstance(val, Fraction):
        return {
            "lo_num": int(val.numerator),
            "lo_den": int(val.denominator),
            "hi_num": int(val.numerator),
            "hi_den": int(val.denominator),
        }
    lo_val, hi_val = _to_mpf_pair(val)
    mag = max(abs(lo_val), abs(hi_val))
    k = _scale_for_digits(mag, digits)
    lo_num, lo_den = _conservative_floor_int(lo_val, k)
    hi_num, hi_den = _conservative_ceil_int(hi_val, k)
    assert Fraction(lo_num, lo_den) <= Fraction(hi_num, hi_den)
    return {
        "lo_num": int(lo_num),
        "lo_den": int(lo_den),
        "hi_num": int(hi_num),
        "hi_den": int(hi_den),
    }


def iv_to_rational_dict(
    x: Any,
    scale_pow10: int | None = None,
    digits: int = 12,
) -> dict[str, int]:
    """
    Convert an mpmath.iv interval (or mpf/float/Fraction) cleanly to exact integer
    rational endpoints {'lo_num', 'lo_den', 'hi_num', 'hi_den'} via conservative
    outward rounding (floor on lower endpoint, ceil on upper endpoint).
    """
    if scale_pow10 is None:
        return mpf_to_rational_bounds(x, digits=digits)
    lo_val, hi_val = _to_mpf_pair(x)
    lo_num, lo_den = _conservative_floor_int(lo_val, scale_pow10)
    hi_num, hi_den = _conservative_ceil_int(hi_val, scale_pow10)
    assert Fraction(lo_num, lo_den) <= Fraction(hi_num, hi_den)
    return {
        "lo_num": int(lo_num),
        "lo_den": int(lo_den),
        "hi_num": int(hi_num),
        "hi_den": int(hi_den),
    }


def default_cert_path(script_path: Path, cert_basename: str) -> Path:
    """Resolve `<repo_root>/certificates/<cert_basename>` relative to script_path."""
    repo_root = Path(script_path).resolve().parent.parent
    return repo_root / "certificates" / cert_basename


def write_certificate(
    cert_path: Path,
    payload: dict[str, Any],
    script_path: Path,
    seed: int | None = None,
) -> str:
    """
    Write deterministic sorted-key JSON certificate (no wall-clock timestamps)
    and return its SHA-256 hex digest.
    """
    out_path = Path(cert_path)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    meta = get_env_metadata(script_path=script_path, seed=seed)
    doc = {
        "certificate": payload,
        "metadata": meta,
        "schema_version": "1.0",
    }
    encoded = json.dumps(doc, sort_keys=True, indent=2) + "\n"
    out_path.write_text(encoded, encoding="utf-8", newline="\n")
    return sha256_file(out_path)
