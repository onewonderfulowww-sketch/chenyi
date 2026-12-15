#!/usr/bin/env python3
"""
Deterministic JSON Certificate -> Lean 4.16.0 Code Generator (C3).

Reads machine-generated CAP certificates from `certificates/*.json`:
  - certificates/g5_certificate.json
  - certificates/cap3_certificate.json
  - certificates/cap5_certificate.json
  - certificates/f3_certificate.json

and deterministically generates:
  mathlib_formalization/PompeiuMathlib/GeneratedCertificates.lean

which imports ONLY `PompeiuMathlib.IntervalArithmetic`, exports exact
`RatInterval` and `Q` constants with ZERO hand-copied literals, and proves
the core rational inequalities with ZERO `sorry` and ZERO `native_decide`.

Stdlib-only; compatible with Python 3.11+ and Python 3.14+.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CERT_DIR = ROOT / "certificates"
DEFAULT_OUT_FILE = (
    ROOT / "mathlib_formalization" / "PompeiuMathlib" / "GeneratedCertificates.lean"
)

REQUIRED_CERTS = [
    ("cap3", "cap3_certificate.json"),
    ("cap5", "cap5_certificate.json"),
    ("f3", "f3_certificate.json"),
    ("g5", "g5_certificate.json"),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _pow10_exp(n: int) -> int | None:
    """Return k if n == 10**k with k >= 12, else None."""
    if n < 10**12:
        return None
    s = str(n)
    if s[0] == "1" and set(s[1:]) == {"0"}:
        return len(s) - 1
    return None


def _split_pow10_factor(n: int) -> tuple[int, int]:
    """Factor n = m * 10**k with maximal k >= 0 (for n != 0)."""
    if n == 0:
        return 0, 0
    sign = -1 if n < 0 else 1
    a = abs(n)
    k = 0
    while a % 10 == 0:
        a //= 10
        k += 1
    return sign * a, k


def fmt_rat_lean(num: int, den: int) -> str:
    """Format an exact rational num / den as a clean Lean 4 `Q` expression."""
    if den <= 0:
        raise ValueError(f"Denominator must be positive, got {den}")
    if den == 1:
        m, k = _split_pow10_factor(num)
        if k >= 12:
            m_str = f"({m} : ℚ)" if m < 0 else f"({m} : ℚ)"
            return f"{m_str} * (10 : ℚ) ^ {k}"
        return f"({num} : ℚ)"
    exp_d = _pow10_exp(den)
    n_str = f"({num} : ℚ)"
    if exp_d is not None:
        return f"{n_str} / (10 : ℚ) ^ {exp_d}"
    return f"{n_str} / {den}"


def rat_from_dict(d: dict[str, Any]) -> Fraction:
    return Fraction(int(d["num"]), int(d["den"]))


def interval_fracs(d: dict[str, Any]) -> tuple[Fraction, Fraction]:
    lo = Fraction(int(d["lo_num"]), int(d["lo_den"]))
    hi = Fraction(int(d["hi_num"]), int(d["hi_den"]))
    if lo > hi:
        raise ValueError(f"Invalid interval: lo={lo} > hi={hi}")
    return lo, hi


def emit_rat_def(name: str, d: dict[str, Any], doc: str) -> list[str]:
    num = int(d["num"])
    den = int(d["den"])
    return [
        f"/-- {doc} -/",
        f"def {name} : ℚ := {fmt_rat_lean(num, den)}",
        "",
    ]


def emit_interval_def(name: str, d: dict[str, Any], doc: str) -> list[str]:
    lo_num, lo_den = int(d["lo_num"]), int(d["lo_den"])
    hi_num, hi_den = int(d["hi_num"]), int(d["hi_den"])
    lo_f, hi_f = interval_fracs(d)
    assert lo_f <= hi_f
    return [
        f"/-- {doc} -/",
        f"def {name} : RatInterval where",
        f"  lo := {fmt_rat_lean(lo_num, lo_den)}",
        f"  hi := {fmt_rat_lean(hi_num, hi_den)}",
        "  valid := by norm_num",
        "",
    ]


def load_certificates(cert_dir: Path) -> tuple[dict[str, dict[str, Any]], dict[str, str]]:
    certs: dict[str, dict[str, Any]] = {}
    hashes: dict[str, str] = {}
    for key, fname in REQUIRED_CERTS:
        p = cert_dir / fname
        if not p.exists():
            raise FileNotFoundError(f"Required certificate not found: {p}")
        hashes[fname] = sha256_file(p)
        certs[key] = json.loads(p.read_text(encoding="utf-8"))
    return certs, hashes


def render_lean(certs: dict[str, dict[str, Any]], hashes: dict[str, str]) -> str:
    cap3 = certs["cap3"]["certificate"]
    cap5 = certs["cap5"]["certificate"]
    f3 = certs["f3"]["certificate"]
    g5 = certs["g5"]["certificate"]

    cap3_meta = certs["cap3"]["metadata"]
    cap5_meta = certs["cap5"]["metadata"]
    f3_meta = certs["f3"]["metadata"]
    g5_meta = certs["g5"]["metadata"]

    # Validate mathematical consistency in Python Fraction before emitting Lean proofs
    sectors = sorted(
        cap3["sectors"],
        key=lambda s: (int(s["q"]), 0 if s["parity"] == "cos" else 1),
    )
    if len(sectors) != 8:
        raise ValueError(f"CAP-3 must contain 8 certified sectors, found {len(sectors)}")
    cap3_min_gap = rat_from_dict(cap3["min_delta_rel_lo"])
    cap3_dv_abs = rat_from_dict(cap3["delta_v_abs_lo"])
    if not (cap3_min_gap > 0 and cap3_dv_abs > 0):
        raise ValueError("CAP-3 Weyl margin must be strictly positive")
    for s in sectors:
        sgap = rat_from_dict(s["rel_gap_lo"])
        tlo_lo, _ = interval_fracs(s["tau_lo"])
        _, thi_hi = interval_fracs(s["tau_hi"])
        if not (sgap > 0 and cap3_min_gap <= sgap and tlo_lo > 1 and thi_hi < 1):
            raise ValueError(f"CAP-3 sector {s['id']} failed rational consistency")

    y0_q = rat_from_dict(cap5["Y0"])
    z1_q = rat_from_dict(cap5["Z1"])
    z2_q = rat_from_dict(cap5["Z2"])
    r_q = rat_from_dict(cap5["r_star"])
    if not (y0_q + (z1_q - 1) * r_q + z2_q * r_q * r_q < 0):
        raise ValueError("CAP-5 Form-2 radii polynomial >= 0 in certificate")
    if not (z1_q + 2 * z2_q * r_q < 1):
        raise ValueError("CAP-5 contraction constant >= 1 in certificate")
    norm_lo, norm_hi = interval_fracs(cap5["norm_phi_prime_interval"])
    re_lo, _ = interval_fracs(cap5["re_ratio_interval"])
    kap_floor = rat_from_dict(cap5["kappa_floor_rat"])
    if not (norm_lo > 0 and 1 + re_lo > 0 and kap_floor > 0 and kap_floor <= (1 + re_lo) / norm_hi):
        raise ValueError("CAP-5 curvature ratio check failed in certificate")

    lines: list[str] = [
        "import PompeiuMathlib.IntervalArithmetic",
        "",
        "/-!",
        "# Auto-Generated Machine-Readable CAP Rational Certificates",
        "",
        "DO NOT EDIT THIS FILE MANUALLY.",
        "Generated deterministically by `scripts/generate_lean_certificates.py` from:",
        f"- `certificates/cap3_certificate.json` (sha256: `{hashes['cap3_certificate.json']}`,",
        f"  script `{cap3_meta['script_name']}` sha256: `{cap3_meta['script_sha256']}`)",
        f"- `certificates/cap5_certificate.json` (sha256: `{hashes['cap5_certificate.json']}`,",
        f"  script `{cap5_meta['script_name']}` sha256: `{cap5_meta['script_sha256']}`)",
        f"- `certificates/f3_certificate.json` (sha256: `{hashes['f3_certificate.json']}`,",
        f"  script `{f3_meta['script_name']}` sha256: `{f3_meta['script_sha256']}`)",
        f"- `certificates/g5_certificate.json` (sha256: `{hashes['g5_certificate.json']}`,",
        f"  script `{g5_meta['script_name']}` sha256: `{g5_meta['script_sha256']}`)",
        "",
        "Every constant below is extracted directly from machine-generated JSON certificates",
        "(ZERO hand-copied literals, ZERO `sorry`, ZERO `native_decide`).",
        "-/",
        "",
        "namespace PompeiuMathlib",
        "",
        "/-! ## 1. CAP-3 (`D_10` 8-Sector Infinite-Dimensional Spectral Isolation) -/",
        "",
    ]

    lines.extend(emit_interval_def("cap3_k0_interval", cap3["k0_interval"], "CAP-3 certified wavenumber `k_0` rational interval."))
    lines.extend(emit_interval_def("cap3_mu0_interval", cap3["mu0_interval"], "CAP-3 certified eigenvalue `mu_0 = k_0^2` rational interval."))
    lines.extend(emit_rat_def("cap3_v_min_lo_rat", cap3["v_min_lo"], "CAP-3 global potential lower bound `V_min`."))
    lines.extend(emit_rat_def("cap3_v_max_hi_rat", cap3["v_max_hi"], "CAP-3 global potential upper bound `V_max`."))
    lines.extend(emit_rat_def("cap3_min_delta_rel_rat", cap3["min_delta_rel_lo"], "CAP-3 uniform relative Weyl spectral gap `delta_rel` across all 8 sectors."))
    lines.extend(emit_rat_def("cap3_delta_v_abs_rat", cap3["delta_v_abs_lo"], "CAP-3 absolute potential perturbation radius `delta_V = delta_rel * V_min`."))

    sector_defs_for_dsimp: list[str] = ["cap3_min_delta_rel_rat"]
    sector_props: list[str] = []
    for s in sectors:
        sid = str(s["id"])
        tag = str(s["tag"])
        role = str(s["role"])
        tlo_name = f"cap3_sector_{sid}_tau_lo"
        thi_name = f"cap3_sector_{sid}_tau_hi"
        gap_name = f"cap3_sector_{sid}_rel_gap_lo"
        lines.extend(emit_interval_def(tlo_name, s["tau_lo"], f"CAP-3 sector `{tag}` ({role}) lower-threshold enclosure `tau_lo > 1`."))
        lines.extend(emit_interval_def(thi_name, s["tau_hi"], f"CAP-3 sector `{tag}` ({role}) upper-threshold enclosure `tau_hi < 1`."))
        lines.extend(emit_rat_def(gap_name, s["rel_gap_lo"], f"CAP-3 sector `{tag}` ({role}) certified relative spectral gap lower bound."))
        sector_defs_for_dsimp.extend([tlo_name, thi_name, gap_name])
        sector_props.append(
            f"(0 < {gap_name} ∧ cap3_min_delta_rel_rat ≤ {gap_name} ∧ 1 < {tlo_name}.lo ∧ {thi_name}.hi < 1)"
        )

    lines.append("/-- Machine-checked positivity and ordering of all 8 CAP-3 sector spectral gaps. -/")
    lines.append("theorem cap3_all_sectors_gap_pos :")
    for idx, prop in enumerate(sector_props):
        sep = " ∧" if idx < len(sector_props) - 1 else " := by"
        lines.append(f"    {prop}{sep}")
    dsimp_list = ", ".join(sector_defs_for_dsimp)
    lines.append(f"  dsimp only [{dsimp_list}]")
    lines.append("  norm_num")
    lines.append("")

    lines.extend([
        "/-- Machine-checked CAP-3 Weyl stability margin positivity. -/",
        "theorem cap3_weyl_margin_pos :",
        "    0 < cap3_min_delta_rel_rat ∧ 0 < cap3_delta_v_abs_rat := by",
        "  dsimp only [cap3_min_delta_rel_rat, cap3_delta_v_abs_rat]",
        "  norm_num",
        "",
        "/-! ## 2. CAP-5 (`D_182` Strictly Convex 2D Counterexample) -/",
        "",
    ])

    lines.extend(emit_rat_def("cap5_r_star", cap5["r_star"], "CAP-5 certified Banach ball contraction radius `r*`."))
    lines.extend(emit_rat_def("cap5_Y0", cap5["Y0"], "CAP-5 certified residual bound `Y_0`."))
    lines.extend(emit_rat_def("cap5_Z0", cap5["Z0"], "CAP-5 certified finite defect bound `Z_0`."))
    lines.extend(emit_rat_def("cap5_Z1", cap5["Z1"], "CAP-5 certified linear contraction defect bound `Z_1`."))
    lines.extend(emit_rat_def("cap5_Z2", cap5["Z2"], "CAP-5 certified quadratic Lipschitz bound `Z_2`."))
    lines.extend(emit_interval_def("cap5_norm_phi_prime_interval", cap5["norm_phi_prime_interval"], "CAP-5 global enclosure of normalized `‖Φ'(e^{iθ})‖` over `∂D`."))
    lines.extend(emit_interval_def("cap5_re_ratio_interval", cap5["re_ratio_interval"], "CAP-5 global enclosure of `Re(e^{iθ} Φ''(e^{iθ}) / Φ'(e^{iθ}))` over `∂D`."))
    lines.extend(emit_rat_def("cap5_kappa_floor_rat", cap5["kappa_floor_rat"], "CAP-5 certified rational lower bound on global boundary curvature `κ(θ)`."))
    lines.extend(emit_interval_def("cap5_kappa_envelope_interval", cap5["kappa_envelope"], "CAP-5 global boundary curvature enclosure `[κ_min, κ_max]`."))
    lines.extend(emit_interval_def("cap5_k_star_interval", cap5["k_star_interval"], "CAP-5 certified normalized wavenumber `k*`."))
    lines.extend(emit_interval_def("cap5_mu_star_interval", cap5["mu_star_interval"], "CAP-5 certified normalized eigenvalue `μ* = (k*)^2`."))
    lines.extend(emit_rat_def("cap5_unival_hi_rat", cap5["unival_hi"], "CAP-5 global univalence upper bound `sup |Φ*' - 1|`."))
    lines.extend(emit_rat_def("cap5_a1_norm_lo_rat", cap5["a1_norm_lo"], "CAP-5 strict non-diskness lower bound `|a_1*|`."))
    lines.extend(emit_rat_def("cap5_delta_v_a1_lo_rat", cap5["delta_v_a1_lo"], "CAP-5 A_1-sector Weyl stability radius `δ_{V,A1}`."))
    lines.extend(emit_rat_def("cap5_diff_v_star_hi_rat", cap5["diff_v_star_hi"], "CAP-5 potential perturbation bound `‖V* - V̄‖_∞`."))

    alpha_leading = sorted(cap5["alpha_bar_leading"], key=lambda item: int(item["q"]))
    if len(alpha_leading) < 5:
        raise ValueError("CAP-5 certificate must include alpha_bar[0..4]")
    for item in alpha_leading[:5]:
        q_idx = int(item["q"])
        lines.extend(
            emit_interval_def(
                f"cap5_alpha_bar_{q_idx}",
                item["raw_interval"],
                f"CAP-5 leading frozen conformal derivative coefficient `alpha_bar[{q_idx}]`.",
            )
        )
        lines.extend(
            emit_interval_def(
                f"cap5_alpha_bar_norm_{q_idx}",
                item["normalized_interval"],
                f"CAP-5 normalized conformal derivative coefficient `alpha_bar[{q_idx}] / alpha_bar[0]`.",
            )
        )

    lines.extend([
        "/-- Machine-checked CAP-5 Form-2 Radii Polynomial inequality `p_2(r*) < 0`. -/",
        "theorem cap5_radii_poly_neg :",
        "    cap5_Y0 + (cap5_Z1 - 1) * cap5_r_star + cap5_Z2 * cap5_r_star * cap5_r_star < 0 := by",
        "  dsimp only [cap5_Y0, cap5_Z1, cap5_Z2, cap5_r_star]",
        "  norm_num",
        "",
        "/-- Machine-checked CAP-5 Form-1 Radii Polynomial inequality `p_1(r*) < 0`. -/",
        "theorem cap5_radii_poly_form1_neg :",
        "    cap5_Y0 + (cap5_Z1 - 1) * cap5_r_star + (1 / 2 : ℚ) * cap5_Z2 * cap5_r_star * cap5_r_star < 0 := by",
        "  dsimp only [cap5_Y0, cap5_Z1, cap5_Z2, cap5_r_star]",
        "  norm_num",
        "",
        "/-- Machine-checked CAP-5 Banach contraction inequality `Z_1 + 2 Z_2 r* < 1`. -/",
        "theorem cap5_contraction_lt_one :",
        "    cap5_Z1 + 2 * cap5_Z2 * cap5_r_star < 1 := by",
        "  dsimp only [cap5_Z1, cap5_Z2, cap5_r_star]",
        "  norm_num",
        "",
        "/-- Machine-checked CAP-5 global strict convexity curvature ratio positivity. -/",
        "theorem cap5_curvature_ratio_pos :",
        "    0 < cap5_norm_phi_prime_interval.lo ∧",
        "    0 < 1 + cap5_re_ratio_interval.lo ∧",
        "    cap5_kappa_floor_rat ≤ (1 + cap5_re_ratio_interval.lo) / cap5_norm_phi_prime_interval.hi ∧",
        "    0 < cap5_kappa_floor_rat := by",
        "  dsimp only [cap5_norm_phi_prime_interval, cap5_re_ratio_interval, cap5_kappa_floor_rat]",
        "  norm_num",
        "",
        "/-- Machine-checked CAP-5 univalence, non-diskness, and A_1 Weyl linkage bounds. -/",
        "theorem cap5_geometry_and_weyl_valid :",
        "    cap5_unival_hi_rat < 1 ∧ 0 < cap5_a1_norm_lo_rat ∧ cap5_diff_v_star_hi_rat < cap5_delta_v_a1_lo_rat := by",
        "  dsimp only [cap5_unival_hi_rat, cap5_a1_norm_lo_rat, cap5_diff_v_star_hi_rat, cap5_delta_v_a1_lo_rat]",
        "  norm_num",
        "",
        "/-! ## 3. Frontier G5 (Unconstrained Spectral Floors) -/",
        "",
    ])

    lines.extend(emit_rat_def("g5_rect_floor_rat", g5["rect_floor_exact"], "G5 exact Schiffer-admissible rectangle minimum ratio `min(λ_5/λ_3) = 44/35`."))
    lines.extend(emit_interval_def("g5_j21_j11_interval", g5["j21_over_j11_interval"], "G5 certified disk Bessel zero ratio `j_{2,1} / j_{1,1}`."))
    lines.extend(emit_rat_def("g5_j21_j11_lo_rat", g5["j21_over_j11_lo"], "G5 conservative rational lower bound on `j_{2,1} / j_{1,1}`."))
    lines.extend(emit_interval_def("g5_area_ratio_interval", g5["area_ratio_3j01sq_over_j11sq"], "G5 certified disk area threshold `3 j_{0,1}^2 / j_{1,1}^2`."))

    lines.extend([
        "/-- Machine-checked G5 rational floor and Bessel ratio bounds. -/",
        "theorem g5_spectral_floors_valid :",
        "    1 < g5_rect_floor_rat ∧ 1 < g5_j21_j11_lo_rat ∧ g5_j21_j11_lo_rat ≤ g5_j21_j11_interval.lo := by",
        "  dsimp only [g5_rect_floor_rat, g5_j21_j11_lo_rat, g5_j21_j11_interval]",
        "  norm_num",
        "",
        "/-! ## 4. Frontier F3 (Infinite Sub-Threshold Families & Olver/Hankel Ray) -/",
        "",
    ])

    f3_rat = f3["exact_rational_invariants"]
    lines.extend(emit_interval_def("f3_hankel_leading_cert", f3["hankel_leading_cert"], "F3 certified Olver/Hankel continued-fraction ray root `y(1/6)` in `[1.1, 1.9]`."))
    lines.extend(emit_rat_def("f3_gamma_lo_rat", f3_rat["window"]["gamma_lo"], "F3 sub-threshold window lower endpoint `γ_- = 11/10`."))
    lines.extend(emit_rat_def("f3_gamma_hi_rat", f3_rat["window"]["gamma_hi"], "F3 sub-threshold window upper endpoint `γ_+ = 19/10`."))
    lines.extend(emit_rat_def("f3_gap_s2_rat", f3_rat["window"]["gap_s2"], "F3 uniform `s ≥ 2` gap `4 - γ_+^2 = 39/100`."))
    lines.extend(emit_rat_def("f3_c3_min_rat", f3_rat["cubic_lower_bound"]["c3_min"], "F3 uniform cubic coefficient lower bound `c_{3,min} = 363/8000`."))
    lines.extend(emit_rat_def("f3_ivt_lo_rat", f3_rat["ivt_sign_change"]["f_lo"], "F3 IVT lower-endpoint bound `f(1/2) ≥ 95/128 > 0`."))
    lines.extend(emit_rat_def("f3_ivt_hi_rat", f3_rat["ivt_sign_change"]["f_hi"], "F3 IVT upper-endpoint bound `f(3/2) ≤ -79/128 < 0`."))

    lines.extend([
        "/-- Machine-checked F3 Hankel/Olver ray enclosure and sub-threshold rational invariants. -/",
        "theorem f3_subthreshold_invariants_valid :",
        "    f3_gamma_lo_rat < f3_hankel_leading_cert.lo ∧",
        "    f3_hankel_leading_cert.hi < f3_gamma_hi_rat ∧",
        "    0 < f3_gap_s2_rat ∧",
        "    (1 / 25 : ℚ) < f3_c3_min_rat ∧",
        "    0 < f3_ivt_lo_rat ∧",
        "    f3_ivt_hi_rat < 0 := by",
        "  dsimp only [f3_gamma_lo_rat, f3_gamma_hi_rat, f3_hankel_leading_cert, f3_gap_s2_rat, f3_c3_min_rat, f3_ivt_lo_rat, f3_ivt_hi_rat]",
        "  norm_num",
        "",
        "end PompeiuMathlib",
        "",
    ])

    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Generate or verify Lean 4 GeneratedCertificates.lean from certificates/*.json."
    )
    parser.add_argument(
        "--cert-dir",
        type=str,
        default=str(DEFAULT_CERT_DIR),
        help="Directory containing CAP JSON certificates (default: certificates/).",
    )
    parser.add_argument(
        "--out",
        type=str,
        default=str(DEFAULT_OUT_FILE),
        help="Output Lean file path (default: mathlib_formalization/PompeiuMathlib/GeneratedCertificates.lean).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify that the existing Lean file is byte-identical to what certificates/*.json generate.",
    )
    args = parser.parse_args()

    cert_dir = Path(args.cert_dir)
    out_file = Path(args.out)

    try:
        certs, hashes = load_certificates(cert_dir)
        rendered = render_lean(certs, hashes)
    except Exception as exc:
        print(f"ERROR: failed to generate Lean certificates: {exc}", file=sys.stderr)
        return 1

    if args.check:
        if not out_file.exists():
            print(f"ERROR: generated Lean file missing: {out_file}", file=sys.stderr)
            return 1
        existing = out_file.read_text(encoding="utf-8")
        if existing != rendered:
            print(
                f"ERROR: {out_file} is OUT OF SYNC with {cert_dir}/*.json! "
                "Re-run `python scripts/generate_lean_certificates.py`.",
                file=sys.stderr,
            )
            return 1
        out_sha = sha256_file(out_file)
        print(f"GENERATED LEAN CERTIFICATES SYNC CHECK: PASSED ({out_file.name}, sha256={out_sha})")
        return 0

    out_file.parent.mkdir(parents=True, exist_ok=True)
    out_file.write_text(rendered, encoding="utf-8", newline="\n")
    out_sha = sha256_file(out_file)
    print(f"Generated {out_file} ({len(rendered)} bytes, sha256={out_sha})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
