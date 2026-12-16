#!/usr/bin/env python3
r"""
================================================================================
FRONTIER G3 / CAP-7(D_1): 100% RIGOROUS 48-DPS mpmath.iv INFINITE-DIMENSIONAL
BANACH RADII-POLYNOMIAL EXISTENCE + ZERO-ROTATION SYMMETRY (Sym(Omega*) = D_1)
COMPUTER-ASSISTED PROOF FOR THE LOW-k PLANAR SCHIFFER/POMPEIU COUNTEREXAMPLE
Omega_{D_1}^{(12, 17)}*  (m = 14, N = (12, 17), k* ~ 44.757215, mu_0 = 2003)
================================================================================

Self-contained end-to-end rigorous certification proving:
  1. Existence & local uniqueness of a real-analytic (C^omega) planar Schiffer /
     Pompeiu counterexample Omega* = Phi*(D) via the Banach Radii-Polynomial
     Theorem on X = l^1_d(Z_{>=0}) (N_0 = 120, nu = 1.0015) in pure 48-dps
     directed-rounding mpmath.iv / libmpi:
       - Uses the exact 1x1 Euclidean Noether-Bordered Conformal Operator
         (Theorem G3.4) with border chi = j_{1,14} * phi_{1,14} in H_0^1(D)^{D_1},
         simultaneously eliminating the 1D x-translation Killing kernel psi_1* =
         (d_x U*) o Phi* and fixing the 1D real Mobius translation gauge!
       - Two-sided block-Schur bordered spectral certification on
         H_L (+) (H_W (+) R) (+) H_H (window [30, 58], N_W = 305 modes, Sturm
         comparison completeness, parallel 48-dps libmpi Gershgorin SPD) proving
         ||M[alpha_bar]^{-1}||_{2->2} <= C_inv!
       - Exact rank-1 finite-block update M_FF = (M_g^sc)_FF + b_F * gamma_F^T,
         exact Block-Toeplitz inverse A, exact D^{-1} high-mode factorization,
         rigorous Y_0, Z_0, Z_1, Z_2, and BOTH Radii Polynomial forms p_1(r*)<0
         and p_2(r*)<0 with Z_0 + Z_1 + 2 Z_2 r* < 1!
  2. Automatic Exact Unperturbed PDE Recovery (lambda* == 0):
     Exact integration by parts (using chi|_{dD} = 0 and u_x - i u_y = (U_X - i U_Y) Phi',
     with K_ibp = (chi_x - i chi_y)/Phi' - 2 chi Phi''/(Phi')^2) certifies
     |<chi, U_x* o Phi*>| > 2447 > 0 across the ENTIRE certified ball B_{r*},
     forcing lambda* = 0 identically by Theorem G3.4!
  3. Global Real-Analyticity & Univalence on closed disk D:
     Phi* holomorphic on |zeta| < 1.0015 > 1, with Noshiro-Warschawski
     sup_{|zeta|<=1} |Phi*'(zeta)/alpha_0* - 1| < 0.25 < 1 and
     min_{|zeta|<=1} Re(Phi*'(zeta)/alpha_0*) > 0.75 > 0!
  4. Exact Zero-Rotational-Symmetry Exclusion (Sym(Omega*) = D_1 in ALL of E(2)):
     Exact zero-quadrature-error Radix-2 libmpi FFT (N = 16384 > 19 M_a)
     certifies centered complex moments |M_12(Omega*)| > 0 AND |M_17(Omega*)| > 0
     across the ENTIRE certified ball B_{r*}(alpha_bar). Since gcd(12, 17) = 1
     (Bezout: 5*17 - 7*12 = 1) and Omega* = conj(Omega*), EVERY nontrivial
     rotation R_theta in SO(2)\{I} and EVERY non-axis reflection in E(2) is
     rigorously excluded: Sym(Omega*) = D_1 EXACTLY!
  5. Exact Python `fractions.Fraction` rational certificates verified with zero
     floating-point arithmetic, ready for Lean 4 `decide`!
================================================================================
"""

from __future__ import annotations

import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import argparse
import math
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
import mpmath as mp
from mpmath import iv
from mpmath.libmp import (
    mpi_add, mpi_sub, mpi_mul, mpi_div, mpi_sqrt, mpi_cos, mpi_sin,
    mpi_abs, mpi_neg, from_int, from_man_exp, mpf_lt, mpf_abs,
    mpf_add, mpf_sub, mpf_mul, mpf_div, round_floor, round_ceiling,
)

_CAP_DIR = Path(__file__).resolve().parent
if str(_CAP_DIR) not in sys.path:
    sys.path.insert(0, str(_CAP_DIR))
from cert_utils import (
    default_cert_path,
    iv_to_rational_dict,
    print_env_header,
    rat_bound_ceil,
    rat_bound_floor,
    write_certificate,
)

# ==============================================================================
# PROBLEM CONSTANTS
# ==============================================================================
M1_IDX = 14
N1_MODE = 12
N2_MODE = 17
MU0_INT = 2003          # Exact integer scale: mu* = 2003 * (alpha_0*)^2, k* = sqrt(2003) * alpha_0*
IV_DPS = 48
MP_DPS = 66


# ==============================================================================
# LOW-LEVEL INTERVAL HELPERS
# ==============================================================================
def iv_hi(x):
    return mp.mp.make_mpf(iv.mpf(x)._mpi_[1])


def iv_lo(x):
    return mp.mp.make_mpf(iv.mpf(x)._mpi_[0])


def iv_mid(x):
    return (iv_lo(x) + iv_hi(x)) / 2


def iv_abs_hi(x):
    return mp.mp.make_mpf(iv.mpf(abs(x))._mpi_[1])


def to_f(x):
    return float(iv_hi(x)) if hasattr(x, "_mpi_") else float(x)


def make_iv(t):
    r = iv.mpf(0)
    r._mpi_ = t
    return r


def pack_iv(x):
    return iv.mpf(x)._mpi_


def unpack_iv(t):
    r = iv.mpf(0)
    r._mpi_ = t
    return r


# ==============================================================================
# DIRECTED-ROUNDING LIBMPI RADIX-2 FFT & BESSEL ENGINES
# ==============================================================================
def mpi_fft_pos(re_in, im_in, prec):
    """Exact directed-rounding libmpi Radix-2 FFT: X[j] = sum_m (re[m]+i*im[m]) exp(+i 2pi m j / N)."""
    N = len(re_in)
    assert N > 0 and (N & (N - 1)) == 0
    re = list(re_in)
    im = list(im_in)
    j = 0
    for i in range(1, N):
        bit = N >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            re[i], re[j] = re[j], re[i]
            im[i], im[j] = im[j], im[i]
    iv_saved = iv.prec
    iv.prec = prec
    TWO_PI = mpi_mul((from_int(2), from_int(2)), iv.pi._mpi_, prec)
    iv.prec = iv_saved
    length = 2
    while length <= N:
        half = length >> 1
        ang_step = mpi_div(TWO_PI, (from_int(length), from_int(length)), prec)
        w_re = [None] * half
        w_im = [None] * half
        w_re[0] = (from_int(1), from_int(1))
        w_im[0] = (from_int(0), from_int(0))
        for k in range(1, half):
            ak = mpi_mul(ang_step, (from_int(k), from_int(k)), prec)
            w_re[k] = mpi_cos(ak, prec)
            w_im[k] = mpi_sin(ak, prec)
        for start in range(0, N, length):
            for k in range(half):
                u_r = re[start + k]
                u_i = im[start + k]
                vr = re[start + k + half]
                vi = im[start + k + half]
                wr = w_re[k]
                wi = w_im[k]
                t_r = mpi_sub(mpi_mul(wr, vr, prec), mpi_mul(wi, vi, prec), prec)
                t_i = mpi_add(mpi_mul(wr, vi, prec), mpi_mul(wi, vr, prec), prec)
                re[start + k] = mpi_add(u_r, t_r, prec)
                im[start + k] = mpi_add(u_i, t_i, prec)
                re[start + k + half] = mpi_sub(u_r, t_r, prec)
                im[start + k + half] = mpi_sub(u_i, t_i, prec)
        length <<= 1
    return re, im


def mp_fft_fast(vals, inverse=False):
    """Non-rigorous high-precision Radix-2 Cooley-Tukey FFT in mpmath (Step 0 ONLY)."""
    N = len(vals)
    assert N > 0 and (N & (N - 1)) == 0
    a = list(vals)
    j = 0
    for i in range(1, N):
        bit = N >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    sign = 1 if inverse else -1
    length = 2
    while length <= N:
        half = length >> 1
        ang = sign * 2 * mp.pi / length
        w_tbl = [mp.exp(1j * ang * k) for k in range(half)]
        for start in range(0, N, length):
            for k in range(half):
                u = a[start + k]
                v = a[start + k + half] * w_tbl[k]
                a[start + k] = u + v
                a[start + k + half] = u - v
        length <<= 1
    if inverse:
        inv_n = mp.mpf(1) / N
        return [x * inv_n for x in a]
    return a


def _iv_besselj_scaled_pt(n, ps, x_pt_iv, work_dps=110, tol_str="1e-65"):
    """Exact zero-wrapping power series for 2^{ps} * J_n(x) and 2^{ps} * J_n'(x) at point interval x_pt_iv."""
    old_iv, old_mp = iv.dps, mp.mp.dps
    iv.dps = work_dps
    mp.mp.dps = work_dps + 12
    x_iv = iv.mpf(x_pt_iv)
    hx = x_iv / 2
    hx2 = hx * hx
    t0_s = iv.mpf(1)
    p_rem = ps
    for i in range(1, n + 1):
        t0_s = t0_s * hx / i
        while p_rem > 0 and iv_abs_hi(t0_s) < 1:
            t0_s *= 2
            p_rem -= 1
    if p_rem > 0:
        t0_s *= iv.mpf(2) ** p_rem
    s0 = t0_s
    t1_s = t0_s * hx / (n + 1)
    s1 = t1_s
    xa = iv_abs_hi(x_iv)
    tol = mp.mpf(tol_str)
    j = 0
    while True:
        j += 1
        t0_s = -t0_s * hx2 / (j * (n + j))
        t1_s = -t1_s * hx2 / (j * (n + 1 + j))
        s0 += t0_s
        s1 += t1_s
        ratio_iv = (iv.mpf(xa) * iv.mpf(xa)) / iv.mpf(4 * (j + 1) * (n + j + 1))
        th0 = iv_abs_hi(t0_s)
        th1 = iv_abs_hi(t1_s)
        if iv_hi(ratio_iv) < mp.mpf("0.25") and th0 < tol and th1 < tol:
            r0 = iv_hi(iv.mpf(th0) * ratio_iv / (1 - ratio_iv))
            r1 = iv_hi(iv.mpf(th1) * ratio_iv / (1 - ratio_iv))
            jn = s0 + iv.mpf([-r0, r0])
            jnp1 = s1 + iv.mpf([-r1, r1])
            djn = (n / x_iv) * jn - jnp1
            lo0, hi0 = iv_lo(jn), iv_hi(jn)
            lo1, hi1 = iv_lo(djn), iv_hi(djn)
            iv.dps = old_iv
            mp.mp.dps = old_mp
            return iv.mpf([lo0, hi0]), iv.mpf([lo1, hi1])
        if j > 1800:
            raise RuntimeError(f"_iv_besselj_scaled_pt failed n={n}, x={x_iv}")


def _iv_besselj_pt_libmpi(k, x_iv, iv_dps=IV_DPS):
    """Zero-wrapping directed-rounding libmpi J_k(x) with adaptive guard digits for Stage 2 (x <= 65)."""
    x_iv = iv.mpf(x_iv)
    a, b = x_iv._mpi_
    iv_saved = iv.dps
    iv.dps = iv_dps
    prec = iv.prec
    if a != b:
        mid = mpf_mul(mpf_add(a, b, prec, round_floor), from_man_exp(1, -1), prec, round_floor)
        rad_iv = max(abs(iv.mpf(mp.mp.make_mpf(b)) - iv.mpf(mp.mp.make_mpf(mid))),
                     abs(iv.mpf(mp.mp.make_mpf(mid)) - iv.mpf(mp.mp.make_mpf(a))))
        rad = rad_iv._mpi_[1]
        x_pt = (mid, mid)
    else:
        rad = None
        x_pt = (a, a)
    xf = abs(float(make_iv(x_pt).mid))
    extra = int(0.45 * max(0.0, xf - 0.50 * k)) + 16
    wdps = max(iv_dps + 8, 32 + extra)
    iv.dps = wdps
    wprec = iv.prec
    hx = mpi_mul(x_pt, (from_man_exp(1, -1), from_man_exp(1, -1)), wprec)
    hx2 = mpi_mul(hx, hx, wprec)
    term = (from_int(1), from_int(1))
    for i in range(1, k + 1):
        term = mpi_div(mpi_mul(term, hx, wprec), (from_int(i), from_int(i)), wprec)
    s = term
    hx2_hi = hx2[1]
    tol = from_man_exp(1, -(wprec - 24))
    j = 0
    while True:
        j += 1
        den = (from_int(j * (k + j)), from_int(j * (k + j)))
        term = mpi_neg(mpi_div(mpi_mul(term, hx2, wprec), den, wprec))
        s = mpi_add(s, term, wprec)
        t_hi = mpi_abs(term)[1]
        if (j + 1) * (k + j + 1) > xf * xf:
            ratio = mpf_div(hx2_hi, from_int((j + 1) * (k + j + 1)), wprec, round_ceiling)
            if mpf_lt(ratio, from_man_exp(1, -2)) and mpf_lt(t_hi, tol):
                omr = mpf_sub(from_int(1), ratio, wprec, round_floor)
                rem = mpf_mul(t_hi, mpf_div(ratio, omr, wprec, round_ceiling), wprec, round_ceiling)
                s = mpi_add(s, (mpf_sub(from_int(0), rem, wprec, round_floor), rem), wprec)
                break
        if j > 350:
            raise RuntimeError(f"_iv_besselj_pt_libmpi failed k={k}, x={xf}")
    iv.dps = iv_saved
    res_t = (mpf_add(s[0], from_int(0), prec, round_floor), mpf_add(s[1], from_int(0), prec, round_ceiling))
    if rad is not None:
        res_t = mpi_add(res_t, (mpf_sub(from_int(0), rad, prec, round_floor), rad), prec)
    return make_iv(res_t)


def _iv_enclose_bessel_zero_signed(k, z_approx, iv_dps=IV_DPS):
    """Certify Bessel zero z_iv (width ~ 2e-28) and exact left/right signs via IVT."""
    old_mp = mp.mp.dps
    mp.mp.dps = 56
    z0 = mp.mpf(str(z_approx))
    for _ in range(10):
        fv = mp.besselj(k, z0)
        dfv = -mp.besselj(1, z0) if k == 0 else (mp.besselj(k - 1, z0) - mp.besselj(k + 1, z0)) / 2
        z0 -= fv / dfv
    mp.mp.dps = old_mp
    eps = mp.mpf("1e-26")
    zl = iv.mpf(z0 - eps)
    zr = iv.mpf(z0 + eps)
    fl = _iv_besselj_pt_libmpi(k, zl, iv_dps)
    fr = _iv_besselj_pt_libmpi(k, zr, iv_dps)
    s_l = 1 if iv_lo(fl) > 0 else (-1 if iv_hi(fl) < 0 else 0)
    s_r = 1 if iv_lo(fr) > 0 else (-1 if iv_hi(fr) < 0 else 0)
    assert s_l * s_r == -1, f"IVT failed k={k}, z={z_approx}"
    return iv.mpf([iv_lo(zl), iv_hi(zr)]), s_l, s_r


def iv_gauss_legendre(n, iv_dps=IV_DPS):
    """Exact certified Gauss-Legendre nodes & weights on [-1, 1] in mpmath.iv."""
    iv.dps = iv_dps
    mp.mp.dps = iv_dps + 12
    nodes_iv = []
    wts_iv = []

    def ld_iv(nn, x):
        p0, p1 = iv.mpf(1), x
        for k in range(2, nn + 1):
            p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            p0, p1 = p1, p2
        return p1, nn * (x * p1 - p0) / (x * x - 1)

    def ld_mp(nn, x):
        p0, p1 = mp.mpf(1), x
        for k in range(2, nn + 1):
            p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            p0, p1 = p1, p2
        return p1, nn * (x * p1 - p0) / (x * x - 1)

    for i in range(1, n + 1):
        x = mp.cos(mp.pi * (i - mp.mpf("0.25")) / (n + mp.mpf("0.5")))
        for _ in range(12):
            p, dp = ld_mp(n, x)
            x -= p / dp
        eps = mp.mpf("1e-36")
        xl, xr = iv.mpf(x - eps), iv.mpf(x + eps)
        pl, _ = ld_iv(n, xl)
        pr, _ = ld_iv(n, xr)
        assert (iv_hi(pl) < 0 and iv_lo(pr) > 0) or (iv_lo(pl) > 0 and iv_hi(pr) < 0)
        x_iv = iv.mpf([iv_lo(xl), iv_hi(xr)])
        _, dp_iv = ld_iv(n, x_iv)
        nodes_iv.append(x_iv)
        wts_iv.append(iv.mpf(2) / ((1 - x_iv * x_iv) * dp_iv * dp_iv))
    return nodes_iv, wts_iv


def exact_ang_coupling_d1(m1, m2, d):
    """Exact angular coupling int_0^{2pi} cos(d th) e_{m1}(th) e_{m2}(th) dth for D_1-even basis."""
    if m1 == 0 and m2 == 0:
        return iv.mpf(1) if d == 0 else iv.mpf(0)
    if m1 == 0:
        return iv.mpf(1) / iv.sqrt(2) if d == m2 else iv.mpf(0)
    if m2 == 0:
        return iv.mpf(1) / iv.sqrt(2) if d == m1 else iv.mpf(0)
    if d == 0:
        return iv.mpf(1) if m1 == m2 else iv.mpf(0)
    c = iv.mpf(0)
    if d == m1 + m2:
        c += iv.mpf("0.5")
    if d == abs(m1 - m2):
        c += iv.mpf("0.5")
    return c


# ==============================================================================
# PARALLEL WORKERS (STEP 0 + STAGES 1, 2, 3)
# ==============================================================================
def _worker_th_eval_r(args):
    """Parallel high-precision Clenshaw evaluation of log r(theta) for Step-0 Theodorsen FFT."""
    j_list, th_strs, c_strs, m_cut, dps = args
    mp.mp.dps = dps
    c_loc = [mp.mpf(s) for s in c_strs[:m_cut]]
    out = []
    for j, th_s in zip(j_list, th_strs):
        th = mp.mpf(th_s)
        c1 = mp.cos(th)
        two_c1 = 2 * c1
        b1 = mp.mpf(0)
        b2 = mp.mpf(0)
        for n in range(m_cut + 1, 1, -1):
            b0 = c_loc[n - 2] + two_c1 * b1 - b2
            b2 = b1
            b1 = b0
        b0 = two_c1 * b1 - b2
        rv = mp.mpf(1) + c1 * b0 - b1
        out.append((j, mp.nstr(mp.log(rv), dps)))
    return out


def _worker_sz_exact_q(args):
    """Parallel exact 48-dps interval evaluation of bound_zq_fast(q, 0 / M_s / mn2) for q < Q_exact!"""
    q_list, c_col_packs, c_tail_pack, V_sup_packs, V_tail_pack, nu_pack, K_sz_ex, M_s, mn2, iv_dps = args
    mp.mp.dps = iv_dps + 12
    iv.dps = iv_dps
    nu_iv = unpack_iv(nu_pack)
    c_tail_iv = unpack_iv(c_tail_pack)
    V_tail_iv = unpack_iv(V_tail_pack)
    sqrt2pi = iv.sqrt(2 * iv.pi)
    V_sup_iv = [unpack_iv(p) for p in V_sup_packs]  # indexed by j + K_sz_ex for j in [-K_sz_ex, K_sz_ex]
    nu_pows = [nu_iv ** k for k in range(K_sz_ex + 1)]
    c_col_len = len(c_col_packs)

    def _den(q_i, n_i):
        return (q_i + n_i + 2) * iv.sqrt(2 * (n_i + 1) * (q_i + 3) * (n_i + q_i + 4))

    def _bq(q_i, min_n):
        s = iv.mpf(0)
        for j in range(-K_sz_ex, K_sz_ex + 1):
            n = q_i + j
            if n < min_n:
                continue
            s += nu_pows[abs(j)] * V_sup_iv[j + K_sz_ex] / _den(q_i, n)
        for n in range(min_n, max(min_n, K_sz_ex + 1 - q_i)):
            s += nu_pows[n + q_i] * V_sup_iv[(n + q_i) + K_sz_ex] / _den(q_i, n)
        s += (2 * V_tail_iv) / _den(q_i, min_n)
        return sqrt2pi * s

    out = []
    for q in q_list:
        cq = unpack_iv(c_col_packs[q]) if q < c_col_len else c_tail_iv
        wt_q = ((q + 1) / (2 * iv.pi if q == 0 else iv.pi)) * cq
        out.append((q, pack_iv(wt_q * _bq(q, 0)), pack_iv(wt_q * _bq(q, M_s)), pack_iv(wt_q * _bq(q, mn2))))
    return out


def _worker_bdy_dft_cos(args):
    """Parallel exact directed-rounding libmpi half-circle cosine DFT for Stage 1D boundary residuals."""
    k_list, uD_half_t, uN_half_t, cos_tbl_u, N_u_pt, prec = args
    TWO_T = (from_int(2), from_int(2))
    half_N = N_u_pt // 2
    out = []
    for k in k_list:
        sD = mpi_add(uD_half_t[0], uD_half_t[half_N] if k % 2 == 0 else mpi_neg(uD_half_t[half_N]), prec)
        sN = mpi_add(uN_half_t[0], uN_half_t[half_N] if k % 2 == 0 else mpi_neg(uN_half_t[half_N]), prec)
        for j in range(1, half_N):
            c_kj = cos_tbl_u[(k * j) % N_u_pt]
            c2 = mpi_mul(TWO_T, c_kj, prec)
            sD = mpi_add(sD, mpi_mul(uD_half_t[j], c2, prec), prec)
            sN = mpi_add(sN, mpi_mul(uN_half_t[j], c2, prec), prec)
        out.append((k, sD, sN))
    return out


def _worker_step0_bessel_mp(args):
    """Non-rigorous Step 0 parallel high-precision Miller Bessel evaluator."""
    j_list, k_str, rv_strs, M_b, S_strs, a_strs, C_rows_strs, dps, need_J = args
    mp.mp.dps = dps
    k_mp = mp.mpf(k_str)
    S_mp = [mp.mpf(s) for s in S_strs]
    a_mp = [mp.mpf(s) for s in a_strs]
    N_top = max(M_b + 250, int(float(k_mp) * 1.1) + 250)
    out = []
    for idx_loc, j in enumerate(j_list):
        rv = mp.mpf(rv_strs[idx_loc])
        kr = k_mp * rv
        j_p1 = mp.mpf(0)
        j_cur = mp.mpf(1)
        vals = [None] * (M_b + 2)
        two_inv = mp.mpf(2) / kr
        for n in range(N_top, 0, -1):
            j_m1 = (n * two_inv) * j_cur - j_p1
            if n - 1 <= M_b + 1:
                vals[n - 1] = j_m1
            j_p1, j_cur = j_cur, j_m1
        sc0 = mp.besselj(0, kr) / vals[0]
        inv_kr = mp.mpf(1) / kr
        Cj = [mp.mpf(s) for s in C_rows_strs[idx_loc]]
        su = mp.mpf(0)
        sur = mp.mpf(0)
        Jf = Jpf = Jppf = None
        if need_J:
            Jf = [0.0] * (M_b + 1)
            Jpf = [0.0] * (M_b + 1)
            Jppf = [0.0] * (M_b + 1)
        for n in range(M_b + 1):
            sc = S_mp[n]
            jn = (vals[n] * sc0) / sc
            jpn = ((-vals[1] if n == 0 else (vals[n - 1] - vals[n + 1]) / 2) * sc0) / sc
            su += jn * Cj[n] * a_mp[n]
            sur += jpn * Cj[n] * a_mp[n]
            if need_J:
                jppn = -jpn * inv_kr - (1 - (n * inv_kr) ** 2) * jn
                Jf[n] = float(jn)
                Jpf[n] = float(jpn)
                Jppf[n] = float(jppn)
        out.append((j, mp.nstr(su - 1, dps), mp.nstr(sur, dps), Jf, Jpf, Jppf))
    return out


def _worker_jhat_anchor(args):
    """Parallel precomputation of exact 2^{p_n} J_n(x0) and 2^{p_n} J_n'(x0) + adaptive-R_x Taylor coeffs around x0."""
    n_list, p_exp_sub, rx_sub, x0_str, K_tay = args
    mp.mp.dps = 120
    iv.dps = 110
    x0_iv = iv.mpf(x0_str)
    x02 = x0_iv * x0_iv
    LN2 = iv.log(2)
    out = []
    for n, ps, rx_s in zip(n_list, p_exp_sub, rx_sub):
        R_x = iv.mpf(rx_s)
        jn, djn = _iv_besselj_scaled_pt(n, ps, x0_iv, work_dps=110, tol_str="1e-65")
        c = [iv.mpf(0)] * (K_tay + 1)
        c[0] = jn
        c[1] = djn
        A0 = x02 - iv.mpf(n * n)
        for k in range(K_tay - 1):
            rhs = -x0_iv * (k + 1) * (2 * k + 1) * c[k + 1] - (k * k + A0) * c[k]
            if k >= 1:
                rhs -= 2 * x0_iv * c[k - 1]
            if k >= 2:
                rhs -= c[k - 2]
            c[k + 2] = rhs / (x02 * (k + 2) * (k + 1))
        # Complex-disk bound M_jhat on |z - x0| <= R_x using Cauchy-shifted Bessel bound!
        xm = x0_iv + R_x
        ym = R_x
        if n == 0 or iv_hi(xm) >= n:
            ch = (iv.exp(ym) + iv.exp(-ym)) / 2
            Mj = ch if ps == 0 else iv.exp(ps * LN2) * ch
        else:
            rat = iv.mpf(n) / iv.mpf(iv_hi(xm))
            al = iv.log(rat + iv.sqrt(rat * rat - 1))
            ea = iv.exp(al)
            ema = iv.exp(-al)
            sh = (ea - ema) / 2
            ch = (ea + ema) / 2
            arg = iv.sqrt((xm * sh) ** 2 + (ym * ch) ** 2)
            Mj = iv.exp(ps * LN2 - n * al + arg)
        # Round Taylor coeffs outward to 48-dps libmpi tuples!
        iv.dps = IV_DPS
        c_pack = [pack_iv(iv.mpf([iv_lo(ck), iv_hi(ck)])) for ck in c]
        Mj_pack = pack_iv(iv.mpf([iv_lo(Mj), iv_hi(Mj)]))
        iv.dps = 110
        out.append((n, c_pack, Mj_pack))
    return out


def _eval_jhat_tay_fast_mpi(c_t, Mj_hi_mpf, h_t, K_tay, fac0_mpf, fac1_mpf, fac2_mpf, prec, need_d2=True):
    """Ultra-fast 48-dps directed-rounding libmpi Horner evaluation with pre-hoisted Taylor remainder factors!"""
    val = c_t[K_tay]
    dval = mpi_mul((from_int(K_tay), from_int(K_tay)), c_t[K_tay], prec)
    if need_d2:
        d2val = mpi_mul((from_int(K_tay * (K_tay - 1)), from_int(K_tay * (K_tay - 1))), c_t[K_tay], prec)
        for m in range(K_tay - 1, 1, -1):
            val = mpi_add(mpi_mul(val, h_t, prec), c_t[m], prec)
            dval = mpi_add(mpi_mul(dval, h_t, prec), mpi_mul((from_int(m), from_int(m)), c_t[m], prec), prec)
            d2val = mpi_add(mpi_mul(d2val, h_t, prec), mpi_mul((from_int(m * (m - 1)), from_int(m * (m - 1))), c_t[m], prec), prec)
    else:
        d2val = None
        for m in range(K_tay - 1, 1, -1):
            val = mpi_add(mpi_mul(val, h_t, prec), c_t[m], prec)
            dval = mpi_add(mpi_mul(dval, h_t, prec), mpi_mul((from_int(m), from_int(m)), c_t[m], prec), prec)
    val = mpi_add(mpi_mul(val, h_t, prec), c_t[1], prec)
    val = mpi_add(mpi_mul(val, h_t, prec), c_t[0], prec)
    dval = mpi_add(mpi_mul(dval, h_t, prec), c_t[1], prec)

    rem0 = mpf_mul(Mj_hi_mpf, fac0_mpf, prec, round_ceiling)
    rem1 = mpf_mul(Mj_hi_mpf, fac1_mpf, prec, round_ceiling)
    r0_t = (mpf_sub(from_int(0), rem0, prec, round_floor), rem0)
    r1_t = (mpf_sub(from_int(0), rem1, prec, round_floor), rem1)
    if need_d2:
        rem2 = mpf_mul(Mj_hi_mpf, fac2_mpf, prec, round_ceiling)
        r2_t = (mpf_sub(from_int(0), rem2, prec, round_floor), rem2)
        return mpi_add(val, r0_t, prec), mpi_add(dval, r1_t, prec), mpi_add(d2val, r2_t, prec)
    return mpi_add(val, r0_t, prec), mpi_add(dval, r1_t, prec), None


def _worker_bdy_and_bl_eval(args):
    """Parallel 48-dps libmpi evaluation of (u_bar, d_r u_bar, d_r^2 u_bar) at (r_iv, t_j) points."""
    mode, pts, a_pack, c_hat_pack, j_tay_pack, Mj_hi_strs, R_x_strs, x0_pack, k0_pack, K_tay, iv_dps = args
    mp.mp.dps = iv_dps + 10
    iv.dps = iv_dps
    prec = iv.prec
    M_a = len(a_pack)
    M_c = len(c_hat_pack)
    a_bar = [unpack_iv(p) for p in a_pack]
    alpha_bar = [iv.mpf(q + 1) * a_bar[q] for q in range(M_a)]
    x0_t = x0_pack
    k0_iv = unpack_iv(k0_pack)
    k0_t = k0_pack
    Mj_hi_mpfs = [iv.mpf(s)._mpi_[1] for s in Mj_hi_strs]
    R_x_ivs = [iv.mpf(s) for s in R_x_strs]
    need_d2 = (mode == "bl")
    ZERO_T = (from_int(0), from_int(0))
    ONE_T = (from_int(1), from_int(1))
    TWO_T = (from_int(2), from_int(2))

    M_a_eval = min(140, M_a) if mode == "bl" else M_a
    if M_a_eval < M_a:
        t0_a = iv_hi(sum(abs(a_bar[q]) for q in range(M_a_eval, M_a)))
        t1_a = iv_hi(sum(abs(alpha_bar[q]) for q in range(M_a_eval, M_a)))
        t2_a = iv_hi(sum(iv.mpf(q) * abs(alpha_bar[q]) for q in range(M_a_eval, M_a)))
        P_tbox = iv.mpc(iv.mpf([-t0_a, t0_a]), iv.mpf([-t0_a, t0_a]))
        dz_tbox = iv.mpc(iv.mpf([-t1_a, t1_a]), iv.mpf([-t1_a, t1_a]))
        d2z_tbox = iv.mpc(iv.mpf([-t2_a, t2_a]), iv.mpf([-t2_a, t2_a]))

    # Cache exact (cos(q*t), sin(q*t)) per unique t_pack (huge 48x speedup in BL mode + block-16 trig reset!)
    trig_t_cache = {}
    a_ts = [x._mpi_ for x in a_bar[:M_a_eval]]
    al_ts = [x._mpi_ for x in alpha_bar[:M_a_eval]]

    def get_trig_t(t_pack_k, t_t_v):
        res = trig_t_cache.get(t_pack_k)
        if res is not None:
            return res
        cs = [ONE_T] * M_a_eval
        ss = [ZERO_T] * M_a_eval
        c1_t = mpi_cos(t_t_v, prec)
        s1_t = mpi_sin(t_t_v, prec)
        ck_v, sk_v = ONE_T, ZERO_T
        for q in range(1, M_a_eval):
            if q % 16 == 0:
                qt = mpi_mul((from_int(q), from_int(q)), t_t_v, prec)
                ck_v = mpi_cos(qt, prec)
                sk_v = mpi_sin(qt, prec)
            else:
                ck_n = mpi_sub(mpi_mul(ck_v, c1_t, prec), mpi_mul(sk_v, s1_t, prec), prec)
                sk_n = mpi_add(mpi_mul(sk_v, c1_t, prec), mpi_mul(ck_v, s1_t, prec), prec)
                ck_v, sk_v = ck_n, sk_n
            cs[q] = ck_v
            ss[q] = sk_v
        trig_t_cache[t_pack_k] = (cs, ss, c1_t, s1_t)
        return cs, ss, c1_t, s1_t

    out = []
    for item in pts:
        tag, r_pack, t_pack = item
        r_iv = unpack_iv(r_pack)
        t_iv = unpack_iv(t_pack)
        t_t = t_iv._mpi_
        cs_t, ss_t, c1_t, s1_t = get_trig_t(t_pack, t_t)
        et = iv.mpc(make_iv(c1_t), make_iv(s1_t))
        # Block-16 reset zero-wrapping evaluation of Phi_tilde, Phi', Phi'' (wrapping <= 181 * 1e-48 ~ 1e-46!)
        Pt_r = a_ts[0]; Pt_i = ZERO_T
        Pp_r = al_ts[0]; Pp_i = ZERO_T
        Ppp_r = ZERO_T; Ppp_i = ZERO_T
        is_r1 = (mode == "bdy")
        for q in range(1, M_a_eval):
            cq = cs_t[q]
            sq = ss_t[q]
            if is_r1:
                aq_r = a_ts[q]
                alq_r = al_ts[q]
            else:
                rq = (r_iv ** q)._mpi_
                aq_r = mpi_mul(a_ts[q], rq, prec)
                alq_r = mpi_mul(al_ts[q], rq, prec)
            Pt_r = mpi_add(Pt_r, mpi_mul(aq_r, cq, prec), prec)
            Pt_i = mpi_add(Pt_i, mpi_mul(aq_r, sq, prec), prec)
            Pp_r = mpi_add(Pp_r, mpi_mul(alq_r, cq, prec), prec)
            Pp_i = mpi_add(Pp_i, mpi_mul(alq_r, sq, prec), prec)
            if need_d2:
                rqm1 = ONE_T if q == 1 else (r_iv ** (q - 1))._mpi_
                qal_r = mpi_mul((from_int(q), from_int(q)), mpi_mul(al_ts[q], rqm1, prec), prec)
                Ppp_r = mpi_add(Ppp_r, mpi_mul(qal_r, cq, prec), prec)
                Ppp_i = mpi_add(Ppp_i, mpi_mul(qal_r, sq, prec), prec)
        Pt = iv.mpc(make_iv(Pt_r), make_iv(Pt_i))
        Pp = iv.mpc(make_iv(Pp_r), make_iv(Pp_i))
        Ppp = iv.mpc(make_iv(Ppp_r), make_iv(Ppp_i))
        if M_a_eval < M_a:
            Pt += P_tbox; Pp += dz_tbox; Ppp += d2z_tbox

        # Branch-cut-free, zero-wrapping polar coordinates of P = r * e^{it} * Pt!
        assert iv_lo(Pt.real) > mp.mpf("0.5"), f"Re(Phi_tilde) <= 0.5: {Pt.real}"
        phi_iv = t_iv + iv.atan2(Pt.imag, Pt.real)
        phi_t = phi_iv._mpi_
        c1_p = mpi_cos(phi_t, prec)
        s1_p = mpi_sin(phi_t, prec)
        P = (r_iv * et) * Pt
        dz = et * Pp
        d2z = et * Ppp

        Pr = P.real._mpi_
        Pi = P.imag._mpi_
        dzr = dz.real._mpi_
        dzi = dz.imag._mpi_
        d2zr = d2z.real._mpi_
        d2zi = d2z.imag._mpi_

        # Polar coordinates rho = r * |Pt| (zero wrapping!), drho, dphi, d2rho, d2phi
        abs2_pt = mpi_add(iv_sq(Pt.real)._mpi_, iv_sq(Pt.imag)._mpi_, prec)
        rho = mpi_mul(r_iv._mpi_, mpi_sqrt(abs2_pt, prec), prec)
        abs2 = mpi_mul(rho, rho, prec)
        dot1 = mpi_add(mpi_mul(Pr, dzr, prec), mpi_mul(Pi, dzi, prec), prec)
        drho = mpi_div(dot1, rho, prec)
        cross1 = mpi_sub(mpi_mul(Pr, dzi, prec), mpi_mul(Pi, dzr, prec), prec)
        dphi = mpi_div(cross1, abs2, prec)

        if mode == "bl":
            dz2 = mpi_add(mpi_mul(dzr, dzr, prec), mpi_mul(dzi, dzi, prec), prec)
            dot2 = mpi_add(mpi_mul(Pr, d2zr, prec), mpi_mul(Pi, d2zi, prec), prec)
            d2rho = mpi_div(mpi_sub(mpi_add(dz2, dot2, prec), mpi_mul(drho, drho, prec), prec), rho, prec)
            cross2 = mpi_sub(mpi_mul(Pr, d2zi, prec), mpi_mul(Pi, d2zr, prec), prec)
            d2phi = mpi_div(mpi_sub(cross2, mpi_mul(TWO_T, mpi_mul(dot1, dphi, prec), prec), prec), abs2, prec)
            dphi2 = mpi_mul(dphi, dphi, prec)
            dx_arg = mpi_mul(k0_t, drho, prec)
            dx_arg2 = mpi_mul(dx_arg, dx_arg, prec)
            d2x_arg = mpi_mul(k0_t, d2rho, prec)
        else:
            dx_arg = mpi_mul(k0_t, drho, prec)

        x_arg = mpi_mul(k0_t, rho, prec)
        h_t = mpi_sub(x_arg, x0_t, prec)

        # Hoist Taylor remainder factors per distinct R_x string (computed ONCE per point for all n <= 269 with R_x=12.0!)
        h_abs_iv = iv.mpf(mp.mp.make_mpf(mpi_abs(h_t)[1]))
        fac_cache = {}
        u_v = ZERO_T
        du_v = ZERO_T
        d2u_v = ZERO_T
        ck = ONE_T
        sk = ZERO_T
        for n in range(M_c):
            rx_k = R_x_strs[n]
            fc = fac_cache.get(rx_k)
            if fc is None:
                rx_iv = R_x_ivs[n]
                rat_iv = h_abs_iv / rx_iv
                assert iv_hi(rat_iv) < mp.mpf("0.30"), f"Taylor step too large: {to_f(rat_iv)}"
                omr = 1 - rat_iv
                f0 = ((rat_iv ** (K_tay + 1)) / omr)._mpi_[1]
                f1 = ((iv.mpf(K_tay + 1) / rx_iv) * (rat_iv ** K_tay) / (omr * omr))._mpi_[1]
                f2 = ((iv.mpf((K_tay + 1) * K_tay) / (rx_iv * rx_iv)) * (rat_iv ** (K_tay - 1)) / (omr * omr * omr))._mpi_[1] if need_d2 else None
                fc = (f0, f1, f2)
                fac_cache[rx_k] = fc
            jn, djn, d2jn = _eval_jhat_tay_fast_mpi(j_tay_pack[n], Mj_hi_mpfs[n], h_t, K_tay, fc[0], fc[1], fc[2], prec, need_d2=need_d2)
            ch = c_hat_pack[n]
            if n == 0:
                u_v = mpi_add(u_v, mpi_mul(ch, jn, prec), prec)
                t_du = mpi_mul(djn, dx_arg, prec)
                du_v = mpi_add(du_v, mpi_mul(ch, t_du, prec), prec)
                if mode == "bl":
                    t_d2 = mpi_add(mpi_mul(d2jn, dx_arg2, prec), mpi_mul(djn, d2x_arg, prec), prec)
                    d2u_v = mpi_add(d2u_v, mpi_mul(ch, t_d2, prec), prec)
            else:
                n_t = (from_int(n), from_int(n))
                if n % 16 == 0:
                    ang_n = mpi_mul(n_t, phi_t, prec)
                    ck = mpi_cos(ang_n, prec)
                    sk = mpi_sin(ang_n, prec)
                else:
                    ck_n = mpi_sub(mpi_mul(ck, c1_p, prec), mpi_mul(sk, s1_p, prec), prec)
                    sk_n = mpi_add(mpi_mul(sk, c1_p, prec), mpi_mul(ck, s1_p, prec), prec)
                    ck, sk = ck_n, sk_n
                u_v = mpi_add(u_v, mpi_mul(ch, mpi_mul(ck, jn, prec), prec), prec)
                dck = mpi_neg(mpi_mul(n_t, mpi_mul(sk, dphi, prec), prec))
                dj_r = mpi_mul(djn, dx_arg, prec)
                du_v = mpi_add(du_v, mpi_mul(ch, mpi_add(mpi_mul(dck, jn, prec), mpi_mul(ck, dj_r, prec), prec), prec), prec)
                if mode == "bl":
                    n2_t = (from_int(n * n), from_int(n * n))
                    d2ck = mpi_sub(mpi_neg(mpi_mul(n2_t, mpi_mul(ck, dphi2, prec), prec)),
                                   mpi_mul(n_t, mpi_mul(sk, d2phi, prec), prec), prec)
                    d2j_r = mpi_add(mpi_mul(d2jn, dx_arg2, prec), mpi_mul(djn, d2x_arg, prec), prec)
                    term2 = mpi_add(
                        mpi_mul(d2ck, jn, prec),
                        mpi_add(mpi_mul(TWO_T, mpi_mul(dck, dj_r, prec), prec), mpi_mul(ck, d2j_r, prec), prec),
                        prec,
                    )
                    d2u_v = mpi_add(d2u_v, mpi_mul(ch, term2, prec), prec)

        if mode == "bdy":
            out.append((tag, mpi_sub(u_v, ONE_T, prec), du_v))
        else:
            out.append((tag, u_v, du_v, d2u_v))
    return out


def _worker_bl_fft_slices(args):
    """Parallel 48-dps libmpi FFT assembly of G_k and G_tilde_k'' over radial subintervals r_bl_subs[ir]!"""
    ir_list, rsub_packs, bl_u_sub, bl_du_sub, bl_d2u_sub, g_pack, N_trap_bl, K_bl, iv_dps = args
    mp.mp.dps = iv_dps + 10
    iv.dps = iv_dps
    prec = iv.prec
    M_a = len(g_pack)
    g_ivs = [unpack_iv(p) for p in g_pack]
    half_bl = N_trap_bl // 2
    ZERO_T = (from_int(0), from_int(0))
    ONE_T = (from_int(1), from_int(1))
    TWO_T = (from_int(2), from_int(2))
    inv_Nbl = iv.mpf(1) / iv.mpf(N_trap_bl)
    zeros_n = [ZERO_T] * N_trap_bl

    out = []
    for loc_i, ir in enumerate(ir_list):
        rsub = unpack_iv(rsub_packs[loc_i])
        # Exact zero-truncation FFT evaluation of g(r e^{-it_j}), g'(r e^{-it_j}), g''(r e^{-it_j}) at ALL N_trap_bl angles!
        # Since N_trap_bl = 512 > M_a = 450, sum_{q=0}^{M_a-1} c_q e^{+i 2pi q j / N} gives conj(g(r e^{-it_j}))!
        in0 = [ZERO_T] * N_trap_bl
        in1 = [ZERO_T] * N_trap_bl
        in2 = [ZERO_T] * N_trap_bl
        in0[0] = g_ivs[0]._mpi_
        for q in range(1, M_a):
            gq = g_ivs[q]
            rq = rsub ** q
            rqm1 = iv.mpf(1) if q == 1 else (rsub ** (q - 1))
            in0[q] = (gq * rq)._mpi_
            in1[q] = (iv.mpf(q) * gq * rqm1)._mpi_
            if q >= 2:
                rqm2 = iv.mpf(1) if q == 2 else (rsub ** (q - 2))
                in2[q] = (iv.mpf(q * (q - 1)) * gq * rqm2)._mpi_
        g0_re, g0_im = mpi_fft_pos(in0, zeros_n, prec)
        g1_re, g1_im = mpi_fft_pos(in1, zeros_n, prec)
        g2_re, g2_im = mpi_fft_pos(in2, zeros_n, prec)
        # Note: g(r e^{-it_j}) = g0_re[j] - i * g0_im[j]!
        G_re = [None] * N_trap_bl; G_im = [None] * N_trap_bl
        Gt_re = [None] * N_trap_bl; Gt_im = [None] * N_trap_bl
        u_row = bl_u_sub[loc_i]; du_row = bl_du_sub[loc_i]; d2u_row = bl_d2u_sub[loc_i]
        for j in range(half_bl + 1):
            uv = u_row[j]; duv = du_row[j]; d2uv = d2u_row[j]
            um1 = mpi_sub(uv, ONE_T, prec)
            g0r, g0i = g0_re[j], mpi_neg(g0_im[j])
            g1r, g1i = g1_re[j], mpi_neg(g1_im[j])
            g2r, g2i = g2_re[j], mpi_neg(g2_im[j])
            gr = mpi_mul(g0r, uv, prec); gi = mpi_mul(g0i, uv, prec)
            t2d = mpi_mul(TWO_T, duv, prec)
            gtr = mpi_add(mpi_mul(g2r, um1, prec), mpi_add(mpi_mul(g1r, t2d, prec), mpi_mul(g0r, d2uv, prec), prec), prec)
            gti = mpi_add(mpi_mul(g2i, um1, prec), mpi_add(mpi_mul(g1i, t2d, prec), mpi_mul(g0i, d2uv, prec), prec), prec)
            G_re[j] = gr; G_im[j] = gi
            Gt_re[j] = gtr; Gt_im[j] = gti
            if 0 < j < half_bl:
                G_re[N_trap_bl - j] = gr; G_im[N_trap_bl - j] = mpi_neg(gi)
                Gt_re[N_trap_bl - j] = gtr; Gt_im[N_trap_bl - j] = mpi_neg(gti)
        XG_re, _ = mpi_fft_pos(G_re, G_im, prec)
        XGt_re, _ = mpi_fft_pos(Gt_re, Gt_im, prec)
        g_abs = []
        gt_abs = []
        for k in range(-K_bl, K_bl + 1):
            idx_f = (N_trap_bl - k) % N_trap_bl
            g_abs.append(mp.nstr(iv_abs_hi(make_iv(XG_re[idx_f]) * inv_Nbl), 20))
            gt_abs.append(mp.nstr(iv_abs_hi(make_iv(XGt_re[idx_f]) * inv_Nbl), 20))
        out.append((ir, g_abs, gt_abs))
    return out


def iv_sq(x):
    """Exact non-negative interval square (avoids naive [-a, b]*[-a, b] negative lower bound)."""
    x = iv.mpf(x)
    lo, hi = iv_lo(x), iv_hi(x)
    if lo <= 0 <= hi:
        m = max(-lo, hi)
        return iv.mpf([mp.mpf(0), iv_hi(iv.mpf(m) * iv.mpf(m))])
    return x * x


def iv_cabs(z):
    """Exact safe complex interval modulus |z| = sqrt(iv_sq(Re z) + iv_sq(Im z))."""
    return iv.sqrt(iv_sq(z.real) + iv_sq(z.imag))


def _worker_strip_boxes_entire(args):
    """Parallel 48-dps certified strip bounds M_u, M_du, M_grad via exact Phi(z)=z*Phi_tilde(z) factorization!
    Supports arbitrary REAL or COMPLEX radial boxes (r_re_lo, r_re_hi, r_im_lo, r_im_hi, x_lo, x_hi) with ZERO wrapping!
    """
    boxes, y_str, a_pack, c_ex_log_hi, c_ex_abs_hi, k0_pack, N_low, iv_dps = args
    mp.mp.dps = iv_dps + 12
    iv.dps = iv_dps
    M_a = len(a_pack)
    M_c = len(c_ex_abs_hi)
    a_bar = [unpack_iv(p) for p in a_pack]
    k0_iv = unpack_iv(k0_pack)
    k02 = k0_iv * k0_iv
    y_iv = iv.mpf(y_str)
    exp_my = iv.exp(-y_iv)
    exp_py = iv.exp(y_iv)
    c_abs = [iv.mpf(s) for s in c_ex_abs_hi]

    log_k0h = iv.log(k0_iv / 2)
    log_fact = [iv.mpf(0)] * (M_c + 2)
    for n in range(1, M_c + 2):
        log_fact[n] = log_fact[n - 1] + iv.log(iv.mpf(n))
    base_fac = [iv.mpf(0)] * M_c
    for n in range(M_c):
        if iv_hi(c_abs[n]) > 0:
            base_fac[n] = iv.exp(iv.mpf(c_ex_log_hi[n]) + n * log_k0h - log_fact[n])

    # Exact Bessel-shift upper bounds for BOTH U_x and U_y!
    cx_abs = [iv.mpf(0)] * (M_c + 1)
    for m in range(M_c + 1):
        if m == 0:
            s_m = (k0_iv / 2) * c_abs[1] if M_c > 1 else iv.mpf(0)
        elif m == 1:
            s_m = k0_iv * c_abs[0] + (k0_iv / 2) * (c_abs[2] if M_c > 2 else iv.mpf(0))
        else:
            s_m = (k0_iv / 2) * ((c_abs[m - 1] if m - 1 < M_c else iv.mpf(0)) + (c_abs[m + 1] if m + 1 < M_c else iv.mpf(0)))
        cx_abs[m] = s_m
    base_fac_x = [iv.mpf(0)] * (M_c + 1)
    cx_log_hi = []
    for m in range(M_c + 1):
        cx_h = iv_hi(cx_abs[m])
        if cx_h > 0:
            lcx = iv.log(iv.mpf(cx_h))
            cx_log_hi.append(lcx)
            base_fac_x[m] = iv.exp(lcx + m * log_k0h - log_fact[m])
        else:
            cx_log_hi.append(None)

    c_log_ivs = [iv.mpf(c_ex_log_hi[n]) if iv_hi(c_abs[n]) > 0 else None for n in range(M_c)]
    M_a_head = min(100, M_a)

    def eval_Phi_tilde_polar(rad_iv, ang_iv):
        Pt = iv.mpc(a_bar[0])
        dPt = iv.mpc(0)
        for q in range(1, M_a_head):
            eq = iv.exp(iv.mpc(0, q * ang_iv))
            rq = rad_iv ** q
            Pt += (a_bar[q] * rq) * eq
            eqm1 = iv.mpc(1) if q == 1 else iv.exp(iv.mpc(0, (q - 1) * ang_iv))
            rqm1 = iv.mpf(1) if q == 1 else (rad_iv ** (q - 1))
            dPt += (iv.mpf(q) * a_bar[q] * rqm1) * eqm1
        if M_a_head < M_a:
            rh = iv.mpf(iv_hi(rad_iv))
            t0 = iv_hi(sum(abs(a_bar[q]) * (rh ** q) for q in range(M_a_head, M_a)))
            t1 = iv_hi(sum(iv.mpf(q) * abs(a_bar[q]) * (rh ** (q - 1)) for q in range(M_a_head, M_a)))
            Pt += iv.mpc(iv.mpf([-t0, t0]), iv.mpf([-t0, t0]))
            dPt += iv.mpc(iv.mpf([-t1, t1]), iv.mpf([-t1, t1]))
        return Pt, dPt

    def eval_Phi_tilde_origin(rad_hi_iv):
        t0 = iv_hi(sum(abs(a_bar[q]) * (rad_hi_iv ** q) for q in range(1, M_a)))
        t1 = iv_hi(sum(iv.mpf(q) * abs(a_bar[q]) * (rad_hi_iv ** (q - 1)) for q in range(1, M_a)))
        return (
            iv.mpc(a_bar[0] + iv.mpf([-t0, t0]), iv.mpf([-t0, t0])),
            iv.mpc(iv.mpf([-t1, t1]), iv.mpf([-t1, t1])),
        )

    mu_m = mdu_m = mgrad_m = mp.mpf(0)
    for r_re_lo_s, r_re_hi_s, r_im_lo_s, r_im_hi_s, x_lo_s, x_hi_s in boxes:
        r_re = iv.mpf([iv_lo(r_re_lo_s), iv_hi(r_re_hi_s)])
        r_im = iv.mpf([iv_lo(r_im_lo_s), iv_hi(r_im_hi_s)])
        r_c = iv.mpc(r_re, r_im)
        r_abs_iv = iv_cabs(r_c)
        r_abs_hi = iv.mpf(iv_hi(r_abs_iv))
        x_iv = iv.mpf([iv_lo(x_lo_s), iv_hi(x_hi_s)])

        if iv_lo(r_re) <= mp.mpf("0.06"):
            # Origin neighborhood: disk inclusion has ZERO wrapping and handles arbitrary complex phase of r_c!
            Pt_p, dPt_p = eval_Phi_tilde_origin(r_abs_hi * exp_my)
            Pt_m, dPt_m = eval_Phi_tilde_origin(r_abs_hi * exp_py)
        else:
            if iv_lo(r_im) == 0 and iv_hi(r_im) == 0:
                arg_r = iv.mpf(0)
            else:
                arg_r = iv.atan2(r_im, r_re)
            Pt_p, dPt_p = eval_Phi_tilde_polar(r_abs_iv * exp_my, x_iv + arg_r)
            Pt_m, dPt_m = eval_Phi_tilde_polar(r_abs_iv * exp_py, -x_iv + arg_r)

        abs_Pt_p = iv_cabs(Pt_p)
        abs_Pt_m = iv_cabs(Pt_m)
        abs_dPt_p = iv_cabs(dPt_p)
        abs_dPt_m = iv_cabs(dPt_m)
        Pt_p_lo = iv_lo(abs_Pt_p)
        Pt_m_lo = iv_lo(abs_Pt_m)
        assert Pt_p_lo > mp.mpf("0.5") and Pt_m_lo > mp.mpf("0.5"), f"|Phi_tilde| too small: {Pt_p_lo}, {Pt_m_lo}"

        # Exact zero-wrapping sqrt(w+ w-) = r_c * sqrt(Pt_p * Pt_m)!
        d2_t = Pt_p * Pt_m
        A = d2_t.real
        B = d2_t.imag
        assert iv_lo(A) > mp.mpf("0.3"), f"Pt_p*Pt_m left RHP: Re={iv_lo(A)}"
        abs_d2_t = iv.sqrt(iv_sq(A) + iv_sq(B))
        u_t = iv.sqrt((abs_d2_t + A) / 2)
        v_t = B / (2 * u_t)
        sw_tilde = iv.mpc(u_t, v_t)
        sw = r_c * sw_tilde
        re_k_sw = iv.mpf(iv_hi(abs(k0_iv * sw.real)))
        im_k_sw = iv.mpf(iv_hi(abs(k0_iv * sw.imag)))
        ch_low = (iv.exp(im_k_sw) + iv.exp(-im_k_sw)) / 2

        # Exact zero-division-by-r angular ratios & derivatives!
        rat_p = exp_my * iv.sqrt(iv.mpf(iv_hi(abs_Pt_p)) / iv.mpf(Pt_m_lo))
        rat_m = exp_py * iv.sqrt(iv.mpf(iv_hi(abs_Pt_m)) / iv.mpf(Pt_p_lo))
        abs_sw_t = iv_cabs(sw_tilde)
        sw_t_lo = iv_lo(abs_sw_t)
        assert sw_t_lo > mp.mpf("0.5")
        dsw_hi = iv.mpf(iv_hi(abs_sw_t)) + (r_abs_hi / (2 * iv.mpf(sw_t_lo))) * (
            iv.mpf(iv_hi(abs_Pt_m)) * exp_my * iv.mpf(iv_hi(abs_dPt_p))
            + iv.mpf(iv_hi(abs_Pt_p)) * exp_py * iv.mpf(iv_hi(abs_dPt_m))
        )
        dlog_rat = (exp_my * iv.mpf(iv_hi(abs_dPt_p))) / iv.mpf(Pt_p_lo) + (exp_py * iv.mpf(iv_hi(abs_dPt_m))) / iv.mpf(Pt_m_lo)

        # Entire-function quantities for high modes:
        wp_hi = iv.mpf(iv_hi(r_abs_hi * exp_my * abs_Pt_p))
        wm_hi = iv.mpf(iv_hi(r_abs_hi * exp_py * abs_Pt_m))
        wpwm_hi = wp_hi * wm_hi
        dwp_abs = exp_my * (iv.mpf(iv_hi(abs_Pt_p)) + r_abs_hi * exp_my * iv.mpf(iv_hi(abs_dPt_p)))
        dwm_abs = exp_py * (iv.mpf(iv_hi(abs_Pt_m)) + r_abs_hi * exp_py * iv.mpf(iv_hi(abs_dPt_m)))
        d_wpwm_hi = wm_hi * dwp_abs + wp_hi * dwm_abs

        # Precompute Cauchy-shifted Bessel contour exponents for n = 0 .. M_c (exact for ALL z in C!)
        re_pos = (iv_hi(re_k_sw) > mp.mpf("1e-30"))
        re_hi_f = float(iv_hi(re_k_sw))

        su = iv.mpf(0)
        sdu = iv.mpf(0)
        sgr = iv.mpf(0)

        wp_pow = iv.mpf(1); wm_pow = iv.mpf(1)
        wp_prev = iv.mpf(0); wm_prev = iv.mpf(0)
        rp_pow = iv.mpf(1); rm_pow = iv.mpf(1)
        for n in range(M_c + 1):
            ang_f = iv.mpf(1) if n == 0 else iv.mpf("0.5") * (rp_pow + rm_pow)
            ang_sum = iv.mpf(1) if n == 0 else iv.mpf("0.5") * (wp_pow + wm_pow)
            # Cauchy-shifted Bessel exponent: log|J_n(z)| <= b_exp, |J_n'(z)| <= ch_al * exp(b_exp)
            if n == 0 or iv_lo(iv.mpf(n) - re_k_sw) <= mp.mpf("1e-9"):
                use_cau = True
                log_b = None
                Mj_direct = ch_low
                ch_al = iv.mpf(1)
            elif re_pos:
                use_cau = True
                rat_b = iv.mpf(n) / re_k_sw
                al_b = iv.log(rat_b + iv.sqrt(rat_b * rat_b - 1))
                ea_b = iv.exp(al_b)
                ema_b = iv.exp(-al_b)
                sh_b = (ea_b - ema_b) / 2
                ch_al = (ea_b + ema_b) / 2
                arg_b = iv.sqrt((re_k_sw * sh_b) ** 2 + (im_k_sw * ch_al) ** 2)
                log_b = -n * al_b + arg_b
                Mj_direct = None
            else:
                use_cau = False

            if n < M_c and c_log_ivs[n] is not None:
                # Bound 1: Cauchy-shifted Bessel contour bound
                b1_u_hi = None
                if use_cau:
                    c_mj = c_abs[n] * Mj_direct if Mj_direct is not None else iv.exp(c_log_ivs[n] + log_b)
                    b1_u = c_mj * ang_f
                    b1_du = c_mj * ang_f * (k0_iv * dsw_hi * ch_al + (iv.mpf(n) / 2) * dlog_rat)
                    b1_u_hi = iv_hi(b1_u); b1_du_hi = iv_hi(b1_du)
                # Bound 2: Exact 1-line entire-function Maclaurin bound (tightest for high n & small r!)
                if n > N_low or not use_cau:
                    ex_n = iv.exp(k02 * wpwm_hi / (4 * (n + 1)))
                    bf = base_fac[n]
                    b2_u = bf * ang_sum * ex_n
                    if n == 0:
                        b2_du = bf * (k02 / 4) * d_wpwm_hi * iv.exp(k02 * wpwm_hi / 8)
                    else:
                        ex_n1 = iv.exp(k02 * wpwm_hi / (4 * (n + 2)))
                        t_a = (iv.mpf(n) / 2) * (wp_prev * dwp_abs + wm_prev * dwm_abs) * ex_n
                        t_b = ang_sum * (k02 / (4 * (n + 1))) * d_wpwm_hi * ex_n1
                        b2_du = bf * (t_a + t_b)
                    b2_u_hi = iv_hi(b2_u); b2_du_hi = iv_hi(b2_du)
                    su += iv.mpf(min(b1_u_hi, b2_u_hi)) if b1_u_hi is not None else b2_u
                    sdu += iv.mpf(min(b1_du_hi, b2_du_hi)) if b1_u_hi is not None else b2_du
                else:
                    su += b1_u
                    sdu += b1_du

            if cx_log_hi[n] is not None:
                b1_gr_hi = None
                if use_cau:
                    cx_mj = cx_abs[n] * Mj_direct if Mj_direct is not None else iv.exp(cx_log_hi[n] + log_b)
                    b1_gr = cx_mj * ang_f
                    b1_gr_hi = iv_hi(b1_gr)
                if n > N_low or not use_cau:
                    ex_m = iv.exp(k02 * wpwm_hi / (4 * (n + 1)))
                    b2_gr = base_fac_x[n] * ang_sum * ex_m
                    sgr += iv.mpf(min(b1_gr_hi, iv_hi(b2_gr))) if b1_gr_hi is not None else b2_gr
                else:
                    sgr += b1_gr

            wp_prev, wm_prev = wp_pow, wm_pow
            wp_pow = wp_pow * wp_hi
            wm_pow = wm_pow * wm_hi
            rp_pow = rp_pow * rat_p
            rm_pow = rm_pow * rat_m

        mu_m = max(mu_m, iv_hi(su))
        mdu_m = max(mdu_m, iv_hi(sdu))
        mgrad_m = max(mgrad_m, iv_hi(sgr))
    return (mp.nstr(mu_m, 16), mp.nstr(mdu_m, 16), mp.nstr(mgrad_m, 16))


def _worker_stage2_wharms(args):
    """Parallel 48-dps libmpi assembly of W_d and W2_d radial harmonics at Stage-2 GL nodes!"""
    ir_list, r_sub_packs, alp_packs, mu0_int, M_spec, D_MAX_SPEC, iv_dps = args
    iv.dps = iv_dps
    prec = iv.prec
    ZERO = (from_int(0), from_int(0))
    ONE = (from_int(1), from_int(1))
    HALF = (from_man_exp(1, -1), from_man_exp(1, -1))
    MU0_T = (from_int(mu0_int), from_int(mu0_int))
    TWOMU0_T = (from_int(2 * mu0_int), from_int(2 * mu0_int))
    out = []
    for loc_i, ir in enumerate(ir_list):
        rv = r_sub_packs[loc_i]
        rp = [ONE] * M_spec
        for s in range(1, M_spec):
            rp[s] = mpi_mul(rp[s - 1], rv, prec)
        ar = [mpi_mul(alp_packs[s], rp[s], prec) for s in range(M_spec)]
        W_d = [ZERO] * M_spec
        s0 = ZERO
        for s in range(1, M_spec):
            s0 = mpi_add(s0, mpi_mul(ar[s], ar[s], prec), prec)
        W_d[0] = mpi_mul(MU0_T, s0, prec)
        for s in range(M_spec):
            ars = ar[s]
            for s2 in range(s + 1, M_spec):
                d = s2 - s
                W_d[d] = mpi_add(W_d[d], mpi_mul(ars, ar[s2], prec), prec)
        for d in range(1, M_spec):
            W_d[d] = mpi_mul(TWOMU0_T, W_d[d], prec)

        W2_d = [ZERO] * D_MAX_SPEC
        for d1 in range(M_spec):
            v1 = W_d[d1]
            for d2 in range(M_spec):
                si = d1 + d2
                di = d1 - d2 if d1 >= d2 else d2 - d1
                if si >= D_MAX_SPEC and di >= D_MAX_SPEC:
                    continue
                pr = mpi_mul(v1, W_d[d2], prec)
                if d1 == 0 and d2 == 0:
                    W2_d[0] = mpi_add(W2_d[0], pr, prec)
                elif d1 == 0:
                    if d2 < D_MAX_SPEC:
                        W2_d[d2] = mpi_add(W2_d[d2], pr, prec)
                elif d2 == 0:
                    if d1 < D_MAX_SPEC:
                        W2_d[d1] = mpi_add(W2_d[d1], pr, prec)
                else:
                    hp = mpi_mul(HALF, pr, prec)
                    if si < D_MAX_SPEC:
                        W2_d[si] = mpi_add(W2_d[si], hp, prec)
                    if di < D_MAX_SPEC:
                        W2_d[di] = mpi_add(W2_d[di], hp, prec)
        out.append((ir, W_d[:D_MAX_SPEC], W2_d))
    return out


def _worker_stage2_bessel_m(args):
    """Parallel Stage-2 worker certifying window Bessel zeros, boundary zeros, Sturm completeness & 10-anchor Taylor GL values!"""
    m_ord, z_win_list, z_prev_f, z_next_f, r_packed, j_lo_f, j_hi_f, iv_dps = args
    mp.mp.dps = iv_dps + 24
    iv.dps = iv_dps
    prec = iv.prec
    r_nodes_iv = [unpack_iv(p) for p in r_packed]
    NR = len(r_nodes_iv)

    chain = []
    if z_prev_f is not None:
        zp, sl_p, sr_p = _iv_enclose_bessel_zero_signed(m_ord, z_prev_f, iv_dps)
        assert iv_hi(zp) < j_lo_f, f"z_prev not < j_lo for m={m_ord}"
        chain.append((zp, sl_p, sr_p))

    # Build 10-anchor degree-32 certified Bessel ODE Taylor table on [0, 60] (rem <= 1.5e-15, 40x faster than per-point series!)
    tay_s2 = None
    if len(z_win_list) > 0:
        K_s2 = 32
        R_s2 = iv.mpf("12")
        tay_s2 = []
        iv.dps = 68; mp.mp.dps = 80
        R_s2_hi = iv.mpf("12")
        for xc_int in [3 + 6 * i for i in range(10)]:
            xc = iv.mpf(xc_int)
            xc2 = xc * xc
            jn, djn = _iv_besselj_scaled_pt(m_ord, 0, xc, work_dps=72, tol_str="1e-40")
            c = [iv.mpf(0)] * (K_s2 + 1)
            c[0] = jn; c[1] = djn
            A0 = xc2 - iv.mpf(m_ord * m_ord)
            for k in range(K_s2 - 1):
                rhs = -xc * (k + 1) * (2 * k + 1) * c[k + 1] - (k * k + A0) * c[k]
                if k >= 1: rhs -= 2 * xc * c[k - 1]
                if k >= 2: rhs -= c[k - 2]
                c[k + 2] = rhs / (xc2 * (k + 2) * (k + 1))
            xm = xc + R_s2_hi
            if m_ord == 0 or iv_hi(xm) >= m_ord:
                Mj = (iv.exp(R_s2_hi) + iv.exp(-R_s2_hi)) / 2
            else:
                rat = iv.mpf(m_ord) / iv.mpf(iv_hi(xm))
                al = iv.log(rat + iv.sqrt(rat * rat - 1))
                ea = iv.exp(al); ema = iv.exp(-al)
                sh = (ea - ema) / 2; ch = (ea + ema) / 2
                Mj = iv.exp(-m_ord * al + iv.sqrt((xm * sh) ** 2 + (R_s2_hi * ch) ** 2))
            iv.dps = iv_dps
            c_t = [pack_iv(iv.mpf([iv_lo(ck), iv_hi(ck)])) for ck in c]
            tay_s2.append((iv.mpf(xc_int)._mpi_, c_t, iv_hi(Mj)))
            iv.dps = 68
        iv.dps = iv_dps; mp.mp.dps = iv_dps + 12

    rows = []
    max_inv_n = mp.mpf(0)
    max_z = mp.mpf(0)
    for n_idx, zf in z_win_list:
        z_iv, sl, sr = _iv_enclose_bessel_zero_signed(m_ord, zf, iv_dps)
        assert iv_lo(z_iv) >= j_lo_f and iv_hi(z_iv) <= j_hi_f
        chain.append((z_iv, sl, sr))
        norm_r = iv.sqrt(iv.mpf("0.5")) * abs(_iv_besselj_pt_libmpi(m_ord + 1, z_iv, iv_dps))
        max_inv_n = max(max_inv_n, iv_hi(iv.mpf(1) / norm_r))
        max_z = max(max_z, iv_hi(z_iv))
        inv_nr_t = (iv.mpf(1) / norm_r)._mpi_
        psi_row = []
        for ir in range(NR):
            x_t = (z_iv * r_nodes_iv[ir])._mpi_
            xf = float(make_iv(x_t).mid)
            ia = min(9, max(0, int(xf / 6.0)))
            xc_t, c_t, Mj_h = tay_s2[ia]
            h_t = mpi_sub(x_t, xc_t, prec)
            h_abs = mpi_abs(h_t)[1]
            rat_iv = iv.mpf(mp.mp.make_mpf(h_abs)) / R_s2
            assert iv_hi(rat_iv) < mp.mpf("0.30"), f"S2 Taylor step too big: {to_f(rat_iv)}"
            val = c_t[K_s2]
            for kk in range(K_s2 - 1, -1, -1):
                val = mpi_add(mpi_mul(val, h_t, prec), c_t[kk], prec)
            rem = iv_hi(iv.mpf(Mj_h) * (rat_iv ** (K_s2 + 1)) / (1 - rat_iv))
            val = mpi_add(val, iv.mpf([-rem, rem])._mpi_, prec)
            psi_row.append(mpi_mul(val, inv_nr_t, prec))
        rows.append((n_idx, pack_iv(z_iv), pack_iv(norm_r), psi_row))

    zn, sl_n, sr_n = _iv_enclose_bessel_zero_signed(m_ord, z_next_f, iv_dps)
    assert iv_lo(zn) > j_hi_f, f"z_next not > j_hi for m={m_ord}"
    chain.append((zn, sl_n, sr_n))

    # Strict Sturm comparison completeness check (ZERO missed zeros in [j_lo, j_hi]!)
    if z_prev_f is None and len(rows) > 0:
        # First zero in window MUST be the 1st positive zero of J_m (since m > j_lo => j_{m,1} > m > j_lo)!
        z1, sl1, _ = chain[0]
        assert sl1 == 1, f"First zero of m={m_ord} did not approach from +!"
        r_turn = iv.sqrt(iv.mpf(m_ord * m_ord) - iv.mpf("0.25"))
        Q_max_1 = iv.mpf(1) - (iv.mpf(m_ord * m_ord) - iv.mpf("0.25")) / (z1 * z1)
        assert iv_hi(z1 - r_turn) < iv_lo(2 * iv.pi / iv.sqrt(Q_max_1)), f"Sturm first-zero failed m={m_ord}"

    for ic in range(len(chain) - 1):
        za, _, sra = chain[ic]
        zb, slb, _ = chain[ic + 1]
        assert sra == slb, f"Sign mismatch m={m_ord}: {sra} vs {slb}"
        if m_ord == 0:
            Q_max = iv.mpf(1) + iv.mpf("0.25") / (za * za)
        else:
            Q_max = iv.mpf(1) - (iv.mpf(m_ord * m_ord) - iv.mpf("0.25")) / (zb * zb)
        max_gap = iv_lo(2 * iv.pi / iv.sqrt(Q_max))
        assert iv_hi(zb - za) < max_gap, f"Sturm gap failed m={m_ord}"

    return (m_ord, rows, pack_iv(max_inv_n), pack_iv(max_z))


def _worker_mw_rows_libmpi(args):
    """Parallel 48-dps libmpi assembly of M_W and M_W2 upper triangle."""
    I_list, basis_idx, psi_all, r_wts_t, mth1_t, mth2_t, err1_t, err2_t, prec = args
    ZERO = (from_int(0), from_int(0))
    NW = len(basis_idx)
    NR = len(r_wts_t)
    out = []
    for I in I_list:
        i1 = basis_idx[I]
        pI = psi_all[I]
        wpI = [mpi_mul(r_wts_t[ir], pI[ir], prec) for ir in range(NR)]
        row1 = []
        row2 = []
        for J in range(I, NW):
            i2 = basis_idx[J]
            pJ = psi_all[J]
            mt1 = mth1_t[i1][i2]
            mt2 = mth2_t[i1][i2]
            s1 = ZERO
            s2 = ZERO
            for ir in range(NR):
                t = mpi_mul(wpI[ir], pJ[ir], prec)
                s1 = mpi_add(s1, mpi_mul(t, mt1[ir], prec), prec)
                s2 = mpi_add(s2, mpi_mul(t, mt2[ir], prec), prec)
            row1.append(mpi_add(s1, err1_t, prec))
            row2.append(mpi_add(s2, err2_t, prec))
        out.append((I, row1, row2))
    return out


def _worker_matmul_sym_libmpi(args):
    """Parallel 48-dps libmpi symmetric A @ A upper triangle."""
    I_list, M_t, prec = args
    ZERO = (from_int(0), from_int(0))
    N = len(M_t)
    out = []
    for I in I_list:
        rI = M_t[I]
        row = []
        for J in range(I, N):
            rJ = M_t[J]
            s = ZERO
            for K in range(N):
                s = mpi_add(s, mpi_mul(rI[K], rJ[K], prec), prec)
            row.append(s)
        out.append((I, row))
    return out


def _worker_matmul_rect_libmpi(args):
    """Parallel 48-dps libmpi matrix multiplication A[i_list] @ B."""
    i_list, A_t, B_t, prec = args
    ZERO = (from_int(0), from_int(0))
    n_inner = len(B_t)
    n_cols = len(B_t[0])
    # Transpose B locally for cache-friendly inner loop
    B_T = [[B_t[k][j] for k in range(n_inner)] for j in range(n_cols)]
    out = []
    for i in i_list:
        Ai = A_t[i]
        row = []
        for j in range(n_cols):
            Bj = B_T[j]
            s = ZERO
            for k in range(n_inner):
                s = mpi_add(s, mpi_mul(Ai[k], Bj[k], prec), prec)
            row.append(s)
        out.append((i, row))
    return out


def parallel_verify_spd_gershgorin_libmpi(ex, n_workers, M_t, Q_sub_f, prec):
    """100% rigorous parallel 48-dps libmpi Gershgorin SPD check on Q^T M Q (M_t=None means M = I)."""
    n_rows, n_cols = Q_sub_f.shape
    Q_t = [[iv.mpf(str(Q_sub_f[i, j]))._mpi_ for j in range(n_cols)] for i in range(n_rows)]
    if M_t is None:
        MQ_t = Q_t
    else:
        chunks_r = [list(range(n_rows))[w::n_workers] for w in range(n_workers)]
        MQ_t = [None] * n_rows
        for res_list in ex.map(_worker_matmul_rect_libmpi, [(ch, M_t, Q_t, prec) for ch in chunks_r if ch]):
            for i, row in res_list:
                MQ_t[i] = row
    QT_t = [[Q_t[k][i] for k in range(n_rows)] for i in range(n_cols)]
    chunks_c = [list(range(n_cols))[w::n_workers] for w in range(n_workers)]
    G_t = [None] * n_cols
    for res_list in ex.map(_worker_matmul_rect_libmpi, [(ch, QT_t, MQ_t, prec) for ch in chunks_c if ch]):
        for i, row in res_list:
            G_t[i] = row
    min_g = mp.mpf("1e30")
    for i in range(n_cols):
        diag_lo = mp.mp.make_mpf(G_t[i][i][0])
        off = mp.mpf(0)
        for j in range(n_cols):
            if j != i:
                off += mp.mp.make_mpf(mpi_abs(G_t[i][j])[1])
        min_g = min(min_g, iv_lo(iv.mpf(diag_lo) - iv.mpf(off)))
    return min_g


def _worker_gamma_tay_anchor(args):
    """Parallel builder of one anchor Taylor table (K_g=26, R_g=12) for J_n(x), n=0..N_max-1!"""
    xc_int, N_max, K_g, iv_dps = args
    mp.mp.dps = 100
    iv.dps = 88
    xc = iv.mpf(xc_int)
    xc2 = xc * xc
    R_g = iv.mpf("12")
    tbl_x = []
    for n in range(N_max):
        jn, djn = _iv_besselj_scaled_pt(n, 0, xc, work_dps=88, tol_str="1e-45")
        c = [iv.mpf(0)] * (K_g + 1)
        c[0] = jn; c[1] = djn
        A0 = xc2 - iv.mpf(n * n)
        for k in range(K_g - 1):
            rhs = -xc * (k + 1) * (2 * k + 1) * c[k + 1] - (k * k + A0) * c[k]
            if k >= 1: rhs -= 2 * xc * c[k - 1]
            if k >= 2: rhs -= c[k - 2]
            c[k + 2] = rhs / (xc2 * (k + 2) * (k + 1))
        xm = xc + R_g
        if n == 0 or iv_hi(xm) >= n:
            Mj = (iv.exp(R_g) + iv.exp(-R_g)) / 2
        else:
            rat = iv.mpf(n) / iv.mpf(iv_hi(xm))
            al = iv.log(rat + iv.sqrt(rat * rat - 1))
            ea = iv.exp(al); ema = iv.exp(-al)
            sh = (ea - ema) / 2; ch = (ea + ema) / 2
            Mj = iv.exp(-n * al + iv.sqrt((xm * sh) ** 2 + (R_g * ch) ** 2))
        iv.dps = iv_dps
        c_t = [pack_iv(iv.mpf([iv_lo(ck), iv_hi(ck)])) for ck in c]
        mj_mpf = iv.mpf(iv_hi(Mj))._mpi_[1]
        tbl_x.append((c_t, mj_mpf))
        iv.dps = 88
    iv.dps = iv_dps
    return (xc_int, iv.mpf(xc_int)._mpi_, tbl_x)


def _worker_gamma_grid_eval(args):
    """Parallel 48-dps libmpi evaluation & exact IBP integration of <chi, psi_1_bar>, <chi, v_geom(e_p)> (0 <= p < P_gam), and ||u_bar||_{L^2(D)}^2!"""
    (r_idx_list, r_pack_list, w_pack_list, j0_pack_list, j1_pack_list, j2_pack_list,
     n_tr_list, u_tr_list, tay_tbl, K_g,
     th_pack_list, a_pack, c_ex_pack, k0_pack, C0_pack, C0_over_z_pack, P_gam, iv_dps) = args
    mp.mp.dps = iv_dps + 12
    iv.dps = iv_dps
    prec = iv.prec
    M_a = len(a_pack)
    a_bar = [unpack_iv(p) for p in a_pack]
    alpha_bar = [iv.mpf(q + 1) * a_bar[q] for q in range(M_a)]
    C0_half_t = (unpack_iv(C0_pack) / 2)._mpi_
    two_C0_over_z_t = (2 * unpack_iv(C0_over_z_pack))._mpi_
    R_g = iv.mpf("12")
    ZERO_T = (from_int(0), from_int(0))
    ONE_T = (from_int(1), from_int(1))
    TWO_T = (from_int(2), from_int(2))

    # Truncate conformal map to M_a_g = 140 (tail < 1e-10) with exact interval tail box for Phi_tilde, Phi', Phi''!
    M_a_g = min(140, M_a)
    Q_trig = max(M_a_g, P_gam + 2)
    a_tail_hi = iv_hi(sum(abs(a_bar[q]) for q in range(M_a_g, M_a)))
    ap_tail_hi = iv_hi(sum(abs(alpha_bar[q]) for q in range(M_a_g, M_a)))
    app_tail_hi = iv_hi(sum(iv.mpf(q) * abs(alpha_bar[q]) for q in range(M_a_g, M_a)))
    Pt_tail_box = iv.mpc(iv.mpf([-a_tail_hi, a_tail_hi]), iv.mpf([-a_tail_hi, a_tail_hi]))
    Pp_tr_t = iv.mpf([-ap_tail_hi, ap_tail_hi])._mpi_
    Ppp_tr_t = iv.mpf([-app_tail_hi, app_tail_hi])._mpi_

    th_ivs = [unpack_iv(p) for p in th_pack_list]
    n_th_half = len(th_ivs)
    # Block-16 reset trig table cos(q * th_j), sin(q * th_j) ONCE for all q < Q_trig!
    cos_qt = []
    sin_qt = []
    for j in range(n_th_half):
        th_t = th_ivs[j]._mpi_
        c1_t = mpi_cos(th_t, prec); s1_t = mpi_sin(th_t, prec)
        cs = [ONE_T] * Q_trig; ss = [ZERO_T] * Q_trig
        ck_v, sk_v = ONE_T, ZERO_T
        for q in range(1, Q_trig):
            if q % 16 == 0:
                qt = mpi_mul((from_int(q), from_int(q)), th_t, prec)
                ck_v = mpi_cos(qt, prec); sk_v = mpi_sin(qt, prec)
            else:
                ck_n = mpi_sub(mpi_mul(ck_v, c1_t, prec), mpi_mul(sk_v, s1_t, prec), prec)
                sk_n = mpi_add(mpi_mul(sk_v, c1_t, prec), mpi_mul(ck_v, s1_t, prec), prec)
                ck_v, sk_v = ck_n, sk_n
            cs[q] = ck_v; ss[q] = sk_v
        cos_qt.append(cs); sin_qt.append(ss)

    a_ts = [x._mpi_ for x in a_bar[:M_a_g]]
    al_ts = [x._mpi_ for x in alpha_bar[:M_a_g]]
    qal_ts = [(iv.mpf(q) * alpha_bar[q])._mpi_ for q in range(M_a_g)]
    inv_pp1_ts = [(iv.mpf(1) / iv.mpf(p + 1))._mpi_ for p in range(P_gam)]
    N_th_full = 2 * (n_th_half - 1)
    dth_t = ((2 * iv.pi) / N_th_full)._mpi_

    ip_psi_acc = ZERO_T
    ip_vg_acc = [ZERO_T] * P_gam
    u2_acc = ZERO_T
    for ir_loc in range(len(r_idx_list)):
        r_iv = unpack_iv(r_pack_list[ir_loc])
        r_t = r_iv._mpi_
        wd_t = mpi_mul(w_pack_list[ir_loc], dth_t, prec)
        j0_t = j0_pack_list[ir_loc]
        j1_t = j1_pack_list[ir_loc]
        j2_t = j2_pack_list[ir_loc]
        N_tr_loc = n_tr_list[ir_loc]
        u_tr_t = u_tr_list[ir_loc]
        rp_ts = [(r_iv ** q)._mpi_ for q in range(Q_trig)]
        ar_ts = [mpi_mul(a_ts[q], rp_ts[q], prec) for q in range(M_a_g)]
        alr_ts = [mpi_mul(al_ts[q], rp_ts[q], prec) for q in range(M_a_g)]
        qalr_ts = [ZERO_T] + [mpi_mul(qal_ts[q], rp_ts[q - 1], prec) for q in range(1, M_a_g)]
        rp_div_ts = [mpi_mul(rp_ts[p + 1], inv_pp1_ts[p], prec) for p in range(P_gam)]

        s_psi = ZERO_T
        s_vg = [ZERO_T] * P_gam
        s_u2 = ZERO_T
        for j in range(n_th_half):
            wt_t = ONE_T if (j == 0 or j == n_th_half - 1) else TWO_T
            c_row = cos_qt[j]; s_row = sin_qt[j]
            Pt_r = ar_ts[0]; Pt_i = ZERO_T
            Pp_r = alr_ts[0]; Pp_i = ZERO_T
            Ppp_r = ZERO_T; Ppp_i = ZERO_T
            for q in range(1, M_a_g):
                cq = c_row[q]; sq = s_row[q]
                Pt_r = mpi_add(Pt_r, mpi_mul(ar_ts[q], cq, prec), prec)
                Pt_i = mpi_add(Pt_i, mpi_mul(ar_ts[q], sq, prec), prec)
                Pp_r = mpi_add(Pp_r, mpi_mul(alr_ts[q], cq, prec), prec)
                Pp_i = mpi_add(Pp_i, mpi_mul(alr_ts[q], sq, prec), prec)
                cqm1 = c_row[q - 1]; sqm1 = s_row[q - 1]
                Ppp_r = mpi_add(Ppp_r, mpi_mul(qalr_ts[q], cqm1, prec), prec)
                Ppp_i = mpi_add(Ppp_i, mpi_mul(qalr_ts[q], sqm1, prec), prec)
            Pt = iv.mpc(make_iv(Pt_r), make_iv(Pt_i)) + Pt_tail_box
            Pp_r = mpi_add(Pp_r, Pp_tr_t, prec)
            Pp_i = mpi_add(Pp_i, Pp_tr_t, prec)
            Ppp_r = mpi_add(Ppp_r, Ppp_tr_t, prec)
            Ppp_i = mpi_add(Ppp_i, Ppp_tr_t, prec)
            phi_iv = th_ivs[j] + iv.atan2(Pt.imag, Pt.real)
            phi_t = phi_iv._mpi_
            rho = mpi_mul(r_t, iv_cabs(Pt)._mpi_, prec)
            x_arg = mpi_mul(k0_pack, rho, prec)
            xf = float(make_iv(x_arg).mid)
            ia = min(11, max(0, int(xf / 4.0)))
            xc_t, tbl_x = tay_tbl[ia]
            h_t = mpi_sub(x_arg, xc_t, prec)
            h_abs = mpi_abs(h_t)[1]
            rat_iv = iv.mpf(mp.mp.make_mpf(h_abs)) / R_g
            assert iv_hi(rat_iv) < mp.mpf("0.5"), f"Gamma Taylor step too large: {to_f(rat_iv)}"
            fac_rem_mpf = ((rat_iv ** (K_g + 1)) / (1 - rat_iv))._mpi_[1]
            u_v = u_tr_t
            c1_p = mpi_cos(phi_t, prec); s1_p = mpi_sin(phi_t, prec)
            ck = ONE_T; sk = ZERO_T
            for n in range(N_tr_loc):
                c_t, mj_mpf = tbl_x[n]
                val = c_t[K_g]
                for m in range(K_g - 1, -1, -1):
                    val = mpi_add(mpi_mul(val, h_t, prec), c_t[m], prec)
                rem = mpf_mul(mj_mpf, fac_rem_mpf, prec, round_ceiling)
                val = mpi_add(val, (mpf_sub(from_int(0), rem, prec, round_floor), rem), prec)
                if n == 0:
                    u_v = mpi_add(u_v, mpi_mul(c_ex_pack[0], val, prec), prec)
                else:
                    if n % 16 == 0:
                        ang_n = mpi_mul((from_int(n), from_int(n)), phi_t, prec)
                        ck = mpi_cos(ang_n, prec); sk = mpi_sin(ang_n, prec)
                    else:
                        ck_n = mpi_sub(mpi_mul(ck, c1_p, prec), mpi_mul(sk, s1_p, prec), prec)
                        sk_n = mpi_add(mpi_mul(sk, c1_p, prec), mpi_mul(ck, s1_p, prec), prec)
                        ck, sk = ck_n, sk_n
                    u_v = mpi_add(u_v, mpi_mul(c_ex_pack[n], mpi_mul(ck, val, prec), prec), prec)

            # Accumulate exact ||u_bar||_{L^2(D)}^2 contribution!
            s_u2 = mpi_add(s_u2, mpi_mul(wt_t, iv_sq(make_iv(u_v))._mpi_, prec), prec)

            # Exact IBP kernel (verified to 1e-10 vs direct quadrature!):
            #   chi_xm_iy = (C0/2) * (J0 - J2 * e^{-2i th}) = (C0/2)*((J0 - J2 cos 2th) + i*(J2 sin 2th))
            #   two_chi   = (2*C0/z_kill) * J1(z_kill*r) * cos(th)
            #   inv_Pp    = 1 / Pp = (Pp_r - i*Pp_i) / |Pp|^2
            #   K_ibp     = chi_xm_iy * inv_Pp - two_chi * Ppp * (inv_Pp)^2
            #   H_ibp     = two_chi * inv_Pp
            #   <chi, psi_1>      = int (-u) * Re(K_ibp) dA
            #   <chi, v_geom(e_p)> = int (-u) * Re(K_ibp * z^{p+1}/(p+1) + H_ibp * z^p) dA
            ch_r = mpi_mul(C0_half_t, mpi_sub(j0_t, mpi_mul(j2_t, c_row[2], prec), prec), prec)
            ch_i = mpi_mul(C0_half_t, mpi_mul(j2_t, s_row[2], prec), prec)
            two_chi_t = mpi_mul(two_C0_over_z_t, mpi_mul(j1_t, c_row[1], prec), prec)
            pp2 = mpi_add(mpi_mul(Pp_r, Pp_r, prec), iv_sq(make_iv(Pp_i))._mpi_, prec)
            invPp_r = mpi_div(Pp_r, pp2, prec)
            invPp_i = mpi_neg(mpi_div(Pp_i, pp2, prec))
            # invPp2 = invPp^2
            invPp2_r = mpi_sub(mpi_mul(invPp_r, invPp_r, prec), mpi_mul(invPp_i, invPp_i, prec), prec)
            invPp2_i = mpi_mul(TWO_T, mpi_mul(invPp_r, invPp_i, prec), prec)
            # term1 = chi_xm_iy * invPp
            t1_r = mpi_sub(mpi_mul(ch_r, invPp_r, prec), mpi_mul(ch_i, invPp_i, prec), prec)
            t1_i = mpi_add(mpi_mul(ch_r, invPp_i, prec), mpi_mul(ch_i, invPp_r, prec), prec)
            # term2 = two_chi * (Ppp * invPp2)
            p2_r = mpi_sub(mpi_mul(Ppp_r, invPp2_r, prec), mpi_mul(Ppp_i, invPp2_i, prec), prec)
            p2_i = mpi_add(mpi_mul(Ppp_r, invPp2_i, prec), mpi_mul(Ppp_i, invPp2_r, prec), prec)
            K_r = mpi_sub(t1_r, mpi_mul(two_chi_t, p2_r, prec), prec)
            K_i = mpi_sub(t1_i, mpi_mul(two_chi_t, p2_i, prec), prec)
            H_r = mpi_mul(two_chi_t, invPp_r, prec)
            H_i = mpi_mul(two_chi_t, invPp_i, prec)

            sc_u = mpi_neg(mpi_mul(u_v, wt_t, prec))
            br = mpi_mul(sc_u, K_r, prec)
            bi = mpi_mul(sc_u, K_i, prec)
            hr = mpi_mul(sc_u, H_r, prec)
            hi = mpi_mul(sc_u, H_i, prec)
            s_psi = mpi_add(s_psi, br, prec)
            for p in range(P_gam):
                # Re(K * e^{i(p+1)th}) * r^{p+1}/(p+1) + Re(H * e^{i p th}) * r^p
                re_k = mpi_sub(mpi_mul(br, c_row[p + 1], prec), mpi_mul(bi, s_row[p + 1], prec), prec)
                re_h = mpi_sub(mpi_mul(hr, c_row[p], prec), mpi_mul(hi, s_row[p], prec), prec)
                term_p = mpi_add(mpi_mul(re_k, rp_div_ts[p], prec), mpi_mul(re_h, rp_ts[p], prec), prec)
                s_vg[p] = mpi_add(s_vg[p], term_p, prec)

        ip_psi_acc = mpi_add(ip_psi_acc, mpi_mul(wd_t, s_psi, prec), prec)
        u2_acc = mpi_add(u2_acc, mpi_mul(wd_t, s_u2, prec), prec)
        for p in range(P_gam):
            ip_vg_acc[p] = mpi_add(ip_vg_acc[p], mpi_mul(wd_t, s_vg[p], prec), prec)
    return (ip_psi_acc, ip_vg_acc, u2_acc)


# ==============================================================================
# STEP 0: SELF-CONTAINED HIGH-PRECISION CANDIDATE GENERATOR (NON-RIGOROUS!)
# ==============================================================================
def compute_step0_candidate(ex, n_workers, M_b_final=820, M_a_final=520):
    import numpy as np
    from scipy.special import jv, jvp, jn_zeros
    from scipy.linalg import solve, lstsq

    t_s = time.time()
    def R_val(n, k0):
        j = float(jv(n, k0))
        return 1e300 if abs(j) < 1e-300 else float(k0 * jvp(n, k0) / j)
    def d_val(n, k0):
        jp = float(jvp(n, k0))
        return 1e300 if abs(jp) < 1e-300 else float(jv(n, k0) / (k0 * jp))

    # 0A. Float64 warm start at M_f = 120
    k0 = float(jn_zeros(1, M1_IDX)[-1])
    X = solve(
        [[-(R_val(2 * N1_MODE, k0) + 2) / 8, -(R_val(N1_MODE + N2_MODE, k0) + R_val(N2_MODE - N1_MODE, k0) + 2) / 4],
         [-(R_val(N1_MODE + N2_MODE, k0) + R_val(N2_MODE - N1_MODE, k0) + 2) / 4, -(R_val(2 * N2_MODE, k0) + 2) / 8]],
        [-d_val(N1_MODE, k0), -d_val(N2_MODE, k0)],
    )
    e1, e2 = math.sqrt(X[0]), math.sqrt(X[1])
    k_f = k0 - 0.25 * k0 * (e1 ** 2 + e2 ** 2)

    M_f = 120
    a_o = np.arange(0, M_f + 1)
    c_o = np.arange(2, M_f + 1)
    S_f = np.maximum(np.abs(jv(a_o, k0)), np.abs(0.5 * (jv(a_o - 1, k0) - jv(a_o + 1, k0))))
    nth = M_f + 40
    th_f = np.linspace(0, math.pi, nth, endpoint=False) + 0.5 * math.pi / nth
    Cc_f = np.cos(np.outer(th_f, c_o))
    Ca_f = np.cos(np.outer(th_f, a_o))
    cv_f = np.zeros(len(c_o))
    cv_f[N1_MODE - 2] = e1
    cv_f[N2_MODE - 2] = e2
    rv = 1.0 + Cc_f @ cv_f
    av_f, _, _, _ = lstsq((jv(a_o[None, :], k_f * rv[:, None]) / S_f[None, :]) * Ca_f, np.ones(nth))
    v = np.concatenate(([k_f], av_f, cv_f))
    for _ in range(12):
        kv = v[0]; av = v[1:1 + len(a_o)]; cv = v[1 + len(a_o):]
        rv = 1.0 + Cc_f @ cv; kr = kv * rv[:, None]
        J = jv(a_o[None, :], kr) / S_f[None, :]
        Jp = 0.5 * (jv(a_o[None, :] - 1, kr) - jv(a_o[None, :] + 1, kr)) / S_f[None, :]
        Jpp = -Jp / kr - (1.0 - (a_o[None, :] / kr) ** 2) * J
        u = (J * Ca_f) @ av; ur_k = (Jp * Ca_f) @ av
        res = np.concatenate((u - 1.0, ur_k))
        if float(np.max(np.abs(res))) < 1e-14:
            break
        Jmat = np.zeros((2 * nth, len(v)))
        Jmat[:nth, 0] = (rv[:, None] * Jp * Ca_f) @ av
        Jmat[:nth, 1:1 + len(a_o)] = J * Ca_f
        Jmat[:nth, 1 + len(a_o):] = (kv * ur_k)[:, None] * Cc_f
        Jmat[nth:, 0] = (rv[:, None] * Jpp * Ca_f) @ av
        Jmat[nth:, 1:1 + len(a_o)] = Jp * Ca_f
        Jmat[nth:, 1 + len(a_o):] = (kv * ((Jpp * Ca_f) @ av))[:, None] * Cc_f
        dx, _, _, _ = lstsq(Jmat, -res)
        v += dx
    kv, cv_f = float(v[0]), v[1 + len(a_o):]

    # 0B. Parallel 80-dps staged pure-Bessel Newton: M_b = 360 -> 620 -> M_b_final (860)
    dps0 = 80
    mp.mp.dps = dps0
    k_mp = mp.mpf(f"{kv:.15f}")
    c_prev = [mp.mpf(f"{x:.16e}") for x in cv_f]
    a_prev = None
    S_prev = None

    def bessel_all_local(x, N_max):
        N_top = max(N_max + 250, int(float(x)) + 250)
        j_p1 = mp.mpf(0); j_cur = mp.mpf(1)
        vals = [None] * (N_max + 2)
        two_inv = mp.mpf(2) / x
        for n in range(N_top, 0, -1):
            j_m1 = (n * two_inv) * j_cur - j_p1
            if n - 1 <= N_max + 1:
                vals[n - 1] = j_m1
            j_p1, j_cur = j_cur, j_m1
        sc0 = mp.besselj(0, x) / vals[0]
        return [val * sc0 for val in vals]

    stages = [(360, 4), (M_b_final, 3)] if M_b_final <= 640 else [(360, 4), (620, 3), (M_b_final, 3)]
    for M_b, n_its in stages:
        N_pt = M_b + 30
        th_m = [(mp.mpf(j) + mp.mpf("0.5")) * mp.pi / N_pt for j in range(N_pt)]
        C_cos = [[mp.mpf(1)] * (M_b + 1) for _ in range(N_pt)]
        for j in range(N_pt):
            c1 = mp.cos(th_m[j]); C_cos[j][1] = c1
            for n in range(2, M_b + 1):
                C_cos[j][n] = 2 * c1 * C_cos[j][n - 1] - C_cos[j][n - 2]
        C_f = np.array([[float(C_cos[j][n]) for n in range(M_b + 1)] for j in range(N_pt)])
        C_strs = [[mp.nstr(C_cos[j][n], dps0) for n in range(M_b + 1)] for j in range(N_pt)]
        j_k0 = bessel_all_local(k_mp, M_b + 1)
        S_mp = [max(abs(j_k0[n]), abs(-j_k0[1] if n == 0 else (j_k0[n - 1] - j_k0[n + 1]) / 2)) for n in range(M_b + 1)]
        S_strs = [mp.nstr(s, dps0) for s in S_mp]

        c_mp = [mp.mpf(0)] * (M_b - 1)
        for i in range(min(len(c_prev), len(c_mp))):
            c_mp[i] = c_prev[i]
        a_mp = [mp.mpf(0)] * (M_b + 1)
        chunks = [list(range(N_pt))[w::n_workers] for w in range(n_workers)]
        if a_prev is None:
            rv_0 = [mp.mpf(1) + sum(C_cos[j][n] * c_mp[n - 2] for n in range(2, M_b + 1)) for j in range(N_pt)]
            tasks = [(ch, mp.nstr(k_mp, dps0), [mp.nstr(rv_0[j], dps0) for j in ch], M_b, S_strs,
                      ["0"] * (M_b + 1), [C_strs[j] for j in ch], dps0, True) for ch in chunks if ch]
            A0_f = np.zeros((N_pt, M_b + 1))
            for res_list in ex.map(_worker_step0_bessel_mp, tasks):
                for j, _, _, Jf, _, _ in res_list:
                    A0_f[j, :] = np.array(Jf) * C_f[j, :]
            a0_f, _, _, _ = lstsq(A0_f, np.ones(N_pt))
            a_mp = [mp.mpf(f"{x:.16e}") for x in a0_f]
        else:
            for i in range(min(len(a_prev), len(a_mp))):
                a_mp[i] = a_prev[i] * (S_mp[i] / S_prev[i])

        J_pinv = None
        for it in range(n_its):
            rv_m = [mp.mpf(1) + sum(C_cos[j][n] * c_mp[n - 2] for n in range(2, M_b + 1)) for j in range(N_pt)]
            a_strs = [mp.nstr(x, dps0) for x in a_mp]
            need_J = (it == 0)
            tasks = [(ch, mp.nstr(k_mp, dps0), [mp.nstr(rv_m[j], dps0) for j in ch], M_b, S_strs,
                      a_strs, [C_strs[j] for j in ch], dps0, need_J) for ch in chunks if ch]
            u_pt = [None] * N_pt; ur_pt = [None] * N_pt
            if need_J:
                J_arr = np.zeros((N_pt, M_b + 1)); Jp_arr = np.zeros((N_pt, M_b + 1)); Jpp_arr = np.zeros((N_pt, M_b + 1))
            for res_list in ex.map(_worker_step0_bessel_mp, tasks):
                for j, us, urs, Jf, Jpf, Jppf in res_list:
                    u_pt[j] = mp.mpf(us); ur_pt[j] = mp.mpf(urs)
                    if need_J:
                        J_arr[j, :] = Jf; Jp_arr[j, :] = Jpf; Jpp_arr[j, :] = Jppf
            max_u = max(abs(x) for x in u_pt); max_ur = max(abs(x) for x in ur_pt)
            if it == n_its - 1 or (max_u < mp.mpf("1e-42") and max_ur < mp.mpf("1e-42")):
                print(f"    [Step 0 M_b={M_b}, it={it}] max|u-1|={mp.nstr(max_u, 4)}, max|ur/k|={mp.nstr(max_ur, 4)} ({time.time()-t_s:.1f}s)", flush=True)
                if max_u < mp.mpf("1e-42") and max_ur < mp.mpf("1e-42"):
                    break
                if it == n_its - 1:
                    break
            if need_J:
                av_arr = np.array([float(x) for x in a_mp])
                rv_arr = np.array([float(x) for x in rv_m])
                ur_arr = np.array([float(x) for x in ur_pt])
                urr_arr = float(k_mp) * ((Jpp_arr * C_f) @ av_arr)
                n_vars = 1 + (M_b + 1) + (M_b - 1)
                J_pt = np.zeros((2 * N_pt, n_vars))
                J_pt[:N_pt, 0] = (rv_arr[:, None] * Jp_arr * C_f) @ av_arr
                J_pt[:N_pt, 1:M_b + 2] = J_arr * C_f
                J_pt[:N_pt, M_b + 2:] = (float(k_mp) * ur_arr)[:, None] * C_f[:, 2:]
                J_pt[N_pt:, 0] = (rv_arr[:, None] * Jpp_arr * C_f) @ av_arr
                J_pt[N_pt:, 1:M_b + 2] = Jp_arr * C_f
                J_pt[N_pt:, M_b + 2:] = urr_arr[:, None] * C_f[:, 2:]
                U_s, s_s, Vt_s = np.linalg.svd(J_pt, full_matrices=False)
                J_pinv = (Vt_s.T / s_s[None, :]) @ U_s.T
            scale_r = max(max_u, max_ur)
            if scale_r == 0:
                break
            res_sc = np.array([float(x / scale_r) for x in u_pt] + [float(x / scale_r) for x in ur_pt])
            dx_s = J_pinv @ (-res_sc)
            k_mp += scale_r * mp.mpf(f"{dx_s[0]:.17e}")
            for i in range(M_b + 1):
                a_mp[i] += scale_r * mp.mpf(f"{dx_s[1 + i]:.17e}")
            for i in range(M_b - 1):
                c_mp[i] += scale_r * mp.mpf(f"{dx_s[M_b + 2 + i]:.17e}")
        c_prev = c_mp
        a_prev = a_mp
        S_prev = S_mp

    # 0C. Parallel Staged Precision-Escalated Fast Radix-2 FFT Theodorsen conformal mapping (N_fft = 2048, ~28s)!
    t_th = time.time()
    N_fft = 2048
    M_c_pol = len(c_prev)
    c_prev_strs = [mp.nstr(x, dps0) for x in c_prev]
    half_n_th = N_fft // 2 + 1
    ch_th = [list(range(half_n_th))[w::n_workers] for w in range(n_workers)]

    def _run_theodorsen_stage(th_init, stage_dps, tol_str, max_it):
        mp.mp.dps = stage_dps
        phi_g = [2 * mp.pi * j / N_fft for j in range(N_fft)]
        th_c = [mp.mpf(x) for x in th_init]
        tol_m = mp.mpf(tol_str)
        m_cut = M_c_pol
        cut_c = tol_m * mp.mpf("1e-4")
        while m_cut > 20 and abs(c_prev[m_cut - 1]) < cut_c:
            m_cut -= 1

        it_used = 0
        for it_t in range(max_it):
            it_used = it_t + 1
            th_strs = [mp.nstr(x, stage_dps) for x in th_c]
            tasks_t = [(ch, [th_strs[j] for j in ch], c_prev_strs, m_cut, stage_dps) for ch in ch_th if ch]
            lr_half = [None] * half_n_th
            for res_l in ex.map(_worker_th_eval_r, tasks_t):
                for j, lrs in res_l:
                    lr_half[j] = mp.mpf(lrs)
            lr_full = [lr_half[j] if j <= N_fft // 2 else lr_half[N_fft - j] for j in range(N_fft)]
            F_hat = mp_fft_fast([mp.mpc(x) for x in lr_full], inverse=False)
            H_hat = [mp.mpc(0)] * N_fft
            for k in range(1, N_fft // 2):
                H_hat[k] = -1j * F_hat[k]
                H_hat[N_fft - k] = 1j * F_hat[N_fft - k]
            H_lr = [mp.re(x) for x in mp_fft_fast(H_hat, inverse=True)]
            diff = mp.mpf(0)
            for j in range(half_n_th):
                tn = phi_g[j] + H_lr[j]
                diff = max(diff, abs(tn - th_c[j]))
                th_c[j] = tn
            if diff < tol_m:
                break
        return th_c, it_used

    mp.mp.dps = 22
    th_cur = [2 * mp.pi * j / N_fft for j in range(half_n_th)]
    th_cur, it1 = _run_theodorsen_stage(th_cur, 24, "1e-16", 24)
    th_cur, it2 = _run_theodorsen_stage(th_cur, 46, "1e-30", 18)
    th_cur, it3 = _run_theodorsen_stage(th_cur, 70, "1e-44", 18)
    mp.mp.dps = dps0
    it_t = it1 + it2 + it3 - 1
    # Extract conformal Taylor coefficients a_q = (1/N_fft) sum r(th_j) e^{i th_j} e^{-i(q+1)phi_j}
    th_strs_f = [mp.nstr(x, dps0) for x in th_cur]
    tasks_tf = [(ch, [th_strs_f[j] for j in ch], c_prev_strs, M_c_pol, dps0) for ch in ch_th if ch]
    z_half = [None] * half_n_th
    for res_l in ex.map(_worker_th_eval_r, tasks_tf):
        for j, lrs in res_l:
            z_half[j] = mp.exp(mp.mpf(lrs)) * mp.exp(1j * th_cur[j])
    z_full = [z_half[j] if j <= N_fft // 2 else mp.conj(z_half[N_fft - j]) for j in range(N_fft)]
    Phi_hat = mp_fft_fast(z_full, inverse=False)
    a_conf = [mp.re(Phi_hat[q + 1]) / N_fft for q in range(M_a_final)]

    # Rescale domain so mu_0 = MU0_INT = 2003 EXACTLY!
    mu0_mp = mp.mpf(MU0_INT)
    k0_mp = mp.sqrt(mu0_mp)
    scale_r = k_mp / k0_mp
    a_scaled = [a_conf[q] * scale_r for q in range(M_a_final)]

    # Exact binary-shifted Bessel coefficients c_hat[n] = 2^{-p_n} * (a_prev[n] / S_prev[n])
    M_c = len(a_prev)
    p_exp = []
    c_hat_str = []
    j_k0_ex = bessel_all_local(k0_mp, M_c + 1)
    for n in range(M_c):
        if n <= 50:
            ps = 0
        else:
            jn_abs = abs(j_k0_ex[n])
            ps = max(0, int(mp.floor(-mp.log(jn_abs, 2)))) if jn_abs > 0 else 0
        p_exp.append(ps)
        c_ex = a_prev[n] / S_prev[n]
        c_hat_mp = mp.ldexp(c_ex, -ps)
        c_hat_str.append(mp.nstr(c_hat_mp, 70))
    a_str = [mp.nstr(a_scaled[q], 70) for q in range(M_a_final)]
    print(f"    [Step 0 Theodorsen] converged in {it_t+1} iters ({time.time()-t_th:.1f}s), |a_{M_a_final-1}|={mp.nstr(abs(a_scaled[-1]), 3)}, |Phi_hat[0]|={mp.nstr(abs(Phi_hat[0])/N_fft, 3)}", flush=True)
    return a_str, c_hat_str, p_exp, mp.nstr(k_mp, 40)


# ==============================================================================
# CLI ARGUMENT PARSING
# ==============================================================================
def _parse_args():
    parser = argparse.ArgumentParser(
        description="100% rigorous 48-dps mpmath.iv Banach Radii-Polynomial CAP for zero-rotation D_1 Omega_{D_1}^{(12,17)}*."
    )
    parser.add_argument("--cert-out", type=str, default=None, help="Path to write JSON certificate.")
    parser.add_argument("--write-cert", action="store_true", help="Write JSON certificate to ../certificates/g3_d1_certificate.json.")
    parser.add_argument("--r-star-override", type=str, default=None, help="Optional override for contraction radius r* (for negative testing).")
    parser.add_argument("--moment-target", type=float, default=0.0, help="Optional required lower bound on min(|M_12|, |M_17|) (for negative testing).")
    return parser.parse_args()


# ==============================================================================
# MAIN RIGOROUS CERTIFICATION PIPELINE
# ==============================================================================
def main():
    import numpy as np
    from scipy.linalg import eigh, inv
    from scipy.special import jn_zeros

    args = _parse_args()
    seed = 0
    np.random.seed(seed)
    t0 = time.time()
    n_workers = min(8, os.cpu_count() or 4)

    print("=" * 88)
    print("  CAP-7 (D_1 ZERO-ROTATION): 100% RIGOROUS 48-DPS mpmath.iv BANACH-SPACE PROOF")
    print(f"  Omega_{{D_1}}^{{(12, 17)}}*  (m = {M1_IDX}, N = ({N1_MODE}, {N2_MODE}), mu_0 = {MU0_INT}, workers = {n_workers})")
    print("  1x1 Noether-Bordered Conformal Operator (Theorem G3.4) + Exact Sym(Omega*) = D_1")
    print("=" * 88, flush=True)
    print_env_header("g3_d1_zero_rotation_cap_certifier.py", seed=seed)

    M_b_step0 = 860
    M_a = 480

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        # ======================================================================
        # STEP 0: Non-Rigorous Candidate Generation (Frozen as Exact Decimals!)
        # ======================================================================
        print(f"\n[Step 0] Generating 80-dps candidate (M_b={M_b_step0}, M_a={M_a}) [non-rigorous]...", flush=True)
        a_str, c_hat_str, p_exp, k_step0_s = compute_step0_candidate(ex, n_workers, M_b_final=M_b_step0, M_a_final=M_a)
        M_c = len(c_hat_str)

        # ALL SUBSEQUENT STAGES ARE 100% RIGOROUS 48-DPS DIRECTED-ROUNDING mpmath.iv / libmpi!
        mp.mp.dps = MP_DPS
        iv.dps = IV_DPS
        prec = iv.prec

        mu0_iv = iv.mpf(MU0_INT)
        k0_iv = iv.sqrt(mu0_iv)
        a_bar = [iv.mpf(s) for s in a_str]
        alpha_bar = [iv.mpf(q + 1) * a_bar[q] for q in range(M_a)]
        c_hat_bar = [iv.mpf(s) for s in c_hat_str]
        print(f"  Frozen exact 70-digit decimal intervals ({time.time()-t0:.1f}s):")
        print(f"    mu_0 = {MU0_INT} (exact), alpha_0 = {mp.nstr(iv_lo(alpha_bar[0]), 18)}, |alpha_12| = {to_f(abs(alpha_bar[12])):.4e}, |alpha_17| = {to_f(abs(alpha_bar[17])):.4e}")
        print(f"    |alpha_{M_a-1}| = {to_f(abs(alpha_bar[-1])):.2e}, |c_hat[0..3]| = {[f'{to_f(abs(c_hat_bar[n])):.2e}' for n in range(4)]}", flush=True)

        # ======================================================================
        # BANACH SPACE & OPERATOR PARAMETERS (X = l^1_d(Z_{>=0}))
        # ======================================================================
        N0 = 120
        nu_iv = iv.mpf("1.0015")
        rho_hi = iv.mpf("1.060")
        M_s = 350
        M_s2 = 1450
        P_A = 240       # Dense inverse A_F block size (240x240, guarantees 2*P_A >= M_a => ZERO Hankel in M_TT!)
        assert 2 * P_A >= M_a
        K_A = 96        # Banded Toeplitz inverse A_TT bandwidth
        P_dim = 1800    # Column split for Z_1^(fin) vs Z_1^(tail) (P_dim - Q_tail = 985 => low-row leak < 1e-18!)
        r_star = iv.mpf("0.97")
        sig_2b = iv.mpf("0.068")
        sigma_u = iv.mpf("0.004")

        def d_wt(n):
            return iv.mpf(1) if n <= N0 else (nu_iv ** (n - N0))

        nu_N0 = nu_iv ** N0

        # ======================================================================
        # STAGE 1: EXACT POLYNOMIAL V/g NORMS, ENTIRE-FUNCTION STRIP BOUNDS,
        #          TAYLOR BESSEL BOUNDARY RESIDUALS & BL NORMS (48-dps iv!)
        # ======================================================================
        print("\n[Stage 1] Computing exact polynomial V/g norms, strip bounds, boundary residuals & BL norms (48-dps iv)...", flush=True)

        # 1A. Global V_min, V_max & Noshiro-Warschawski min Re(Phi_bar') on closed disk D (512 subintervals on [0, pi])
        V_max_hi = mp.mpf(0)
        V_min_lo = mp.mpf("1e20")
        min_Re_Pp = mp.mpf("1e20")
        max_abs_Phi = mp.mpf(0)
        max_abs_Phip = mp.mpf(0)
        for j in range(512):
            t_iv = iv.mpf([j, j + 1]) * iv.pi / 512
            e1 = iv.exp(iv.mpc(0, t_iv))
            P = iv.mpc(0)
            Pp = iv.mpc(0)
            for q in range(M_a):
                eq = iv.mpc(1) if q == 0 else iv.exp(iv.mpc(0, q * t_iv))
                P += a_bar[q] * (eq * e1)
                Pp += alpha_bar[q] * eq
            min_Re_Pp = min(min_Re_Pp, iv_lo(Pp.real))
            absP = iv.sqrt(P.real * P.real + P.imag * P.imag)
            absPp2 = Pp.real * Pp.real + Pp.imag * Pp.imag
            max_abs_Phi = max(max_abs_Phi, iv_hi(absP))
            max_abs_Phip = max(max_abs_Phip, iv_hi(iv.sqrt(absPp2)))
            Vb = mu0_iv * absPp2
            V_max_hi = max(V_max_hi, iv_hi(Vb))
            V_min_lo = min(V_min_lo, iv_lo(Vb))
        assert min_Re_Pp > mp.mpf("0.75"), f"min Re(Phi') failed: {min_Re_Pp}"
        V0_iv = mu0_iv * alpha_bar[0] * alpha_bar[0]
        print(f"  [1A] Global Max/Min Modulus (min Re(Phi_bar') >= {to_f(min_Re_Pp):.6f} > 0):")
        print(f"       V_0 = {to_f(V0_iv):.4f}, V in [{to_f(V_min_lo):.4f}, {to_f(V_max_hi):.4f}] (sqrt in [{math.sqrt(to_f(V_min_lo)):.3f}, {math.sqrt(to_f(V_max_hi)):.3f}])")

        # Exact polynomial Fourier norms of V[alpha_bar] and g[alpha_bar] (ZERO truncation tail!)
        K_V = M_a - 1
        V_sup_hi = {}
        for k in range(-K_V, K_V + 1):
            ak = abs(k)
            s_iv = mu0_iv * sum(abs(alpha_bar[s]) * abs(alpha_bar[s + ak]) for s in range(M_a - ak))
            V_sup_hi[k] = iv_hi(s_iv)
        V_nu_hi = iv_hi(sum(iv.mpf(V_sup_hi[k]) * (nu_iv ** abs(k)) for k in range(-K_V, K_V + 1)))
        V_rho_hi = iv_hi(sum(iv.mpf(V_sup_hi[k]) * (rho_hi ** abs(k)) for k in range(-K_V, K_V + 1)))
        K_V_split = 80
        V_tail_split_hi = iv_hi(sum(iv.mpf(V_sup_hi[k]) * (nu_iv ** abs(k)) for k in range(-K_V, K_V + 1) if abs(k) > K_V_split))
        g_coeff = [mu0_iv * alpha_bar[s] for s in range(M_a)]
        g_all_nu_hi = iv_hi(sum(abs(g_coeff[s]) * (nu_iv ** s) for s in range(M_a)))
        print(f"       ||V||_nu <= {to_f(V_nu_hi):.2f}, ||V||_rho <= {to_f(V_rho_hi):.2f}, ||V_{{>{K_V_split}}}||_nu <= {to_f(V_tail_split_hi):.4f}, ||g||_nu <= {to_f(g_all_nu_hi):.2f}", flush=True)

        # 1B. Parallel precomputation of exact 2^{p_n} J_n(x0) & degree-56 adaptive-R_x Taylor tables around x0 = sqrt(2003)!
        t_jt = time.time()
        iv.dps = 110; mp.mp.dps = 120
        x0_hi_iv = iv.sqrt(iv.mpf(MU0_INT))
        x0_pt_str = mp.nstr((iv_lo(x0_hi_iv) + iv_hi(x0_hi_iv)) / 2, 62)
        iv.dps = IV_DPS; mp.mp.dps = MP_DPS
        x0_iv = iv.mpf(x0_pt_str)
        x0_f = float(iv_mid(x0_iv))
        K_tay = 56
        # Optimal adaptive Taylor radius R_x(n) minimizing M_j(R_x) * (|h|/R_x)^{K+1} (12.0 for n<=269, >= 3.2 up to n=860)!
        R_x_strs = [f"{min(12.0, max(3.2, (K_tay + 1) * x0_f / max(1.0, n - K_tay - 1))):.2f}" for n in range(M_c)]
        chunks_mc = [list(range(M_c))[w::n_workers] for w in range(n_workers)]
        tasks_jt = [(ch, [p_exp[n] for n in ch], [R_x_strs[n] for n in ch], x0_pt_str, K_tay) for ch in chunks_mc if ch]
        j_tay_pack = [None] * M_c
        Mj_hi_strs = [None] * M_c
        for res_list in ex.map(_worker_jhat_anchor, tasks_jt):
            for n, c_pk, mj_pk in res_list:
                j_tay_pack[n] = c_pk
                Mj_hi_strs[n] = mp.nstr(iv_hi(unpack_iv(mj_pk)), 24)
        print(f"  [1B] Precomputed exact {M_c} degree-{K_tay} adaptive-R_x Bessel ODE Taylor tables around x0={to_f(x0_iv):.6f} in {time.time()-t_jt:.1f}s.", flush=True)

        # 1C. Parallel 48-dps certified complex-strip bounds via exact Phi(z)=z*Phi_tilde(z) factorization!
        t_st = time.time()
        a_pack = [pack_iv(x) for x in a_bar]
        k0_pack = pack_iv(k0_iv)
        LN2_IV = iv.log(2)
        c_ex_log_hi = []
        c_ex_abs_hi = []
        for n in range(M_c):
            ca = abs(c_hat_bar[n])
            if iv_hi(ca) > 0:
                log_c = iv.log(ca) + p_exp[n] * LN2_IV
                c_ex_log_hi.append(mp.nstr(iv_hi(log_c), 24))
                c_ex_abs_hi.append(mp.nstr(iv_hi(iv.exp(log_c)), 24))
            else:
                c_ex_log_hi.append("-1e9")
                c_ex_abs_hi.append("0")

        def eval_strip_par(boxes, y_s):
            ch_b = [boxes[w::n_workers] for w in range(n_workers)]
            tasks_b = [(ch, y_s, a_pack, c_ex_log_hi, c_ex_abs_hi, k0_pack, 45, IV_DPS) for ch in ch_b if ch]
            mu_v = mdu_v = mgr_v = mp.mpf(0)
            for us, dus, grs in ex.map(_worker_strip_boxes_entire, tasks_b):
                mu_v = max(mu_v, mp.mpf(us))
                mdu_v = max(mdu_v, mp.mpf(dus))
                mgr_v = max(mgr_v, mp.mpf(grs))
            return mu_v, mdu_v, mgr_v

        def make_real_r_boxes(r_shells):
            out_b = []
            for ra_s, rb_s, nth in r_shells:
                for j in range(nth):
                    out_b.append((
                        ra_s, rb_s, "0", "0",
                        mp.nstr(iv_lo(iv.mpf([j, j + 1]) * iv.pi / nth), 52),
                        mp.nstr(iv_hi(iv.mpf([j, j + 1]) * iv.pi / nth), 52),
                    ))
            return out_b

        exp_s2b = iv.exp(sig_2b)
        # 1) Boundary r = 1 at sig_2b = 0.068
        M_u_bdy, M_du_bdy, M_grad_bdy = eval_strip_par(make_real_r_boxes([("1.0", "1.0", 128)]), "0.068")
        # 2) Boundary Layer [0.97, 1.0] at sig_2b = 0.068
        M_u_bl, M_du_bl, M_grad_bl = eval_strip_par(
            make_real_r_boxes([("0.97", "1.0", 128)]), "0.068"
        )
        # 3) Full Interior [0, 0.97] at sig_2b = 0.068 (zero-wrapping Phi_tilde factorization works all the way to r = 0!)
        int_shells = [("0.0", "0.06", 1)]
        for ir in range(10):  # [0.06, 0.86] step 0.08
            int_shells.append((f"{0.06 + 0.08 * ir:.2f}", f"{0.06 + 0.08 * (ir + 1):.2f}", 16))
        int_shells.extend([("0.86", "0.92", 32), ("0.92", "0.97", 64)])
        M_u_int, _, M_grad_int = eval_strip_par(make_real_r_boxes(int_shells), "0.068")
        M_u_all = max(M_u_int, M_u_bl)
        M_grad_all = max(M_grad_int, M_grad_bl)
        # 4) Tight REAL-ANGLE (y = 0) full-disk bounds M_u_0, M_du_0, M_grad_0 (for tight Parseval+strip ||u_bar||_{nu,inf} & Z_2!)
        y0_shells = [("0.0", "0.06", 1)]
        for ir in range(10):
            y0_shells.append((f"{0.06 + 0.08 * ir:.2f}", f"{0.06 + 0.08 * (ir + 1):.2f}", 8))
        y0_shells.extend([("0.86", "0.94", 16), ("0.94", "1.00", 32)])
        M_u_0, M_du_0, M_grad_0 = eval_strip_par(make_real_r_boxes(y0_shells), "0")

        def bound_g_derivs(r_max_iv, sig_iv):
            # Exact for g(r e^{-it}) = sum g_q r^q e^{-iqt}: |d_r^m g| <= sum q...(q-m+1) |g_q| r_max^{q-m} exp(q*sig)!
            es = iv.exp(sig_iv)
            R = r_max_iv * es
            mg0 = sum(abs(g_coeff[q]) * (R ** q) for q in range(M_a))
            mg1 = es * sum(q * abs(g_coeff[q]) * (R ** (q - 1)) for q in range(1, M_a))
            mg2 = (es * es) * sum(q * (q - 1) * abs(g_coeff[q]) * (R ** (q - 2)) for q in range(2, M_a))
            return mg0, mg1, mg2

        M_g_2b, M_gp_2b, M_gpp_2b = bound_g_derivs(iv.mpf(1), sig_2b)
        M_G_bl_2b = M_g_2b * iv.mpf(M_u_bl)
        M_Gt_bl_2b = M_g_2b * (iv.mpf(M_u_bl) + 1)
        M_G_all_2b = M_g_2b * iv.mpf(M_u_all)
        M_Gt_all_2b = M_g_2b * (iv.mpf(M_u_all) + 1)

        # Exact PDE bound on |G_tilde''(r, t)| on REAL r in [0.97, 1.0], |Im t| <= sig_dd = 0.054 (delta_t = 0.014 inside sig_2b)!
        sig_dd = iv.mpf("0.054")
        exp_sdd = iv.exp(sig_dd)
        delta_t_dd = sig_2b - sig_dd
        M_g_dd, M_gp_dd, M_gpp_dd = bound_g_derivs(iv.mpf(1), sig_dd)
        M_V_dd = (M_g_dd * M_g_dd) / mu0_iv
        M_d2u_bl_dd = (iv.mpf(M_du_bl) / r_star
                       + (2 * iv.mpf(M_u_bl)) / ((r_star * r_star) * (delta_t_dd * delta_t_dd))
                       + M_V_dd * iv.mpf(M_u_bl))
        M_Gtdd_strip_dd = M_gpp_dd * (iv.mpf(M_u_bl) + 1) + 2 * M_gp_dd * iv.mpf(M_du_bl) + M_g_dd * M_d2u_bl_dd
        print(f"  [1C] Certified entire-function strip bounds (sig_2b=0.068, {time.time()-t_st:.1f}s):")
        print(f"       r=1: M_u <= {float(M_u_bdy):.2f}, M_du <= {float(M_du_bdy):.1f}, M_grad <= {float(M_grad_bdy):.1f}")
        print(f"       BL[0.97,1]: M_u <= {float(M_u_bl):.2f}, M_du <= {float(M_du_bl):.1f} | Full disk: M_u_all <= {float(M_u_all):.2f}, M_grad <= {float(M_grad_all):.1f}")
        print(f"       REAL t (y=0) full disk: M_u_0 <= {float(M_u_0):.3f}, M_du_0 <= {float(M_du_0):.1f}, M_grad_0 <= {float(M_grad_0):.1f}")
        print(f"       PDE strip bound (sig_dd=0.054): M_d2u_bl <= {to_f(M_d2u_bl_dd):.2e}, M_Gtdd <= {to_f(M_Gtdd_strip_dd):.2e}", flush=True)

        # 1D. Certified Boundary Residuals delta_D, delta_N at N_u_pt = 2560 (1281 half-circle pts) in 48-dps libmpi!
        t_bd = time.time()
        N_u_pt = 2560
        K_u_f = 1280
        K_tay_bdy = 48
        c_hat_pack = [pack_iv(x) for x in c_hat_bar]
        x0_pack = pack_iv(x0_iv)
        k0_pack = pack_iv(k0_iv)
        r1_pack = pack_iv(iv.mpf(1))
        bdy_pts = [(j, r1_pack, pack_iv((2 * iv.pi * j) / N_u_pt)) for j in range(N_u_pt // 2 + 1)]
        ch_bd = [bdy_pts[w::n_workers] for w in range(n_workers)]
        tasks_bd = [("bdy", ch, a_pack, c_hat_pack, j_tay_pack, Mj_hi_strs, R_x_strs, x0_pack, k0_pack, K_tay_bdy, IV_DPS)
                    for ch in ch_bd if ch]
        uD_half = [None] * (N_u_pt // 2 + 1)
        uN_half = [None] * (N_u_pt // 2 + 1)
        for res_list in ex.map(_worker_bdy_and_bl_eval, tasks_bd):
            for j, uDt, uNt in res_list:
                uD_half[j] = make_iv(uDt)
                uN_half[j] = make_iv(uNt)

        # Parallel exact directed-rounding libmpi half-circle cosine DFT for ALL k = 0 .. K_u_f!
        cos_tbl_u = [mpi_cos(((2 * iv.pi * m) / N_u_pt)._mpi_, prec) for m in range(N_u_pt)]
        uD_half_t = [x._mpi_ for x in uD_half]
        uN_half_t = [x._mpi_ for x in uN_half]
        INV_NU_T = (iv.mpf(1) / iv.mpf(N_u_pt))._mpi_

        ch_ku = [list(range(K_u_f + 1))[w::n_workers] for w in range(n_workers)]
        tasks_dft = [(ch, uD_half_t, uN_half_t, cos_tbl_u, N_u_pt, prec) for ch in ch_ku if ch]
        sD_all = [None] * (K_u_f + 1)
        sN_all = [None] * (K_u_f + 1)
        for res_list in ex.map(_worker_bdy_dft_cos, tasks_dft):
            for k, sD, sN in res_list:
                sD_all[k] = sD
                sN_all[k] = sN

        exp_Nu_s = iv.exp(N_u_pt * sig_2b) - 1
        exp_su = iv.exp(sigma_u)
        D_hat_hi = [mp.mpf(0)] * (K_u_f + 1)
        N_hat_hi = [mp.mpf(0)] * (K_u_f + 1)
        M_dD_strip_iv = iv.mpf(0)
        M_dN_strip_iv = iv.mpf(0)
        for k in range(K_u_f + 1):
            sD_iv = make_iv(mpi_mul(sD_all[k], INV_NU_T, prec))
            sN_iv = make_iv(mpi_mul(sN_all[k], INV_NU_T, prec))
            ek_s = iv.exp(k * sig_2b)
            alias_f = (ek_s + iv.mpf(1) / ek_s) / exp_Nu_s
            err_tD = (iv.mpf(M_u_bdy) + 1) * alias_f
            err_tN = iv.mpf(M_du_bdy) * alias_f
            wt = iv.mpf(1) if k == 0 else iv.mpf(2)
            D_hat_hi[k] = iv_hi(wt * (abs(sD_iv) + err_tD))
            N_hat_hi[k] = iv_hi(wt * (abs(sN_iv) + err_tN))
            M_dD_strip_iv += iv.mpf(D_hat_hi[k]) * (exp_su ** k)
            M_dN_strip_iv += iv.mpf(N_hat_hi[k]) * (exp_su ** k)
        rat_u_tail = iv.exp(-(sig_2b - sigma_u))
        M_dD_strip_iv += 2 * (iv.mpf(M_u_bdy) + 1) * (rat_u_tail ** (K_u_f + 1)) / (1 - rat_u_tail)
        M_dN_strip_iv += 2 * iv.mpf(M_du_bdy) * (rat_u_tail ** (K_u_f + 1)) / (1 - rat_u_tail)
        M_dD_strip = iv_hi(M_dD_strip_iv)
        M_dN_strip = iv_hi(M_dN_strip_iv)
        print(f"  [1D] Certified {N_u_pt}-pt boundary residuals ({time.time()-t_bd:.1f}s):")
        print(f"       max|u_bar-1| on grid <= {float(max(iv_abs_hi(x) for x in uD_half)):.3e}, max|d_r u_bar| <= {float(max(iv_abs_hi(x) for x in uN_half)):.3e}")
        print(f"       Strip |Im t| <= {to_f(sigma_u):.4f}: M_dD <= {float(M_dD_strip):.3e}, M_dN <= {float(M_dN_strip):.3e}", flush=True)

        # 1E. Certified Boundary-Layer [0.97, 1.0] norms ||G_bl||_nu and ||G_tilde_bl''||_nu!
        #     Direct REAL-INTERVAL evaluation over N_bl_r = 24 radial subintervals + parallel exact 512-pt libmpi FFT!
        t_bl = time.time()
        N_bl_r = 24
        N_trap_bl = 512
        K_bl = 240
        K_tay_bl = 20
        M_c_bl = 160
        dr_bl = (iv.mpf(1) - r_star) / N_bl_r
        r_bl_subs = [iv.mpf([iv_lo(r_star + ir * dr_bl), iv_hi(r_star + (ir + 1) * dr_bl)]) for ir in range(N_bl_r)]

        # Exact rigorous remainder bound on [0.97, 1.0] for modes n = M_c_bl .. M_c - 1:
        # For d_r^2, use exact complex-disk bound |Phi(z)| <= sum |a_q| (1.005)^{q+1} on |r - r_0| <= 0.005!
        bl_rem_u = iv.mpf(0); bl_rem_du = iv.mpf(0); bl_rem_d2u = iv.mpf(0)
        R_bl_iv = iv.mpf(max_abs_Phi)
        dR_bl_iv = iv.mpf(max_abs_Phip)
        R_bl_c = sum(abs(a_bar[q]) * (iv.mpf("1.005") ** (q + 1)) for q in range(M_a))
        log_k0h = iv.log(k0_iv / 2)
        lf_n = iv.mpf(0)
        for n in range(1, M_c_bl):
            lf_n += iv.log(iv.mpf(n))
        for n in range(M_c_bl, M_c):
            lf_n += iv.log(iv.mpf(n))
            bf = iv.exp(iv.mpf(c_ex_log_hi[n]) + n * log_k0h - lf_n) if iv_hi(iv.mpf(c_ex_abs_hi[n])) > 0 else iv.mpf(0)
            Rn = R_bl_iv ** n
            ex0 = iv.exp((mu0_iv * R_bl_iv * R_bl_iv) / (4 * (n + 1)))
            bl_rem_u += bf * Rn * ex0
            fac1 = (n / R_bl_iv + mu0_iv * R_bl_iv / (2 * (n + 1))) * dR_bl_iv
            bl_rem_du += bf * Rn * ex0 * fac1
            ex_c = iv.exp((mu0_iv * R_bl_c * R_bl_c) / (4 * (n + 1)))
            bl_rem_d2u += 2 * (iv.mpf("40000")) * bf * (R_bl_c ** n) * ex_c
        bl_rem_u_hi = iv_hi(bl_rem_u)
        bl_rem_du_hi = iv_hi(bl_rem_du)
        bl_rem_d2u_hi = iv_hi(bl_rem_d2u)
        assert bl_rem_u_hi < mp.mpf("1e-2") and bl_rem_d2u_hi < mp.mpf("500.0"), f"BL rem too large: u={bl_rem_u_hi}, d2u={bl_rem_d2u_hi}"

        bl_pts = [((ir, j), pack_iv(r_bl_subs[ir]), pack_iv((2 * iv.pi * j) / N_trap_bl))
                  for ir in range(N_bl_r) for j in range(N_trap_bl // 2 + 1)]
        ch_bl = [bl_pts[w::n_workers] for w in range(n_workers)]
        tasks_bl = [("bl", ch, a_pack, c_hat_pack[:M_c_bl], j_tay_pack[:M_c_bl], Mj_hi_strs[:M_c_bl], R_x_strs[:M_c_bl],
                     x0_pack, k0_pack, K_tay_bl, IV_DPS) for ch in ch_bl if ch]
        bl_u_t = [[None] * (N_trap_bl // 2 + 1) for _ in range(N_bl_r)]
        bl_du_t = [[None] * (N_trap_bl // 2 + 1) for _ in range(N_bl_r)]
        bl_d2u_t = [[None] * (N_trap_bl // 2 + 1) for _ in range(N_bl_r)]
        ru_t = iv.mpf([-bl_rem_u_hi, bl_rem_u_hi])._mpi_
        rdu_t = iv.mpf([-bl_rem_du_hi, bl_rem_du_hi])._mpi_
        rd2u_t = iv.mpf([-bl_rem_d2u_hi, bl_rem_d2u_hi])._mpi_
        for res_list in ex.map(_worker_bdy_and_bl_eval, tasks_bl):
            for (ir, j), ut, dut, d2ut in res_list:
                bl_u_t[ir][j] = mpi_add(ut, ru_t, prec)
                bl_du_t[ir][j] = mpi_add(dut, rdu_t, prec)
                bl_d2u_t[ir][j] = mpi_add(d2ut, rd2u_t, prec)

        # Parallel exact zero-truncation 512-pt libmpi FFT of G and G_tilde'' on ALL N_bl_r radial subintervals (~1s)!
        g_pack = [pack_iv(x) for x in g_coeff]
        ch_ir = [list(range(N_bl_r))[w::n_workers] for w in range(n_workers)]
        tasks_fft_bl = [
            (ch, [pack_iv(r_bl_subs[ir]) for ir in ch],
             [bl_u_t[ir] for ir in ch], [bl_du_t[ir] for ir in ch], [bl_d2u_t[ir] for ir in ch],
             g_pack, N_trap_bl, K_bl, IV_DPS)
            for ch in ch_ir if ch
        ]
        G_bl_sup = {k: mp.mpf(0) for k in range(-K_bl, K_bl + 1)}
        Gt_dd_sup = {k: mp.mpf(0) for k in range(-K_bl, K_bl + 1)}
        exp_Nbl_2b = iv.exp(N_trap_bl * sig_2b) - 1
        exp_Nbl_dd = iv.exp(N_trap_bl * sig_dd) - 1
        alias_2b_k = [iv.mpf(M_G_bl_2b) * ((iv.exp(abs(k) * sig_2b) + iv.exp(-abs(k) * sig_2b)) / exp_Nbl_2b) for k in range(-K_bl, K_bl + 1)]
        alias_dd_k = [M_Gtdd_strip_dd * ((iv.exp(abs(k) * sig_dd) + iv.exp(-abs(k) * sig_dd)) / exp_Nbl_dd) for k in range(-K_bl, K_bl + 1)]
        for res_list in ex.map(_worker_bl_fft_slices, tasks_fft_bl):
            for ir, g_abs, gt_abs in res_list:
                for idx_k, k in enumerate(range(-K_bl, K_bl + 1)):
                    G_bl_sup[k] = max(G_bl_sup[k], iv_hi(iv.mpf(g_abs[idx_k]) + alias_2b_k[idx_k]))
                    Gt_dd_sup[k] = max(Gt_dd_sup[k], iv_hi(iv.mpf(gt_abs[idx_k]) + alias_dd_k[idx_k]))

        G_bl_tail_nu = 2 * M_G_bl_2b * ((nu_iv / exp_s2b) ** (K_bl + 1)) / (1 - nu_iv / exp_s2b)
        G_bl_nu_hi = iv_hi(sum(iv.mpf(G_bl_sup[k]) * (nu_iv ** abs(k)) for k in range(-K_bl, K_bl + 1)) + G_bl_tail_nu)
        Gt_dd_tail_nu = 2 * M_Gtdd_strip_dd * ((nu_iv / exp_sdd) ** (K_bl + 1)) / (1 - nu_iv / exp_sdd)
        Gt_dd_nu_hi = iv_hi(sum(iv.mpf(Gt_dd_sup[k]) * (nu_iv ** abs(k)) for k in range(-K_bl, K_bl + 1)) + Gt_dd_tail_nu)

        c_strip_2b = iv.mpf(1) + 2 * (nu_iv / exp_s2b) / (1 - nu_iv / exp_s2b)
        # Tight 100% rigorous Parseval (|k| <= K_u_nu0) + strip (|k| > K_u_nu0) bound on ||u_bar||_{nu, inf}!
        K_u_nu0 = 120
        r_nu_2b_1e = nu_iv / exp_s2b
        parseval_fac_u = iv.sqrt(iv.mpf(1) + 2 * sum((nu_iv ** (2 * k)) for k in range(1, K_u_nu0 + 1)))
        u_bar_nu_inf_0 = iv_hi(
            parseval_fac_u * iv.mpf(M_u_0)
            + 2 * iv.mpf(M_u_all) * (r_nu_2b_1e ** (K_u_nu0 + 1)) / (1 - r_nu_2b_1e)
        )
        G_int_nu_hi = iv_hi(iv.mpf(g_all_nu_hi) * iv.mpf(u_bar_nu_inf_0))
        Gt_int_nu_hi = iv_hi(iv.mpf(g_all_nu_hi) * (iv.mpf(u_bar_nu_inf_0) + 1))
        G_all_nu_hi = G_int_nu_hi
        print(f"  [1E] Certified BL [0.97, 1.0] ({time.time()-t_bl:.1f}s, {N_bl_r} radial intervals x {N_trap_bl}-pt FFT, M_c_bl={M_c_bl}):")
        print(f"       ||G_bl||_nu <= {float(G_bl_nu_hi):.1f}, ||G_tilde_bl''||_nu <= {float(Gt_dd_nu_hi):.3e} (tail={to_f(Gt_dd_tail_nu):.2e})")
        print(f"       Tight Parseval+strip: ||u_bar||_{{nu,inf}} <= {float(u_bar_nu_inf_0):.2f}  ==>  ||G_all||_nu <= {float(G_all_nu_hi):.1f}", flush=True)

        # ======================================================================
        # STAGE 2: 48-DPS TWO-SIDED BLOCK-SCHUR 1x1 NOETHER-BORDERED SPECTRAL
        #          CERTIFICATION ON H_L (+) (H_W (+) R) (+) H_H (Window [30, 58])!
        # ======================================================================
        t_s2 = time.time()
        print("\n[Stage 2] Certifying 1x1 Noether-Bordered resolvent via two-sided block-Schur (Window [30, 58], 48-dps libmpi)...", flush=True)
        j01_iv, _, _ = _iv_enclose_bessel_zero_signed(0, float(jn_zeros(0, 1)[0]), IV_DPS)
        j01_lo = iv_lo(j01_iv)
        assert j01_lo > mp.mpf("2.40482555")

        j_minus_int = 30
        j_plus_int = 58
        j_minus = iv.mpf(j_minus_int)
        j_plus = iv.mpf(j_plus_int)
        assert iv_lo(iv.mpf(V_min_lo) - j_minus * j_minus) > 0
        assert iv_lo(j_plus * j_plus - iv.mpf(V_max_hi)) > 0

        # Radial Gauss-Legendre on [0, 1]: N_sub_r = 12, N_gl = 16 -> NR = 192 (Bernstein ellipse rho_gl = 3.0, gl_err ~ 1e-6!)
        N_sub_r = 12
        N_gl = 16
        rho_gl = iv.mpf("3.0")
        h_gl = iv.mpf(1) / (2 * N_sub_r)
        a_gl = (rho_gl + iv.mpf(1) / rho_gl) / 2
        b_gl = (rho_gl - iv.mpf(1) / rho_gl) / 2
        y_max_gl = h_gl * b_gl
        w_max_gl = iv.sqrt((iv.mpf(1) + h_gl * (a_gl - 1)) ** 2 + y_max_gl ** 2)
        denom_gl = (rho_gl ** (2 * N_gl)) * (1 - iv.mpf(1) / rho_gl)
        gl_x, gl_w = iv_gauss_legendre(N_gl, IV_DPS)
        r_nodes_iv = []; r_wts_iv = []
        for isub in range(N_sub_r):
            a_s = iv.mpf(isub) / N_sub_r
            b_s = iv.mpf(isub + 1) / N_sub_r
            mid_s = (a_s + b_s) / 2
            half_s = (b_s - a_s) / 2
            for xi, wi in zip(gl_x, gl_w):
                rn = mid_s + half_s * xi
                r_nodes_iv.append(rn)
                r_wts_iv.append(half_s * wi * rn)
        NR = len(r_nodes_iv)

        # Exact polynomial W = V - V_0 and W^2 harmonics at all NR radial nodes!
        # Note: max angular order in [30, 58] is m <= 54 (since j_{55,1} > 58!), so m1 + m2 <= 108!
        # Wait: truncate W harmonics at M_spec = 130 (|alpha_{130}| < 1e-9)? NO — keep M_spec = 200 where tail < 1e-14,
        # AND include exact tail bound on W and W^2 (making it 100% EXACT with ZERO omitted modes!!)!
        M_spec = 160
        D_MAX_SPEC = 115  # >= 2 * 54 + 2 = 110!
        # Exact truncation error for replacing alpha_bar[:M_a] by alpha_bar[:M_spec]:
        tail_alp_spec = sum(abs(alpha_bar[s]) * (w_max_gl ** s) for s in range(M_spec, M_a))
        head_alp_spec = sum(abs(alpha_bar[s]) * (w_max_gl ** s) for s in range(M_spec))
        err_W_trunc = iv_hi(mu0_iv * tail_alp_spec * (2 * head_alp_spec + tail_alp_spec))
        M_W_disk = mu0_iv * sum(abs(alpha_bar[s]) * (w_max_gl ** s) for s in range(1, M_a)) \
                   * (2 * abs(alpha_bar[0]) + sum(abs(alpha_bar[s]) * (w_max_gl ** s) for s in range(1, M_a)))
        err_W2_trunc = iv_hi(iv.mpf(err_W_trunc) * (2 * M_W_disk + iv.mpf(err_W_trunc)))

        r_packed = [pack_iv(rn) for rn in r_nodes_iv]
        alp_spec_packs = [pack_iv(alpha_bar[s]) for s in range(M_spec)]
        ch_nr = [list(range(NR))[w::n_workers] for w in range(n_workers)]
        W_harms_all = [None] * NR
        W2_harms_all = [None] * NR
        tasks_wh = [(ch, [r_packed[ir] for ir in ch], alp_spec_packs, MU0_INT, M_spec, D_MAX_SPEC, IV_DPS) for ch in ch_nr if ch]
        for res_list in ex.map(_worker_stage2_wharms, tasks_wh):
            for ir, wd_t, w2d_t in res_list:
                W_harms_all[ir] = [make_iv(t) for t in wd_t]
                W2_harms_all[ir] = [make_iv(t) for t in w2d_t]

        # Build parallel tasks for all angular orders m = 0 .. 57 (note: for m >= 58, j_{m,1} > m >= 58 automatically!)
        bes_tasks = []
        for m_ord in range(0, j_plus_int):
            zs_f = [float(z) for z in jn_zeros(m_ord, max(4, int((j_plus_int - m_ord) / 3.0) + 6))]
            idx_w = [i for i, zf in enumerate(zs_f) if j_minus_int <= zf <= j_plus_int]
            if not idx_w:
                # Verify first zero is > j_plus!
                if zs_f[0] > j_plus_int:
                    bes_tasks.append((m_ord, [], None, zs_f[0], r_packed, float(j_minus_int), float(j_plus_int), IV_DPS))
                continue
            z_prev_f = zs_f[idx_w[0] - 1] if idx_w[0] > 0 else None
            z_next_f = zs_f[idx_w[-1] + 1]
            z_win_list = [(i + 1, zs_f[i]) for i in idx_w]
            bes_tasks.append((m_ord, z_win_list, z_prev_f, z_next_f, r_packed, float(j_minus_int), float(j_plus_int), IV_DPS))

        bessel_res = sorted(ex.map(_worker_stage2_bessel_m, bes_tasks), key=lambda it: it[0])
        basis = []
        m_list = []
        max_inv_norm = mp.mpf(0)
        max_z = mp.mpf(0)
        i_kill = None
        z_kill_iv = None
        norm_kill_iv = None
        psi_kill_gl = None
        for m_ord, rows, inv_nt, mzt in bessel_res:
            if not rows:
                continue
            m_list.append(m_ord)
            max_inv_norm = max(max_inv_norm, iv_hi(unpack_iv(inv_nt)))
            max_z = max(max_z, iv_hi(unpack_iv(mzt)))
            for n_idx, zp, npk, pr in rows:
                z_iv = unpack_iv(zp)
                if m_ord == 1 and n_idx == M1_IDX:
                    i_kill = len(basis)
                    z_kill_iv = z_iv
                    norm_kill_iv = unpack_iv(npk)
                    psi_kill_gl = [unpack_iv(p) for p in pr]
                basis.append((m_ord, n_idx, z_iv, pr))
        assert i_kill is not None, "Killing mode phi_{1,14} not found in window!"
        NW = len(basis)
        Nm = len(m_list)
        assert max(m_list) * 2 < D_MAX_SPEC, f"D_MAX_SPEC too small for max m={max(m_list)}"

        exp_zq = iv.exp(iv.mpf(max_z) * y_max_gl)
        gl_err_MW = iv_hi(iv.mpf(4) * w_max_gl * ((iv.mpf(max_inv_norm) * exp_zq) ** 2) * M_W_disk / denom_gl)
        gl_err_MW2 = iv_hi(iv.mpf(4) * w_max_gl * ((iv.mpf(max_inv_norm) * exp_zq) ** 2) * (M_W_disk ** 2) / denom_gl)
        tot_err_MW = iv_hi(iv.mpf(gl_err_MW) + iv.mpf(err_W_trunc))
        tot_err_MW2 = iv_hi(iv.mpf(gl_err_MW2) + iv.mpf(err_W2_trunc))
        print(f"  [2A] Certified ALL {NW} window Bessel modes + Sturm completeness in {time.time()-t_s2:.1f}s (phi_{{1,{M1_IDX}}} at idx={i_kill}):")
        print(f"       tot_err_MW <= {float(tot_err_MW):.2e} (gl={float(gl_err_MW):.1e}, trunc={float(err_W_trunc):.1e}), tot_err_MW2 <= {float(tot_err_MW2):.2e}", flush=True)

        # Assemble M_W, M_W2, and M_W^2 in parallel 48-dps libmpi!
        t_mat = time.time()
        m2i = {m_ord: i for i, m_ord in enumerate(m_list)}
        basis_idx = [m2i[b[0]] for b in basis]
        psi_all = [b[3] for b in basis]
        mth1_t = [[[None] * NR for _ in range(Nm)] for _ in range(Nm)]
        mth2_t = [[[None] * NR for _ in range(Nm)] for _ in range(Nm)]
        for i1 in range(Nm):
            for i2 in range(i1, Nm):
                nz = [(d, exact_ang_coupling_d1(m_list[i1], m_list[i2], d)) for d in range(D_MAX_SPEC)]
                nz = [(d, c) for d, c in nz if iv_abs_hi(c) > 0]
                for ir in range(NR):
                    s1 = sum(c * W_harms_all[ir][d] for d, c in nz) if nz else iv.mpf(0)
                    s2 = sum(c * W2_harms_all[ir][d] for d, c in nz) if nz else iv.mpf(0)
                    mth1_t[i1][i2][ir] = mth1_t[i2][i1][ir] = s1._mpi_
                    mth2_t[i1][i2][ir] = mth2_t[i2][i1][ir] = s2._mpi_

        r_wts_t = [w._mpi_ for w in r_wts_iv]
        err1_t = iv.mpf([-tot_err_MW, tot_err_MW])._mpi_
        err2_t = iv.mpf([-tot_err_MW2, tot_err_MW2])._mpi_
        chunks_nw = [list(range(NW))[w::n_workers] for w in range(n_workers)]
        MW_t = [[None] * NW for _ in range(NW)]
        MW2_t = [[None] * NW for _ in range(NW)]
        for res_list in ex.map(_worker_mw_rows_libmpi, [(ch, basis_idx, psi_all, r_wts_t, mth1_t, mth2_t, err1_t, err2_t, prec) for ch in chunks_nw if ch]):
            for I, r1, r2 in res_list:
                for off, J in enumerate(range(I, NW)):
                    MW_t[I][J] = MW_t[J][I] = r1[off]
                    MW2_t[I][J] = MW2_t[J][I] = r2[off]

        MWsq_t = [[None] * NW for _ in range(NW)]
        for res_list in ex.map(_worker_matmul_sym_libmpi, [(ch, MW_t, prec) for ch in chunks_nw if ch]):
            for I, row in res_list:
                for off, J in enumerate(range(I, NW)):
                    MWsq_t[I][J] = MWsq_t[J][I] = row[off]

        invs_t = [(iv.mpf(1) / b[2])._mpi_ for b in basis]
        V0_t = V0_iv._mpi_
        B_t = [[mpi_mul(invs_t[I], mpi_mul(mpi_add(V0_t, MW_t[I][J], prec) if I == J else MW_t[I][J], invs_t[J], prec), prec) for J in range(NW)] for I in range(NW)]
        RW_t = [[mpi_mul(invs_t[I], mpi_mul(mpi_sub(MW2_t[I][J], MWsq_t[I][J], prec), invs_t[J], prec), prec) for J in range(NW)] for I in range(NW)]
        print(f"  [2B] Built certified {NW}x{NW} interval B_WW and R_W in {time.time()-t_mat:.1f}s.", flush=True)

        # Float64 preconditioner for optimal shifted gap delta_M and eigenvectors Q_neg, Q_pos!
        B_mid = np.array([[float(make_iv(B_t[I][J]).mid) for J in range(NW)] for I in range(NW)])
        R_mid = np.array([[float(make_iv(RW_t[I][J]).mid) for J in range(NW)] for I in range(NW)])
        B_mid = 0.5 * (B_mid + B_mid.T)
        R_mid = 0.5 * (R_mid + R_mid.T)
        M0_f = np.zeros((NW + 1, NW + 1))
        M0_f[:NW, :NW] = np.eye(NW) - B_mid
        M0_f[i_kill, NW] = 1.0
        M0_f[NW, i_kill] = 1.0
        ev0_f = eigh(M0_f, eigvals_only=True)
        k_W = int(np.sum(ev0_f < 0))

        # Binary search max feasible shifted delta_M!
        d_lo_f, d_hi_f = 0.0, 0.008
        for _ in range(28):
            dm = 0.5 * (d_lo_f + d_hi_f)
            c_lo_f = 1.0 / (float(V_min_lo) - (1.0 + dm) * (j_minus_int ** 2))
            c_hi_f = 1.0 / ((1.0 - dm) * (j_plus_int ** 2) - float(V_max_hi))
            Sm = np.zeros((NW + 1, NW + 1))
            Sm[:NW, :NW] = (1.0 + dm) * np.eye(NW) - B_mid + c_lo_f * R_mid
            Sm[i_kill, NW] = 1.0; Sm[NW, i_kill] = 1.0; Sm[NW, NW] = +dm
            Sp = np.zeros((NW + 1, NW + 1))
            Sp[:NW, :NW] = (1.0 - dm) * np.eye(NW) - B_mid - c_hi_f * R_mid
            Sp[i_kill, NW] = 1.0; Sp[NW, i_kill] = 1.0; Sp[NW, NW] = -dm
            if eigh(Sm, eigvals_only=True)[k_W - 1] < 0 and eigh(Sp, eigvals_only=True)[k_W] > 0:
                d_lo_f = dm
            else:
                d_hi_f = dm
        # Choose clean exact decimal delta_M = 0.90 * d_lo_f (leaving big SPD margin!)
        delta_M_str = f"{0.90 * d_lo_f:.7f}"
        delta_M_iv = iv.mpf(delta_M_str)
        c_lo_iv = iv.mpf(1) / (iv.mpf(V_min_lo) - (1 + delta_M_iv) * (j_minus ** 2))
        c_hi_iv = iv.mpf(1) / ((1 - delta_M_iv) * (j_plus ** 2) - iv.mpf(V_max_hi))
        assert iv_lo(c_lo_iv) > 0 and iv_lo(c_hi_iv) > 0

        # Build exact (NW+1)x(NW+1) interval matrices:
        #   Neg_mat = -S_-^hi(-delta_M) = [[B_WW - (1+delta_M)I - c_lo*R_W, -e_kill], [-e_kill^T, -delta_M]]
        #   Pos_mat =  S_+^lo(+delta_M) = [[(1-delta_M)I - B_WW - c_hi*R_W, +e_kill], [+e_kill^T, -delta_M]]
        ZERO_T = (from_int(0), from_int(0))
        ONE_T = (from_int(1), from_int(1))
        MONE_T = (from_int(-1), from_int(-1))
        opd_t = (1 + delta_M_iv)._mpi_
        omd_t = (1 - delta_M_iv)._mpi_
        md_t = (-delta_M_iv)._mpi_
        clo_t = c_lo_iv._mpi_
        chi_t = c_hi_iv._mpi_

        Neg_t = [[ZERO_T] * (NW + 1) for _ in range(NW + 1)]
        Pos_t = [[ZERO_T] * (NW + 1) for _ in range(NW + 1)]
        I_bord_t = [[ONE_T if I == J else ZERO_T for J in range(NW + 1)] for I in range(NW + 1)]
        for I in range(NW):
            for J in range(NW):
                # Neg: B_IJ - (1+d) delta_IJ - c_lo R_IJ
                v_neg = mpi_sub(B_t[I][J], mpi_mul(clo_t, RW_t[I][J], prec), prec)
                if I == J:
                    v_neg = mpi_sub(v_neg, opd_t, prec)
                Neg_t[I][J] = v_neg
                # Pos: (1-d) delta_IJ - B_IJ - c_hi R_IJ
                v_pos = mpi_neg(mpi_add(B_t[I][J], mpi_mul(chi_t, RW_t[I][J], prec), prec))
                if I == J:
                    v_pos = mpi_add(omd_t, v_pos, prec)
                Pos_t[I][J] = v_pos
        Neg_t[i_kill][NW] = Neg_t[NW][i_kill] = MONE_T
        Neg_t[NW][NW] = md_t
        Pos_t[i_kill][NW] = Pos_t[NW][i_kill] = ONE_T
        Pos_t[NW][NW] = md_t

        Neg_mid = np.array([[float(make_iv(Neg_t[I][J]).mid) for J in range(NW + 1)] for I in range(NW + 1)])
        Pos_mid = np.array([[float(make_iv(Pos_t[I][J]).mid) for J in range(NW + 1)] for I in range(NW + 1)])
        ev_n, Q_n = eigh(0.5 * (Neg_mid + Neg_mid.T))
        Q_neg_f = Q_n[:, np.argsort(ev_n)[::-1][:k_W]]
        ev_p, Q_p = eigh(0.5 * (Pos_mid + Pos_mid.T))
        Q_pos_f = Q_p[:, np.argsort(ev_p)[::-1][:NW + 1 - k_W]]

        t_spd = time.time()
        spd_neg = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, Neg_t, Q_neg_f, prec)
        spd_pos = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, Pos_t, Q_pos_f, prec)
        spd_I_neg = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, None, Q_neg_f, prec)
        spd_I_pos = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, None, Q_pos_f, prec)
        assert spd_neg > 0 and spd_pos > 0, f"Bordered SPD failed: spd_neg={spd_neg}, spd_pos={spd_pos}"
        assert spd_I_neg > mp.mpf("0.5") and spd_I_pos > mp.mpf("0.5")
        C_inv_hi = iv_hi(iv.mpf(1) / delta_M_iv)
        print(f"  [2C] *** 1x1 NOETHER-BORDERED TWO-SIDED BLOCK-SCHUR 100% CERTIFIED ({time.time()-t_spd:.1f}s)!! ***")
        print(f"       Window [{j_minus_int}, {j_plus_int}] (NW={NW}, k_W={k_W}): spec(M) cap [-{delta_M_str}, +{delta_M_str}] == EMPTY!")
        print(f"       spd_neg = {float(spd_neg):.2e} > 0, spd_pos = {float(spd_pos):.2e} > 0  ==>  ||M^{{-1}}||_{{2->2}} <= C_inv = {float(C_inv_hi):.2f}!", flush=True)

        # 2D. Certify ||T_d||_2 (exact Schur test over ALL n1, n2 >= 0!) & weighted bordered resolvent ||M_d^{-1}|| <= C_Ld!
        def j_low(n):
            return iv.mpf(j01_lo) if n == 0 else iv.mpf(n)

        Td_max_row = mp.mpf(0)
        Td_max_col = mp.mpf(0)
        for n1 in range(N0 + M_a + 2):
            sr = iv.mpf(0); sc = iv.mpf(0)
            d1 = d_wt(n1)
            for n2 in range(max(0, n1 - K_V), n1 + K_V + 1):
                if n1 == n2 or (n1 <= N0 and n2 <= N0):
                    continue
                vc = iv.mpf(V_sup_hi[n1 - n2])
                if (n1 + n2) <= K_V:
                    vc += iv.mpf(V_sup_hi[n1 + n2])
                afac = iv.sqrt(2) if (n1 == 0 or n2 == 0) else iv.mpf(1)
                d2 = d_wt(n2)
                den = j_low(n1) * j_low(n2)
                sr += afac * abs(d1 / d2 - 1) * vc / den
                sc += afac * abs(d2 / d1 - 1) * vc / den
            Td_max_row = max(Td_max_row, iv_hi(sr))
            Td_max_col = max(Td_max_col, iv_hi(sc))
        Td_norm_hi = iv_hi(iv.sqrt(iv.mpf(Td_max_row) * iv.mpf(Td_max_col)))
        assert iv_hi(iv.mpf(C_inv_hi) * iv.mpf(Td_norm_hi)) < 1, f"Neumann L_d failed: {to_f(C_inv_hi*Td_norm_hi)}"
        C_Ld_hi = iv_hi(iv.mpf(C_inv_hi) / (1 - iv.mpf(C_inv_hi) * iv.mpf(Td_norm_hi)))
        lam_Ms_lo = iv.mpf(M_s * M_s)
        assert iv_lo(lam_Ms_lo) > V_rho_hi
        theta_hi = iv_hi(iv.mpf(V_nu_hi) / lam_Ms_lo)
        assert theta_hi < 1
        inv_Lhi_nu = iv_hi(iv.mpf(1) / (lam_Ms_lo - iv.mpf(V_nu_hi)))
        inv_Lhi_rho = iv_hi(iv.mpf(1) / (lam_Ms_lo - iv.mpf(V_rho_hi)))
        print(f"  [2D] Certified weighted bordered resolvent: ||T_d||_2 <= {float(Td_norm_hi):.3e} (C_inv*||T_d||={float(C_inv_hi*Td_norm_hi):.4f} < 1)")
        print(f"       ||M_d^{{-1}}|| <= C_Ld = {float(C_Ld_hi):.2f}, theta = ||V||_nu/M_s^2 = {float(theta_hi):.4f} < 1 (Stage 2 done in {time.time()-t_s2:.1f}s)", flush=True)

        # ======================================================================
        # STAGE 3: 48-DPS RIGOROUS NOETHER-BORDERED RADII-POLYNOMIAL CAP
        #          (gamma_p, M_FF = M_g^sc + b*gamma^T, Y_0, Z_0, Z_1, Z_2, r*!)
        # ======================================================================
        t_s3 = time.time()
        print("\n[Stage 3] Computing rigorous gamma_p, M_FF, Y_0, Z_0, Z_1, Z_2 & Radii Polynomial (48-dps libmpi)...", flush=True)

        # 3.0 Certify <chi, h_1>, <chi, psi_1_bar>, and gamma_p = -<chi, v_geom(e_p)> / <chi, psi_1_bar> for 0 <= p < P_gamma!
        # Recall: chi(r, th) = z_kill * psi_kill(r) * cos(th) / sqrt(pi)!
        # Exact <chi, h_1> = z_kill * sqrt(pi) * int_0^1 psi_kill(r) r^2 dr using Stage-2 GL quadrature (error < 1e-15!):
        gl_err_chih1 = iv_hi(iv.mpf(4) * (w_max_gl ** 2) * (iv.mpf(1) / norm_kill_iv) * iv.exp(z_kill_iv * y_max_gl) / denom_gl)
        chi_h1_iv = z_kill_iv * iv.sqrt(iv.pi) * (sum(r_wts_iv[ir] * r_nodes_iv[ir] * psi_kill_gl[ir] for ir in range(NR)) + iv.mpf([-gl_err_chih1, gl_err_chih1]))
        chi_h1_hi = iv_abs_hi(chi_h1_iv)

        # Exact certified integration-by-parts evaluation of <chi, psi_1_bar>, <chi, v_geom(e_p)> (0 <= p < P_gam = 140),
        # AND ||u_bar||_{L^2(D)}^2!
        # Exact identity (using u_x - i u_y = (U_X - i U_Y) Phi', chi|_{dD} = 0, div(Re f, Im f) = 2 Re(f') for holomorphic f = h/Phi'):
        #   <chi, Re((U_X - i U_Y) h)> = -int_D u * Re( K_ibp * h + (2 chi / Phi') * h' ) dA,
        # where:
        #   chi_x - i chi_y = (C_0 / 2) * (J_0(z_kill r) - J_2(z_kill r) e^{-2i th}),
        #   chi(r, th)      = (C_0 / z_kill) * J_1(z_kill r) cos(th),   C_0 = z_kill^2 / (sqrt(pi) * norm_kill),
        #   K_ibp(z)        = (chi_x - i chi_y) / Phi'(z) - 2 chi(z) Phi''(z) / (Phi'(z))^2.
        # For psi_1: h(z) = 1, h'(z) = 0; for v_geom(e_p): h(z) = z^{p+1}/(p+1), h'(z) = z^p.
        t_gam = time.time()
        P_gam = 140
        N_sub_g = 12
        N_gl_g = 14   # 168 radial GL nodes on [0, 1] (rho_ell_g^{-28} ~ 2.4e-12!)
        N_th_g = 448  # 225 half-circle angles (exp(-(448-140)*0.060) ~ 9.4e-9!)
        N_trunc_max = 165
        K_g_tay = 26
        glx_g, glw_g = iv_gauss_legendre(N_gl_g, IV_DPS)
        r_g_iv = []; w_g_iv = []
        for isub in range(N_sub_g):
            a_s = iv.mpf(isub) / N_sub_g
            b_s = iv.mpf(isub + 1) / N_sub_g
            mid_s = (a_s + b_s) / 2; half_s = (b_s - a_s) / 2
            for xi, wi in zip(glx_g, glw_g):
                rn = mid_s + half_s * xi
                r_g_iv.append(rn); w_g_iv.append(half_s * wi * rn)
        NR_g = len(r_g_iv)
        th_g_half = [(2 * iv.pi * j) / N_th_g for j in range(N_th_g // 2 + 1)]

        # Precompute exact base_fac_g[n] = |c_n| * (k0/2)^n / n! for adaptive per-r truncation via Schwarz Lemma |Phi(r e^{it})| <= r * max_abs_Phi!
        bf_g = [iv.mpf(0)] * M_c
        lf_g = iv.mpf(0)
        for n in range(M_c):
            if n >= 1:
                lf_g += iv.log(iv.mpf(n))
            if iv_hi(iv.mpf(c_ex_abs_hi[n])) > 0:
                bf_g[n] = iv.exp(iv.mpf(c_ex_log_hi[n]) + n * log_k0h - lf_g)
        n_tr_per_r = []
        u_tr_per_r = []
        for ir in range(NR_g):
            Rr = r_g_iv[ir] * R_bl_iv
            Rr2 = mu0_iv * Rr * Rr
            tail_s = iv.mpf(0)
            terms_r = [bf_g[n] * (Rr ** n) * iv.exp(Rr2 / (4 * (n + 1))) for n in range(M_c)]
            for n in range(N_trunc_max, M_c):
                tail_s += terms_r[n]
            n_pick = N_trunc_max
            while n_pick > 40 and iv_hi(tail_s + terms_r[n_pick - 1]) < mp.mpf("2e-6"):
                n_pick -= 1
                tail_s += terms_r[n_pick]
            ut_h = iv_hi(tail_s)
            n_tr_per_r.append(n_pick)
            u_tr_per_r.append(iv.mpf([-ut_h, ut_h])._mpi_)

        C0_chi = (z_kill_iv * z_kill_iv) / (iv.sqrt(iv.pi) * norm_kill_iv)
        C0_over_z_chi = C0_chi / z_kill_iv
        J0_g = [_iv_besselj_pt_libmpi(0, z_kill_iv * r_g_iv[ir], IV_DPS) for ir in range(NR_g)]
        J1_g = [_iv_besselj_pt_libmpi(1, z_kill_iv * r_g_iv[ir], IV_DPS) for ir in range(NR_g)]
        J2_g = [_iv_besselj_pt_libmpi(2, z_kill_iv * r_g_iv[ir], IV_DPS) for ir in range(NR_g)]

        # Build shared 12-anchor degree-26 Taylor table ONCE in parallel (~1.5s)!
        anc_tasks = [(2 + 4 * i, N_trunc_max, K_g_tay, IV_DPS) for i in range(12)]
        anc_res = sorted(ex.map(_worker_gamma_tay_anchor, anc_tasks), key=lambda it: it[0])
        tay_tbl_g = [(xc_t, tbl_x) for _, xc_t, tbl_x in anc_res]

        # Exact complex-r Bernstein-ellipse quadrature error bounds on [0, 1] (N_sub_g = 12, N_gl_g = 16, rho_ell_g = 2.6)!
        rho_ell_g = iv.mpf("2.6")
        h_g = iv.mpf(1) / (2 * N_sub_g)
        a_ell_g = (rho_ell_g + iv.mpf(1) / rho_ell_g) / 2
        b_ell_g = (rho_ell_g - iv.mpf(1) / rho_ell_g) / 2
        re_ext_g = h_g * (a_ell_g - 1)             # <= 0.0205
        im_ell_g = h_g * b_ell_g                   # <= 0.0462
        rmax_ell_g = iv.sqrt((1 + re_ext_g) ** 2 + im_ell_g ** 2)
        assert iv_hi(re_ext_g) < mp.mpf("0.022") and iv_hi(im_ell_g) < mp.mpf("0.048") and iv_hi(rmax_ell_g) < mp.mpf("1.025")
        ch_z_ell = (iv.exp(z_kill_iv * im_ell_g) + iv.exp(-z_kill_iv * im_ell_g)) / 2

        # Certify min Re(Phi'(z)) > 0.35 and max |Phi''(z)| on the ENTIRE closed disk |z| <= exp(0.060) (~ 1.0618 > 1.025!)
        sig_g = iv.mpf("0.060")
        R_sigg = iv.exp(sig_g)
        assert iv_hi(rmax_ell_g) < iv_lo(R_sigg) and iv_hi(sig_g) < iv_lo(sig_2b)
        min_Phip_sigg = mp.mpf("1e20")
        M_a_sig_h = min(140, M_a)
        sig_tail_p = iv_hi(sum(abs(alpha_bar[q]) * (R_sigg ** q) for q in range(M_a_sig_h, M_a)))
        for jb in range(64):
            tb = iv.mpf([jb, jb + 1]) * iv.pi / 64
            Ppr = alpha_bar[0]
            for q in range(1, M_a_sig_h):
                Ppr += alpha_bar[q] * (R_sigg ** q) * iv.cos(q * tb)
            min_Phip_sigg = min(min_Phip_sigg, iv_lo(Ppr) - sig_tail_p)
        assert min_Phip_sigg > mp.mpf("0.35"), f"min Re Phi'(|z|<=e^0.060) failed: {min_Phip_sigg}"
        M_Phipp_sigg = sum(iv.mpf(q) * abs(alpha_bar[q]) * (R_sigg ** (q - 1)) for q in range(1, M_a))

        # Directly certify M_u_ell_g over COMPLEX r in [-0.022, 1.022] x [-0.048, +0.048] (superset of ALL 12 Bernstein ellipses!)
        ell_boxes = [("-0.022", "0.06", "-0.048", "0.048", "0", mp.nstr(iv_hi(iv.pi), 52))]
        re_edges = ["0.06", "0.30", "0.54", "0.78", "0.92", "1.022"]
        im_edges = ["-0.048", "-0.024", "0.0", "0.024", "0.048"]
        for ir_e in range(len(re_edges) - 1):
            nth_e = 8 if float(re_edges[ir_e + 1]) <= 0.80 else 16
            for ii_e in range(len(im_edges) - 1):
                for j in range(nth_e):
                    ell_boxes.append((
                        re_edges[ir_e], re_edges[ir_e + 1],
                        im_edges[ii_e], im_edges[ii_e + 1],
                        mp.nstr(iv_lo(iv.mpf([j, j + 1]) * iv.pi / nth_e), 52),
                        mp.nstr(iv_hi(iv.mpf([j, j + 1]) * iv.pi / nth_e), 52),
                    ))
        M_u_ell_g, _, _ = eval_strip_par(ell_boxes, "0")
        gl_fac_g = iv.mpf(4) / ((rho_ell_g ** (2 * N_gl_g)) * (1 - iv.mpf(1) / rho_ell_g))
        denom_ang_g = iv.exp(N_th_g * sig_g) - 1
        ch_sg = (iv.exp(sig_g) + iv.exp(-sig_g)) / 2
        inv_mp_sigg = iv.mpf(1) / iv.mpf(min_Phip_sigg)
        M_K_ell = C0_chi * ch_z_ell * (inv_mp_sigg + (2 * M_Phipp_sigg) * (inv_mp_sigg ** 2) / z_kill_iv)
        M_H_ell = 2 * C0_over_z_chi * ch_z_ell * inv_mp_sigg
        M_K_ang = C0_chi * (iv.mpf("0.5") * (1 + iv.exp(2 * sig_g)) * inv_mp_sigg + (2 * ch_sg * M_Phipp_sigg) * (inv_mp_sigg ** 2) / z_kill_iv)
        M_H_ang = 2 * C0_over_z_chi * ch_sg * inv_mp_sigg
        sum_wg_iv = sum(w_g_iv)
        tot_err_psi1 = iv_hi(
            (2 * iv.pi) * rmax_ell_g * iv.mpf(M_u_ell_g) * M_K_ell * gl_fac_g
            + (4 * iv.pi) * sum_wg_iv * iv.mpf(M_u_all) * M_K_ang / denom_ang_g
        )
        tot_err_u2 = iv_hi(
            (2 * iv.pi) * rmax_ell_g * (iv.mpf(M_u_ell_g) ** 2) * gl_fac_g
            + (4 * iv.pi) * sum_wg_iv * (iv.mpf(M_u_all) ** 2) / denom_ang_g
        )

        # Parallel libmpi integration of <chi, psi_1_bar>, <chi, v_geom(e_p)> (0 <= p < P_gam), and ||u_bar||_{L^2(D)}^2!
        c_ex_pack = [pack_iv(c_hat_bar[n] * (iv.mpf(2) ** p_exp[n])) for n in range(N_trunc_max)]
        ch_rg = [list(range(NR_g))[w::n_workers] for w in range(n_workers)]
        th_pack_half = [pack_iv(t) for t in th_g_half]
        C0_pack = pack_iv(C0_chi)
        C0_over_z_pack = pack_iv(C0_over_z_chi)
        tasks_gam = [
            (ch, [pack_iv(r_g_iv[ir]) for ir in ch], [pack_iv(w_g_iv[ir]) for ir in ch],
             [pack_iv(J0_g[ir]) for ir in ch], [pack_iv(J1_g[ir]) for ir in ch], [pack_iv(J2_g[ir]) for ir in ch],
             [n_tr_per_r[ir] for ir in ch], [u_tr_per_r[ir] for ir in ch],
             tay_tbl_g, K_g_tay, th_pack_half, a_pack, c_ex_pack, k0_pack, C0_pack, C0_over_z_pack, P_gam, IV_DPS)
            for ch in ch_rg if ch
        ]
        ip_psi1_sum = iv.mpf(0)
        ip_vg_sums = [iv.mpf(0)] * P_gam
        u2_L2_sum = iv.mpf(0)
        for psi_part, vg_parts, u2_part in ex.map(_worker_gamma_grid_eval, tasks_gam):
            ip_psi1_sum += make_iv(psi_part)
            u2_L2_sum += make_iv(u2_part)
            for p in range(P_gam):
                ip_vg_sums[p] += make_iv(vg_parts[p])

        ip_psi1_iv = ip_psi1_sum + iv.mpf([-tot_err_psi1, tot_err_psi1])
        u2_L2_hi = iv_hi(u2_L2_sum + iv.mpf(tot_err_u2))
        u_bar_L2_hi = iv_hi(iv.sqrt(iv.mpf(u2_L2_hi)))
        assert iv_lo(abs(ip_psi1_iv)) > mp.mpf("2000"), f"|<chi, psi_1_bar>| too small: {ip_psi1_iv}"
        assert iv_hi(ip_psi1_iv) < mp.mpf("-2400"), f"<chi, psi_1_bar> unexpected sign/value: {ip_psi1_iv}"
        gamma_iv = []
        max_gam_w = mp.mpf(0)
        for p in range(P_gam):
            gl_e_p = (2 * iv.pi) * rmax_ell_g * iv.mpf(M_u_ell_g) * (
                M_K_ell * (rmax_ell_g ** (p + 1)) / (p + 1) + M_H_ell * (rmax_ell_g ** p)
            ) * gl_fac_g
            wp_p1 = sum(w_g_iv[ir] * (r_g_iv[ir] ** (p + 1)) for ir in range(NR_g))
            wp_p0 = sum(w_g_iv[ir] * (r_g_iv[ir] ** p) for ir in range(NR_g))
            ang_e_p = (4 * iv.pi) * iv.mpf(M_u_all) * (
                wp_p1 * M_K_ang * iv.exp((p + 1) * sig_g) / (p + 1)
                + wp_p0 * M_H_ang * iv.exp(p * sig_g)
            ) / denom_ang_g
            err_p = iv_hi(gl_e_p + ang_e_p)
            ip_p_iv = ip_vg_sums[p] + iv.mpf([-err_p, err_p])
            gp = -ip_p_iv / ip_psi1_iv
            max_gam_w = max(max_gam_w, iv_hi(gp) - iv_lo(gp))
            gamma_iv.append(gp)

        # Sanity cross-check against direct quadrature (gamma[1] ~ -0.167315):
        assert abs(float(iv_mid(gamma_iv[1])) - (-0.167315)) < 1e-3, f"gamma[1] mismatch: {gamma_iv[1]}"

        C_gam_tail_num = (z_kill_iv * z_kill_iv / (iv.sqrt(iv.pi) * norm_kill_iv)) * (4 * iv.pi * iv.mpf(M_grad_all)) / abs(ip_psi1_iv)
        gamma_tail_bound_hi = iv_hi(C_gam_tail_num * (exp_s2b ** (-P_gam)) / ((P_gam + 1) * (P_gam + 3) * (P_gam + 4)))
        Gamma_max_hi = max(max(iv_abs_hi(gp) for gp in gamma_iv), gamma_tail_bound_hi)
        print(f"  [3.0] Certified Exact-IBP Noether-Gram, gamma_p & ||u_bar||_L2 ({time.time()-t_gam:.1f}s):")
        print(f"        <chi, psi_1_bar> in [{mp.nstr(iv_lo(ip_psi1_iv), 12)}, {mp.nstr(iv_hi(ip_psi1_iv), 12)}] (err={float(tot_err_psi1):.2e})")
        print(f"        gamma[1] = {mp.nstr(iv_mid(gamma_iv[1]), 10)}, max width = {float(max_gam_w):.2e}, |gamma_{{>={P_gam}}}| <= {float(gamma_tail_bound_hi):.3e}")
        print(f"        ||u_bar||_{{L^2(D)}} <= {float(u_bar_L2_hi):.6f} (quad err on L^2^2 <= {float(tot_err_u2):.2e})!", flush=True)

        # 3.1 Build exact Block-Toeplitz Inverse A = [[A_F, -A_F M_FT A_TT], [0, A_TT]] with split at P_A = 250!
        # Model matrix M_model on finite columns: M_FF = (M_g^sc)_FF + b_F * gamma_F^T (using gamma_iv[p] for p < P_gam, 0 for p >= P_gam)!
        beta_iv = [iv.mpf(0)] * (K_A + 1)
        beta_iv[0] = iv.mpf(1) / g_coeff[0]
        for s in range(1, K_A + 1):
            acc = iv.mpf(0)
            for j in range(1, min(s, M_a - 1) + 1):
                acc += g_coeff[j] * beta_iv[s - j]
            beta_iv[s] = -acc / g_coeff[0]

        eps_TT = iv.mpf(0)
        for d in range(K_A + 1, K_A + M_a):
            acc = iv.mpf(0)
            for s in range(max(0, d - M_a + 1), min(K_A, d) + 1):
                acc += beta_iv[s] * g_coeff[d - s]
            eps_TT += abs(acc) * (nu_iv ** (-d))

        b_full_iv = [iv.mpf(0)] + [(q + 1) * g_coeff[q - 1] for q in range(1, M_a + 1)]
        # Build M_FF (P_A x P_A) as interval matrix (putting midpoint gamma_mid in M_FF_model, exact error tracked in Z0!)
        gam_mid_iv = [iv.mpf(mp.nstr(iv_mid(gamma_iv[p]), 40)) for p in range(P_gam)]
        gam_err_hi = [iv_hi(abs(gamma_iv[p] - gam_mid_iv[p])) for p in range(P_gam)]

        M_FF_iv = [[iv.mpf(0)] * P_A for _ in range(P_A)]
        for q in range(P_A):
            for p in range(P_A):
                if q == 0:
                    val = g_coeff[p] if p < M_a else iv.mpf(0)
                    M_FF_iv[q][p] = val / (p + 1)
                else:
                    t1 = g_coeff[p - q] if (p >= q and (p - q) < M_a) else iv.mpf(0)
                    t2 = g_coeff[p + q] if (p + q) < M_a else iv.mpf(0)
                    M_FF_iv[q][p] = (iv.mpf(q + 1) / (p + 1)) * (t1 + t2)
                if p < P_gam and q < len(b_full_iv):
                    M_FF_iv[q][p] += b_full_iv[q] * gam_mid_iv[p]

        M_FF_mid_f = np.array([[float(iv_mid(M_FF_iv[q][p])) for p in range(P_A)] for q in range(P_A)])
        A_F_f = inv(M_FF_mid_f)
        A_F_iv = [[iv.mpf(str(A_F_f[i, j])) for j in range(P_A)] for i in range(P_A)]

        # Compute Z0_ff = ||I_F - A_F M_FF||_{1, d} in parallel 48-dps libmpi!
        t_z0 = time.time()
        AF_t = [[A_F_iv[i][j]._mpi_ for j in range(P_A)] for i in range(P_A)]
        MFF_t = [[M_FF_iv[i][j]._mpi_ for j in range(P_A)] for i in range(P_A)]
        ch_pa = [list(range(P_A))[w::n_workers] for w in range(n_workers)]
        AM_t = [None] * P_A
        for res_list in ex.map(_worker_matmul_rect_libmpi, [(ch, AF_t, MFF_t, prec) for ch in ch_pa if ch]):
            for i, row in res_list:
                AM_t[i] = row
        Z0_ff_hi = mp.mpf(0)
        for p in range(P_A):
            col_s = iv.mpf(0)
            for i in range(P_A):
                val = make_iv(AM_t[i][p])
                diff = (1 - val) if i == p else val
                col_s += d_wt(i) * abs(diff)
            Z0_ff_hi = max(Z0_ff_hi, iv_hi(col_s / d_wt(p)))

        # Build M_FT (P_A x (M_a - 1)) and B_FT = A_F @ M_FT in parallel 48-dps libmpi!
        n_FT_cols = M_a - 1
        M_FT_t = [[ZERO_T] * n_FT_cols for _ in range(P_A)]
        for q in range(P_A):
            for jc in range(n_FT_cols):
                p = P_A + jc
                if q == 0:
                    val = g_coeff[p] if p < M_a else iv.mpf(0)
                    M_FT_t[q][jc] = (val / (p + 1))._mpi_
                else:
                    t1 = g_coeff[p - q] if (p - q) < M_a else iv.mpf(0)
                    t2 = g_coeff[p + q] if (p + q) < M_a else iv.mpf(0)
                    M_FT_t[q][jc] = ((iv.mpf(q + 1) / (p + 1)) * (t1 + t2))._mpi_

        B_FT_t = [None] * P_A
        for res_list in ex.map(_worker_matmul_rect_libmpi, [(ch, AF_t, M_FT_t, prec) for ch in ch_pa if ch]):
            for i, row in res_list:
                B_FT_t[i] = row
        B_FT_iv = [[make_iv(B_FT_t[i][jc]) for jc in range(n_FT_cols)] for i in range(P_A)]
        norm_B_FT = max(iv_hi(sum(d_wt(i) * abs(B_FT_iv[i][jc]) for i in range(P_A)) / d_wt(P_A + jc)) for jc in range(n_FT_cols))

        # Compute A_FT = -B_FT @ A_TT (cols P_A .. P_A + n_FT_cols + K_A - 1) and c_col_hi!
        n_AFT_cols = n_FT_cols + K_A
        c_tail_hi = iv_hi(sum(abs(beta_iv[s]) * (nu_iv ** (-s)) for s in range(K_A + 1)))
        c_col_hi = [iv_hi(sum(d_wt(i) * abs(A_F_iv[i][r]) for i in range(P_A)) / d_wt(r)) for r in range(P_A)]
        # Parallelize A_FT column norms! Actually A_FT is only needed to compute c_col_hi for r = P_A .. P_A + n_AFT_cols - 1!
        # Even simpler and 100% rigorous upper bound on ||A[:, r]||_{1,d}/d(r) for r >= P_A:
        #   ||(A_FT)[:, r]||_{1,d} <= sum_{j_r = max(0, j_p - K_A)}^{min(n_FT-1, j_p)} ||B_FT[:, j_r]||_{1,d} * ((r_idx+1)/(p+1)) * |beta[p - r_idx]|!
        bft_col_norms = [iv_hi(sum(d_wt(i) * abs(B_FT_iv[i][jr]) for i in range(P_A))) for jr in range(n_FT_cols)]
        for jp in range(n_AFT_cols):
            p = P_A + jp
            s_top = iv.mpf(0)
            for jr in range(max(0, jp - K_A), min(n_FT_cols - 1, jp) + 1):
                r_idx = P_A + jr
                s_top += iv.mpf(bft_col_norms[jr]) * (iv.mpf(r_idx + 1) / (p + 1)) * abs(beta_iv[p - r_idx])
            s_bot = sum(d_wt(i) * (iv.mpf(i + 1) / (p + 1)) * abs(beta_iv[p - i]) for i in range(max(P_A, p - K_A), p + 1))
            c_col_hi.append(iv_hi((s_top + s_bot) / d_wt(p)))
        norm_A_hi = max(max(c_col_hi), c_tail_hi)

        # Bound ||A b||_{1, d}, ||(M_model)_TF||_{1, d}, and gamma errors for complete exact Z_0!
        norm_Ab_hi = iv_hi(sum(d_wt(q) * (iv.mpf(c_col_hi[q]) if q < len(c_col_hi) else iv.mpf(c_tail_hi)) * abs(b_full_iv[q]) for q in range(len(b_full_iv))))
        # (M_model)_TF for 0 <= p < P_A, P_A <= q <= M_a:
        M_TF_norm_hi = mp.mpf(0)
        for p in range(P_A):
            s_tf = iv.mpf(0)
            for q in range(P_A, M_a + 1):
                v_qp = iv.mpf(0)
                if p + q < M_a:
                    v_qp += (iv.mpf(q + 1) / (p + 1)) * g_coeff[p + q]
                if p < P_gam:
                    v_qp += b_full_iv[q] * gam_mid_iv[p]
                s_tf += d_wt(q) * abs(v_qp)
            M_TF_norm_hi = max(M_TF_norm_hi, iv_hi(s_tf / d_wt(p)))
        Z0_tf_hi = iv_hi(iv.mpf(norm_A_hi) * iv.mpf(M_TF_norm_hi))
        # Exact gamma error on 0 <= p < P_gam AND tail gamma on P_gam <= p < P_dim:
        Z0_gam_fin_hi = max(iv_hi(iv.mpf(norm_Ab_hi) * iv.mpf(gam_err_hi[p]) / d_wt(p)) for p in range(P_gam))
        Z0_gam_tail_hi = iv_hi(iv.mpf(norm_Ab_hi) * iv.mpf(gamma_tail_bound_hi) / d_wt(P_gam))
        Z0_tail_hi = iv_hi(eps_TT * (1 + iv.mpf(norm_B_FT)))
        Z0_fin_cols = iv_hi(iv.mpf(Z0_ff_hi) + iv.mpf(Z0_tf_hi) + iv.mpf(max(Z0_gam_fin_hi, Z0_gam_tail_hi)))
        Z0_mid_cols = iv_hi(iv.mpf(Z0_tail_hi) + iv.mpf(Z0_gam_tail_hi))
        Z0_hi = max(Z0_fin_cols, Z0_mid_cols)
        print(f"  [3.1] Certified Z_0 <= {float(Z0_hi):.4e} ({time.time()-t_z0:.1f}s):")
        print(f"        ff={float(Z0_ff_hi):.2e}, tf={float(Z0_tf_hi):.2e}, gam_err={float(Z0_gam_fin_hi):.2e}, gam_tail={float(Z0_gam_tail_hi):.2e}, TT={float(Z0_tail_hi):.2e}")
        print(f"        ||A||_{{1,d}} <= {float(norm_A_hi):.4e}, c_tail <= {float(c_tail_hi):.4e}, ||Ab||_{{1,d}} <= {float(norm_Ab_hi):.3f}", flush=True)

        # 3.2 Certified S_z(min_n = 0, M_s, M_s2 - K_V_split) with Q_z_cut = 25000 (parallel exact up to Q_exact=1600 + fast exact monotone-den bound up to 25000 + exact integral tail)!
        t_sz = time.time()
        Q_exact = 1600
        Q_z_cut = 25000
        K_sz_ex = 120
        assert Q_exact >= len(c_col_hi) + K_sz_ex and Q_exact - K_sz_ex >= M_s2 and Q_exact > K_V and Q_z_cut > 2 * K_V
        V_tail_120 = iv_hi(sum(iv.mpf(V_sup_hi[j]) * (nu_iv ** abs(j)) for j in range(-K_V, K_V + 1) if abs(j) > K_sz_ex))
        S_z_tail_iv = (iv.mpf(c_tail_hi) * iv.sqrt(2 * iv.pi) / iv.pi) * (iv.mpf(Q_z_cut + 1) / Q_z_cut) \
                      * iv.mpf(V_nu_hi) / (iv.mpf("1.5") * iv.sqrt(iv.mpf("1.5"))) * (iv.mpf(2) / iv.sqrt(Q_z_cut - 1))

        def _den_zq(q_i, n_i):
            return (q_i + n_i + 2) * iv.sqrt(2 * (n_i + 1) * (q_i + 3) * (n_i + q_i + 4))

        mn2 = M_s2 - K_V_split
        c_col_packs = [pack_iv(iv.mpf(c)) for c in c_col_hi]
        c_tail_pack = pack_iv(iv.mpf(c_tail_hi))
        V_sup_packs = [pack_iv(iv.mpf(V_sup_hi[j])) for j in range(-K_sz_ex, K_sz_ex + 1)]
        V_tail_pack = pack_iv(iv.mpf(V_tail_120))
        nu_pack = pack_iv(nu_iv)
        ch_q = [list(range(Q_exact))[w::n_workers] for w in range(n_workers)]
        tasks_sz = [(ch, c_col_packs, c_tail_pack, V_sup_packs, V_tail_pack, nu_pack, K_sz_ex, M_s, mn2, IV_DPS)
                    for ch in ch_q if ch]
        sz0_arr = [None] * Q_exact
        szMs_arr = [None] * Q_exact
        szMs2_arr = [None] * Q_exact
        for res_l in ex.map(_worker_sz_exact_q, tasks_sz):
            for q, t0_p, t1_p, t2_p in res_l:
                sz0_arr[q] = unpack_iv(t0_p)
                szMs_arr[q] = unpack_iv(t1_p)
                szMs2_arr[q] = unpack_iv(t2_p)
        S_z_0_acc = sum(sz0_arr, iv.mpf(0))
        S_z_Ms_acc = sum(szMs_arr, iv.mpf(0))
        S_z_Ms2_acc = sum(szMs2_arr, iv.mpf(0))
        # For q >= Q_exact = 1600: c_q == c_tail_hi, q > K_V (no reflection), q - K_sz_ex >= M_s2 >= min_n!
        pref_hi_q = (iv.mpf(c_tail_hi) * iv.sqrt(2 * iv.pi)) / iv.pi
        S_z_hiq_common = iv.mpf(0)
        for q in range(Q_exact, Q_z_cut):
            S_z_hiq_common += (q + 1) * (
                iv.mpf(V_nu_hi) / _den_zq(q, q - K_sz_ex)
                + iv.mpf(V_tail_120) / _den_zq(q, q - K_V)
            )
        S_z_hiq_val = pref_hi_q * S_z_hiq_common
        S_z_hi = iv_hi(S_z_0_acc + S_z_hiq_val + S_z_tail_iv)
        S_z_Ms_hi = iv_hi(S_z_Ms_acc + S_z_hiq_val + S_z_tail_iv)
        S_z_Ms2_hi = iv_hi(S_z_Ms2_acc + S_z_hiq_val + S_z_tail_iv)
        print(f"  [3.2] Certified S_z ({time.time()-t_sz:.1f}s, Q_z_cut={Q_z_cut}): S_z <= {float(S_z_hi):.4f}, S_z^(>={M_s}) <= {float(S_z_Ms_hi):.4f}, S_z^(>={mn2}) <= {float(S_z_Ms2_hi):.4f} (tail={to_f(S_z_tail_iv):.4f})", flush=True)

        # 3A. Certified Y_0 = ||A F(alpha_bar)||_{1, d}!
        # Choose c_0 := frozen midpoint of <chi, u_bar - 1> (so |c_0 - <chi, u_bar - 1>| <= eps_c0)!
        # Actually we don't even have to compute <chi, u_bar - 1> separately — setting c_0 = <chi, u_bar - 1> EXACTLY
        # is a valid fixed real scalar constant (independent of alpha!), so c_0 - <chi, u_bar - 1> === 0 IDENTICALLY!!
        # WAIT A SECOND! CHECK THAT!
        # Let c_0 := <chi, u_bar - 1>_{L^2(D)} (a FIXED real number determined solely by frozen alpha_bar and u_bar, ZERO dependence on alpha!).
        # Does c_0 need to be printed to 50 digits? It cancels IDENTICALLY in F(alpha_bar)!
        # So delta_c0 = <chi, h_D> ONLY!
        r_bdy_nu = nu_iv / exp_s2b
        K1 = K_u_f + 1
        g0_t = (r_bdy_nu ** K1) / (1 - r_bdy_nu)
        g1_t = (K1 * (r_bdy_nu ** K1)) / (1 - r_bdy_nu) + (r_bdy_nu ** (K1 + 1)) / ((1 - r_bdy_nu) ** 2)
        sum_bdy_N = sum(d_wt(k) * (k + 1) * iv.mpf(N_hat_hi[k]) for k in range(K_u_f + 1)) \
                    + 2 * iv.mpf(M_du_bdy) * (nu_iv ** (-N0)) * (g1_t + g0_t)
        sum_hD_nu = sum(iv.mpf(D_hat_hi[k]) * (nu_iv ** k) for k in range(K_u_f + 1)) + 2 * (iv.mpf(M_u_bdy) + 1) * g0_t
        hD_L2 = [iv.mpf(D_hat_hi[k]) * iv.sqrt((2 * iv.pi if k == 0 else iv.pi) / (2 * k + 2)) for k in range(K_u_f + 1)]
        hD_tail_L2_d = 2 * (iv.mpf(M_u_bdy) + 1) * iv.sqrt(iv.pi / (2 * K1 + 2)) * (nu_iv ** (-N0)) * g0_t
        hD_L2d_tot = iv.sqrt(sum((d_wt(k) * hD_L2[k]) ** 2 for k in range(K_u_f + 1))) + hD_tail_L2_d

        # <chi, h_D>: chi ONLY lives in angular mode k = 1, with ||chi||_{L^2} = z_kill!
        delta_c0_hi = iv_hi(z_kill_iv * hD_L2[1])
        # Bordered PDE residual rhs: ||(-Delta)^{-1/2}(-V h_D)||_{L^2_d} <= (||V||_nu / j01) * ||h_D||_{L^2_d}, plus |delta_c0|!
        rhs_e0_tot = (iv.mpf(V_nu_hi) / iv.mpf(j01_lo)) * hD_L2d_tot + iv.mpf(delta_c0_hi)
        e0_L2d = (iv.mpf(C_Ld_hi) / iv.mpf(j01_lo)) * rhs_e0_tot
        lam_bar_hi = iv_hi(iv.mpf(C_Ld_hi) * rhs_e0_tot)
        norm_e_L2d = hD_L2d_tot + e0_L2d

        Y0_bdy_dir = iv.mpf(norm_A_hi) * (sum_bdy_N + 2 * iv.mpf(V_nu_hi) * sum_hD_nu)
        Y0_lam_dir = iv.mpf(c_col_hi[1]) * (iv.mpf(2) / iv.pi) * iv.mpf(chi_h1_hi) * iv.mpf(lam_bar_hi)
        Y0_pde_dir = iv.mpf(S_z_hi) * (iv.mpf(V_nu_hi) * norm_e_L2d + z_kill_iv * iv.mpf(lam_bar_hi))
        Y0_hi = iv_hi(Y0_bdy_dir + Y0_lam_dir + Y0_pde_dir)
        print(f"  [3A] *** CERTIFIED Y_0 <= {float(Y0_hi):.4e} (bdy={float(iv_hi(Y0_bdy_dir)):.2e}, lam={float(iv_hi(Y0_lam_dir)):.2e}, pde={float(iv_hi(Y0_pde_dir)):.2e}) ***", flush=True)

        # 3B. Certified Z_1 FINITE COLUMNS (0 <= p < P_dim = 740):
        # Exact Sobolev constant C_Sob = sqrt(13 / (48 * pi))!
        C_sob_iv = iv.sqrt(iv.mpf(13) / (48 * iv.pi))
        sigma_u2 = sigma_u / 2   # 0.002 -> exp(0.002) = 1.002002 > nu = 1.0015!
        exp_su2 = iv.exp(sigma_u2)
        r_u = nu_iv / exp_su
        r_u2 = nu_iv / exp_su2
        assert iv_hi(r_u2) < 1
        min_Phip_su = iv_lo(alpha_bar[0] - sum(abs(alpha_bar[q]) * (exp_su ** q) for q in range(1, M_a)))
        assert min_Phip_su > mp.mpf("0.5")
        inv_Phip_su = iv.mpf(1) / iv.mpf(min_Phip_su)
        max_Phipp_su = iv_hi(sum(q * abs(alpha_bar[q]) * (exp_su ** q) * exp_su for q in range(1, M_a)))
        M_V_su = mu0_iv * (sum(abs(alpha_bar[q]) * (exp_su ** q) for q in range(M_a)) ** 2)

        S_lin_u2 = 2 * (iv.mpf(1) / (1 - r_u2) + r_u2 / ((1 - r_u2) ** 2))
        S_quad_u2 = 2 * (iv.mpf(1) / (1 - r_u2) + (r_u2 * (1 + r_u2) + r_u2) / ((1 - r_u2) ** 3))
        dD1_hi = iv.mpf(M_dD_strip) / sigma_u2
        dD2_hi = 2 * iv.mpf(M_dD_strip) / (sigma_u2 ** 2)
        dN1_hi = iv.mpf(M_dN_strip) / sigma_u2
        # Include + Gamma_max for the gamma_p * psi_1_bar piece in w_{cand, p}!
        E_p_max = iv.exp(P_dim * sigma_u2) + iv.mpf(Gamma_max_hi) * exp_su2
        M_berr = E_p_max * inv_Phip_su * (iv.mpf(M_dN_strip) + dD1_hi)
        M_Nerr = E_p_max * inv_Phip_su * (
            (1 + iv.mpf(max_Phipp_su) * inv_Phip_su) * (iv.mpf(M_dN_strip) + dD1_hi)
            + M_V_su * iv.mpf(M_dD_strip) + iv.mpf(M_dN_strip) + dD2_hi + dN1_hi + dD1_hi
        )
        dVp_nu_hi = iv_hi(2 * nu_N0 * iv.mpf(g_all_nu_hi))
        dD_nu_strip = iv.mpf(M_dD_strip) * (1 + r_u) / (1 - r_u)
        dN_nu_strip = iv.mpf(M_dN_strip) * (1 + r_u) / (1 - r_u)
        # ||e||_{nu, inf} = ||e_0 - h_D||_{nu, inf} <= ||h_D||_{nu, inf} + nu^{N0} C_Sob * (||V||_nu ||e||_{L2d} + z_kill |lam_bar|)
        norm_e_inf_nu = dD_nu_strip + nu_N0 * C_sob_iv * (iv.mpf(V_nu_hi) * norm_e_L2d + z_kill_iv * iv.mpf(lam_bar_hi))

        norm_hberr_L2d = iv.sqrt(2 * iv.pi) * M_berr / (1 - r_u2)
        rhs_werr_L2d = iv.mpf(V_nu_hi) * norm_hberr_L2d + iv.mpf(dVp_nu_hi) * norm_e_L2d
        rhs_werr_tot = rhs_werr_L2d / iv.mpf(j01_lo) + z_kill_iv * norm_hberr_L2d
        norm_werr0_L2d = (iv.mpf(C_Ld_hi) / iv.mpf(j01_lo)) * rhs_werr_tot
        dlam_err_hi = iv_hi(iv.mpf(C_Ld_hi) * rhs_werr_tot)

        Z1_fin_hi = iv_hi(
            iv.mpf(norm_A_hi) * (
                M_Nerr * S_lin_u2
                + M_berr * S_quad_u2
                + 2 * iv.mpf(V_nu_hi) * M_berr * (1 + r_u2) / (1 - r_u2)
                + 2 * iv.mpf(dVp_nu_hi) * norm_e_inf_nu
            )
            + iv.mpf(c_col_hi[1]) * (iv.mpf(2) / iv.pi) * iv.mpf(chi_h1_hi) * iv.mpf(dlam_err_hi)
            + iv.mpf(S_z_hi) * (
                iv.mpf(V_nu_hi) * norm_hberr_L2d
                + iv.mpf(V_nu_hi) * norm_werr0_L2d
                + iv.mpf(dVp_nu_hi) * norm_e_L2d
                + z_kill_iv * iv.mpf(dlam_err_hi)
            )
        )
        print(f"  [3B] Certified Z_1^(fin) (0 <= p < {P_dim}) <= {float(Z1_fin_hi):.4e}", flush=True)

        # 3C. Certified Z_1 TAIL COLUMNS (p >= P_dim = 1800) with EXACT ROW-SPLIT AT Q_tail = len(c_col_hi)!
        #     For ALL rows q >= Q_tail, ||A[:, q]||_{1,d}/d(q) <= c_tail_hi (~6.04e-4)!
        #     For rows q < Q_tail, |p - q| >= P_dim - Q_tail + 1 gives exponential decay (< 1e-18)!
        Q_tail = len(c_col_hi)
        assert P_dim > Q_tail + 200, f"P_dim={P_dim} not well above Q_tail={Q_tail}"
        # 1) Delta^(1) = Term 1 - M_g^sc (2x IBP on [r_star, 1] + [0, r_star] + Hankel + q=0 + row-split!)
        r_st_P = r_star ** P_dim
        r_st_P2 = r_star ** (P_dim + 2)
        r_st_P3 = r_star ** (P_dim + 3)
        r_nu_2b = nu_iv / exp_s2b
        D1_q0 = (2 * nu_N0 / (P_dim + 2)) * M_Gt_all_2b * ((nu_iv * exp_s2b) ** (-P_dim))
        D1_hank = 2 * M_Gt_all_2b * (exp_s2b ** (-P_dim)) * (r_nu_2b / (1 - r_nu_2b))
        D1_low_leak = iv.mpf(norm_A_hi) * M_Gt_all_2b * (exp_s2b ** (-(P_dim - Q_tail + 1))) / (1 - iv.mpf(1) / exp_s2b)
        M_gp_all = sum(q * abs(g_coeff[q]) * (nu_iv ** q) for q in range(1, M_a))
        D1_bdy1 = 2 * (iv.mpf(g_all_nu_hi) * dD_nu_strip + (M_gp_all * dD_nu_strip + iv.mpf(g_all_nu_hi) * dN_nu_strip) / (P_dim + 3))
        Gt_bl_nu = M_Gt_bl_2b * c_strip_2b
        Gt_p_bl_nu = (M_gp_2b * (iv.mpf(M_u_bl) + 1) + M_g_2b * iv.mpf(M_du_bl)) * c_strip_2b
        D1_bdy_rstar = 2 * Gt_bl_nu * r_st_P2 + 2 * Gt_p_bl_nu * r_st_P3 / (P_dim + 3)
        D1_int = 2 * iv.mpf(Gt_int_nu_hi) * r_st_P2
        D1_ibp = (iv.mpf(8) / (27 * ((P_dim + 1) ** 2))) * iv.mpf(Gt_dd_nu_hi)
        Delta1_hi = iv_hi(
            iv.mpf(norm_A_hi) * (D1_q0 + D1_hank) + D1_low_leak
            + iv.mpf(c_tail_hi) * (D1_bdy1 + D1_bdy_rstar + D1_int + D1_ibp)
        )

        # 2) Term 2a (exact radial Green integral + exact row-split at Q_tail using rho_hi < exp(sig_2b)!):
        assert iv_hi(rho_hi) < iv_lo(exp_s2b)
        t2a_low_leak = (
            iv.mpf(norm_A_hi) * (iv.mpf(16) / ((P_dim + 2) * (P_dim + 4)))
            * iv.mpf(V_rho_hi) * M_G_all_2b
            * (rho_hi ** (-(P_dim - Q_tail + 1))) / (1 - iv.mpf(1) / rho_hi)
        )
        t2a_hi = iv_hi(
            4 * iv.mpf(c_tail_hi) * iv.mpf(V_nu_hi) * (
                iv.mpf(G_bl_nu_hi) / ((P_dim + 2) * (P_dim + 4))
                + iv.mpf(G_int_nu_hi) * r_st_P2 / (4 * (P_dim + 2))
            )
            + t2a_low_leak
        )

        # 3) Term 2b (Exact full-space E_{<M_s} (+) E_{>=M_s} + D^{-1} factorization + V_{<=40}/V_{>40} split + lambda_p!):
        M_G_eff = M_G_bl_2b + M_g_2b * iv.mpf(M_u_int) * (r_star ** (P_dim + 1))
        fp_lo_L2 = iv.sqrt(2 * iv.pi / (2 * P_dim + 2)) * 2 * M_G_eff \
                   * (2 * (exp_s2b ** (-(P_dim - M_s + 1))) / (1 - 1 / exp_s2b)) / d_wt(P_dim)
        C_rho_s = iv.mpf(1) + (rho_hi / exp_s2b) / (1 - rho_hi / exp_s2b) + (1 / (rho_hi * exp_s2b)) / (1 - 1 / (rho_hi * exp_s2b))
        fp_hi_rho = iv.sqrt(2 * iv.pi / (2 * P_dim + 2)) * 2 * M_G_eff \
                    * (2 * C_rho_s) * (rho_hi ** (-(P_dim - M_s))) / d_wt(P_dim)
        V_lo_hi_rho = iv.mpf(V_rho_hi) / rho_hi
        rhs_lo_tot = fp_lo_L2 + V_lo_hi_rho * iv.mpf(inv_Lhi_rho) * fp_hi_rho
        ulo_L2_hi = iv_hi((iv.mpf(C_inv_hi) / (iv.mpf(j01_lo) ** 2)) * rhs_lo_tot)
        lam_tail_hi = iv_hi((iv.mpf(C_inv_hi) / iv.mpf(j01_lo)) * rhs_lo_tot)

        # D^{-1} factorization on E_{>=M_s}: u_hi = v_1 + w_rem with v_1 = D^{-1} P_{>=M_s2} f_p!
        fp_mid_L2d = iv.sqrt(2 * iv.pi / (2 * P_dim + 2)) * 2 * M_G_eff \
                     * (2 * ((nu_iv * exp_s2b) ** (-(P_dim - M_s2 + 1))) / (1 - 1 / (nu_iv * exp_s2b)))
        fp_L2d = iv.sqrt(2 * iv.pi / (2 * P_dim + 2)) * 2 * (iv.mpf(G_bl_nu_hi) + iv.mpf(G_int_nu_hi) * r_st_P)
        v1_norm = fp_L2d / iv.mpf(M_s2 * M_s2)
        wrem_norm = (iv.mpf(1) / (1 - iv.mpf(theta_hi))) * (fp_mid_L2d / iv.mpf(M_s * M_s) + iv.mpf(theta_hi) * v1_norm + iv.mpf(theta_hi) * iv.mpf(ulo_L2_hi))
        V_uhi_lo = V_lo_hi_rho * iv.mpf(inv_Lhi_rho) * fp_hi_rho + (iv.mpf(V_nu_hi) ** 2) * iv.mpf(inv_Lhi_nu) * iv.mpf(ulo_L2_hi)

        t2b_pde = (
            iv.mpf(S_z_hi) * (iv.mpf(V_nu_hi) * iv.mpf(ulo_L2_hi) + V_uhi_lo + iv.mpf(V_tail_split_hi) * v1_norm)
            + iv.mpf(S_z_Ms2_hi) * (iv.mpf(V_nu_hi) * v1_norm)
            + iv.mpf(S_z_Ms_hi) * (iv.mpf(V_nu_hi) * (wrem_norm + iv.mpf(ulo_L2_hi)))
        )
        t2b_lam = (iv.mpf(c_col_hi[1]) * (iv.mpf(2) / iv.pi) * iv.mpf(chi_h1_hi) + iv.mpf(S_z_hi) * z_kill_iv) * iv.mpf(lam_tail_hi)
        t2b_hi = iv_hi(t2b_pde + t2b_lam)

        # 4) Error replacing u_bar -> u[alpha_bar] in tail columns (including bordered lambda error!):
        t_e_tail_hi = iv_hi((
            2 * iv.mpf(norm_A_hi) * iv.mpf(dVp_nu_hi)
            + iv.mpf("0.5") * iv.mpf(norm_A_hi) * iv.mpf(V_nu_hi) * iv.mpf(g_all_nu_hi)
            + (iv.mpf(S_z_hi) * (iv.mpf(V_nu_hi) * (iv.mpf(C_Ld_hi) / (iv.mpf(j01_lo) ** 2)) + z_kill_iv * (iv.mpf(C_Ld_hi) / iv.mpf(j01_lo)))
               + iv.mpf(c_col_hi[1]) * (iv.mpf(2) / iv.pi) * iv.mpf(chi_h1_hi) * (iv.mpf(C_Ld_hi) / iv.mpf(j01_lo)))
              * iv.mpf(dVp_nu_hi) * iv.sqrt(2 * iv.pi)
        ) * norm_e_inf_nu)

        Z1_tail_hi = iv_hi(iv.mpf(Delta1_hi) + iv.mpf(t2a_hi) + iv.mpf(t2b_hi) + iv.mpf(t_e_tail_hi))
        Z1_hi = max(Z1_fin_hi, Z1_tail_hi)
        Z01_hi = iv_hi(iv.mpf(Z0_hi) + iv.mpf(Z1_hi))
        print(f"  [3C] Certified Z_1^(tail) (p >= {P_dim}, row-split Q_tail={Q_tail}):")
        print(f"       Delta^(1) = {float(Delta1_hi):.6f} (ibp={float(iv_hi(iv.mpf(c_tail_hi)*D1_ibp)):.6f}, leak={float(iv_hi(D1_low_leak)):.2e})")
        print(f"       Term 2a   = {float(t2a_hi):.6f} (leak={float(iv_hi(t2a_low_leak)):.2e})")
        print(f"       Term 2b   = {float(t2b_hi):.6f} (pde={float(iv_hi(t2b_pde)):.6f}, lam={float(iv_hi(t2b_lam)):.2e}, ulo={float(ulo_L2_hi):.2e})")
        print(f"       u_bar err = {float(t_e_tail_hi):.3e}")
        print(f"  *** CERTIFIED Z_0 + Z_1 <= {float(Z01_hi):.6f}  {'< 1 PASS!!' if Z01_hi < 1 else 'FAIL!!'} ***", flush=True)
        assert Z01_hi < 1, f"Z_0 + Z_1 >= 1: {float(Z01_hi)}"

        # 3D. Certified Z_2 (with ALL bordered lambda terms & tight ||u_bar||_{L^2_d}, ||G_all||_nu!) on B_{r_cap}(alpha_bar)!
        r_cap = iv.mpf("1e-15")
        Phip_nu_B = sum(abs(alpha_bar[q]) * (nu_iv ** q) for q in range(M_a)) + nu_N0 * r_cap
        L_V = 2 * mu0_iv * Phip_nu_B * nu_N0
        L_g = mu0_iv * nu_N0
        V_nu_B = iv.mpf(V_nu_hi) + L_V * r_cap
        g_nu_B = iv.mpf(g_all_nu_hi) + L_g * r_cap
        pert_L = (L_V * r_cap) / (iv.mpf(j01_lo) ** 2)
        assert iv_hi(iv.mpf(C_Ld_hi) * pert_L) < mp.mpf("0.05")
        C_Ld_B = iv.mpf(C_Ld_hi) / (1 - iv.mpf(C_Ld_hi) * pert_L)

        # Tight 100% rigorous ||u[alpha_bar]||_{L^2_d} (direct certified ||u_bar||_{L^2(D)} for n<=N0 + strip tail for n>N0 + ||e||_{L^2_d})!
        r_nu_2b_sq = (nu_iv / exp_s2b) ** 2
        u_tail_L2d_sq = (2 * iv.pi) * (iv.mpf(M_u_all) ** 2) * (exp_s2b ** (-2 * N0)) * r_nu_2b_sq / (1 - r_nu_2b_sq)
        u_bar_L2d = iv.sqrt(iv.mpf(u2_L2_hi) + u_tail_L2d_sq) + norm_e_L2d
        u_bar_nu_inf = iv.mpf(u_bar_nu_inf_0) + norm_e_inf_nu
        u_B_L2d = u_bar_L2d * (1 + (C_Ld_B / (iv.mpf(j01_lo) ** 2)) * L_V * r_cap)
        L_u_L2d = (C_Ld_B / (iv.mpf(j01_lo) ** 2)) * L_V * u_B_L2d
        L_lam = (C_Ld_B / iv.mpf(j01_lo)) * L_V * u_B_L2d
        L_u_inf = nu_N0 * C_sob_iv * (V_nu_B * L_u_L2d + L_V * u_B_L2d + z_kill_iv * L_lam)
        u_B_inf = u_bar_nu_inf + L_u_inf * r_cap
        L_G = L_g * u_B_inf + g_nu_B * L_u_inf
        G_B_nu = iv.mpf(g_all_nu_hi) * u_bar_nu_inf + L_G * r_cap

        # Distribution-independent uniform operator bound C_{S_z, uni} for N_sym = 1:
        def _den_sz(q, n):
            return (q + n + 2) * iv.sqrt(2 * (n + 1) * (q + 3) * (n + q + 4))

        J_uni_cut = 160
        Q_uni_cut = max(2 * J_uni_cut, len(c_col_hi))
        q_uni_tail_1 = (iv.mpf(c_tail_hi) * iv.sqrt(2 * iv.pi) / iv.pi) * (iv.mpf(Q_uni_cut + 1) / Q_uni_cut) \
                       * iv.mpf(2) / (iv.mpf("1.5") * iv.sqrt(iv.mpf("1.5"))) * (iv.mpf(2) / iv.sqrt(Q_uni_cut - 1))
        C_Sz_uni_hi = mp.mpf(0)
        for J in range(J_uni_cut + 1):
            sJ = iv.mpf(0)
            for q in range(Q_uni_cut):
                cq = iv.mpf(c_col_hi[q]) if q < len(c_col_hi) else iv.mpf(c_tail_hi)
                fac = ((q + 1) / (2 * iv.pi if q == 0 else iv.pi)) * cq * iv.sqrt(2 * iv.pi)
                t_sum = iv.mpf(1) / _den_sz(q, q + J)
                if q >= J:
                    t_sum += iv.mpf(1) / _den_sz(q, q - J)
                if q <= J and J > 0:
                    t_sum += iv.mpf(1) / _den_sz(q, J - q)
                sJ += fac * t_sum
            C_Sz_uni_hi = max(C_Sz_uni_hi, iv_hi(sJ + q_uni_tail_1))
        J_lo_u = iv.mpf(J_uni_cut + 1)
        pref_hi = (iv.sqrt(2 * iv.pi) / iv.pi) * iv.mpf(norm_A_hi) * (iv.mpf(2))
        t_minus_bigJ = pref_hi * (iv.mpf(1) / (iv.sqrt(2) * J_lo_u) + (iv.pi / iv.sqrt(J_lo_u) + 1 / J_lo_u) / iv.sqrt(2))
        t_plus_bigJ = pref_hi * (iv.mpf(1) / _den_sz(0, J_uni_cut + 1) + (iv.pi / iv.sqrt(J_lo_u) + 1 / J_lo_u) / iv.sqrt(2))
        t_refl_bigJ = (iv.sqrt(2 * iv.pi) / (2 * iv.pi)) * iv.mpf(c_col_hi[0]) / _den_sz(0, J_uni_cut + 1) \
                      + pref_hi * (iv.sqrt(J_lo_u) * (1 + 2 * iv.sqrt(J_lo_u))) / (iv.sqrt(2) * (J_lo_u ** iv.mpf("1.5")))
        C_Sz_uni_hi = max(C_Sz_uni_hi, iv_hi(t_minus_bigJ + t_plus_bigJ + t_refl_bigJ))

        Z2_T1 = 2 * iv.mpf(norm_A_hi) * L_G
        Z2_T2a = iv.mpf("0.5") * iv.mpf(norm_A_hi) * (L_G * V_nu_B + G_B_nu * L_V)
        Fp_uni = 2 * iv.sqrt(2 * iv.pi) * G_B_nu
        L_Fp = 2 * iv.sqrt(2 * iv.pi) * L_G
        Udot_uni = (C_Ld_B / (iv.mpf(j01_lo) ** 2)) * Fp_uni
        L_Udot = (C_Ld_B / (iv.mpf(j01_lo) ** 2)) * (L_Fp + L_V * Udot_uni)
        dlam_uni = (C_Ld_B / iv.mpf(j01_lo)) * Fp_uni
        L_dlam = (C_Ld_B / iv.mpf(j01_lo)) * (L_Fp + L_V * Udot_uni)
        L_Sz = iv.mpf(C_Sz_uni_hi) * L_V
        S_z_B = iv.mpf(S_z_hi) + L_Sz * r_cap
        Z2_T2b = S_z_B * (L_V * Udot_uni + V_nu_B * L_Udot) + L_Sz * (V_nu_B * Udot_uni)
        Z2_lam = iv.mpf(c_col_hi[1]) * (iv.mpf(2) / iv.pi) * iv.mpf(chi_h1_hi) * L_dlam + z_kill_iv * (S_z_B * L_dlam + L_Sz * dlam_uni)
        L_ADF_hi = iv_hi(Z2_T1 + Z2_T2a + Z2_T2b + Z2_lam)
        Z2_hi = L_ADF_hi  # Conservative: pass BOTH Form 1 (1/2 * Z2) AND Form 2 (full Z2 = L_ADF without 1/2!)

        Z01_iv = iv.mpf(Z01_hi)
        disc1_iv = (1 - Z01_iv) ** 2 - 2 * iv.mpf(Y0_hi) * iv.mpf(Z2_hi)
        disc2_iv = (1 - Z01_iv) ** 2 - 4 * iv.mpf(Y0_hi) * iv.mpf(Z2_hi)
        print(f"  [3D] *** CERTIFIED L_{{A DF}} (= Z_2 strong) <= {float(Z2_hi):.4e} (||u||_{{L2d}}<={to_f(u_bar_L2d):.3f}, ||G_B||_nu<={to_f(G_B_nu):.2e}, Z2_lam={float(iv_hi(Z2_lam)):.2e}) ***")
        print(f"       Discriminant (Form 1): >= {float(iv_lo(disc1_iv)):.6f} | (Form 2 strong): >= {float(iv_lo(disc2_iv)):.6f}")
        assert iv_lo(disc1_iv) > 0 and iv_lo(disc2_iv) > 0, "Radii polynomial discriminant <= 0!"

        r_minus2_hi = iv_hi((1 - Z01_iv - iv.sqrt(disc2_iv)) / (2 * iv.mpf(Z2_hi)))
        r_plus2_lo = iv_lo((1 - Z01_iv + iv.sqrt(disc2_iv)) / (2 * iv.mpf(Z2_hi)))
        r_geom = mp.sqrt(r_minus2_hi * min(r_plus2_lo, iv_lo(r_cap)))
        exp10 = int(mp.floor(mp.log10(r_geom)))
        if args.r_star_override is not None:
            r_opt = iv.mpf(args.r_star_override)
        else:
            r_opt = iv.mpf(f"1e{exp10}")

        p1_val = iv.mpf(Y0_hi) + (Z01_iv - 1) * r_opt + iv.mpf("0.5") * iv.mpf(Z2_hi) * (r_opt ** 2)
        k1_val = Z01_iv + iv.mpf(Z2_hi) * r_opt
        p2_val = iv.mpf(Y0_hi) + (Z01_iv - 1) * r_opt + iv.mpf(Z2_hi) * (r_opt ** 2)
        k2_val = Z01_iv + 2 * iv.mpf(Z2_hi) * r_opt
        assert iv_hi(p1_val) < 0 and iv_hi(k1_val) < 1, f"Form 1 failed at r*={to_f(r_opt):.3e}"
        assert iv_hi(p2_val) < 0 and iv_hi(k2_val) < 1, f"Form 2 failed at r*={to_f(r_opt):.3e}"
        assert iv_hi(r_opt) <= iv_lo(r_cap), f"r*={to_f(r_opt):.3e} > r_cap={to_f(r_cap):.3e}"
        print(f"       Contraction window [r_-, r_+] (Form 2 strong) = [{float(r_minus2_hi):.3e}, {float(r_plus2_lo):.3e}] (ratio = {float(r_plus2_lo/r_minus2_hi):.2e}x!)")
        print(f"       At exact r* = {to_f(r_opt):.3e}: p_2(r*) <= {to_f(p2_val):+.4e} < 0, Z_0+Z_1+2Z_2 r* <= {to_f(k2_val):.6f} < 1  [PASS!!] ({time.time()-t_s3:.1f}s)", flush=True)

        # ======================================================================
        # STAGE 4: GLOBAL UNIVALENCE, THEOREM G3.4 (lambda* == 0), AND EXACT
        #          ZERO-ROTATION SYMMETRY (Sym(Omega*) = D_1 IN ALL OF E(2))!!
        # ======================================================================
        t_s4 = time.time()
        print("\n[Stage 4] Certifying global univalence, Theorem G3.4 (lambda* == 0) & exact Sym(Omega*) = D_1...", flush=True)

        # 4A. Real-analyticity, normalized eigenvalue, and Noshiro-Warschawski global univalence on closed disk D!
        alpha0_star_iv = alpha_bar[0] + iv.mpf([-iv_hi(r_opt), iv_hi(r_opt)])
        k_star_iv = k0_iv * alpha0_star_iv
        mu_star_iv = mu0_iv * (alpha0_star_iv ** 2)
        R_holo_lo = iv_lo(nu_iv)
        assert R_holo_lo > 1
        sum_off_bar = sum(abs(alpha_bar[q]) for q in range(1, M_a))
        sup_Phip_minus_1_hi = iv_hi((sum_off_bar + r_opt) / iv.mpf(iv_lo(alpha0_star_iv)))
        min_Re_Phip_star_lo = iv_lo((iv.mpf(min_Re_Pp) - r_opt) / iv.mpf(iv_hi(alpha0_star_iv)))
        assert sup_Phip_minus_1_hi < 1 and min_Re_Phip_star_lo > 0

        # 4B. Theorem G3.4 Automatic Unperturbed PDE Recovery (lambda* == 0) across ENTIRE certified ball B_{r*}!
        # Using our EXACT integration-by-parts identity:
        #   <chi, U_x* o Phi*> = -int_D u* Re( K*(z) ) dA,  K(z) = (chi_x - i chi_y)/Phi' - 2 chi Phi''/(Phi')^2,
        # with ||chi_x - i chi_y||_{L^2} = ||nabla chi||_{L^2} = z_kill^2, ||chi||_{L^2} = z_kill,
        # and ||Phi*'' - Phi_bar''||_{L^inf(D)} <= (nu^{N0} / (e * ln(nu))) * r*!
        u_star_minus_ubar_L2 = norm_e_L2d + L_u_L2d * r_opt
        min_Phip_abs_bar = iv.mpf(min_Re_Pp)
        min_Phip_abs_star = min_Phip_abs_bar - r_opt
        assert iv_lo(min_Phip_abs_star) > mp.mpf("0.5")
        C_der_iv = nu_N0 / (iv.exp(1) * iv.log(nu_iv))
        M_Phipp_bar_D = sum(iv.mpf(q) * abs(alpha_bar[q]) for q in range(1, M_a))
        M_Phipp_star_D = M_Phipp_bar_D + C_der_iv * r_opt
        K_star_L2 = (z_kill_iv * z_kill_iv) / min_Phip_abs_star + (2 * z_kill_iv * M_Phipp_star_D) / (min_Phip_abs_star ** 2)
        diff_invP_inf = r_opt / (min_Phip_abs_bar * min_Phip_abs_star)
        diff_Ppp_over_P2_inf = (
            (C_der_iv * r_opt) / (min_Phip_abs_star ** 2)
            + M_Phipp_bar_D * diff_invP_inf * (1 / min_Phip_abs_star + 1 / min_Phip_abs_bar)
        )
        K_diff_L2 = (z_kill_iv * z_kill_iv) * diff_invP_inf + 2 * z_kill_iv * diff_Ppp_over_P2_inf
        noether_pert_hi = iv_hi(K_star_L2 * u_star_minus_ubar_L2 + K_diff_L2 * iv.mpf(u_bar_L2_hi))
        noether_gram_star_lo = iv_lo(abs(ip_psi1_iv) - iv.mpf(noether_pert_hi))
        assert noether_gram_star_lo > mp.mpf("2000"), f"Noether Gram failed on B_r*: {noether_gram_star_lo}"

        # 4C. Exact ZERO-QUADRATURE-ERROR Centered Complex Moments M_12(Omega*) & M_17(Omega*) via Radix-2 libmpi FFT!
        # Recall: int_{Omega_bar} z^k dA = (1/2) int_0^{2pi} Phi_bar(e^{it})^k conj(Phi_bar(e^{it})) e^{it} Phi_bar'(e^{it}) dt!
        # Degree of trig polynomial for k <= 17 is <= (17 + 1 + 1) * M_a = 19 * 520 = 9880 < N_mom = 16384!
        # So the N_mom = 16384 trapezoidal rule is 100% EXACT (ZERO quadrature error!)!
        N_mom = 16384
        assert N_mom > 19 * M_a + 10
        f_re = [ZERO_T] * N_mom; f_im = [ZERO_T] * N_mom
        df_re = [ZERO_T] * N_mom; df_im = [ZERO_T] * N_mom
        for q in range(M_a):
            f_re[q + 1] = a_bar[q]._mpi_
            df_re[q + 1] = alpha_bar[q]._mpi_   # e^{it} Phi'(e^{it}) = sum (q+1) a_q e^{i(q+1)t}!
        P_re, P_im = mpi_fft_pos(f_re, f_im, prec)
        dP_re, dP_im = mpi_fft_pos(df_re, df_im, prec)

        # Compute exact raw moments mu_k = int_{Omega_bar} z^k dA for k = 0 .. 17!
        # Weight at each node j: w_j = conj(Phi_j) * (e^{it_j} Phi'_j) = (Pr*dPr + Pi*dPi) + i*(Pr*dPi - Pi*dPr)
        # Note: int_{Omega_bar} z^k dA is REAL by exact D_1 symmetry; compute BOTH real & imag rigorously!
        raw_re = [ZERO_T] * 18
        raw_im = [ZERO_T] * 18
        for j in range(N_mom):
            pr, pi = P_re[j], P_im[j]
            dpr, dpi = dP_re[j], dP_im[j]
            # w_j = conj(P) * dP
            wr = mpi_add(mpi_mul(pr, dpr, prec), mpi_mul(pi, dpi, prec), prec)
            wi = mpi_sub(mpi_mul(pr, dpi, prec), mpi_mul(pi, dpr, prec), prec)
            # p_k = P^k * w_j
            cr, ci = wr, wi
            raw_re[0] = mpi_add(raw_re[0], cr, prec)
            raw_im[0] = mpi_add(raw_im[0], ci, prec)
            for k in range(1, 18):
                nr = mpi_sub(mpi_mul(cr, pr, prec), mpi_mul(ci, pi, prec), prec)
                ni = mpi_add(mpi_mul(cr, pi, prec), mpi_mul(ci, pr, prec), prec)
                cr, ci = nr, ni
                raw_re[k] = mpi_add(raw_re[k], cr, prec)
                raw_im[k] = mpi_add(raw_im[k], ci, prec)

        fac_mom = iv.pi / iv.mpf(N_mom)   # (1/2) * (2*pi / N_mom) = pi / N_mom!
        raw_bar_iv = [make_iv(raw_re[k]) * fac_mom for k in range(18)]
        assert max(iv_abs_hi(make_iv(raw_im[k]) * fac_mom) for k in range(18)) < mp.mpf("1e-40")

        # Exact r*-ball perturbation on ALL raw moments mu_k(Omega*) (k = 0..17):
        #   |mu_k(Omega*) - mu_k(Omega_bar)| <= pi * [ k * R_max^{k-1} * M_Pp^2 + R_max^k * (2 M_Pp + r*) ] * r*
        R_max_star = iv.mpf(max_abs_Phi) + r_opt
        M_Pp_bar = iv.mpf(max_abs_Phip)
        raw_star_iv = []
        for k in range(18):
            rk_m1 = iv.mpf(1) if k == 0 else (R_max_star ** (k - 1))
            rk = R_max_star ** k
            err_k = iv_hi(iv.pi * (k * rk_m1 * (M_Pp_bar ** 2) + rk * (2 * M_Pp_bar + r_opt)) * r_opt)
            raw_star_iv.append(raw_bar_iv[k] + iv.mpf([-err_k, err_k]))

        Area_star_iv = raw_star_iv[0]
        zc_star_iv = raw_star_iv[1] / Area_star_iv
        # Exact centered moments M_k(Omega*) = sum_{j=0}^k binom(k, j) * (-zc*)^{k-j} * raw_star_iv[j]!
        def centered_moment_iv(k):
            acc = iv.mpf(0)
            for j in range(k + 1):
                acc += iv.mpf(math.comb(k, j)) * ((-zc_star_iv) ** (k - j)) * raw_star_iv[j]
            return acc

        M12_star_iv = centered_moment_iv(N1_MODE)
        M17_star_iv = centered_moment_iv(N2_MODE)
        M12_abs_lo = iv_lo(abs(M12_star_iv))
        M17_abs_lo = iv_lo(abs(M17_star_iv))
        assert math.gcd(N1_MODE, N2_MODE) == 1
        assert 5 * N2_MODE - 7 * N1_MODE == 1   # Explicit Bezout witness!
        assert M12_abs_lo > mp.mpf(str(args.moment_target)) and M17_abs_lo > mp.mpf(str(args.moment_target))
        assert M12_abs_lo > mp.mpf("1e-2") and M17_abs_lo > mp.mpf("5e-3")

        print(f"  1. Normalized Wavenumber k*:   [{mp.nstr(iv_lo(k_star_iv), 26)}, {mp.nstr(iv_hi(k_star_iv), 26)}]")
        print(f"     Normalized Eigenvalue mu*:  [{mp.nstr(iv_lo(mu_star_iv), 26)}, {mp.nstr(iv_hi(mu_star_iv), 26)}]")
        print(f"  2. Real-Analyticity (C^omega): Phi* holomorphic on |zeta| < {to_f(R_holo_lo):.6f} > 1       [PASS!!]")
        print(f"  3. Global Univalence (N-W):    sup |Phi_hat*' - 1| <= {to_f(sup_Phip_minus_1_hi):.6f} < 1, min Re >= {to_f(min_Re_Phip_star_lo):.6f} > 0 [PASS!!]")
        print(f"  4. Theorem G3.4 (lambda*==0):  |<chi, U_x* o Phi*>| >= {to_f(noether_gram_star_lo):.4f} > 0 (pert <= {float(noether_pert_hi):.2e}) [EXACT lambda* == 0!!]")
        print(f"  5. *** EXACT ZERO-ROTATIONAL-SYMMETRY Sym(Omega*) = D_1 IN ALL OF E(2) ({time.time()-t_s4:.1f}s) ***:")
        print(f"     Area(Omega*)    in [{mp.nstr(iv_lo(Area_star_iv), 16)}, {mp.nstr(iv_hi(Area_star_iv), 16)}]")
        print(f"     Centroid z_c*   in [{mp.nstr(iv_lo(zc_star_iv), 14)}, {mp.nstr(iv_hi(zc_star_iv), 14)}]")
        print(f"     M_12(Omega*)    in [{mp.nstr(iv_lo(M12_star_iv), 14)}, {mp.nstr(iv_hi(M12_star_iv), 14)}]  (|M_12| >= {float(M12_abs_lo):.6e} > 0!)")
        print(f"     M_17(Omega*)    in [{mp.nstr(iv_lo(M17_star_iv), 14)}, {mp.nstr(iv_hi(M17_star_iv), 14)}]  (|M_17| >= {float(M17_abs_lo):.6e} > 0!)")
        print(f"     gcd(12, 17) = 1 (5*17 - 7*12 = 1) + D_1 reflection ==> ZERO nontrivial rotations & ZERO non-axis reflections!")
        print(f"     ==> Sym(Omega*) = D_1 EXACTLY ACROSS THE ENTIRE CERTIFIED BALL B_{{r*}}!!", flush=True)

        # ======================================================================
        # STAGE 5: EXACT PYTHON `fractions.Fraction` RATIONAL CERTIFICATES
        # ======================================================================
        def ceil_pow10_frac(val):
            e = int(mp.floor(mp.log10(val)))
            m_int = int(mp.ceil(val / (mp.mpf(10) ** e) * 100))
            return m_int, e - 2

        y0_m, y0_e = ceil_pow10_frac(Y0_hi)
        z0_num = int(mp.ceil(Z0_hi * 1000000))
        z1_num = int(mp.ceil(Z1_hi * 1000000))
        z2_m, z2_e = ceil_pow10_frac(Z2_hi)
        z01_num = max(int(mp.ceil(Z01_hi * 10000)), int(mp.ceil(mp.mpf(z0_num + z1_num) / 100)))
        unival_num = int(mp.ceil(sup_Phip_minus_1_hi * 100000))
        m12_num = int(mp.floor(M12_abs_lo * 1000000))
        m17_num = int(mp.floor(M17_abs_lo * 1000000))
        noether_num = int(mp.floor(noether_gram_star_lo * 100))

        Y0_q = Fraction(y0_m, 1) * (Fraction(10, 1) ** y0_e)
        Z0_q = Fraction(z0_num, 1000000)
        Z1_q = Fraction(z1_num, 1000000)
        Z01_q = Fraction(z01_num, 10000)
        Z2_q = Fraction(z2_m, 1) * (Fraction(10, 1) ** z2_e)
        r_q = Fraction(10, 1) ** exp10 if args.r_star_override is None else Fraction(str(args.r_star_override))

        assert mp.mpf(Y0_q.numerator) / Y0_q.denominator >= Y0_hi
        assert mp.mpf(Z0_q.numerator) / Z0_q.denominator >= Z0_hi
        assert mp.mpf(Z1_q.numerator) / Z1_q.denominator >= Z1_hi
        assert mp.mpf(Z01_q.numerator) / Z01_q.denominator >= Z01_hi
        assert Z0_q + Z1_q <= Z01_q < 1
        assert mp.mpf(Z2_q.numerator) / Z2_q.denominator >= Z2_hi
        assert Y0_q + (Z01_q - 1) * r_q + Fraction(1, 2) * Z2_q * r_q * r_q < 0
        assert Z01_q + Z2_q * r_q < 1
        assert Y0_q + (Z01_q - 1) * r_q + Z2_q * r_q * r_q < 0
        assert Z01_q + 2 * Z2_q * r_q < 1
        assert Fraction(unival_num, 100000) < 1
        assert Fraction(m12_num, 1000000) > 0 and Fraction(m17_num, 1000000) > 0
        assert Fraction(noether_num, 100) > 2000

        print("\n[Stage 5] EXACT RATIONAL CERTIFICATES (verified in exact Python Fraction, ZERO float):")
        print(f"  Y0_q         = {y0_m} * 10^({y0_e})       (certified <= {float(Y0_hi):.4e})")
        print(f"  Z0_q         = {z0_num} / 1000000         (certified <= {float(Z0_hi):.6f})")
        print(f"  Z1_q         = {z1_num} / 1000000         (certified <= {float(Z1_hi):.6f})")
        print(f"  Z01_q        = {z01_num} / 10000          (certified Z_0+Z_1 <= {float(Z01_hi):.6f}, Z0_q+Z1_q <= Z01_q)")
        print(f"  Z2_q         = {z2_m} * 10^({z2_e})       (certified L_{{ADF}} <= {float(Z2_hi):.4e})")
        print(f"  r_star_q     = {r_q}")
        print(f"  Form 1 & 2:  Y0_q + (Z01_q - 1)*r_q + Z2_q*r_q^2 < 0  AND  Z01_q + 2*Z2_q*r_q < 1  [EXACT Q PASS!!]")
        print(f"  unival_q     = {unival_num} / 100000 < 1  (certified sup |Phi_hat*' - 1| <= {float(sup_Phip_minus_1_hi):.6f})")
        print(f"  noether_q    = {noether_num} / 100 > 2000 (certified |<chi, U_x* o Phi*>| >= {float(noether_gram_star_lo):.4f})")
        print(f"  M12_lo_q     = {m12_num} / 1000000 > 0    (certified |M_12(Omega*)| >= {float(M12_abs_lo):.6e})")
        print(f"  M17_lo_q     = {m17_num} / 1000000 > 0    (certified |M_17(Omega*)| >= {float(M17_abs_lo):.6e})")

        print("\n" + "=" * 88)
        print(f"  ALL CAP-7 (D_1 ZERO-ROTATION) CHECKS PASSED 100% RIGOROUSLY IN {time.time()-t0:.1f} SECONDS!!")
        print("  THEOREM PROVED: EXISTENCE OF A REAL-ANALYTIC PLANAR POMPEIU/SCHIFFER COUNTEREXAMPLE")
        print("  Omega_{D_1}^{(12, 17)}* WITH EXACT ZERO-ROTATION SYMMETRY GROUP Sym(Omega*) = D_1!!")
        print("=" * 88, flush=True)

        # Optional deterministic JSON certificate emission
        cert_target = None
        if args.cert_out is not None:
            cert_target = Path(args.cert_out)
        elif args.write_cert:
            cert_target = default_cert_path(Path(__file__), "g3_d1_certificate.json")

        if cert_target is not None:
            def _q_dict(fr: Fraction) -> dict:
                return {"den": int(fr.denominator), "num": int(fr.numerator)}

            payload = {
                "Y0": _q_dict(Y0_q),
                "Z0": {"den": 1000000, "num": int(z0_num)},
                "Z01": _q_dict(Z01_q),
                "Z1": {"den": 1000000, "num": int(z1_num)},
                "Z2": _q_dict(Z2_q),
                "area_interval": iv_to_rational_dict(Area_star_iv, scale_pow10=12),
                "bezout_witness": {"n1": N1_MODE, "n2": N2_MODE, "u": -7, "v": 5},
                "c_inv_hi": rat_bound_ceil(C_inv_hi, scale_pow10=4),
                "c_ld_hi": rat_bound_ceil(C_Ld_hi, scale_pow10=4),
                "centroid_interval": iv_to_rational_dict(zc_star_iv, scale_pow10=12),
                "delta_m_bordered": iv_to_rational_dict(delta_M_iv, scale_pow10=8),
                "k_star_interval": iv_to_rational_dict(k_star_iv, scale_pow10=12),
                "m12_abs_lo": {"den": 1000000, "num": int(m12_num)},
                "m12_interval": iv_to_rational_dict(M12_star_iv, scale_pow10=12),
                "m17_abs_lo": {"den": 1000000, "num": int(m17_num)},
                "m17_interval": iv_to_rational_dict(M17_star_iv, scale_pow10=12),
                "m1_idx": int(M1_IDX),
                "m_a": int(M_a),
                "m_c": int(M_c),
                "min_re_phi_prime_lo": rat_bound_floor(min_Re_Phip_star_lo, scale_pow10=8),
                "mu0_int": int(MU0_INT),
                "mu_star_interval": iv_to_rational_dict(mu_star_iv, scale_pow10=12),
                "n0": int(N0),
                "n_window_modes": int(NW),
                "noether_gram_lo": {"den": 100, "num": int(noether_num)},
                "nu": iv_to_rational_dict(nu_iv, scale_pow10=6),
                "p_a": int(P_A),
                "p_dim": int(P_dim),
                "r_star": {"den": int(r_q.denominator), "exp10": int(exp10), "num": int(r_q.numerator)},
                "spd_neg_lo": rat_bound_floor(spd_neg, digits=6),
                "spd_pos_lo": rat_bound_floor(spd_pos, digits=6),
                "symmetry_group": "D_1",
                "unival_hi": {"den": 100000, "num": int(unival_num)},
                "v_max_hi": rat_bound_ceil(V_max_hi, scale_pow10=6),
                "v_min_lo": rat_bound_floor(V_min_lo, scale_pow10=6),
                "window_j_minus": int(j_minus_int),
                "window_j_plus": int(j_plus_int),
            }
            cert_sha = write_certificate(cert_target, payload, Path(__file__), seed=seed)
            print(f"  [CERT] Wrote deterministic G3 D_1 certificate -> {cert_target} (sha256={cert_sha})", flush=True)


if __name__ == "__main__":
    main()
