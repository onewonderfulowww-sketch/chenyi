#!/usr/bin/env python3
r"""
================================================================================
FRONTIER G3 / G1: 100% RIGOROUS 48-DPS mpmath.iv UNCONSTRAINED LOCAL RIGIDITY
CERTIFIER FOR THE ZERO-ROTATION COUNTEREXAMPLE Omega_{D_1}^{(12, 17)}* in M_0(2)
================================================================================

Proves rigorously in pure 48-dps directed-rounding mpmath.iv / libmpi that the
Wave-10C certified zero-rotation planar Schiffer/Pompeiu counterexample
Omega_{D_1}^{(12, 17)}* (m = 14, N = (12, 17), mu_0 = 2003, r* = 10^{-22},
Sym(Omega*) = D_1) satisfies:

    dim E_{mu*}^{Dir, -}(Omega*) = 2   (spanned by d_y U* and L_0 U*),

which combined with Wave-10C's D_1-even certification (dim E_{mu*}^{Dir, +} = 1,
spanned by d_x U*, Weyl margin > 3.9e16x across B_{r*}) proves UNCONDITIONALLY
with ZERO symmetry assumptions:

    dim E_{mu*}^{Dir}(Omega_{D_1}^{(12, 17)}*) = 1 + 2 = 3 = dim Isom(R^2)
        ==>  delta_exc(Omega_{D_1}^{(12, 17)}*) = 0
        ==>  Omega_{D_1}^{(12, 17)}* in M_0(2)!!

KEY MATHEMATICAL DISCOVERY & TWO-STAGE PROOF ARCHITECTURE:
  Every coprime bimodal D_1 counterexample Omega_{D_1}^{(N_1, N_2)}* possesses a
  3rd ultra-soft D_1-odd Dirichlet mode — the relative-phase pseudo-Goldstone
  mode Psi = N_2 phi_1 - N_1 phi_2 — whose eigenvalue splitting arises only at
  high order (here order 12 + 17 = 29, giving lambda_{odd, 3} ~ +5.563365e-13 > 0,
  matching the exact 29th-order phase-locking splitting k*(-,+) - k*(+,+) ~ +1.068e-14).
  Because lambda_{odd, 3} ~ 5.56e-13 is far smaller than the Bessel-basis truncation
  tail (~3e-4 on window [30, 58]), a naive 2x2 border on [30, 58] cannot separate
  lambda_{odd, 3} from 0. We overcome this completely with a 100% rigorous two-stage
  pure 48-dps mpmath.iv proof across the ENTIRE Wave-10C ball B_{r*} (r* = 10^{-22}):

  [Stage A] Two-Sided Unbordered Block-Schur 3-Cluster Spectral Isolation on
            Window [30, 58] (NW = 296 D_1-odd Bessel modes, m in [1, 50],
            Sturm completeness, parallel 48-dps libmpi Gershgorin SPD):
              lambda_{n_L + 131}(L_-[alpha*]) < -tau_lo* < 0
              lambda_{n_L + 135}(L_-[alpha*]) > +tau_hi* > 0,
            with tau_lo* >= 0.0035, tau_hi* >= 0.0065 (Weyl margin > 10^{16}x!).
            Thus spec(L_-[alpha*]) cap [-tau_lo*, +tau_hi*] consists of EXACTLY
            THREE eigenvalues (counting multiplicity), of which TWO are identically
            0 (the linearly independent odd Killing fields d_y U*, L_0 U*).

  [Stage B] Certified Single-Vector Krylov-Bogoliubov Enclosure of lambda_{odd, 3}:
            Using an explicit frozen D_1-odd entire Helmholtz function
              v_3(x, y) = sum_{n=1}^{M_3} b_hat_n (2^{p_n} J_n(k_3 rho)) sin(n phi)
            with exact rational/decimal k_3 > sqrt(2003) (tau_3 = 1 - 2003/k_3^2
            ~ +5.563365e-13 > 0), pulled back to w_3 = v_3 o Phi* and corrected by
            its harmonic extension h_3 (u_3 = w_3 - h_3 in H_0^1(D)^{D_1-odd}),
            exact weak-formulation identity gives:
              (L_-[alpha*] - tau_3 I) tilde_u_3 = (-Delta_-)^{-1/2}(V[alpha*] h_3).
            Certifying global boundary trace eps_3 = sup_{dD} |v_3(Phi*)| <= ~1e-19
            (via 48-dps libmpi 2048-pt FFT + entire-function strip bound + exact
            global ||grad v_3||_inf * r*) and interior norm ||w_3||_{L^2(D)} >= c_0 > 0
            across ALL alpha* in B_{r*} yields:
              dist(tau_3, spec(L_-[alpha*])) <= rho_3 << tau_3!
            Hence L_-[alpha*] has an eigenvalue lambda_{odd, 3}(alpha*) in
              [tau_3 - rho_3, tau_3 + rho_3] subset (0, +tau_hi*)!
            Being strictly nonzero and strictly inside (-tau_lo*, +tau_hi*), it MUST
            be the unique 3rd eigenvalue in the cluster, locking dim ker L_-[alpha*] = 2!

  [Stage C] Exact Python `fractions.Fraction` rational certificate verification
            (zero floating-point arithmetic) + deterministic JSON certificate!
================================================================================
"""

from __future__ import annotations

import os
for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ.setdefault(_v, "1")

import argparse
import json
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
    mpi_abs, mpi_neg, from_int, from_man_exp, mpf_lt,
    mpf_add, mpf_sub, mpf_mul, mpf_div, round_floor, round_ceiling,
)

# Shared certificate utilities & Wave-10C D_1 helper primitives in cap_certifiers/
_REPO_CAP_DIR = Path(__file__).resolve().parent
if str(_REPO_CAP_DIR) not in sys.path:
    sys.path.insert(0, str(_REPO_CAP_DIR))

from cert_utils import (
    iv_to_rational_dict,
    print_env_header,
    rat_bound_ceil,
    rat_bound_floor,
    write_certificate,
)
from g3_d1_zero_rotation_cap_certifier import (
    IV_DPS,
    M1_IDX,
    MP_DPS,
    MU0_INT,
    N1_MODE,
    N2_MODE,
    _iv_besselj_pt_libmpi,
    _iv_besselj_scaled_pt,
    _iv_enclose_bessel_zero_signed,
    _worker_jhat_anchor,
    _worker_matmul_rect_libmpi,
    _worker_matmul_sym_libmpi,
    _worker_mw_rows_libmpi,
    _worker_stage2_bessel_m,
    _worker_stage2_wharms,
    compute_step0_candidate,
    iv_abs_hi,
    iv_cabs,
    iv_gauss_legendre,
    iv_hi,
    iv_lo,
    iv_mid,
    iv_sq,
    make_iv,
    mpi_fft_pos,
    pack_iv,
    parallel_verify_spd_gershgorin_libmpi,
    to_f,
    unpack_iv,
)

# ==============================================================================
# D_1-ODD ANGULAR COUPLING (EXACT!)
# ==============================================================================
def exact_ang_coupling_d1_odd(m1: int, m2: int, d: int):
    """Exact angular coupling (1/pi) int_0^{2pi} cos(d th) sin(m1 th) sin(m2 th) dth for m1, m2 >= 1."""
    assert m1 >= 1 and m2 >= 1 and d >= 0
    if d == 0:
        return iv.mpf(1) if m1 == m2 else iv.mpf(0)
    c = iv.mpf(0)
    if d == abs(m1 - m2):
        c += iv.mpf("0.5")
    if d == m1 + m2:
        c -= iv.mpf("0.5")
    return c


# ==============================================================================
# STEP 0B (NON-RIGOROUS): GENERATE FROZEN 3RD ODD HELMHOLTZ TRIAL FUNCTION v_3
# ==============================================================================
def _bessel_all_mp(x, N_max):
    N_top = max(N_max + 220, int(float(x)) + 220)
    jp1 = mp.mpf(0)
    jc = mp.mpf(1)
    vals = [None] * (N_max + 2)
    two_inv = mp.mpf(2) / x
    for n in range(N_top, 0, -1):
        jm1 = (n * two_inv) * jc - jp1
        if n - 1 <= N_max + 1:
            vals[n - 1] = jm1
        jp1, jc = jc, jm1
    sc0 = mp.besselj(0, x) / vals[0]
    return [val * sc0 for val in vals]


def _worker_step0_v3_bessel_mp(args):
    """Non-rigorous Step 0B parallel Miller Bessel evaluator for D_1-odd trial eigenfunction v_3."""
    j_list, k_str, rho_strs, phi_strs, M_odd, S_strs, b_strs, dps, need_J = args
    mp.mp.dps = dps
    k_mp = mp.mpf(k_str)
    S_mp = [mp.mpf(s) for s in S_strs]
    b_mp = [mp.mpf(s) for s in b_strs]
    N_top = max(M_odd + 220, int(float(k_mp) * 1.1) + 220)
    out = []
    for idx_loc, j in enumerate(j_list):
        rho = mp.mpf(rho_strs[idx_loc])
        phi = mp.mpf(phi_strs[idx_loc])
        kr = k_mp * rho
        jp1 = mp.mpf(0)
        jc = mp.mpf(1)
        vals = [None] * (M_odd + 2)
        two_inv = mp.mpf(2) / kr
        for n in range(N_top, 0, -1):
            jm1 = (n * two_inv) * jc - jp1
            if n - 1 <= M_odd + 1:
                vals[n - 1] = jm1
            jp1, jc = jc, jm1
        sc0 = mp.besselj(0, kr) / vals[0]
        s1 = mp.sin(phi)
        c1 = mp.cos(phi)
        sk_prev = mp.mpf(0)
        sk = s1
        sv = mp.mpf(0)
        dsv = mp.mpf(0)
        row_J = [0.0] * M_odd if need_J else None
        for n in range(1, M_odd + 1):
            if n > 1:
                sk_next = 2 * c1 * sk - sk_prev
                sk_prev, sk = sk, sk_next
            jn = (vals[n] * sc0) / S_mp[n - 1]
            jpn = (((vals[n - 1] - vals[n + 1]) / 2) * sc0) / S_mp[n - 1]
            sv += b_mp[n - 1] * jn * sk
            dsv += b_mp[n - 1] * (rho * jpn) * sk
            if need_J:
                row_J[n - 1] = float(jn * sk)
        out.append((j, mp.nstr(sv, dps), mp.nstr(dsv, dps), row_J))
    return out


def compute_step0_v3_candidate(ex, n_workers, a_str, M_3_final=680, dps=76):
    """Non-rigorous high-precision candidate generator for the 3rd D_1-odd Dirichlet mode (k_3, b_hat_3)."""
    import numpy as np
    from scipy.linalg import svd

    t_s = time.time()
    mp.mp.dps = dps
    M_a = len(a_str)
    a_mp = [mp.mpf(s) for s in a_str]
    k0_mp = mp.sqrt(mp.mpf(MU0_INT))
    # Initial guess for 3rd odd mode wavenumber (29th-order relative-phase mode, tau3 ~ +5.563e-13)
    k3_mp = k0_mp * (mp.mpf(1) + mp.mpf("2.781682e-13"))

    j_k0 = _bessel_all_mp(k0_mp, M_3_final + 2)
    S_mp = [max(abs(j_k0[n]), abs((j_k0[n - 1] - j_k0[n + 1]) / 2)) for n in range(1, M_3_final + 1)]
    S_strs = [mp.nstr(s, dps) for s in S_mp]

    def eval_bdy_polar(N_c):
        tc = [(mp.mpf(j) + mp.mpf("0.5")) * mp.pi / N_c for j in range(N_c)]
        rhoc, phic = [], []
        for j in range(N_c):
            tj = tc[j]
            c1 = mp.cos(tj)
            s1 = mp.sin(tj)
            ck, sk = c1, s1
            pr = mp.mpf(0)
            pi = mp.mpf(0)
            for q in range(M_a):
                pr += a_mp[q] * ck
                pi += a_mp[q] * sk
                ck, sk = ck * c1 - sk * s1, sk * c1 + ck * s1
            rhoc.append(mp.nstr(mp.sqrt(pr * pr + pi * pi), dps))
            phic.append(mp.nstr(mp.atan2(pi, pr), dps))
        return rhoc, phic

    # Stage 1: M1 = 220 float64 SVD to extract the 3rd mode direction inside the 3D near-nullspace
    M1 = 220
    N1 = M1 + 20
    rho1, phi1 = eval_bdy_polar(N1)
    ch1 = [list(range(N1))[w::n_workers] for w in range(n_workers)]
    tasks1 = [(ch, mp.nstr(k0_mp, dps), [rho1[j] for j in ch], [phi1[j] for j in ch], M1,
               S_strs[:M1], ["0"] * M1, dps, True) for ch in ch1 if ch]
    A1_f = np.zeros((N1, M1))
    for res_l in ex.map(_worker_step0_v3_bessel_mp, tasks1):
        for j, _, _, row_J in res_l:
            A1_f[j, :] = row_J
    _, _, Vt1 = svd(A1_f, full_matrices=False)
    v_target = np.zeros(M1)
    v_target[16] = 0.5976
    v_target[11] = -0.5561
    v_target[4] = 0.5192
    V3 = Vt1[-3:, :].T
    b_init_f = V3 @ (V3.T @ v_target)
    b_init_f /= b_init_f[16]  # Fix b_17 = 1!
    b_prev = [mp.mpf(f"{x:.16e}") for x in b_init_f]

    # Staged Newton refinement: M = 260 -> 460 -> M_3_final (680)
    stages = [(260, 7), (460, 7), (M_3_final, 8)]
    for M_cur, n_its in stages:
        N_c = M_cur + 30
        rhoc, phic = eval_bdy_polar(N_c)
        b_cur = [mp.mpf(0)] * M_cur
        for i in range(min(len(b_prev), M_cur)):
            b_cur[i] = b_prev[i]
        b_cur[16] = mp.mpf(1)
        chunks_c = [list(range(N_c))[w::n_workers] for w in range(n_workers)]
        J_pinv = None
        for it in range(n_its):
            need_J = (it == 0 or it == 3)
            b_strs = [mp.nstr(x, dps) for x in b_cur]
            tasks_c = [(ch, mp.nstr(k3_mp, dps), [rhoc[j] for j in ch], [phic[j] for j in ch],
                        M_cur, S_strs[:M_cur], b_strs, dps, need_J) for ch in chunks_c if ch]
            res_mp = [None] * N_c
            dres_mp = [None] * N_c
            if need_J:
                A_f = np.zeros((N_c, M_cur))
            for res_l in ex.map(_worker_step0_v3_bessel_mp, tasks_c):
                for j, svs, dsvs, row_J in res_l:
                    res_mp[j] = mp.mpf(svs)
                    dres_mp[j] = mp.mpf(dsvs)
                    if need_J:
                        A_f[j, :] = row_J
            max_r = max(abs(x) for x in res_mp)
            if it == n_its - 1 or max_r < mp.mpf("1e-34"):
                tau3_p = 1 - mp.mpf(MU0_INT) / (k3_mp * k3_mp)
                print(f"    [Step 0B v3 M_3={M_cur}, it={it}] max|v3|={mp.nstr(max_r, 4)}, tau3={mp.nstr(tau3_p, 14)} ({time.time()-t_s:.1f}s)", flush=True)
                if max_r < mp.mpf("1e-34") or it == n_its - 1:
                    break
            if need_J:
                Jmat = np.zeros((N_c, M_cur))
                Jmat[:, 0] = [float(x) for x in dres_mp]
                col = 1
                for n_i in range(M_cur):
                    if n_i == 16:
                        continue
                    Jmat[:, col] = A_f[:, n_i]
                    col += 1
                Uj, sj, Vtj = svd(Jmat, full_matrices=False)
                J_pinv = (Vtj.T / sj[None, :]) @ Uj.T
            r_sc = np.array([float(x / max_r) for x in res_mp])
            dx_sc = J_pinv @ (-r_sc)
            k3_mp += max_r * mp.mpf(f"{dx_sc[0]:.17e}")
            col = 1
            for n_i in range(M_cur):
                if n_i == 16:
                    continue
                b_cur[n_i] += max_r * mp.mpf(f"{dx_sc[col]:.17e}")
                col += 1
        b_prev = b_cur

    # Exact binary-shifted Bessel coefficients b_hat[n-1] = 2^{-p_n} * (b_prev[n-1] / S_mp[n-1]) for n = 1 .. M_3_final
    j_k3 = _bessel_all_mp(k3_mp, M_3_final + 2)
    p3_exp = []
    b_hat_str = []
    for n in range(1, M_3_final + 1):
        if n <= 50:
            ps = 0
        else:
            jn_abs = abs(j_k3[n])
            ps = max(0, int(mp.floor(-mp.log(jn_abs, 2)))) if jn_abs > 0 else 0
        p3_exp.append(ps)
        b_ex = b_prev[n - 1] / S_mp[n - 1]
        b_hat_mp = mp.ldexp(b_ex, -ps)
        b_hat_str.append(mp.nstr(b_hat_mp, 70))
    k3_str = mp.nstr(k3_mp, 64)
    return k3_str, b_hat_str, p3_exp


# ==============================================================================
# STAGE B RIGOROUS 48-DPS LIBMPI WORKERS (v_3 BOUNDARY EVAL & STRIP BOUND!)
# ==============================================================================
def _eval_jhat_tay_v0_mpi(c_t, Mj_hi_mpf, h_t, K_tay, fac0_mpf, prec):
    """48-dps directed-rounding libmpi Horner evaluation of 2^{p_n} J_n(x0 + h) with exact Taylor remainder."""
    val = c_t[K_tay]
    for m in range(K_tay - 1, -1, -1):
        val = mpi_add(mpi_mul(val, h_t, prec), c_t[m], prec)
    rem0 = mpf_mul(Mj_hi_mpf, fac0_mpf, prec, round_ceiling)
    r0_t = (mpf_sub(from_int(0), rem0, prec, round_floor), rem0)
    return mpi_add(val, r0_t, prec)


def _worker_v3_bdy_eval(args):
    """Parallel 48-dps libmpi evaluation of v_3(Phi_bar(e^{i t_j})) at half-circle boundary points."""
    pts, a_pack, b_hat_pack, j_tay_pack, Mj_hi_strs, R_x_strs, x0_pack, k3_pack, K_tay, iv_dps = args
    mp.mp.dps = iv_dps + 10
    iv.dps = iv_dps
    prec = iv.prec
    M_a = len(a_pack)
    M_3 = len(b_hat_pack)
    a_ts = [unpack_iv(p)._mpi_ for p in a_pack]
    x0_t = x0_pack
    k3_t = k3_pack
    Mj_hi_mpfs = [iv.mpf(s)._mpi_[1] for s in Mj_hi_strs]
    R_x_ivs = [iv.mpf(s) for s in R_x_strs]
    ZERO_T = (from_int(0), from_int(0))
    ONE_T = (from_int(1), from_int(1))

    out = []
    for j, t_pack in pts:
        t_iv = unpack_iv(t_pack)
        t_t = t_iv._mpi_
        c1_t = mpi_cos(t_t, prec)
        s1_t = mpi_sin(t_t, prec)
        # Block-16 reset zero-wrapping evaluation of Phi_tilde(e^{it}) = sum_{q=0}^{M_a-1} a_q e^{i q t}
        Pt_r = a_ts[0]
        Pt_i = ZERO_T
        ck_v, sk_v = ONE_T, ZERO_T
        for q in range(1, M_a):
            if q % 16 == 0:
                qt = mpi_mul((from_int(q), from_int(q)), t_t, prec)
                ck_v = mpi_cos(qt, prec)
                sk_v = mpi_sin(qt, prec)
            else:
                ck_n = mpi_sub(mpi_mul(ck_v, c1_t, prec), mpi_mul(sk_v, s1_t, prec), prec)
                sk_n = mpi_add(mpi_mul(sk_v, c1_t, prec), mpi_mul(ck_v, s1_t, prec), prec)
                ck_v, sk_v = ck_n, sk_n
            Pt_r = mpi_add(Pt_r, mpi_mul(a_ts[q], ck_v, prec), prec)
            Pt_i = mpi_add(Pt_i, mpi_mul(a_ts[q], sk_v, prec), prec)
        Pt = iv.mpc(make_iv(Pt_r), make_iv(Pt_i))
        assert iv_lo(Pt.real) > mp.mpf("0.5"), f"Re(Phi_tilde) <= 0.5: {Pt.real}"
        phi_iv = t_iv + iv.atan2(Pt.imag, Pt.real)
        phi_t = phi_iv._mpi_
        c1_p = mpi_cos(phi_t, prec)
        s1_p = mpi_sin(phi_t, prec)
        abs2_pt = mpi_add(iv_sq(Pt.real)._mpi_, iv_sq(Pt.imag)._mpi_, prec)
        rho_t = mpi_sqrt(abs2_pt, prec)
        x_arg = mpi_mul(k3_t, rho_t, prec)
        h_t = mpi_sub(x_arg, x0_t, prec)
        h_abs_iv = iv.mpf(mp.mp.make_mpf(mpi_abs(h_t)[1]))

        fac_cache = {}
        v_acc = ZERO_T
        ck = ONE_T
        sk = ZERO_T
        for idx_n in range(M_3):
            n = idx_n + 1
            rx_k = R_x_strs[idx_n]
            f0 = fac_cache.get(rx_k)
            if f0 is None:
                rx_iv = R_x_ivs[idx_n]
                rat_iv = h_abs_iv / rx_iv
                assert iv_hi(rat_iv) < mp.mpf("0.30"), f"Taylor step too big: {to_f(rat_iv)}"
                f0 = ((rat_iv ** (K_tay + 1)) / (1 - rat_iv))._mpi_[1]
                fac_cache[rx_k] = f0
            jn = _eval_jhat_tay_v0_mpi(j_tay_pack[idx_n], Mj_hi_mpfs[idx_n], h_t, K_tay, f0, prec)
            if n % 16 == 0:
                ang_n = mpi_mul((from_int(n), from_int(n)), phi_t, prec)
                ck = mpi_cos(ang_n, prec)
                sk = mpi_sin(ang_n, prec)
            else:
                ck_n = mpi_sub(mpi_mul(ck, c1_p, prec), mpi_mul(sk, s1_p, prec), prec)
                sk_n = mpi_add(mpi_mul(sk, c1_p, prec), mpi_mul(ck, s1_p, prec), prec)
                ck, sk = ck_n, sk_n
            v_acc = mpi_add(v_acc, mpi_mul(b_hat_pack[idx_n], mpi_mul(sk, jn, prec), prec), prec)
        out.append((j, v_acc))
    return out


def _worker_v3_strip_boxes(args):
    """Parallel 48-dps certified complex-strip bound sup_{|Im t| <= y} |v_3(Phi_bar(e^{it}))|."""
    boxes, y_str, a_pack, b_ex_log_hi, b_ex_abs_hi, k3_pack, N_low, iv_dps = args
    mp.mp.dps = iv_dps + 12
    iv.dps = iv_dps
    M_a = len(a_pack)
    M_3 = len(b_ex_abs_hi)
    a_bar = [unpack_iv(p) for p in a_pack]
    k3_iv = unpack_iv(k3_pack)
    k32 = k3_iv * k3_iv
    y_iv = iv.mpf(y_str)
    exp_my = iv.exp(-y_iv)
    exp_py = iv.exp(y_iv)
    b_abs = [iv.mpf(s) for s in b_ex_abs_hi]
    b_log_ivs = [iv.mpf(b_ex_log_hi[i]) if iv_hi(b_abs[i]) > 0 else None for i in range(M_3)]

    log_k3h = iv.log(k3_iv / 2)
    log_fact = [iv.mpf(0)] * (M_3 + 2)
    for n in range(1, M_3 + 2):
        log_fact[n] = log_fact[n - 1] + iv.log(iv.mpf(n))
    base_fac = [iv.mpf(0)] * M_3
    for i in range(M_3):
        n = i + 1
        if b_log_ivs[i] is not None:
            base_fac[i] = iv.exp(b_log_ivs[i] + n * log_k3h - log_fact[n])

    M_a_head = min(100, M_a)

    def eval_Pt(rad_iv, ang_iv):
        Pt = iv.mpc(a_bar[0])
        for q in range(1, M_a_head):
            Pt += (a_bar[q] * (rad_iv ** q)) * iv.exp(iv.mpc(0, q * ang_iv))
        if M_a_head < M_a:
            rh = iv.mpf(iv_hi(rad_iv))
            t0 = iv_hi(sum(abs(a_bar[q]) * (rh ** q) for q in range(M_a_head, M_a)))
            Pt += iv.mpc(iv.mpf([-t0, t0]), iv.mpf([-t0, t0]))
        return Pt

    mv_max = mp.mpf(0)
    for x_lo_s, x_hi_s in boxes:
        x_iv = iv.mpf([iv_lo(x_lo_s), iv_hi(x_hi_s)])
        Pt_p = eval_Pt(exp_my, x_iv)
        Pt_m = eval_Pt(exp_py, -x_iv)
        abs_Pt_p = iv_cabs(Pt_p)
        abs_Pt_m = iv_cabs(Pt_m)
        Pt_p_lo = iv_lo(abs_Pt_p)
        Pt_m_lo = iv_lo(abs_Pt_m)
        assert Pt_p_lo > mp.mpf("0.5") and Pt_m_lo > mp.mpf("0.5")

        d2_t = Pt_p * Pt_m
        A = d2_t.real
        B = d2_t.imag
        assert iv_lo(A) > mp.mpf("0.3")
        abs_d2_t = iv.sqrt(iv_sq(A) + iv_sq(B))
        u_t = iv.sqrt((abs_d2_t + A) / 2)
        v_t = B / (2 * u_t)
        sw = iv.mpc(u_t, v_t)
        re_k_sw = iv.mpf(iv_hi(abs(k3_iv * sw.real)))
        im_k_sw = iv.mpf(iv_hi(abs(k3_iv * sw.imag)))
        ch_low = (iv.exp(im_k_sw) + iv.exp(-im_k_sw)) / 2

        rat_p = exp_my * iv.sqrt(iv.mpf(iv_hi(abs_Pt_p)) / iv.mpf(Pt_m_lo))
        rat_m = exp_py * iv.sqrt(iv.mpf(iv_hi(abs_Pt_m)) / iv.mpf(Pt_p_lo))
        wp_hi = iv.mpf(iv_hi(exp_my * abs_Pt_p))
        wm_hi = iv.mpf(iv_hi(exp_py * abs_Pt_m))
        wpwm_hi = wp_hi * wm_hi
        re_pos = (iv_hi(re_k_sw) > mp.mpf("1e-30"))

        sv = iv.mpf(0)
        wp_pow = wp_hi
        wm_pow = wm_hi
        rp_pow = rat_p
        rm_pow = rat_m
        for i in range(M_3):
            n = i + 1
            if b_log_ivs[i] is not None:
                ang_f = iv.mpf("0.5") * (rp_pow + rm_pow)
                ang_sum = iv.mpf("0.5") * (wp_pow + wm_pow)
                b1_hi = None
                if iv_lo(iv.mpf(n) - re_k_sw) <= mp.mpf("1e-9"):
                    b1_hi = iv_hi(b_abs[i] * ch_low * ang_f)
                elif re_pos:
                    rat_b = iv.mpf(n) / re_k_sw
                    al_b = iv.log(rat_b + iv.sqrt(rat_b * rat_b - 1))
                    ea_b = iv.exp(al_b)
                    ema_b = iv.exp(-al_b)
                    sh_b = (ea_b - ema_b) / 2
                    ch_al = (ea_b + ema_b) / 2
                    arg_b = iv.sqrt((re_k_sw * sh_b) ** 2 + (im_k_sw * ch_al) ** 2)
                    b1_hi = iv_hi(iv.exp(b_log_ivs[i] - n * al_b + arg_b) * ang_f)
                if n > N_low or b1_hi is None:
                    b2_hi = iv_hi(base_fac[i] * ang_sum * iv.exp(k32 * wpwm_hi / (4 * (n + 1))))
                    sv += iv.mpf(min(b1_hi, b2_hi)) if b1_hi is not None else iv.mpf(b2_hi)
                else:
                    sv += iv.mpf(b1_hi)
            wp_pow = wp_pow * wp_hi
            wm_pow = wm_pow * wm_hi
            rp_pow = rp_pow * rat_p
            rm_pow = rm_pow * rat_m
        mv_max = max(mv_max, iv_hi(sv))
    return mp.nstr(mv_max, 20)


# ==============================================================================
# CLI ARGUMENT PARSING
# ==============================================================================
def _parse_args():
    parser = argparse.ArgumentParser(
        description="100% rigorous 48-dps mpmath.iv D_1-odd sector rigidity certifier proving Omega_{D_1}^{(12,17)}* in M_0(2)."
    )
    parser.add_argument("--cert-out", type=str, default=None, help="Path to write JSON rigidity certificate.")
    parser.add_argument("--r-star-override", type=str, default="1e-22", help="Certified Wave-10C ball radius r* (default 1e-22).")
    parser.add_argument("--tau-lo-override", type=str, default=None, help="Optional override for Stage-A lower cluster gap tau_lo (negative testing).")
    parser.add_argument("--tau-hi-override", type=str, default=None, help="Optional override for Stage-A upper cluster gap tau_hi (negative testing).")
    return parser.parse_args()


# ==============================================================================
# MAIN RIGOROUS RIGIDITY CERTIFICATION PIPELINE
# ==============================================================================
def main():
    import numpy as np
    from scipy.linalg import eigh
    from scipy.special import jn_zeros

    args = _parse_args()
    seed = 0
    np.random.seed(seed)
    t0 = time.time()
    n_workers = min(4, os.cpu_count() or 4)

    print("=" * 90)
    print("  UNCONSTRAINED LOCAL RIGIDITY CAP (PURE 48-DPS mpmath.iv / libmpi)")
    print(f"  Omega_{{D_1}}^{{(12, 17)}}* in M_0(2)  (m = {M1_IDX}, N = ({N1_MODE}, {N2_MODE}), mu_0 = {MU0_INT}, workers = {n_workers})")
    print("  Stage A: D_1-Odd Two-Sided Block-Schur 3-Cluster Isolation [30, 58] (NW = 296)")
    print("  Stage B: Certified Krylov-Bogoliubov Enclosure of 29th-Order Pseudo-Goldstone Mode")
    print("  Stage C: Exact Rational Synthesis ==> dim E_{mu*}^{Dir} = 1 + 2 = 3 ==> M_0(2)!!")
    print("=" * 90, flush=True)
    print_env_header("g3_d1_odd_sector_rigidity_certifier.py", seed=seed)

    M_b_step0 = 860
    M_a = 480
    M_3 = 680

    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        # ======================================================================
        # STEP 0A: Reproduce Exact Frozen Wave-10C Candidate (Non-Rigorous!)
        # ======================================================================
        print(f"\n[Step 0A] Reproducing exact Wave-10C candidate (M_b={M_b_step0}, M_a={M_a}) [non-rigorous]...", flush=True)
        a_str, _, _, _ = compute_step0_candidate(ex, n_workers, M_b_final=M_b_step0, M_a_final=M_a)

        # ======================================================================
        # STEP 0B: Generate Frozen 3rd D_1-Odd Trial Eigenfunction v_3 (Non-Rigorous!)
        # ======================================================================
        print(f"\n[Step 0B] Generating 76-dps D_1-odd 3rd-mode Helmholtz trial function v_3 (M_3={M_3}) [non-rigorous]...", flush=True)
        k3_str, b_hat_str, p3_exp = compute_step0_v3_candidate(ex, n_workers, a_str, M_3_final=M_3, dps=76)

        # ======================================================================
        # ALL SUBSEQUENT STAGES ARE 100% RIGOROUS 48-DPS DIRECTED-ROUNDING mpmath.iv / libmpi!
        # ======================================================================
        mp.mp.dps = MP_DPS
        iv.dps = IV_DPS
        prec = iv.prec

        mu0_iv = iv.mpf(MU0_INT)
        k0_iv = iv.sqrt(mu0_iv)
        a_bar = [iv.mpf(s) for s in a_str]
        alpha_bar = [iv.mpf(q + 1) * a_bar[q] for q in range(M_a)]
        k3_iv = iv.mpf(k3_str)
        mu3_iv = k3_iv * k3_iv
        b_hat_bar = [iv.mpf(s) for s in b_hat_str]
        r_star_iv = iv.mpf(args.r_star_override)

        # Cross-check exact Wave-10C parameters (read-only verification of g3_d1_certificate.json if available)
        w10_cert_path = _REPO_CAP_DIR.parent / "certificates" / "g3_d1_certificate.json"
        delta_m_even_q = Fraction(332809, 100000000)  # Exact Wave-10C certified lower bound
        if w10_cert_path.exists():
            w10 = json.loads(w10_cert_path.read_text(encoding="utf-8"))["certificate"]
            delta_m_even_q = Fraction(w10["delta_m_bordered"]["lo_num"], w10["delta_m_bordered"]["lo_den"])
            w10_k_lo = Fraction(w10["k_star_interval"]["lo_num"], w10["k_star_interval"]["lo_den"])
            w10_k_hi = Fraction(w10["k_star_interval"]["hi_num"], w10["k_star_interval"]["hi_den"])
            k_check_iv = k0_iv * (alpha_bar[0] + iv.mpf([-iv_hi(r_star_iv), iv_hi(r_star_iv)]))
            assert iv_lo(k_check_iv) >= mp.mpf(w10_k_lo.numerator) / w10_k_lo.denominator - mp.mpf("1e-12")
            assert iv_hi(k_check_iv) <= mp.mpf(w10_k_hi.numerator) / w10_k_hi.denominator + mp.mpf("1e-12")
            print(f"  [Check] Verified exact alignment with Wave-10C g3_d1_certificate.json (k* in [{float(w10_k_lo):.12f}, {float(w10_k_hi):.12f}], delta_M_even >= {float(delta_m_even_q):.8f}).", flush=True)

        # Certify global V_min, V_max, max|Phi_bar|, max|Phi_bar'| on closed disk D (512 subintervals on [0, pi])
        t_v = time.time()
        V_max_hi = mp.mpf(0)
        V_min_lo = mp.mpf("1e20")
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
            max_abs_Phi = max(max_abs_Phi, iv_hi(iv_cabs(P)))
            absPp2 = iv_sq(Pp.real) + iv_sq(Pp.imag)
            max_abs_Phip = max(max_abs_Phip, iv_hi(iv.sqrt(absPp2)))
            Vb = mu0_iv * absPp2
            V_max_hi = max(V_max_hi, iv_hi(Vb))
            V_min_lo = min(V_min_lo, iv_lo(Vb))
        V0_iv = mu0_iv * alpha_bar[0] * alpha_bar[0]

        # Certify j_{0,1} and j_{1,1} in 48-dps mpmath.iv!
        j01_iv, _, _ = _iv_enclose_bessel_zero_signed(0, float(jn_zeros(0, 1)[0]), IV_DPS)
        j11_iv, _, _ = _iv_enclose_bessel_zero_signed(1, float(jn_zeros(1, 1)[0]), IV_DPS)
        j01_lo = iv_lo(j01_iv)
        j11_lo = iv_lo(j11_iv)
        assert j01_lo > mp.mpf("2.40482555") and j11_lo > mp.mpf("3.83170597")

        # Certified uniform potential perturbation across ENTIRE Wave-10C ball B_{r*}:
        #   ||Phi*' - Phi_bar'||_{L^inf(D)} <= ||alpha* - alpha_bar||_{1, d} <= r* (since d(q) >= 1!)
        #   ||V[alpha*] - V[alpha_bar]||_{L^inf(D)} <= mu_0 * r* * (2 * max|Phi_bar'| + r*)!
        dV_ball_hi = iv_hi(mu0_iv * r_star_iv * (2 * iv.mpf(max_abs_Phip) + r_star_iv))
        V_max_star_hi = iv_hi(iv.mpf(V_max_hi) + iv.mpf(dV_ball_hi))
        weyl_odd_shift_hi = iv_hi(iv.mpf(dV_ball_hi) / (iv.mpf(j11_lo) ** 2))
        weyl_even_shift_hi = iv_hi(iv.mpf(dV_ball_hi) / (iv.mpf(j01_lo) ** 2))
        print(f"  [Setup] Global bounds ({time.time()-t_v:.1f}s): V_bar in [{float(V_min_lo):.4f}, {float(V_max_hi):.4f}], max|Phi| <= {float(max_abs_Phi):.6f}")
        print(f"          Ball B_{{r*}} (r*={to_f(r_star_iv):.1e}): ||V* - V_bar||_inf <= {float(dV_ball_hi):.4e}, odd Weyl shift <= {float(weyl_odd_shift_hi):.4e}", flush=True)

        # ======================================================================
        # STAGE A: 48-DPS TWO-SIDED UNBORDERED BLOCK-SCHUR 3-CLUSTER SPECTRAL
        #          ISOLATION IN D_1-ODD SECTOR (Window [30, 58], NW = 296)!
        # ======================================================================
        t_sa = time.time()
        print("\n[Stage A] Certifying D_1-odd 3-cluster spectral isolation via two-sided block-Schur (Window [30, 58], 48-dps libmpi)...", flush=True)

        j_minus_int = 30
        j_plus_int = 58
        j_minus = iv.mpf(j_minus_int)
        j_plus = iv.mpf(j_plus_int)
        assert iv_lo(iv.mpf(V_min_lo) - j_minus * j_minus) > 0
        assert iv_lo(j_plus * j_plus - iv.mpf(V_max_hi)) > 0

        # Composite Gauss-Legendre on [0, 1]: 12 subintervals x 16 nodes = 192 radial nodes (rho_gl = 3.0)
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
        r_nodes_iv = []
        r_wts_iv = []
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

        M_spec = 160
        D_MAX_SPEC = 115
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

        # D_1-odd sector: angular orders m = 1 .. j_plus - 1 ONLY (NO m = 0 since sin(0) == 0!)
        # For m >= j_plus = 58, j_{m,1} > m >= 58 automatically!
        bes_tasks = []
        for m_ord in range(1, j_plus_int):
            zs_f = [float(z) for z in jn_zeros(m_ord, max(4, int((j_plus_int - m_ord) / 3.0) + 6))]
            idx_w = [i for i, zf in enumerate(zs_f) if j_minus_int <= zf <= j_plus_int]
            if not idx_w:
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
        for m_ord, rows, inv_nt, mzt in bessel_res:
            if not rows:
                continue
            m_list.append(m_ord)
            max_inv_norm = max(max_inv_norm, iv_hi(unpack_iv(inv_nt)))
            max_z = max(max_z, iv_hi(unpack_iv(mzt)))
            for n_idx, zp, npk, pr in rows:
                basis.append((m_ord, n_idx, unpack_iv(zp), pr))
        NW = len(basis)
        Nm = len(m_list)
        assert NW == 296, f"Expected NW=296 D_1-odd modes in [30, 58], got {NW}"
        assert max(m_list) * 2 < D_MAX_SPEC

        exp_zq = iv.exp(iv.mpf(max_z) * y_max_gl)
        gl_err_MW = iv_hi(iv.mpf(4) * w_max_gl * ((iv.mpf(max_inv_norm) * exp_zq) ** 2) * M_W_disk / denom_gl)
        gl_err_MW2 = iv_hi(iv.mpf(4) * w_max_gl * ((iv.mpf(max_inv_norm) * exp_zq) ** 2) * (M_W_disk ** 2) / denom_gl)
        tot_err_MW = iv_hi(iv.mpf(gl_err_MW) + iv.mpf(err_W_trunc))
        tot_err_MW2 = iv_hi(iv.mpf(gl_err_MW2) + iv.mpf(err_W2_trunc))
        print(f"  [A1] Certified ALL {NW} D_1-odd window Bessel modes + Sturm completeness in {time.time()-t_sa:.1f}s (m in [1, {max(m_list)}])")
        print(f"       tot_err_MW <= {float(tot_err_MW):.2e}, tot_err_MW2 <= {float(tot_err_MW2):.2e}", flush=True)

        # Assemble M_W, M_W2, and M_W^2 in parallel 48-dps libmpi using EXACT D_1-odd angular coupling!
        t_mat = time.time()
        m2i = {m_ord: i for i, m_ord in enumerate(m_list)}
        basis_idx = [m2i[b[0]] for b in basis]
        psi_all = [b[3] for b in basis]
        mth1_t = [[[None] * NR for _ in range(Nm)] for _ in range(Nm)]
        mth2_t = [[[None] * NR for _ in range(Nm)] for _ in range(Nm)]
        for i1 in range(Nm):
            for i2 in range(i1, Nm):
                nz = [(d, exact_ang_coupling_d1_odd(m_list[i1], m_list[i2], d)) for d in range(D_MAX_SPEC)]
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
        print(f"  [A2] Built certified {NW}x{NW} interval D_1-odd B_WW and R_W in {time.time()-t_mat:.1f}s.", flush=True)

        # Float64 preconditioner to choose clean exact decimal gaps tau_lo, tau_hi & eigenvector matrices Q_neg, Q_pos!
        B_mid = np.array([[float(make_iv(B_t[I][J]).mid) for J in range(NW)] for I in range(NW)])
        R_mid = np.array([[float(make_iv(RW_t[I][J]).mid) for J in range(NW)] for I in range(NW)])
        B_mid = 0.5 * (B_mid + B_mid.T)
        R_mid = 0.5 * (R_mid + R_mid.T)

        k_W = 131
        n_cluster = 3
        k_pos_dim = NW - (k_W + n_cluster)  # 296 - 134 = 162

        # Choose clean exact decimal gaps with huge SPD margins (tau_lo = 0.0036, tau_hi = 0.0066)!
        tau_lo_str = args.tau_lo_override if args.tau_lo_override is not None else "0.0036"
        tau_hi_str = args.tau_hi_override if args.tau_hi_override is not None else "0.0066"
        tau_lo_iv = iv.mpf(tau_lo_str)
        tau_hi_iv = iv.mpf(tau_hi_str)
        c_lo_iv = iv.mpf(1) / (iv.mpf(V_min_lo) - (1 + tau_lo_iv) * (j_minus ** 2))
        c_hi_iv = iv.mpf(1) / ((1 - tau_hi_iv) * (j_plus ** 2) - iv.mpf(V_max_hi))
        assert iv_lo(c_lo_iv) > 0 and iv_lo(c_hi_iv) > 0

        # Build exact NW x NW interval matrices:
        #   Neg_mat = B_WW - (1 + tau_lo) I_W - c_lo R_W  (certify >= k_W positive eigenvalues => lambda_{n_L + k_W} < -tau_lo)
        #   Pos_mat = (1 - tau_hi) I_W - B_WW - c_hi R_W  (certify >= NW - k_W - 3 positive eigenvalues => lambda_{n_L + k_W + 4} > +tau_hi)
        opd_t = (1 + tau_lo_iv)._mpi_
        omd_t = (1 - tau_hi_iv)._mpi_
        clo_t = c_lo_iv._mpi_
        chi_t = c_hi_iv._mpi_
        Neg_t = [[None] * NW for _ in range(NW)]
        Pos_t = [[None] * NW for _ in range(NW)]
        for I in range(NW):
            for J in range(NW):
                v_neg = mpi_sub(B_t[I][J], mpi_mul(clo_t, RW_t[I][J], prec), prec)
                if I == J:
                    v_neg = mpi_sub(v_neg, opd_t, prec)
                Neg_t[I][J] = v_neg
                v_pos = mpi_neg(mpi_add(B_t[I][J], mpi_mul(chi_t, RW_t[I][J], prec), prec))
                if I == J:
                    v_pos = mpi_add(omd_t, v_pos, prec)
                Pos_t[I][J] = v_pos

        Neg_mid = np.array([[float(make_iv(Neg_t[I][J]).mid) for J in range(NW)] for I in range(NW)])
        Pos_mid = np.array([[float(make_iv(Pos_t[I][J]).mid) for J in range(NW)] for I in range(NW)])
        ev_n, Q_n = eigh(0.5 * (Neg_mid + Neg_mid.T))
        Q_neg_f = Q_n[:, np.argsort(ev_n)[::-1][:k_W]]
        ev_p, Q_p = eigh(0.5 * (Pos_mid + Pos_mid.T))
        Q_pos_f = Q_p[:, np.argsort(ev_p)[::-1][:k_pos_dim]]

        t_spd = time.time()
        spd_neg = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, Neg_t, Q_neg_f, prec)
        spd_pos = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, Pos_t, Q_pos_f, prec)
        spd_I_neg = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, None, Q_neg_f, prec)
        spd_I_pos = parallel_verify_spd_gershgorin_libmpi(ex, n_workers, None, Q_pos_f, prec)
        assert spd_neg > 0 and spd_pos > 0, f"Stage A SPD failed: spd_neg={spd_neg}, spd_pos={spd_pos}"
        assert spd_I_neg > mp.mpf("0.5") and spd_I_pos > mp.mpf("0.5")

        tau_lo_star_lo = iv_lo(tau_lo_iv - iv.mpf(weyl_odd_shift_hi))
        tau_hi_star_lo = iv_lo(tau_hi_iv - iv.mpf(weyl_odd_shift_hi))
        assert tau_lo_star_lo > mp.mpf("0.0035") and tau_hi_star_lo > mp.mpf("0.0065")
        delta_V_cluster_lo = iv_lo((iv.mpf(j11_lo) ** 2) * min(tau_lo_iv, tau_hi_iv))
        print(f"  [A3] *** STAGE A (3-CLUSTER ISOLATION) 100% CERTIFIED ({time.time()-t_spd:.1f}s)!! ***")
        print(f"       NW = {NW}, k_W = {k_W}, k_pos = {k_pos_dim} (cluster size = {NW - k_W - k_pos_dim} EXACTLY!)")
        print(f"       spd_neg = {float(spd_neg):.3e} > 0, spd_pos = {float(spd_pos):.3e} > 0")
        print(f"       Across ALL B_{{r*}}: lambda_{{n_L+{k_W}}} < -{float(tau_lo_star_lo):.6f}, lambda_{{n_L+{k_W+4}}} > +{float(tau_hi_star_lo):.6f}")
        print(f"       Weyl cluster margin: delta_V_cluster >= {float(delta_V_cluster_lo):.6f} vs ||V*-V_bar||_inf <= {float(dV_ball_hi):.3e} ({float(delta_V_cluster_lo/dV_ball_hi):.2e}x!!)", flush=True)

        # ======================================================================
        # STAGE B: 48-DPS CERTIFIED SINGLE-VECTOR KRYLOV-BOGOLIUBOV ENCLOSURE
        #          OF THE 3RD D_1-ODD EIGENVALUE lambda_{odd, 3}(alpha*) > 0!!
        # ======================================================================
        t_sb = time.time()
        print("\n[Stage B] Certifying 3rd D_1-odd eigenvalue lambda_{odd, 3}(alpha*) > 0 via Krylov-Bogoliubov (48-dps libmpi)...", flush=True)

        tau3_iv = iv.mpf(1) - mu0_iv / mu3_iv
        assert iv_lo(tau3_iv) > mp.mpf("5e-13") and iv_hi(tau3_iv) < mp.mpf("6e-13"), f"Unexpected tau3: {tau3_iv}"
        print(f"  [B0] Exact trial shift tau_3 = 1 - {MU0_INT}/k_3^2 in [{mp.nstr(iv_lo(tau3_iv), 16)}, {mp.nstr(iv_hi(tau3_iv), 16)}]", flush=True)

        # B1. Exact 3-line global bound on ||grad v_3||_{L^inf(B_{R_max*})} across the real disk |x| <= R_max*!
        R_max_star = iv.mpf(max_abs_Phi) + r_star_iv
        x_max_grad = k3_iv * R_max_star
        LN2_IV = iv.log(2)
        b_ex_log_hi = []
        b_ex_abs_hi = []
        for i in range(M_3):
            ba = abs(b_hat_bar[i])
            if iv_hi(ba) > 0:
                lb = iv.log(ba) + p3_exp[i] * LN2_IV
                b_ex_log_hi.append(mp.nstr(iv_hi(lb), 24))
                b_ex_abs_hi.append(mp.nstr(iv_hi(iv.exp(lb)), 24))
            else:
                b_ex_log_hi.append("-1e9")
                b_ex_abs_hi.append("0")

        # |grad v_3(x)| <= (k_3/2) * sum_{n=1}^{M_3} |b_n^{ex}| * (|J_{n-1}(k_3 rho)| + |J_{n+1}(k_3 rho)|)
        # For ALL real rho in [0, R_max*]: |J_m(k_3 rho)| <= 1 if m <= x_max_grad, else exp(-m*al + x_max_grad*sinh(al))!
        def log_bessel_real_disk_bound(m_ord):
            if m_ord == 0 or iv_lo(iv.mpf(m_ord) - x_max_grad) <= mp.mpf("1e-9"):
                return iv.mpf(0)
            rat = iv.mpf(m_ord) / x_max_grad
            al = iv.log(rat + iv.sqrt(rat * rat - 1))
            sh = (iv.exp(al) - iv.exp(-al)) / 2
            return -m_ord * al + x_max_grad * sh

        grad_v3_acc = iv.mpf(0)
        for i in range(M_3):
            n = i + 1
            if iv_hi(iv.mpf(b_ex_abs_hi[i])) > 0:
                lb = iv.mpf(b_ex_log_hi[i])
                t_m1 = iv.exp(lb + log_bessel_real_disk_bound(n - 1))
                t_p1 = iv.exp(lb + log_bessel_real_disk_bound(n + 1))
                grad_v3_acc += (k3_iv / 2) * (t_m1 + t_p1)
        M_grad_v3_hi = iv_hi(grad_v3_acc)
        bdy_ball_pert_hi = iv_hi(iv.mpf(M_grad_v3_hi) * r_star_iv)
        print(f"  [B1] Certified global ||grad v_3||_{{L^inf(B_{{R*}})}} <= {float(M_grad_v3_hi):.4e}  ==>  B_{{r*}} trace pert <= {float(bdy_ball_pert_hi):.4e}", flush=True)

        # B2. Certified complex-strip bound M_{v3} = sup_{|Im t| <= sig_3} |v_3(Phi_bar(e^{it}))| (sig_3 = 0.068)
        t_st = time.time()
        sig_3 = iv.mpf("0.068")
        a_pack = [pack_iv(x) for x in a_bar]
        k3_pack = pack_iv(k3_iv)
        strip_boxes = [
            (mp.nstr(iv_lo(iv.mpf([j, j + 1]) * iv.pi / 128), 52),
             mp.nstr(iv_hi(iv.mpf([j, j + 1]) * iv.pi / 128), 52))
            for j in range(128)
        ]
        ch_sb = [strip_boxes[w::n_workers] for w in range(n_workers)]
        tasks_sb = [(ch, "0.068", a_pack, b_ex_log_hi, b_ex_abs_hi, k3_pack, 45, IV_DPS) for ch in ch_sb if ch]
        M_v3_strip = mp.mpf(0)
        for ms in ex.map(_worker_v3_strip_boxes, tasks_sb):
            M_v3_strip = max(M_v3_strip, mp.mpf(ms))
        print(f"  [B2] Certified complex-strip bound (sig_3=0.068, {time.time()-t_st:.1f}s): M_{{v3}} <= {float(M_v3_strip):.4e}", flush=True)

        # B3. Precompute degree-52 adaptive-R_x Bessel ODE Taylor tables around x0 = k_3 & evaluate at N_pt = 2048 pts!
        t_tay = time.time()
        iv.dps = 110
        mp.mp.dps = 120
        x0_pt_str = mp.nstr((iv_lo(iv.mpf(k3_str)) + iv_hi(iv.mpf(k3_str))) / 2, 62)
        iv.dps = IV_DPS
        mp.mp.dps = MP_DPS
        x0_iv = iv.mpf(x0_pt_str)
        x0_f = float(iv_mid(x0_iv))
        K_tay_v3 = 52
        R_x_strs = [f"{min(12.0, max(3.2, (K_tay_v3 + 1) * x0_f / max(1.0, n - K_tay_v3 - 1))):.2f}" for n in range(1, M_3 + 1)]
        chunks_m3 = [list(range(M_3))[w::n_workers] for w in range(n_workers)]
        tasks_jt3 = [([i + 1 for i in ch], [p3_exp[i] for i in ch], [R_x_strs[i] for i in ch], x0_pt_str, K_tay_v3) for ch in chunks_m3 if ch]
        j_tay_v3 = [None] * M_3
        Mj_v3_strs = [None] * M_3
        for res_list in ex.map(_worker_jhat_anchor, tasks_jt3):
            for n, c_pk, mj_pk in res_list:
                j_tay_v3[n - 1] = c_pk
                Mj_v3_strs[n - 1] = mp.nstr(iv_hi(unpack_iv(mj_pk)), 24)
        print(f"  [B3] Precomputed {M_3} degree-{K_tay_v3} Bessel ODE Taylor tables around x0={to_f(x0_iv):.6f} in {time.time()-t_tay:.1f}s.", flush=True)

        t_ev = time.time()
        N_v3_pt = 2048
        K_v3_f = N_v3_pt // 2 - 1  # 1023
        b_hat_pack = [pack_iv(x) for x in b_hat_bar]
        x0_pack = pack_iv(x0_iv)
        # Odd function: f(0) = f(pi) = 0 identically; evaluate j = 1 .. N_v3_pt//2 - 1!
        pts_v3 = [(j, pack_iv((2 * iv.pi * j) / N_v3_pt)) for j in range(1, N_v3_pt // 2)]
        ch_pt = [pts_v3[w::n_workers] for w in range(n_workers)]
        tasks_ev3 = [(ch, a_pack, b_hat_pack, j_tay_v3, Mj_v3_strs, R_x_strs, x0_pack, k3_pack, K_tay_v3, IV_DPS) for ch in ch_pt if ch]
        ZERO_T = (from_int(0), from_int(0))
        f_re = [ZERO_T] * N_v3_pt
        f_im = [ZERO_T] * N_v3_pt
        max_grid_v3 = mp.mpf(0)
        for res_list in ex.map(_worker_v3_bdy_eval, tasks_ev3):
            for j, vt in res_list:
                f_re[j] = vt
                f_re[N_v3_pt - j] = mpi_neg(vt)
                max_grid_v3 = max(max_grid_v3, iv_abs_hi(make_iv(vt)))

        # Exact Radix-2 libmpi FFT for all sine coefficients s_k (1 <= k <= K_v3_f = 1023)!
        _, X_im = mpi_fft_pos(f_re, f_im, prec)
        two_over_N = iv.mpf(2) / iv.mpf(N_v3_pt)
        exp_Nv_s = iv.exp(N_v3_pt * sig_3) - 1
        eps3_bar_iv = iv.mpf(0)
        for k in range(1, K_v3_f + 1):
            sk_trap = abs(make_iv(X_im[k]) * two_over_N)
            ek = iv.exp(k * sig_3)
            alias_k = 2 * iv.mpf(M_v3_strip) * ((ek + iv.mpf(1) / ek) / exp_Nv_s)
            eps3_bar_iv += sk_trap + alias_k
        tail_v3 = 2 * iv.mpf(M_v3_strip) * iv.exp(-(K_v3_f + 1) * sig_3) / (1 - iv.exp(-sig_3))
        eps3_bar_hi = iv_hi(eps3_bar_iv + tail_v3)
        eps3_star_hi = iv_hi(iv.mpf(eps3_bar_hi) + iv.mpf(bdy_ball_pert_hi))
        print(f"  [B4] Certified {N_v3_pt}-pt FFT boundary trace ({time.time()-t_ev:.1f}s):")
        print(f"       max|v_3| on grid <= {float(max_grid_v3):.3e}, global sup |v_3(Phi_bar)| <= {float(eps3_bar_hi):.3e} (tail={to_f(tail_v3):.2e})")
        print(f"       GLOBAL sup_{{dD}} |v_3(Phi*)| across ALL B_{{r*}}: eps_3* <= {float(eps3_star_hi):.4e}!!", flush=True)

        # B5. Certified strictly positive lower bound on ||w_3||_{L^2(D)} = ||v_3 o Phi*||_{L^2(D)} across ALL B_{r*}!
        # Use exact Mean-Value-Theorem point-centered disjoint boxes inside [0.40, 0.85] x [0.05, pi - 0.05]:
        #   For any (r, t) in [rm - dr, rm + dr] x [tm - dt, tm + dt]:
        #     |Phi_bar(r e^{it}) - Phi_bar(rm e^{i tm})| <= M_Phip * sqrt(dr^2 + (rm + dr)^2 * dt^2),
        #     |v_3(Phi*(r e^{it})) - v_3(Phi_bar(rm e^{i tm}))| <= M_grad_v3 * (M_Phip * rad_zeta + r*)!
        # Evaluate v_3(Phi_bar(rm e^{i tm})) at the EXACT midpoint (rm, tm) with ZERO interval blowup!
        t_nrm = time.time()
        M_box = 110
        r_box_cap = iv.mpf("0.85")
        R_box_iv = r_box_cap * sum(abs(a_bar[q]) * (r_box_cap ** q) for q in range(M_a))
        x_box_cap = k3_iv * R_box_iv
        box_tail_iv = iv.mpf(0)
        for i in range(M_box, M_3):
            n = i + 1
            if iv_hi(iv.mpf(b_ex_abs_hi[i])) > 0:
                rat = iv.mpf(n) / x_box_cap
                assert iv_lo(rat) > mp.mpf("1.5"), f"M_box={M_box} not well above x_box_cap={to_f(x_box_cap)}"
                al = iv.log(rat + iv.sqrt(rat * rat - 1))
                sh = (iv.exp(al) - iv.exp(-al)) / 2
                box_tail_iv += iv.exp(iv.mpf(b_ex_log_hi[i]) - n * al + x_box_cap * sh)
        box_tail_hi = iv_hi(box_tail_iv)
        assert box_tail_hi < mp.mpf("1e-6"), f"Box tail too large: {box_tail_hi}"

        # Non-rigorous selection of 64 disjoint peak centers on a 16 x 32 grid on [0.46, 0.82] x [0.10, 3.04]
        from scipy.special import jv as sp_jv
        a_f = np.array([float(iv_mid(x)) for x in a_bar[:60]])
        b_ex_f = np.array([float(iv_mid(b_hat_bar[i]) * (mp.mpf(2) ** p3_exp[i])) for i in range(60)])
        k3_f = float(iv_mid(k3_iv))
        r_edges = np.linspace(0.46, 0.82, 17)  # cell dr = 0.0225
        t_edges = np.linspace(0.10, 3.04, 33)  # cell dt = 0.091875
        scored_cells = []
        for ir in range(16):
            rm = 0.5 * (r_edges[ir] + r_edges[ir + 1])
            for it in range(32):
                tm = 0.5 * (t_edges[it] + t_edges[it + 1])
                z_v = sum(a_f[q] * (rm ** (q + 1)) * np.exp(1j * (q + 1) * tm) for q in range(60))
                rho_v = abs(z_v)
                phi_v = math.atan2(z_v.imag, z_v.real)
                val_f = sum(b_ex_f[n - 1] * float(sp_jv(n, k3_f * rho_v)) * math.sin(n * phi_v) for n in range(1, 61))
                scored_cells.append((abs(val_f), ir, it))
        scored_cells.sort(reverse=True)
        peak_est = scored_cells[0][0]
        # Pick box half-widths so M_grad_v3 * M_Phip * sqrt(2) * h <= 0.35 * peak_est (and <= 0.005 so strictly disjoint!)
        h_box_f = min(0.004, 0.30 * peak_est / (float(M_grad_v3_hi) * float(max_abs_Phip) * 1.5))
        h_box_s = f"{h_box_f:.7f}"
        h_box_iv = iv.mpf(h_box_s)
        assert iv_hi(h_box_iv) < mp.mpf("0.01")

        w3_L2_sq_lo = iv.mpf(0)
        b_ex_box = [b_hat_bar[i] * (iv.mpf(2) ** p3_exp[i]) for i in range(M_box)]
        M_a_box = 100
        a_box_tail_hi = iv_hi(sum(abs(a_bar[q]) * (r_box_cap ** q) for q in range(M_a_box, M_a)))
        a_box_tail = iv.mpc(iv.mpf([-a_box_tail_hi, a_box_tail_hi]), iv.mpf([-a_box_tail_hi, a_box_tail_hi]))
        n_pos_boxes = 0
        used_boxes = []
        for _, ir, it in scored_cells[:64]:
            rm = 0.5 * (r_edges[ir] + r_edges[ir + 1])
            tm = 0.5 * (t_edges[it] + t_edges[it + 1])
            rm_iv = iv.mpf(f"{rm:.8f}")
            tm_iv = iv.mpf(f"{tm:.8f}")
            ra_iv, rb_iv = rm_iv - h_box_iv, rm_iv + h_box_iv
            ta_iv, tb_iv = tm_iv - h_box_iv, tm_iv + h_box_iv
            assert iv_lo(ra_iv) > 0 and iv_hi(rb_iv) <= iv_lo(r_box_cap)
            assert iv_lo(ta_iv) > 0 and iv_hi(tb_iv) < iv_lo(iv.pi)
            for pra, prb, pta, ptb in used_boxes:
                disjoint = (iv_hi(rb_iv) < iv_lo(pra) or iv_hi(prb) < iv_lo(ra_iv)
                            or iv_hi(tb_iv) < iv_lo(pta) or iv_hi(ptb) < iv_lo(ta_iv))
                assert disjoint, "Polar integration boxes overlap!"
            used_boxes.append((ra_iv, rb_iv, ta_iv, tb_iv))

            # Zero-wrapping point evaluation of Phi_bar(rm e^{i tm}) = rm e^{i tm} Phi_tilde(rm e^{i tm})!
            Pt_iv = a_box_tail
            for q in range(M_a_box):
                Pt_iv += a_bar[q] * (rm_iv ** q) * iv.exp(iv.mpc(0, q * tm_iv))
            assert iv_lo(Pt_iv.real) > mp.mpf("0.5")
            rho_iv = rm_iv * iv_cabs(Pt_iv)
            phi_iv = tm_iv + iv.atan2(Pt_iv.imag, Pt_iv.real)
            x_iv = k3_iv * rho_iv
            # Evaluate J_n at exact midpoint x_mid (rad == 0!) and absorb |x - x_mid| via M_grad_v3!
            x_mid_mp = iv_mid(x_iv)
            x_rad_hi = iv_hi(abs(x_iv - iv.mpf(x_mid_mp)))
            x_pt_iv = iv.mpf(x_mid_mp)
            v_iv = iv.mpf([-box_tail_hi, box_tail_hi])
            for i in range(M_box):
                n = i + 1
                jn_iv = _iv_besselj_pt_libmpi(n, x_pt_iv, IV_DPS)
                v_iv += b_ex_box[i] * jn_iv * iv.sin(n * phi_iv)
            # MVT variation across ENTIRE box [ra, rb] x [ta, tb] + B_{r*} + x_rad!
            # Since |r e^{it} - rm e^{i tm}|^2 = (r - rm)^2 + 4 r rm sin^2((t-tm)/2) <= h^2 + (rb * h)^2:
            rad_zeta = iv.sqrt(h_box_iv * h_box_iv + (rb_iv * h_box_iv) ** 2)
            box_var_hi = iv_hi(iv.mpf(M_grad_v3_hi) * (iv.mpf(max_abs_Phip) * rad_zeta + r_star_iv + iv.mpf(x_rad_hi) / k3_iv))
            c_lo = iv_lo(abs(v_iv) - iv.mpf(box_var_hi))
            if c_lo > 0:
                n_pos_boxes += 1
                area_box = (rb_iv * rb_iv - ra_iv * ra_iv) / 2 * (tb_iv - ta_iv)
                # Factor 2 for D_1-odd symmetry (both upper and lower half-disk!)
                w3_L2_sq_lo += 2 * (iv.mpf(c_lo) ** 2) * area_box
        w3_L2_lo = iv_lo(iv.sqrt(w3_L2_sq_lo))
        assert n_pos_boxes >= 32 and w3_L2_lo > mp.mpf("1e-4"), f"||w_3||_L2 lower bound too small: {w3_L2_lo} (pos={n_pos_boxes}, h={h_box_s}, peak={peak_est:.3e})"

        # Final Krylov-Bogoliubov spectral distance bound across ENTIRE Wave-10C ball B_{r*}!!
        denom_kb = (iv.mpf(j11_lo) ** 2) * (iv.mpf(w3_L2_lo) - iv.sqrt(iv.pi) * iv.mpf(eps3_star_hi))
        assert iv_lo(denom_kb) > 0
        rho3_hi = iv_hi((iv.mpf(V_max_star_hi) * iv.sqrt(iv.pi) * iv.mpf(eps3_star_hi)) / denom_kb)
        lam3_lo = iv_lo(tau3_iv - iv.mpf(rho3_hi))
        lam3_hi = iv_hi(tau3_iv + iv.mpf(rho3_hi))
        assert lam3_lo > 0, f"Krylov-Bogoliubov enclosure touches zero! tau3={tau3_iv}, rho3={rho3_hi}"
        assert lam3_hi < tau_hi_star_lo, f"Krylov-Bogoliubov enclosure exceeds cluster upper wall!"
        kb_margin = iv_lo(tau3_iv / iv.mpf(rho3_hi))
        print(f"  [B5] Certified ||w_3||_{{L^2(D)}} >= {float(w3_L2_lo):.6f} ({n_pos_boxes}/64 boxes, h={h_box_s}, {time.time()-t_nrm:.1f}s)")
        print(f"  *** STAGE B (KRYLOV-BOGOLIUBOV) 100% CERTIFIED ({time.time()-t_sb:.1f}s)!! ***")
        print(f"       Spectral residual radius:  rho_3 <= {float(rho3_hi):.4e}  (margin tau_3/rho_3 >= {float(kb_margin):.1f}x!!)")
        print(f"       CERTIFIED 3RD ODD EIGENVALUE ACROSS ALL B_{{r*}}:")
        print(f"         lambda_{{odd, 3}}(alpha*) in [{mp.nstr(lam3_lo, 14)}, {mp.nstr(lam3_hi, 14)}] subset (0, +{float(tau_hi_star_lo):.4f})!!", flush=True)

        # ======================================================================
        # STAGE C: EXACT PYTHON `fractions.Fraction` RATIONAL SYNTHESIS
        #          PROVES dim E_{mu*}^{Dir}(Omega_{D_1}^{(12, 17)}*) = 3!
        # ======================================================================
        # Even-sector Weyl check (combining Wave-10C delta_M_even >= 332809/10^8 with our dV_ball_hi):
        delta_V_even_lo = iv_lo((iv.mpf(j01_lo) ** 2) * iv.mpf(delta_m_even_q.numerator) / iv.mpf(delta_m_even_q.denominator))
        assert delta_V_even_lo > dV_ball_hi

        # Convert EVERY inequality to exact Fractions (outward rounded) and verify in exact Q!
        def _ceil_q(val, scale_pow10=None, digits=8):
            d = rat_bound_ceil(val, scale_pow10=scale_pow10, digits=digits)
            q = Fraction(d["num"], d["den"])
            assert mp.mpf(q.numerator) / q.denominator >= val
            return q, d

        def _floor_q(val, scale_pow10=None, digits=8):
            d = rat_bound_floor(val, scale_pow10=scale_pow10, digits=digits)
            q = Fraction(d["num"], d["den"])
            assert mp.mpf(q.numerator) / q.denominator <= val
            return q, d

        dV_ball_q, dV_ball_d = _ceil_q(dV_ball_hi, digits=6)
        j01_sq_q, j01_sq_d = _floor_q(iv_lo(j01_iv * j01_iv), scale_pow10=8)
        j11_sq_q, j11_sq_d = _floor_q(iv_lo(j11_iv * j11_iv), scale_pow10=8)
        tau_lo_q = Fraction(tau_lo_str)
        tau_hi_q = Fraction(tau_hi_str)
        tau_lo_star_q, tau_lo_star_d = _floor_q(
            min(tau_lo_star_lo, mp.mpf((tau_lo_q - dV_ball_q / j11_sq_q).numerator) / (tau_lo_q - dV_ball_q / j11_sq_q).denominator),
            scale_pow10=8,
        )
        tau_hi_star_q, tau_hi_star_d = _floor_q(
            min(tau_hi_star_lo, mp.mpf((tau_hi_q - dV_ball_q / j11_sq_q).numerator) / (tau_hi_q - dV_ball_q / j11_sq_q).denominator),
            scale_pow10=8,
        )
        tau3_lo_q, tau3_lo_d = _floor_q(iv_lo(tau3_iv), digits=12)
        tau3_hi_q, tau3_hi_d = _ceil_q(iv_hi(tau3_iv), digits=12)
        eps3_q, eps3_d = _ceil_q(eps3_star_hi, digits=6)
        w3_lo_q, w3_lo_d = _floor_q(w3_L2_lo, scale_pow10=8)
        rho3_q, rho3_d = _ceil_q(rho3_hi, digits=6)
        lam3_lo_q_exact = tau3_lo_q - rho3_q
        lam3_hi_q_exact = tau3_hi_q + rho3_q
        lam3_lo_q, lam3_lo_d = _floor_q(
            min(lam3_lo, mp.mpf(lam3_lo_q_exact.numerator) / lam3_lo_q_exact.denominator),
            digits=10,
        )
        lam3_hi_q, lam3_hi_d = _ceil_q(
            max(lam3_hi, mp.mpf(lam3_hi_q_exact.numerator) / lam3_hi_q_exact.denominator),
            digits=10,
        )
        spd_neg_q, spd_neg_d = _floor_q(spd_neg, digits=6)
        spd_pos_q, spd_pos_d = _floor_q(spd_pos, digits=6)

        # Exact Q assertions (ZERO floating-point arithmetic, Lean 4 `decide`-ready!):
        assert spd_neg_q > 0 and spd_pos_q > 0
        assert dV_ball_q < j01_sq_q * delta_m_even_q                       # D_1-even Weyl stability => dim E^+ == 1
        assert dV_ball_q < j11_sq_q * tau_lo_q                             # D_1-odd lower cluster wall
        assert dV_ball_q < j11_sq_q * tau_hi_q                             # D_1-odd upper cluster wall
        assert tau_lo_star_q > 0 and tau_hi_star_q > 0
        assert tau_lo_q - dV_ball_q / j11_sq_q >= tau_lo_star_q
        assert tau_hi_q - dV_ball_q / j11_sq_q >= tau_hi_star_q
        assert w3_lo_q > 0 and eps3_q > 0 and rho3_q > 0
        assert tau3_lo_q - rho3_q >= lam3_lo_q > 0                         # lambda_{odd, 3} STRICTLY > 0!!
        assert tau3_hi_q + rho3_q <= lam3_hi_q < tau_hi_star_q             # lambda_{odd, 3} STRICTLY < upper wall!!

        print("\n[Stage C] EXACT RATIONAL RIGIDITY CERTIFICATES (verified in exact Python Fraction, ZERO float):")
        print(f"  D_1-even Weyl check:   dV_ball_q <= {float(dV_ball_q):.3e} < delta_V_even_q = {float(j01_sq_q * delta_m_even_q):.6f} ({float(j01_sq_q * delta_m_even_q / dV_ball_q):.2e}x) [dim E^+ = 1]")
        print(f"  D_1-odd 3-cluster:     lambda_{{n_L+131}} < -{float(tau_lo_star_q):.6f}, lambda_{{n_L+135}} > +{float(tau_hi_star_q):.6f} [EXACTLY 3 EVs in cluster]")
        print(f"  D_1-odd 3rd EV (KB):   lambda_{{odd,3}} in [{float(lam3_lo_q):.10e}, {float(lam3_hi_q):.10e}] subset (0, +{float(tau_hi_star_q):.6f}) [EXACT Q PASS!!]")
        print(f"  Killing + Non-disk:    dim E^{{Dir, -}}(Omega*) = 2  (d_y U*, L_0 U* independent since |M_12| > 0.019651 > 0)")
        print(f"  COMBINED TOTAL:        dim E_{{mu*}}^{{Dir}}(Omega_{{D_1}}^{{(12, 17)}}*) = 1 + 2 = 3 = dim Isom(R^2)  ==>  IN M_0(2)!!")

        print("\n" + "=" * 90)
        print(f"  ALL UNCONSTRAINED LOCAL RIGIDITY CHECKS PASSED 100% RIGOROUSLY IN {time.time()-t0:.1f} SECONDS!!")
        print("  THEOREM PROVED (PURE 48-DPS mpmath.iv): Omega_{D_1}^{(12, 17)}* in M_0(2) — FIRST CERTIFIED")
        print("  ZERO-ROTATION ISOLATED POINT IN THE UNCONSTRAINED PLANAR POMPEIU/SCHIFFER MODULI SPACE!!")
        print("=" * 90, flush=True)

        if args.cert_out is not None:
            payload = {
                "cluster_size": int(n_cluster),
                "delta_m_even_lo": {"den": int(delta_m_even_q.denominator), "num": int(delta_m_even_q.numerator)},
                "delta_v_cluster_lo": rat_bound_floor(delta_V_cluster_lo, scale_pow10=6),
                "delta_v_even_lo": rat_bound_floor(delta_V_even_lo, scale_pow10=6),
                "dim_dir_eigenspace_even": 1,
                "dim_dir_eigenspace_odd": 2,
                "dim_dir_eigenspace_total": 3,
                "dv_ball_hi": dV_ball_d,
                "eps3_bar_hi": rat_bound_ceil(eps3_bar_hi, digits=6),
                "eps3_star_hi": eps3_d,
                "j01_sq_lo": j01_sq_d,
                "j11_sq_lo": j11_sq_d,
                "k3_interval": iv_to_rational_dict(k3_iv, scale_pow10=16),
                "k_w_neg": int(k_W),
                "k_w_pos": int(k_pos_dim),
                "kb_margin_lo": rat_bound_floor(kb_margin, scale_pow10=2),
                "lambda_odd3_interval": {
                    "hi_den": int(lam3_hi_d["den"]),
                    "hi_num": int(lam3_hi_d["num"]),
                    "lo_den": int(lam3_lo_d["den"]),
                    "lo_num": int(lam3_lo_d["num"]),
                },
                "m1_idx": int(M1_IDX),
                "m_3": int(M_3),
                "m_a": int(M_a),
                "m_grad_v3_hi": rat_bound_ceil(M_grad_v3_hi, digits=6),
                "m_v3_strip_hi": rat_bound_ceil(M_v3_strip, digits=6),
                "moduli_stratum": "M_0(2)",
                "mu0_int": int(MU0_INT),
                "n_window_modes_odd": int(NW),
                "r_star": {"den": int(Fraction(args.r_star_override).denominator), "num": int(Fraction(args.r_star_override).numerator)},
                "rho3_hi": rho3_d,
                "spd_neg_lo": spd_neg_d,
                "spd_pos_lo": spd_pos_d,
                "symmetry_group": "D_1",
                "tau3_interval": {
                    "hi_den": int(tau3_hi_d["den"]),
                    "hi_num": int(tau3_hi_d["num"]),
                    "lo_den": int(tau3_lo_d["den"]),
                    "lo_num": int(tau3_lo_d["num"]),
                },
                "tau_hi_star_lo": tau_hi_star_d,
                "tau_lo_star_lo": tau_lo_star_d,
                "v_max_hi": rat_bound_ceil(V_max_hi, scale_pow10=6),
                "v_min_lo": rat_bound_floor(V_min_lo, scale_pow10=6),
                "w3_l2_lo": w3_lo_d,
                "window_j_minus": int(j_minus_int),
                "window_j_plus": int(j_plus_int),
            }
            cert_sha = write_certificate(Path(args.cert_out), payload, Path(__file__), seed=seed)
            print(f"  [CERT] Wrote deterministic rigidity certificate -> {args.cert_out} (sha256={cert_sha})", flush=True)


if __name__ == "__main__":
    main()
