"""
Stage B — Subagent B1b Comprehensive Symbolic & Numerical Verification Script
Covers:
  1. Symbolic algebraic identities (Lean 4.16.0 OrderedField formalization targets)
     + 35-dps mpmath verification of n-dimensional ball first variation dm(B_R, k^2).
  2. Theorem B1b.1: 2D smooth connected dumbbell neck-pinching breakdown
     - Graded composite Gauss-Legendre Rellich-Green MFS two-sided sandwich for m(Omega_delta, mu_0)
       in Regime A (fixed L=0.5) and Regime B (short self-similar neck L_delta=2*delta).
     - Isoparametric P2 FEM verification of even/odd Neumann shifts & Seck boundary variance F(Omega_delta)
       in both Regime A and Regime B.
  3. Theorem B1b.2: Exact first-variation Euler-Lagrange formula dm(Omega, mu)[h] = int q(2-q) h dS
     and d(m_tilde)[h] = (1/|Omega|) int (q(2-q) - m_tilde) h dS on an asymmetric smooth 2D domain.
  4. Theorem B1b.3: High-dimensional d >= 3 convex Morse co-index floor ind_+ >= d,
     Levine-Weinberger shift check on balls and hypercubes, Coxeter group spectral floors
     (D_N, B_3, H_3, F_4, H_4 + irreducibility check on Lambda^2(R^d)), and Guo d=19, 22 benchmarks.
"""

import time
import math
from math import comb, cos, pi, sqrt
from itertools import product
import numpy as np
import sympy as sp
import mpmath as mp
from scipy.special import jv, yv, jn_zeros
from scipy.optimize import brentq
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh

t_start = time.time()

print("=" * 80)
print("SECTION 1: SYMBOLIC ALGEBRAIC IDENTITIES (LEAN 4 TARGETS) & 35-DPS BALL CHECK")
print("=" * 80)

# 1.1 Three-disjoint-rolling-balls contradiction (Theorem B1b.2 connectedness preservation)
# If |e_i|^2 = 1 and |e_i - e_j|^2 >= 4 for i != j, then e_i . e_j <= -1, so |e_1 + e_2 + e_3|^2 <= -3 < 0.
p12, p13, p23 = sp.symbols('p12 p13 p23', real=True)
norm_sum_sq = 3 + 2 * (p12 + p13 + p23)
# Substitute p_ij = -1 - s_ij with s_ij >= 0
s12, s13, s23 = sp.symbols('s12 s13 s23', nonnegative=True)
norm_sum_sub = sp.expand(norm_sum_sq.subs({p12: -1 - s12, p13: -1 - s13, p23: -1 - s23}))
assert norm_sum_sub == -3 - 2*s12 - 2*s13 - 2*s23
print("[PASS] 1.1 Three-rolling-balls identity: |e1+e2+e3|^2 =", norm_sum_sub, "<= -3 < 0")

# 1.2 First-variation quadratic identity for m(Omega, mu) (Theorem B1b.2)
q, Lam = sp.symbols('q Lam', real=True)
el_expr = sp.expand(-2 * q * (q - 1) + q**2 - q * (2 - q))
assert el_expr == 0
disc_id = sp.expand((q - 1)**2 - (1 - Lam) - (q**2 - 2*q + Lam))
assert disc_id == 0
print("[PASS] 1.2 First-variation identity: -2q(q-1) + q^2 = q(2-q); q(2-q)=Lam <=> (q-1)^2 = 1 - Lam")

# 1.3 Exact n-dimensional ball radial first variation: d/dR m(B_R, k^2) == |dB_R| q(R)(2 - q(R))
n_sym, z_sym = sp.symbols('n z', positive=True)
nu_sym = n_sym / 2
a_sym, b_sym = sp.symbols('a b')
da_sym = ((nu_sym - 1) / z_sym) * a_sym - b_sym
db_sym = a_sym - (nu_sym / z_sym) * b_sym
D_sym = a_sym**2 + b_sym**2 - ((n_sym - 2) / z_sym) * a_sym * b_sym
F_sym = 2 * z_sym**(n_sym - 2) * b_sym**2 / D_sym
q_sym = 2 * a_sym * b_sym / (z_sym * D_sym)
dF_dz = sp.diff(F_sym, z_sym) + sp.diff(F_sym, a_sym) * da_sym + sp.diff(F_sym, b_sym) * db_sym
rhs_sym = z_sym**(n_sym - 1) * q_sym * (2 - q_sym)
diff_ball = sp.simplify(sp.together(dF_dz - rhs_sym))
assert diff_ball == 0
print("[PASS] 1.3 Exact symbolic radial ball identity in ALL dimensions n >= 2: residual =", diff_ball)

# 35-dps mpmath numerical verification for n = 2, 3, 4, 5, 6
mp.mp.dps = 35
for n_dim in [2, 3, 4, 5, 6]:
    nu_m = mp.mpf(n_dim) / 2
    k_m = mp.mpf('3.7')
    R_m = mp.mpf('1.3')
    S_nm1 = 2 * mp.pi**(mp.mpf(n_dim) / 2) / mp.gamma(mp.mpf(n_dim) / 2)
    def m_ball_mp(R_val):
        z_v = k_m * R_val
        a_v = mp.besselj(nu_m - 1, z_v)
        b_v = mp.besselj(nu_m, z_v)
        D_v = a_v**2 + b_v**2 - (n_dim - 2) / z_v * a_v * b_v
        vol_B = S_nm1 * (R_val**n_dim) / n_dim
        return vol_B * (2 * n_dim / z_v**2) * (b_v**2 / D_v)
    h_fd = mp.mpf('1e-12')
    dm_fd = (m_ball_mp(R_m + h_fd) - m_ball_mp(R_m - h_fd)) / (2 * h_fd)
    z_v = k_m * R_m
    a_v = mp.besselj(nu_m - 1, z_v)
    b_v = mp.besselj(nu_m, z_v)
    D_v = a_v**2 + b_v**2 - (n_dim - 2) / z_v * a_v * b_v
    q_R = 2 * a_v * b_v / (z_v * D_v)
    dm_exact = S_nm1 * (R_m**(n_dim - 1)) * q_R * (2 - q_R)
    rel_err = abs(dm_fd - dm_exact) / abs(dm_exact)
    assert rel_err < mp.mpf('1e-20'), f"Failed mpmath check for n={n_dim}: {rel_err}"
print("[PASS] 1.3b 35-dps mpmath check of d/dR m(B_R, k^2) == |dB_R| q(R)(2-q(R)) for n=2..6 (rel err < 1e-20)")

# 1.4 Capacity cutoff Pohozaev cancellation: c_0^2 = 2 / |S^{n-1}|
# In n=2: |S^1| = 2*pi, c_0^2 * pi = 1. In n>=3: c_0^2 * ((n-2)*|S^{n-1}|/2) = n - 2.
S_sym = sp.symbols('S_nm1', positive=True)
c0_sq_sym = 2 / S_sym
assert sp.simplify(c0_sq_sym * ((n_sym - 2) * S_sym / 2) - (n_sym - 2)) == 0
assert sp.simplify(c0_sq_sym.subs(S_sym, 2 * sp.pi) * sp.pi - 1) == 0
print("[PASS] 1.4 Capacity-cutoff Pohozaev constant cancellation: c0^2*(n-2)*|S^{n-1}|/2 = n-2 (and 1 in n=2)")

# 1.5 Non-transitivity orbit-stabilizer quadratic identity (Theorem B1b.3(B))
d_sym, m_sym, k_sym = sp.symbols('d m k', integer=True)
f_orbit = m_sym + m_sym*(m_sym - 1)/2 + (d_sym - 1 - m_sym)*(d_sym - 2 - m_sym)/2
orbit_diff = sp.simplify((d_sym - 1)*(d_sym - 2)/2 - f_orbit - m_sym*(d_sym - 2 - m_sym))
assert orbit_diff == 0
killing_dim_floor = sp.simplify(d_sym*(d_sym + 1)/2 - (d_sym - 1)*(d_sym - 2)/2)
assert killing_dim_floor == 2*d_sym - 1
print("[PASS] 1.5 Non-transitivity orbit-stabilizer identity: dim SO(d-1) - f(m) = m(d-2-m) >= 0; dim Phi(se(d)) >= 2d-1")

# 1.6 B_d orbit polytope sharp inradius identity (Theorem B1b.3(C))
Bd_diff = sp.simplify(d_sym / k_sym - (1 + (d_sym - k_sym) / k_sym**2) - (k_sym - 1)*(d_sym - k_sym) / k_sym**2)
assert Bd_diff == 0
print("[PASS] 1.6 B_d orbit-polytope inradius identity: d/k - (1 + (d-k)/k^2) = (k-1)(d-k)/k^2 >= 0")


print("\n" + "=" * 80)
print("SECTION 2: THEOREM B1b.1 — 2D SMOOTH DUMBBELL NECK-PINCHING VERIFICATION")
print("=" * 80)

k0 = float(jn_zeros(1, 1)[0])
mu0 = k0**2
c0_sq_2d = 1.0 / pi
print(f"Unit disk fundamental Schiffer mode: k0 = j_{{1,1}} = {k0:.10f}, mu0 = {mu0:.10f}")

# --- Part 2A: Graded Composite GL Rellich-Green MFS for m(Omega_delta, mu_0) ---
def composite_gl(a, b, edges_or_n, n_pts=20):
    edges = np.linspace(a, b, edges_or_n + 1) if isinstance(edges_or_n, int) else np.asarray(edges_or_n)
    s, w = np.polynomial.legendre.leggauss(n_pts)
    xs, ws = [], []
    for i in range(len(edges) - 1):
        c0, c1 = edges[i], edges[i + 1]
        xs.append(0.5 * (c1 - c0) * s + 0.5 * (c0 + c1))
        ws.append(0.5 * (c1 - c0) * w)
    return np.concatenate(xs), np.concatenate(ws)

def dumbbell_quad_graded(L_half, delta):
    """Exact C^1 circular-arc-fillet dumbbell boundary in 1st quadrant with geometric panel grading."""
    x_c = 1.0 + L_half
    r_f = min(0.5 * delta, 0.7 * L_half)
    dx_fc = math.sqrt((1.0 + r_f)**2 - (delta + r_f)**2)
    x_f = x_c - dx_fc
    alpha = math.asin((delta + r_f) / (1.0 + r_f))
    xs, ys, nxs, nys, ws = [], [], [], [], []
    if x_f > 1e-12:
        n_p = max(10, int(x_f / (0.5 * delta)) + 2)
        x1, w1 = composite_gl(0.0, x_f, min(n_p, 60), 20)
        xs.append(x1); ys.append(np.full_like(x1, delta))
        nxs.append(np.zeros_like(x1)); nys.append(np.ones_like(x1)); ws.append(w1)
    phi, wphi = composite_gl(-pi / 2, -alpha, 12, 20)
    xs.append(x_f + r_f * np.cos(phi)); ys.append(delta + r_f + r_f * np.sin(phi))
    nxs.append(-np.cos(phi)); nys.append(-np.sin(phi)); ws.append(r_f * wphi)
    th_max = pi - alpha
    dists = [0.0]
    step = 0.4 * delta
    while step < th_max:
        dists.append(step)
        step *= 1.6
    dists.append(th_max)
    th_edges = sorted([th_max - d for d in dists])
    refined = [th_edges[0]]
    for a_e, b_e in zip(th_edges[:-1], th_edges[1:]):
        if b_e - a_e > 0.2:
            nsub = int(math.ceil((b_e - a_e) / 0.2))
            refined.extend(np.linspace(a_e, b_e, nsub + 1)[1:])
        else:
            refined.append(b_e)
    th, wth = composite_gl(0.0, th_max, refined, 20)
    xs.append(x_c + np.cos(th)); ys.append(np.sin(th))
    nxs.append(np.cos(th)); nys.append(np.sin(th)); ws.append(wth)
    x = np.concatenate(xs); y = np.concatenate(ys)
    nx = np.concatenate(nxs); ny = np.concatenate(nys); w = np.concatenate(ws)
    area_full = 4.0 * 0.5 * float(np.sum(w * (x * nx + y * ny)))
    return x, y, nx, ny, w, area_full, x_f, r_f, alpha

def is_outside_strict(sx, sy, x, y, L_half, delta, x_f, r_f, min_dist):
    x_c = 1.0 + L_half
    for px, py in [(sx, sy), (-sx, sy), (sx, -sy), (-sx, -sy)]:
        ax, ay = abs(px), abs(py)
        if (ax - x_c)**2 + ay**2 <= (1.0 + min_dist)**2:
            return False
        if ax <= x_f and ay <= delta + min_dist:
            return False
        if ax >= x_f and ax <= x_c and ay < delta + r_f:
            if (ax - x_f)**2 + (ay - (delta + r_f))**2 >= (r_f - min_dist)**2:
                return False
        if float(np.min((x - px)**2 + (y - py)**2)) < min_dist**2:
            return False
    return True

def compute_m_dumbbell(L_half, delta, regime='A'):
    x, y, nx, ny, w, area_full, x_f, r_f, alpha = dumbbell_quad_graded(L_half, delta)
    x_c = 1.0 + L_half
    candidates = []
    if x_f > 1e-12:
        if regime == 'A':
            n_ns = min(50, max(16, int(x_f / (0.8 * delta)) + 4))
            mults = [1.5, 3.5]
        else:
            n_ns = 12
            mults = [1.5, 3.0, 6.0]
        for mult in mults:
            for sx in np.linspace(0.0, max(0.0, x_f - 0.05 * delta), n_ns):
                candidates.append((sx, delta + mult * delta))
    candidates.append((x_f, delta + r_f))
    for phi in np.linspace(-pi / 2, -alpha, 5):
        candidates.append((x_f + 0.3 * r_f * math.cos(phi), delta + r_f + 0.3 * r_f * math.sin(phi)))
    for th in np.linspace(0.05, pi - 0.15, 24):
        candidates.append((x_c + 1.25 * math.cos(th), 1.25 * math.sin(th)))
    sources = [s for s in candidates if is_outside_strict(s[0], s[1], x, y, L_half, delta, x_f, r_f, 0.35 * r_f)]

    V_list, DN_list, F_list, DNF_list = [], [], [], []
    def eval_y0(dx, dy):
        r = np.hypot(dx, dy)
        g0 = yv(0, k0 * r)
        g1 = -k0 * yv(1, k0 * r)
        g2 = -g1 / r - mu0 * g0
        ux = dx / r; uy = dy / r
        vx = g1 * ux; vy = g1 * uy
        dn_v = vx * nx + vy * ny
        f = x * vx + y * vy
        u_dot_x = ux * x + uy * y
        coef = g2 - g1 / r
        fx = vx + coef * u_dot_x * ux + (g1 / r) * x
        fy = vy + coef * u_dot_x * uy + (g1 / r) * y
        return g0, dn_v, f, fx * nx + fy * ny

    for (sx, sy) in sources:
        v_tot = np.zeros_like(x); dn_tot = np.zeros_like(x)
        f_tot = np.zeros_like(x); dnf_tot = np.zeros_like(x)
        for px, py in [(sx, sy), (-sx, sy), (sx, -sy), (-sx, -sy)]:
            v, dn, f, dnf = eval_y0(x - px, y - py)
            v_tot += v; dn_tot += dn; f_tot += f; dnf_tot += dnf
        sc = math.sqrt(float(np.sum(w * (v_tot**2 + dn_tot**2 / mu0)))) + 1e-30
        V_list.append(v_tot / sc); DN_list.append(dn_tot / sc)
        F_list.append(f_tot / sc); DNF_list.append(dnf_tot / sc)

    for a in np.linspace(0.0, pi / 2, 16):
        kx = k0 * math.cos(a); ky = k0 * math.sin(a)
        cx = np.cos(kx * x); sx_v = np.sin(kx * x)
        cy = np.cos(ky * y); sy_v = np.sin(ky * y)
        v = cx * cy; vx = -kx * sx_v * cy; vy = -ky * cx * sy_v
        dn = vx * nx + vy * ny
        f = x * vx + y * vy
        vxx = -kx * kx * v; vyy = -ky * ky * v; vxy = kx * ky * sx_v * sy_v
        dnf = (vx + x * vxx + y * vxy) * nx + (vy + x * vxy + y * vyy) * ny
        sc = math.sqrt(float(np.sum(w * (v**2 + dn**2 / mu0)))) + 1e-30
        V_list.append(v / sc); DN_list.append(dn / sc)
        F_list.append(f / sc); DNF_list.append(dnf / sc)

    V = np.array(V_list); DN = np.array(DN_list)
    F = np.array(F_list); DNF = np.array(DNF_list)
    b = -4.0 * (DN @ w) / mu0
    G = -4.0 * ((DNF * w) @ V.T - (F * w) @ DN.T) / (2.0 * mu0)
    G = 0.5 * (G + G.T)
    evals, evecs = np.linalg.eigh(G)
    min_rel = float(evals[0] / evals[-1])
    assert min_rel > -1e-12, f"Gram matrix negative eigenvalue {min_rel}"
    keep = evals > 1e-11 * evals[-1]
    c = evecs[:, keep] @ ((evecs[:, keep].T @ b) / evals[keep])
    m_lo = float(b @ c)
    neck_up = area_full - 2.0 * pi
    assert 0.0 < m_lo <= neck_up + 1e-12
    return m_lo, neck_up, 4.0 * L_half * delta, min_rel

print("\n[2A] Helmholtz-Bergman defect m(Omega_delta, mu0) two-sided sandwich:")
print("  Regime A (fixed neck length L = 0.5, theory: m/(2*L*delta) -> 1.00000):")
L_fixed = 0.5
prev_ratio = 0.0
for delta in [0.08, 0.05, 0.03, 0.015, 0.008]:
    m_lo, neck_up, asymp, min_rel = compute_m_dumbbell(L_fixed / 2, delta, 'A')
    ratio = m_lo / asymp
    assert ratio > prev_ratio
    prev_ratio = ratio
    print(f"    delta={delta:.3f}: m_lo={m_lo:.6f} <= m <= {neck_up:.6f} (2Ld={asymp:.6f}), m_lo/(2Ld)={ratio:.5f}, min_ev={min_rel:.2e}")
assert prev_ratio > 0.99, "Regime A sharp limit m/(2Ld) -> 1 did not exceed 0.99"

print("  Regime B (short self-similar neck L_delta = 2*delta, theory: m = Theta(delta^2)):")
for delta in [0.10, 0.06, 0.03, 0.015, 0.008]:
    m_lo, neck_up, _, min_rel = compute_m_dumbbell(delta, delta, 'B')
    print(f"    delta={delta:.3f}: m_lo={m_lo:.5e} <= m <= {neck_up:.5e}, m_lo/d^2={m_lo/delta**2:.3f}, neck_up/d^2={neck_up/delta**2:.3f}, min_ev={min_rel:.2e}")

# --- Part 2B: Isoparametric P2 FEM for Neumann Eigenvalues & Seck Boundary Variance ---
def build_p2_quarter_dumbbell(L_half, delta, nx_neck=22, nx_fillet=18, nx_ball=55, ny=24):
    x_c = 1.0 + L_half
    r_f = min(0.5 * delta, 0.7 * L_half)
    dx_fc = math.sqrt((1.0 + r_f)**2 - (delta + r_f)**2)
    x_f = x_c - dx_fc
    alpha = math.asin((delta + r_f) / (1.0 + r_f))
    x_join = x_c - math.cos(alpha)

    def Y_exact(x):
        x = np.asarray(x, dtype=float)
        y = np.zeros_like(x)
        m1 = x <= x_f
        m3 = x >= x_join
        m2 = (~m1) & (~m3)
        y[m1] = delta
        y[m3] = np.sqrt(np.maximum(0.0, 1.0 - (x[m3] - x_c)**2))
        if np.any(m2):
            y[m2] = delta + r_f - np.sqrt(np.maximum(0.0, r_f**2 - (x[m2] - x_f)**2))
        return y

    xs_list = []
    if x_f > 1e-12:
        xs_list.append(np.linspace(0.0, x_f, nx_neck, endpoint=False))
    phi_grid = np.linspace(-pi / 2, -alpha, nx_fillet, endpoint=False)
    xs_list.append(x_f + r_f * np.cos(phi_grid))
    th_grid = np.linspace(pi - alpha, 0.0, nx_ball)
    xs_list.append(x_c + np.cos(th_grid))
    xs = np.concatenate(xs_list)
    nx = len(xs)
    ys_top = Y_exact(xs)

    nodes = []
    node_id = {}
    for i in range(nx - 1):
        for j in range(ny + 1):
            eta = j / ny
            node_id[(i, j)] = len(nodes)
            nodes.append((xs[i], eta * ys_top[i]))
    tip_id = len(nodes)
    nodes.append((xs[-1], 0.0))

    tris = []
    for i in range(nx - 2):
        for j in range(ny):
            n00 = node_id[(i, j)]; n10 = node_id[(i + 1, j)]
            n01 = node_id[(i, j + 1)]; n11 = node_id[(i + 1, j + 1)]
            tris.append((n00, n10, n11))
            tris.append((n00, n11, n01))
    i = nx - 2
    for j in range(ny):
        tris.append((node_id[(i, j)], tip_id, node_id[(i, j + 1)]))

    top_set = set([node_id[(i, ny)] for i in range(nx - 1)] + [tip_id])
    left_set = set([node_id[(0, j)] for j in range(ny + 1)])
    edge_mid = {}
    left_p2 = list(left_set)
    p2_tris = []
    for (v0, v1, v2) in tris:
        mids = []
        for (a, b) in [(v0, v1), (v1, v2), (v2, v0)]:
            key = (min(a, b), max(a, b))
            if key not in edge_mid:
                xa, ya = nodes[a]; xb, yb = nodes[b]
                xm, ym = 0.5 * (xa + xb), 0.5 * (ya + yb)
                if a in top_set and b in top_set:
                    if xm >= x_join:
                        tha = math.atan2(ya, xa - x_c)
                        thb = math.atan2(yb, xb - x_c)
                        thm = 0.5 * (tha + thb)
                        xm = x_c + math.cos(thm); ym = math.sin(thm)
                    elif xm > x_f:
                        ym = float(Y_exact(xm))
                    else:
                        ym = delta
                mid_id = len(nodes)
                nodes.append((xm, ym))
                edge_mid[key] = mid_id
                if a in left_set and b in left_set:
                    left_p2.append(mid_id)
            mids.append(edge_mid[key])
        p2_tris.append((v0, v1, v2, mids[0], mids[1], mids[2]))

    top_chain = [node_id[(i, ny)] for i in range(nx - 1)] + [tip_id]
    top_edges_p2 = []
    for idx in range(len(top_chain) - 1):
        a, b = top_chain[idx], top_chain[idx + 1]
        top_edges_p2.append((a, edge_mid[(min(a, b), max(a, b))], b))
    return np.array(nodes), np.array(p2_tris), left_p2, top_edges_p2

def assemble_p2_iso(nodes, tris):
    a1, b1 = 0.816847572980459, 0.091576213509771
    w1 = 0.109951743655322 * 0.5
    a2, b2 = 0.108103018168070, 0.445948490915965
    w2 = 0.223381589678011 * 0.5
    qpts = np.array([[a1, b1], [b1, a1], [b1, b1], [a2, b2], [b2, a2], [b2, b2]])
    qwts = np.array([w1, w1, w1, w2, w2, w2])
    N = len(nodes); M_tri = len(tris)
    X = nodes[tris]
    Ke = np.zeros((M_tri, 6, 6)); Me = np.zeros((M_tri, 6, 6))
    area_tot = 0.0
    for (xi, eta), w in zip(qpts, qwts):
        l0 = 1.0 - xi - eta; l1 = xi; l2 = eta
        phi = np.array([l0*(2*l0-1), l1*(2*l1-1), l2*(2*l2-1), 4*l0*l1, 4*l1*l2, 4*l2*l0])
        dphi_xi = np.array([-(4*l0-1), 4*l1-1, 0.0, 4*(l0-l1), 4*l2, -4*l2])
        dphi_eta = np.array([-(4*l0-1), 0.0, 4*l2-1, -4*l1, 4*l1, 4*(l0-l2)])
        dx_dxi = X[:, :, 0] @ dphi_xi; dx_deta = X[:, :, 0] @ dphi_eta
        dy_dxi = X[:, :, 1] @ dphi_xi; dy_deta = X[:, :, 1] @ dphi_eta
        detJ = dx_dxi * dy_deta - dx_deta * dy_dxi
        absJ = np.abs(detJ)
        area_tot += w * float(np.sum(absJ))
        g_x = (dy_deta[:, None]*dphi_xi[None, :] - dy_dxi[:, None]*dphi_eta[None, :]) / detJ[:, None]
        g_y = (-dx_deta[:, None]*dphi_xi[None, :] + dx_dxi[:, None]*dphi_eta[None, :]) / detJ[:, None]
        Ke += (w * absJ)[:, None, None] * (g_x[:, :, None]*g_x[:, None, :] + g_y[:, :, None]*g_y[:, None, :])
        Me += (w * absJ)[:, None, None] * (phi[None, :, None]*phi[None, None, :])
    rows = np.repeat(tris, 6, axis=1).ravel()
    cols = np.tile(tris, (1, 6)).ravel()
    return csr_matrix((Ke.ravel(), (rows, cols)), shape=(N, N)), csr_matrix((Me.ravel(), (rows, cols)), shape=(N, N)), area_tot

def solve_p2_dumbbell(L_half, delta):
    nodes, tris, left_nodes, top_edges = build_p2_quarter_dumbbell(L_half, delta)
    K, M, area_q = assemble_p2_iso(nodes, tris)
    evals_e, evecs_e = eigsh(K, k=6, M=M, sigma=mu0, which='LM')
    idx_e = int(np.argmin(np.abs(evals_e - mu0)))
    mu_e = float(evals_e[idx_e])
    u_e = evecs_e[:, idx_e]
    u_e = u_e / (2.0 * math.sqrt(float(u_e @ (M @ u_e))))
    gs = np.array([-math.sqrt(3.0 / 5.0), 0.0, math.sqrt(3.0 / 5.0)])
    gw = np.array([5.0 / 9.0, 8.0 / 9.0, 5.0 / 9.0])
    L_bdry = 0.0; int_u = 0.0; int_u2 = 0.0
    for (a, m, b) in top_edges:
        pts = nodes[[a, m, b]]; uv = u_e[[a, m, b]]
        for s, w in zip(gs, gw):
            N_b = np.array([0.5*s*(s-1), 1.0-s*s, 0.5*s*(s+1)])
            dN_b = np.array([s - 0.5, -2.0*s, s + 0.5])
            ds = math.hypot(float(dN_b @ pts[:, 0]), float(dN_b @ pts[:, 1]))
            val = float(N_b @ uv)
            L_bdry += w * ds; int_u += w * ds * val; int_u2 += w * ds * val * val
    L_bdry *= 4.0; int_u *= 4.0; int_u2 *= 4.0
    ubar = int_u / L_bdry
    F_seck = int_u2 - L_bdry * ubar**2

    N = len(nodes)
    mask = np.ones(N, dtype=bool)
    mask[left_nodes] = False
    free = np.where(mask)[0]
    evals_o, _ = eigsh(K[free][:, free], k=6, M=M[free][:, free], sigma=mu0, which='LM')
    mu_o = float(evals_o[int(np.argmin(np.abs(evals_o - mu0)))])
    return mu_e, mu_o, F_seck, 4.0 * area_q

print("\n[2B] Isoparametric P2 FEM verification of Neumann splitting & Seck boundary variance F(Omega_delta):")
pred_even = -2.0 * c0_sq_2d * k0 * math.tan(k0 * L_fixed / 2.0)
pred_odd  = +2.0 * c0_sq_2d * k0 / math.tan(k0 * L_fixed / 2.0)
xs_n = np.linspace(0.0, L_fixed / 2.0, 4000)
u_b = math.sqrt(c0_sq_2d / 2.0)
u_n = u_b * np.cos(k0 * xs_n) / math.cos(k0 * L_fixed / 2.0)
L_tot_lim = 4.0 * pi + 2.0 * L_fixed
ubar_lim = (4.0 * pi * u_b + 4.0 * float(np.trapezoid(u_n, xs_n))) / L_tot_lim
F_lim_A = 4.0 * pi * (u_b - ubar_lim)**2 + 4.0 * float(np.trapezoid((u_n - ubar_lim)**2, xs_n))
print(f"  Regime A (L=0.5): theory slopes (even={pred_even:.5f}, odd={pred_odd:.5f}), non-zero 2D F_lim={F_lim_A:.6f}:")
for delta in [0.06, 0.03, 0.015, 0.008, 0.004]:
    mu_e, mu_o, F_s, area = solve_p2_dumbbell(L_fixed / 2, delta)
    print(f"    delta={delta:.3f}: (mu_e-mu0)/d={(mu_e-mu0)/delta:+.4f}, (mu_o-mu0)/d={(mu_o-mu0)/delta:+.4f}, F_seck={F_s:.6f}")
assert abs((mu_e - mu0) / 0.004 - pred_even) / abs(pred_even) < 0.12
assert abs((mu_o - mu0) / 0.004 - pred_odd) / abs(pred_odd) < 0.06
assert F_s > F_lim_A  # stays strictly above positive 2D limit!

print("  Regime B (short self-similar neck L_delta=2*delta; odd splitting ~ 1/|log delta|, F_seck -> 0):")
F_prev = 1.0
for delta in [0.10, 0.06, 0.03, 0.015, 0.008, 0.004]:
    mu_e, mu_o, F_s, area = solve_p2_dumbbell(delta, delta)
    assert F_s < F_prev
    F_prev = F_s
    log_prod = (mu_o - mu0) * abs(math.log(delta))
    print(f"    delta={delta:.3f}: mu_e-mu0={mu_e-mu0:+.4e}, (mu_o-mu0)*|log d|={log_prod:.4f}, F_seck={F_s:.4e}, F_seck/d^4={F_s/delta**4:.1f}")
assert F_prev < 1e-7, "Regime B Seck boundary variance did not decay below 1e-7"


print("\n" + "=" * 80)
print("SECTION 3: THEOREM B1b.2 — SHAPE DERIVATIVE dm(Omega, mu)[h] = int q(2-q) h dS")
print("=" * 80)

def asym_domain_bdry(t, eps=0.0, vol_preserving=False):
    r0 = 1.0 + 0.12*np.cos(2*t) + 0.07*np.sin(3*t) + 0.04*np.cos(t)
    dr0 = -0.24*np.sin(2*t) + 0.21*np.cos(3*t) - 0.04*np.sin(t)
    p = 0.7*np.cos(2*t) + 0.5*np.sin(t) - 0.3*np.cos(4*t) + (0.0 if vol_preserving else 0.25)
    dp = -1.4*np.sin(2*t) + 0.5*np.cos(t) + 1.2*np.sin(4*t)
    if vol_preserving:
        # Remove mean of r0 * p so int r0 p dt = 0 (exact 1st-order area preservation!)
        c_shift = np.mean(r0 * p) / np.mean(r0)
        p = p - c_shift
    r = r0 + eps * p; dr = dr0 + eps * dp
    x = r * np.cos(t); y = r * np.sin(t)
    dx = dr * np.cos(t) - r * np.sin(t); dy = dr * np.sin(t) + r * np.cos(t)
    ds = np.hypot(dx, dy); nx = dy / ds; ny = -dx / ds
    h_normal = p * (r0 / np.hypot(r0, dr0))
    return x, y, nx, ny, ds, h_normal

def eval_asym_m(eps, k=3.2, N_quad=420, L_max=22, vol_preserving=False):
    t = np.linspace(0.0, 2.0 * pi, N_quad, endpoint=False)
    dt = 2.0 * pi / N_quad
    x, y, nx, ny, ds, h_normal = asym_domain_bdry(t, eps, vol_preserving)
    w = ds * dt; r = np.hypot(x, y); th = np.arctan2(y, x); mu = k * k
    nr = nx * np.cos(th) + ny * np.sin(th)
    nth = -nx * np.sin(th) + ny * np.cos(th)
    V_l, DN_l, F_l, DNF_l = [], [], [], []
    for l in range(0, L_max + 1):
        R0 = jv(l, k * r)
        R1 = 0.5 * k * (jv(l - 1, k * r) - jv(l + 1, k * r))
        rR1 = r * R1
        dr_rR1 = (l * l / r - mu * r) * R0
        angs = [(np.cos(l * th), -l * np.sin(l * th))]
        if l > 0:
            angs.append((np.sin(l * th), l * np.cos(l * th)))
        for T, dT in angs:
            v = R0 * T
            dn_v = nr * R1 * T + (nth / r) * R0 * dT
            f = rR1 * T
            dn_f = nr * dr_rR1 * T + (nth / r) * rR1 * dT
            sc = math.sqrt(float(np.sum(w * (v*v + dn_v*dn_v / mu)))) + 1e-30
            V_l.append(v/sc); DN_l.append(dn_v/sc); F_l.append(f/sc); DNF_l.append(dn_f/sc)
    V = np.array(V_l); DN = np.array(DN_l); F = np.array(F_l); DNF = np.array(DNF_l)
    b = -(DN @ w) / mu
    G = -((DNF * w) @ V.T - (F * w) @ DN.T) / (2.0 * mu)
    G = 0.5 * (G + G.T)
    evals, evecs = np.linalg.eigh(G)
    keep = evals > 1e-13 * evals[-1]
    c = evecs[:, keep] @ ((evecs[:, keep].T @ b) / evals[keep])
    m_val = float(b @ c)
    q_bdry = c @ V
    area = 0.5 * float(np.sum(w * (x * nx + y * ny)))
    m_tilde = m_val / area
    dm_formula = float(np.sum(w * q_bdry * (2.0 - q_bdry) * h_normal))
    dmt_formula = float(np.sum(w * (q_bdry * (2.0 - q_bdry) - m_tilde) * h_normal)) / area
    return m_val, m_tilde, dm_formula, dmt_formula, area

for label, vp in [("General asymmetric perturbation", False), ("Volume-preserving perturbation", True)]:
    m0_a, mt0_a, dm_f, dmt_f, area0 = eval_asym_m(0.0, vol_preserving=vp)
    eps = 1e-6
    mp_a, mtp_a, _, _, _ = eval_asym_m(+eps, vol_preserving=vp)
    mm_a, mtm_a, _, _, _ = eval_asym_m(-eps, vol_preserving=vp)
    dm_fd = (mp_a - mm_a) / (2.0 * eps)
    dmt_fd = (mtp_a - mtm_a) / (2.0 * eps)
    err_m = abs(dm_f - dm_fd) / max(abs(dm_f), 1e-12)
    err_mt = abs(dmt_f - dmt_fd) / max(abs(dmt_f), 1e-12)
    print(f"[CHECK] {label}:")
    print(f"       dm  formula={dm_f:+.12f} vs FD={dm_fd:+.12f} (rel err={err_m:.2e})")
    print(f"       dmt formula={dmt_f:+.12f} vs FD={dmt_fd:+.12f} (rel err={err_mt:.2e})")
    assert err_m < 1e-8 and err_mt < 1e-8


print("\n" + "=" * 80)
print("SECTION 4: THEOREM B1b.3 — HIGH-DIMENSIONAL CONVEX MORSE FLOOR & COXETER BOUNDS")
print("=" * 80)

def harm_dim(d, l):
    if l == 0: return 1
    if l == 1: return d
    return comb(l + d - 1, d - 1) - comb(l + d - 3, d - 1)

def j_nu_1(nu):
    grid = np.linspace(max(0.5, nu), nu + 25.0, 2000)
    vals = jv(nu, grid)
    for i in range(len(grid) - 1):
        if vals[i] * vals[i + 1] < 0:
            return float(brentq(lambda x: jv(nu, x), grid[i], grid[i + 1], xtol=1e-13))
    raise RuntimeError("root not found")

def count_ND_ball(d, kmax):
    nu = d / 2.0
    total = 0
    l = 0
    while True:
        order = nu + l - 1.0
        if order >= kmax:
            break
        lo_g = max(1e-5, order - 1.5)
        grid = np.linspace(lo_g, kmax + 0.2, int((kmax + 2 - lo_g) * 28) + 100)
        vals = jv(order, grid)
        cnt = 0
        for i in range(len(grid) - 1):
            if vals[i] * vals[i + 1] < 0:
                r = brentq(lambda x: jv(order, x), grid[i], grid[i + 1], xtol=1e-12)
                if r <= kmax - 1e-10:
                    cnt += 1
        total += cnt * harm_dim(d, l)
        l += 1
    return total

# 4.1 Verify unit ball B_1 in R^d Morse co-index across d = 2..22
print("[4.1] Unit ball B_1 in R^d at fundamental Schiffer mode k0 = j_{d/2, 1}:")
for d in [2, 3, 4, 5, 6, 8, 10, 12, 15, 19, 22]:
    nu = d / 2.0
    k_b = j_nu_1(nu)
    NN = 0; ND = 0; dim_ED = 0; dim_EN = 0
    eps = 1e-7
    l = 0
    while True:
        # Exact centrifugal lower bound: every Neumann/Dirichlet root of degree l satisfies k > sqrt(l*(l+d-2))
        k_lb = math.sqrt(l * (l + d - 2)) if l > 0 else 0.0
        if k_lb > k_b + 0.5:
            break
        order = nu + l - 1.0
        mult = harm_dim(d, l)
        lo_g = max(1e-5, k_lb - 0.1)
        n_pts = max(80, int((k_b + 0.6 - lo_g) * 40) + 100)
        grid = np.linspace(lo_g, k_b + 0.5, n_pts)
        if l == 0:
            NN += 1
        vn = l * jv(order, grid) - grid * jv(order + 1.0, grid)
        for i in range(len(grid) - 1):
            if vn[i] * vn[i + 1] < 0:
                r = brentq(lambda x: l*jv(order, x) - x*jv(order+1.0, x), grid[i], grid[i+1], xtol=1e-12)
                if r < k_b - eps: NN += mult
                elif abs(r - k_b) <= eps: dim_EN += mult
        vd = jv(order, grid)
        for i in range(len(grid) - 1):
            if vd[i] * vd[i + 1] < 0:
                r = brentq(lambda x: jv(order, x), grid[i], grid[i+1], xtol=1e-12)
                if r < k_b - eps: ND += mult
                elif abs(r - k_b) <= eps: dim_ED += mult
        l += 1
    ind_p = NN - ND - dim_ED
    assert dim_EN == 1 and dim_ED == d and ND == 1
    assert ind_p >= d
    if d == 2:
        assert ind_p == d
    else:
        assert ind_p >= (d - 1) * (d + 2) // 2 > d
    print(f"    d={d:2d}: k0={k_b:9.6f}, N_N-={NN:7d}, N_D-={ND}, dim_ED={dim_ED:2d}, dim_EN={dim_EN}, ind_+={ind_p:7d} (>= d={d})")

# 4.2 Verify Levine-Weinberger 1-based shift mu_{k+d} < lam_k on balls B_1 (d=2..5) & hypercubes Q_d (d=2..5)
print("\n[4.2] Levine-Weinberger 1-based shift verification (mu_{k+d} < lambda_k, sharpness at d=2,3):")
for d in [2, 3, 4, 5]:
    M_c = 10 if d <= 3 else (6 if d == 4 else 5)
    lam_q = sorted([sum(x*x for x in tup) for tup in product(range(1, M_c + 1), repeat=d)])
    mu_q  = sorted([sum(x*x for x in tup) for tup in product(range(0, M_c + 1), repeat=d)])
    assert all(mu_q[k + d - 1] < lam_q[k - 1] for k in range(1, 25))
    # Also check B_1 in R^d
    nu = d / 2.0; kmax_b = 11.0
    lam_b, mu_b = [], []
    for l in range(0, 18):
        mult = harm_dim(d, l); order = nu + l - 1.0
        grid = np.linspace(1e-5, kmax_b + 0.5, 900)
        vd = jv(order, grid)
        for i in range(len(grid) - 1):
            if vd[i] * vd[i + 1] < 0:
                r = brentq(lambda x: jv(order, x), grid[i], grid[i+1], xtol=1e-11)
                if r <= kmax_b: lam_b.extend([r*r] * mult)
        if l == 0: mu_b.append(0.0)
        vn = l*jv(order, grid) - grid*jv(order+1.0, grid)
        for i in range(len(grid) - 1):
            if vn[i] * vn[i + 1] < 0:
                r = brentq(lambda x: l*jv(order, x) - x*jv(order+1.0, x), grid[i], grid[i+1], xtol=1e-11)
                if r <= kmax_b: mu_b.extend([r*r] * mult)
    lam_b.sort(); mu_b.sort()
    nchk = min(len(lam_b), len(mu_b) - d - 2, 30)
    assert all(mu_b[k + d - 1] < lam_b[k - 1] for k in range(1, nchk + 1))
    # Confirm sharpness of +d shift at k=1 for d=2, 3 (mu_{1+d+1} > lambda_1 on B_1!)
    sharp_str = ""
    if d in (2, 3):
        assert mu_b[1 + d] > lam_b[0]
        sharp_str = f" [SHARP: mu_{{1+d}}={mu_b[d]:.4f} < lam_1={lam_b[0]:.4f} < mu_{{2+d}}={mu_b[d+1]:.4f}]"
    print(f"    [PASS] d={d}: Q_d and B_1 satisfy mu_{{k+d}} < lam_k (checked {nchk} modes){sharp_str}")

# 4.3 Irreducible Coxeter Groups W in O(d): alpha(W), Lambda^2(R^d) irreducibility, & spectral floors
def check_coxeter_group(name, d, m_max, G_roots):
    # Compute fundamental weights & worst-case orbit inradius alpha(W) = min_{j,k} (u_j . u_k)
    G_inv = np.linalg.inv(G_roots)
    assert np.all(G_inv > 1e-10), f"{name}: G^-1 not entrywise positive!"
    D_norm = np.diag(1.0 / np.sqrt(np.diag(G_inv)))
    U = D_norm @ G_inv @ D_norm
    alpha_W = float(np.min(U))

    # Build explicit reflection matrices in orthonormal coordinates using Cholesky G_roots = R^T R
    # Simple roots are columns of R (unit vectors with dot product matrix G_roots)
    R = np.linalg.cholesky(G_roots).T
    assert np.allclose(R.T @ R, G_roots, atol=1e-12)
    refls = [np.eye(d) - 2.0 * np.outer(R[:, i], R[:, i]) for i in range(d)]

    # Verify irreducibility of Lambda^2(R^d) = so(d) under W:
    # Start from the plane rotation L_P in the (alpha_0, alpha_1)-plane (the m_max bond!) and apply
    # reflections repeatedly to generate the W-invariant subspace of skew-symmetric matrices!
    a0 = R[:, 0]; a1 = R[:, 1]
    L0 = np.outer(a0, a1) - np.outer(a1, a0)
    L0 = L0 / np.linalg.norm(L0)
    basis = [L0.ravel()]
    queue = [L0]
    while queue:
        M = queue.pop(0)
        for S in refls:
            M_new = S @ M @ S.T
            v = M_new.ravel()
            # Project out existing basis
            for b in basis:
                v = v - float(v @ b) * b
            nrm = float(np.linalg.norm(v))
            if nrm > 1e-8:
                v = v / nrm
                basis.append(v)
                queue.append(v.reshape(d, d))
    dim_so_d = d * (d - 1) // 2
    assert len(basis) == dim_so_d, f"{name}: W-orbit of L_P only spanned {len(basis)}/{dim_so_d} of so(d)!"

    # Compute exact spectral floor:
    # By Courant's nodal domain theorem, L_P u vanishes on all m_max mirrors of D_{m_max},
    # giving >= 2*m_max nodal domains => N_D(mu_0^-) >= 2*m_max - 1 unconditionally!
    # Combined with the inscribed-ball Dirichlet count M_W = N_D^{B_1}(k_eff^2):
    k_wedge = j_nu_1(m_max + d / 2.0 - 1.0)
    k_eff = alpha_W * k_wedge
    M_W = count_ND_ball(d, k_eff)
    ND_floor = max(M_W, 2 * m_max - 1)
    dim_se = d * (d + 1) // 2
    mu_idx = ND_floor + dim_se + d
    print(f"    {name:6s} (d={d}, m_max={m_max}): alpha={alpha_W:.6f}, span(W.L_P)={len(basis)}/{dim_so_d} (IRRED), "
          f"j_{{m+d/2-1,1}}={k_wedge:.5f}, k_eff={k_eff:.5f}, max(N_D^B1={M_W}, 2m-1={2*m_max-1})={ND_floor:2d} => mu > mu_{{{mu_idx}}}")
    return alpha_W, M_W, mu_idx

print("\n[4.3] Generalized High-Dimensional Coxeter Group Convex Spectral Floors:")
G_B3 = np.array([[1.0, -0.5, 0.0], [-0.5, 1.0, -sqrt(2)/2], [0.0, -sqrt(2)/2, 1.0]])
G_H3 = np.array([[1.0, -cos(pi/5), 0.0], [-cos(pi/5), 1.0, -0.5], [0.0, -0.5, 1.0]])
G_D4 = np.array([[1.0, -0.5, 0.0, 0.0], [-0.5, 1.0, -0.5, -0.5], [0.0, -0.5, 1.0, 0.0], [0.0, -0.5, 0.0, 1.0]])
G_F4 = np.array([[1.0, -0.5, 0.0, 0.0], [-0.5, 1.0, -sqrt(2)/2, 0.0], [0.0, -sqrt(2)/2, 1.0, -0.5], [0.0, 0.0, -0.5, 1.0]])
G_H4 = np.array([[1.0, -cos(pi/5), 0.0, 0.0], [-cos(pi/5), 1.0, -0.5, 0.0], [0.0, -0.5, 1.0, -0.5], [0.0, 0.0, -0.5, 1.0]])
G_D5 = np.array([[1.0, -cos(pi/5)], [-cos(pi/5), 1.0]])
G_D10 = np.array([[1.0, -cos(pi/10)], [-cos(pi/10), 1.0]])

_, _, idx_D5  = check_coxeter_group("D_5",  2, 5, G_D5)
_, _, idx_D10 = check_coxeter_group("D_10", 2, 10, G_D10)
_, _, idx_B3  = check_coxeter_group("B_3",  3, 4, G_B3)
_, _, idx_H3  = check_coxeter_group("H_3",  3, 5, G_H3)
_, _, idx_D4  = check_coxeter_group("D_4",  4, 3, G_D4)
_, _, idx_F4  = check_coxeter_group("F_4",  4, 4, G_F4)
_, _, idx_H4  = check_coxeter_group("H_4",  4, 5, G_H4)
assert (idx_D5, idx_D10, idx_B3, idx_H3, idx_D4, idx_F4, idx_H4) == (15, 47, 16, 26, 19, 21, 74)

# 4.4 Guo d=19 and d=22 convex counterexample benchmarks (exact Bessel counts on B_1)
print("\n[4.4] Guo d=19 (m=29, ell=12) & d=22 (m=16, ell=8) Convex Counterexample Spectral Benchmarks:")
for d, k_sol, m_rad in [(19, 104.813746834, 29), (22, 65.839808750, 16)]:
    k_quad = j_nu_1(d / 2.0 + 1.0)
    ND_98 = count_ND_ball(d, 0.98 * k_quad)
    # Exact Bessel counts on B_1 in R^d at k_sol:
    nu = d / 2.0
    ND_ex = 0; NN_ex = 0; dim_ED_ex = 0
    l = 0
    while True:
        k_lb = math.sqrt(l * (l + d - 2)) if l > 0 else 0.0
        if k_lb > k_sol + 0.5:
            break
        order = nu + l - 1.0
        mult = harm_dim(d, l)
        lo_g = max(1e-5, k_lb - 0.1)
        n_pts = max(80, int((k_sol + 0.6 - lo_g) * 20) + 80)
        grid = np.linspace(lo_g, k_sol + 0.5, n_pts)
        vd = jv(order, grid)
        for i in range(len(grid) - 1):
            if vd[i] * vd[i + 1] < 0:
                r = brentq(lambda x: jv(order, x), grid[i], grid[i+1], xtol=1e-10)
                if r < k_sol - 1e-3: ND_ex += mult
                elif abs(r - k_sol) <= 1e-3: dim_ED_ex += mult
        if l == 0: NN_ex += 1
        vn = l*jv(order, grid) - grid*jv(order+1.0, grid)
        for i in range(len(grid) - 1):
            if vn[i] * vn[i + 1] < 0:
                r = brentq(lambda x: l*jv(order, x) - x*jv(order+1.0, x), grid[i], grid[i+1], xtol=1e-10)
                if r < k_sol - 1e-3: NN_ex += mult
        l += 1
    ind_ex = NN_ex - ND_ex - dim_ED_ex
    assert ind_ex > d and k_sol > k_quad
    print(f"    d={d} (k_sol={k_sol:.6f}, m={m_rad}):")
    print(f"      Universal convex floor: ind_+ >= {d}, dim_ED >= {2*d-1}, mu > mu_{{{3*d}}} (eq.symm: mu > mu_{{{3*d+2}}}, k_max > j_{{d/2+1,1}}={k_quad:.4f})")
    print(f"      Near-spherical pinch (rho>=0.98): N_D^B1({0.98*k_quad:.4f})={ND_98} => mu > mu_{{{ND_98 + (2*d-1) + d}}}")
    print(f"      Exact B_1 benchmark at k_sol: N_D^-={ND_ex:.4e}, N_N^-={NN_ex:.4e}, ind_+={ind_ex:.4e}")

print("\n" + "=" * 80)
print(f"ALL ASSERTIONS PASSED WITH EXIT CODE 0 (elapsed: {time.time() - t_start:.2f}s)")
print("=" * 80)
