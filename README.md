# The Pompeiu / Schiffer Problem & Generalized Post-Counterexample Program — Proofs & Lean 4.16.0 Formalization

[![Lean 4.16.0](https://img.shields.io/badge/Lean-v4.16.0%20(Pure%20Init)-blue.svg)](./lean-toolchain)
[![Sorry Count](https://img.shields.io/badge/sorryAx-0-brightgreen.svg)](./Pompeiu_Complete_Formalization.lean)
[![Audited Theorems](https://img.shields.io/badge/%23print%20axioms-128%20theorems%20(77%20zero--axiom)-brightgreen.svg)](./Pompeiu_Complete_Formalization.lean)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](./LICENSE)

**庞佩乌问题（Pompeiu Problem）、Schiffer 过定特征值问题与广义后反例纲领：完整自然语言证明专著与零外部依赖 Lean 4.16.0 形式化验证库。**

> **Epistemic Honesty & Unrefereed Research Notice / 认识论诚实声明**
> - The classical 1929 Pompeiu Conjecture (and 1954 Schiffer Conjecture) was disproved in the 2026 literature (Colbrook–Stepaniants `arXiv:2608.01579`, 2D non-convex $D_{10}$; Jizhou Guo `arXiv:2609.35419`, $d \ge 19$ strictly convex).
> - All new analytical theorems, pure `mpmath.iv` interval-arithmetic computer-assisted proofs (CAPs), numerical constructions, and the Lean 4.16.0 formalization library in this repository are **independent, unrefereed research outputs** produced in an AI-assisted mathematical research session. Every result is strictly graded into four epistemic tiers (**`[PROVED RIGOROUSLY]`**, **`[RIGOROUS mpmath.iv CAP]`**, **`[NUMERICALLY & SYMBOLICALLY VERIFIED (not CAP)]`**, and **`[GENUINELY OPEN]`**), and all remaining deep open problems are explicitly demarcated in Part VII (§7.3) of the monograph.

---

## Repository Contents / 仓库结构

| Path | Description |
| :--- | :--- |
| [**`Pompeiu_Complete_Proofs_Monograph.md`**](./Pompeiu_Complete_Proofs_Monograph.md) | 完整自然语言证明专著（中文 + LaTeX，全七编），涵盖 1929–2026 背景、定理 C1–C3、CAP-1/3/4A/4B/5/5B/6A、Stage B1–B2、Frontiers F1–F5 及广义后反例纲领 G1–G7 的完整定理与证明。 |
| [**`Pompeiu_Complete_Formalization.lean`**](./Pompeiu_Complete_Formalization.lean) | **单文件自包含** Lean 4.16.0 形式化验证库（**7,955 行**，纯 `Init` 零 Mathlib 依赖），整合全部 22 个模块与 **128 条 `#print axioms` 审计主定理**（其中 **77 条公理集严格为空 `[]`**）。 |
| [**`lean_formalization/`**](./lean_formalization/) | 等价的模块化 Lake 工程（`Pompeiu.lean` + `Pompeiu/*.lean` 共 22 个子模块，`lakefile.toml` + `lean-toolchain`）。 |
| [**`.github/workflows/lean-ci.yml`**](./.github/workflows/lean-ci.yml) | GitHub Actions 自动验证工作流：在 Lean `v4.16.0` 下同时编译单文件与模块化工程，并自动断言 `0` 个 `sorryAx`、`0` 个警告、128 条公理审计全通过。 |

---

## Quick Verification in Lean 4.16.0 / 一键复现形式化核验

Because this formalization uses **pure Lean 4.16.0 `Init` with ZERO Mathlib dependency**, verification takes only seconds after installing `elan` (`leanprover/lean4:v4.16.0`):

### 1. Direct Single-File Verification (Zero Build System Required)
```bash
lean -DautoImplicit=false Pompeiu_Complete_Formalization.lean
```
Expected result: exit code `0`, **128** `#print axioms` lines (of which **77** report `does not depend on any axioms`), **0** `sorryAx`, **0** warnings, **0** custom axioms.

### 2. Modular Lake Build
```bash
cd lean_formalization
lake build
```

---

## Highlights of Covered Results / 核心成果速览

1. **Complete Pure-Boundary Criterion & Moduli Space Theory (Parts I–II: C1–C2, G1.1–G1.2)**:
   - Zero-unknown-function outgoing double-layer potential criterion $\mathcal{W}_k(\partial\Omega) \equiv \frac{1}{2}$ (Theorem C1), universal ball isolation in all dimensions $d \ge 2$ via Siegel (1929), and No-Local-Curvature-Jet meta-theorem (Theorem C2).
   - Universal Pohozaev mass identity $\int_\Omega u^2\,dx = \frac{d}{2}\operatorname{Vol}(\Omega)$ and exact volume–eigenvalue conservation $\frac{d}{dt}(\mu\,\operatorname{Vol}^{2/d}) \equiv 0$ (Theorem G1.1).
   - Zero-derivative-loss Two-Chart Partial Legendre Collar & Transmission Action Functional proving real-analytic Kuranishi stratification, uniform-band finiteness of connected components & eigenvalues, and exact cubic obstruction $c_3 = -(\mu^*)^2\int h_1^3$ (Theorem G1.2).
2. **Euclidean Counterexamples: Strictly Convex 2D Isolation, Unconditional Infinitely Many 2D Families, & Chiral $\operatorname{Sym}=\{I\}$ Theory (Part III: CAP-3/4/5/5B, F2, F3, G2B, G3)**:
   - **CAP-5 + CAP-5B**: Pure `mpmath.iv` proof of the **strictly convex 2D Euclidean counterexample $\Omega_{D_{182}}^*$** ($\min_{\partial\Omega}\kappa \ge +0.350255 > 0$) AND full **94-irrep / 184-subspace** certification $\dim E_{\mu^*}^{\mathrm{Dir}}(\Omega_{D_{182}}^*) = 3$ ($4.39\times 10^{39}\times$ Weyl margin $\implies \Omega_{D_{182}}^* \in \mathcal{M}_0(2)$ rigidly isolated with zero symmetries assumed).
   - **F3**: Unconditional (zero CAP, zero conjectures) proof of infinitely many pairwise non-similar $C^\omega$ simply connected 2D counterexamples — one $\Omega_N^*$ ($\operatorname{Sym} = D_N$) for **every** integer $N \ge N_1$ ($\beta_{\mathrm{crit}} = 0 < \theta_{\mathrm{all}\text{-}N} = \frac{1}{3} < \theta_{\mathrm{inf}} = 1$).
   - **F2 & G3**: Multi-mode chiral symmetry-breaking theory (4-AP & Non-AP $6\times 6 \to 4\times 4$ exact symmetric linearization, scale-invariant Debye convexity barrier $\pi^2/2 > 4.93$, exact $3\times 3$ Euclidean Noether-bordered CAP-7 elimination), macroscopically all-phase-locked pure-3-gauge $\operatorname{Sym}(\Omega)=\{I\}$ enantiomer pairs at $m=27$ ($k^*\approx 85.60$, 48-dps certified open-ball $\operatorname{Sym}=\{I\}$), and the first strictly convex zero-rotational-symmetry 2D counterexample $\Omega_{D_1}^{(63,109)}$ ($k^* \approx 632.24$, 48-dps certified $\min\kappa \ge +0.59778 > 0$).
3. **Global Spectral Distribution & Unconstrained Low/High-Dim Floors (Part IV: B1a, B1b, F4, G5)**:
   - Unconditional 2D exclusion of all $\mu_2 \dots \mu_7$ (Theorem G5.1), planar nodal-graph exclusion of $\mu_8$ for all $\ge 6$-normal domains & $\mu > \mu_{N+5}$ for $C_N$ ($N\ge 3$) (Theorem G5.2), and via the $(d+2)$-dimensional Krein–Rutman Channel Isospectrality Lemma (Lemma G5.3B), **unconditional non-convex $\mu > \mu_{3d}$ for ALL $d \ge 6$** (Theorem G5.3).
4. **Broad Function Classes, Transcendental Sakai Cusps, & Minimal Boundary Regularity (Part V: B2a, G4, G7)**:
   - Finite Radon measures, sharp weighted $L^p_\alpha$ threshold $\alpha_c = p\frac{n-1}{2} - n$, order-1 $\ker_{\mathcal{S}'}$ simplicity vs two-shell $\nu_0=2$ counterexample (Theorem B2a.1).
   - Global exclusion of **all** non-linear entire (arbitrary order $0 \le \rho \le \infty$) and non-Möbius meromorphic conformal domains (smooth or with Sakai half-integer inward cusps) (Theorem G4.1).
   - Complete exclusion of both compact and open positive-measure **Osgood Jordan domains** (Theorem G7.2), and zero-sign exclusion of **all** regular open domains with single-point $\limsup\beta_\infty > 0$ or $\dim_P(\partial\Omega) > n-1$ (Theorem G7.3).
5. **Non-Euclidean Constant-Curvature, Compact Lie Groups, & Higher-Rank Symmetric Spaces (Part VI: CAP-1, B2b, F5, G6)**:
   - $\mathbb{S}^2$ CAP-1, $\mathbb{H}^2$ finite-amplitude strictly horocyclically convex CAP-6A, $\mathbb{H}^3$ families, $SU(2)$ vs $SO(3)$ 3-adic covering separation, and four-geometry $L^p$ ordering.
   - Universal $K$-invariant failure in all rank $r \ge 1$ non-compact symmetric spaces, 5-step $\lambda$-space Paley–Wiener–Chevalley division & exact Koszul equivalence, **58-dps 2D Krawczyk CAPs for four families of connected, $6$-connected, $C^\omega$, genuinely non-$K$-invariant (including zero-symmetry!) counterexamples in irreducible $SL(3,\mathbb{C})/SU(3)$**, and 44-dps disproof of rank-2 integer two-ball $\{B_1, B_2\}$ Pompeiu (Theorems G6.1–G6.4).

---

## License

MIT License — see [`LICENSE`](./LICENSE).
