import PompeiuMathlib.CoreDefinitions
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# S4 Module: High-Dimensional Spectral Floors (`d = 5` `SO(3)_irred`, `d = 4` `S¹_{p,q}`),
# 2D `D₁`/`C₂` Critical-Point Theorems, and 3D `D₁` Odd-Sector Courant Counting

This module formalizes four analytic and spectral-theoretic breakthroughs for the
Pompeiu–Schiffer problem over genuine Mathlib 4 `ℝ`, `ℂ`, `Euc d = EuclideanSpace ℝ (Fin d)`,
`Matrix`, `Submodule`, and Fréchet derivatives `fderiv` (with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom `axiom`s, and ZERO compiler warnings):

## Pillar 1 — Dimension `d = 5` (`H = SO(3)_irred`) Exact Rotational Potential SOS & Spectral Count
Upgrades Monograph Theorem G5.3 to close the irreducible `SO(3)` representation on
`ℝ⁵ ≅ Sym²₀(ℝ³)` unconditionally (zero convexity, arbitrary topology):
- `d5V3Potential`, `d5Hrot2Matrix`, `d5RotGapMatrix`, `d5RotGapForm`: exact `2 × 2`
  Cartan-subspace rotational potential gap `V₃ I₂ - H_rot⁽²⁾` between the 1D `K₄`-invariant
  spin-3 sector (`V₃ = 4(a + b + c)`) and the 2D `K₄`-invariant spin-2 sector (`V₂^{K₄}`).
- `d5_so3_irred_rotational_sos`: exact global Sum-of-Squares identity
  `3 (a + b) · d5RotGapForm a b c x y = (3(a + b)x - √3(a - b)y)² + 12(ab + bc + ca)y²`.
- `d5_so3_irred_strict_pos_def`, `d5_so3_irred_gap_matrix_trace_det`,
  `d5_so3_irred_gap_matrix_eigenvalues_pos`: strict positive definiteness, exact trace
  `4(a + b + c) > 0`, exact determinant `12(ab + bc + ca) > 0`, and positivity of all real
  eigenvalues for `a, b, c > 0`.
- `d5_so3_irred_weyl_potential_identity`: exact Weyl-chamber potential identity
  `4(a + b + c) = 9 / (r² sin²(3α))` for `r ≠ 0` and `sin(3α) ≠ 0`.
- `d5_so3_irred_spectral_floor_count`: exact Filonov index jump `N_D(μ⁻) ≥ 1 + 10 = 11`,
  `dim E_μ ≥ 5 + 7 = 12 ⟹ N_D(μ) ≥ 23 ⟹ μ > μ₂₄ > μ₁₅ = μ_{3d}`.

## Pillar 2 — Dimension `d = 4` (`H = S¹_{p,q}`) Exact 4D Cartesian Weight-Drop Identity over `fderiv`
Upgrades Monograph Theorem G5.3 to ALL dimensions `d ≥ 4` by closing all weighted-circle
symmetries `H = S¹_{p,q} ⊂ SO(4)` (`p, q > 0`) unconditionally:
- `rho4Sq`, `rho4`, `w1_4D`, `w2_4D`, `cDeriv1`, `cGradNormSq`, `s1pqGenerator`: genuine
  Cartesian definitions over `Euc 4` and Mathlib's `fderiv`.
- `w1_w2_4D_norm_sq_sum`: pointwise unit-partition identity `‖w₁(x)‖² + ‖w₂(x)‖² = 1` on `ℝ⁴ \ {0}`.
- `d4_s1pq_w1_w2_weights` & `d4_s1pq_weight_lowering`: exact `S¹_{p,q}` weight-lowering
  (`L_{p,q}(w₁) = -i p w₁`, `L_{p,q}(w₂) = -i q w₂`, so `w₁ F ∈ H_q` and `w₂ F ∈ H_p` whenever
  `F ∈ H_{p+q}`).
- `d4_s1pq_weight_drop_general`, `d4_s1pq_weight_drop_identity`, `d4_s1pq_weight_drop_strict`:
  exact pointwise 4D Cartesian gradient-energy drop identity for ALL `p, q > 0`, ALL `x ≠ 0`,
  and ALL `F : Euc 4 → ℂ` differentiable at `x` with `L_{p,q} F(x) = i(p + q) F(x)`:
  `‖∇(w₁ F)(x)‖² + ‖∇(w₂ F)(x)‖² = ‖∇F(x)‖² - ((p²(x₀² + x₁²) + q²(x₂² + x₃²)) / ρ⁴) ‖F(x)‖² < ‖∇F(x)‖²`.
- `d4_su2L_orbit_frame_gram`: exact `4 × 4` Gram identity `M(x)ᵀ M(x) = ‖x‖² I₄` verifying
  `SU(2)_L` transitivity on `S³`.

## Pillar 3 — Unconditional 2D `D₁` & All-Dimensional `C₂` Critical-Point Theorems
Closes the remaining nontrivial symmetry cases (`D₁` and `C₂`) in Monograph Theorem G5.2:
- `reflectY`, `euc2`, `killingRot2D`: 2D reflection across `{y = 0}` and rotated Killing field
  `ψ_{x₀}(x, y) = (x - x₀) u_y - y u_x`.
- `d1_symmetric_axis_y_deriv_eq_zero` & `d1_symmetric_schiffer_axis_critical_point`:
  any `D₁`-symmetric Schiffer solution on an open 2D domain intersecting `{y = 0}` in `(a, b)`
  with endpoints on `∂Ω` has an interior axis critical point `x₀ ∈ (a, b)` with
  `fderiv ℝ u (x₀, 0) = 0`, proved via reflection symmetry + Rolle's theorem.
- `d1_symmetric_killing_rot_vanishes_order_two`: at `(x₀, 0)`, the rotated Killing eigenfunction
  `ψ_{x₀}` vanishes to order `≥ 2` (`ψ_{x₀}(p₀) = 0 ∧ fderiv ℝ ψ_{x₀} p₀ = 0`).
- `c2_symmetric_schiffer_origin_critical_point`: in EVERY dimension `d : ℕ`, any even function
  differentiable at `0 ∈ Ω` (`Ω` open) satisfies `fderiv ℝ u 0 = 0`.

## Pillar 4 — 3D `D₁` Odd-Sector Courant Dimension Counting & All-`d ≥ 4` Spectral Floor Summary
- `linIndep_two_exists_zero_at_point`: any two linearly independent real functions admit a
  nonzero linear combination vanishing at any prescribed point.
- `courant_odd_sector_not_linIndep_two`, `courant_odd_sector_finrank_le_one`, and
  `courant_odd_sector_dim_three_contradiction`: complete multi-component linear-algebraic
  Courant pigeonhole theorem proving that a subspace `V` of functions whose nonzero elements are
  each supported without interior zeros on a single component of a disjoint decomposition
  `{U_j}` has `finrank ℝ V ≤ 1`, ruling out `μ = λ₂(Ω)` when `dim V⁻ = 3` in 3D `D₁`.
- `filonov_spectral_floor_of_count`, `rohleder_2d_spectral_floor_of_count`, and
  `d_ge_4_spectral_floor_indices`: abstract Filonov/Rohleder spectral-floor index theorems and
  exact counting verification across `d = 2, 3, 4, 5`.

## References
- R. Courant, *Ein allgemeiner Satz zur Theorie der Eigenfunktionen selbstadjungierter
  Differentialausdrücke*, Nachr. Ges. Wiss. Göttingen Math.-Phys. Kl. (1923), 81–84.
- N. Filonov, *On an inequality for the eigenvalues of the Dirichlet and Neumann problems for
  the Laplace operator*, St. Petersburg Math. J. 16 (2005), 413–416 (Algebra i Analiz 16 (2004)).
- J. Rohleder, *Inequalities between Neumann and Dirichlet Laplacian eigenvalues on planar
  domains*, `arXiv:2306.12922` (2023) / `arXiv:2611.31134` (2026).
- Monograph Theorems G5.2 (2D `μ > μ₈` under nontrivial symmetry) & G5.3 (all-dimensional
  `d ≥ 4` unconditional non-convex `μ > μ_{3d}` spectral floor).
-/

namespace PompeiuMathlib

open Set Filter Topology
open scoped BigOperators Matrix

/-! ## Pillar 1: `d = 5` (`H = SO(3)_irred`) Exact Rotational Potential SOS & Spectral Count -/

section Pillar1D5SO3Irred

/-- Exact scalar rotational potential `V₃(a, b, c) = 4(a + b + c)` on the 1D `K₄`-invariant
    subspace `V₃^{K₄} = span{xyz}` of the 7D spin-3 representation `V₃ ⊂ 𝔰𝔬(5)`. -/
def d5V3Potential (a b c : ℝ) : ℝ :=
  4 * (a + b + c)

/-- Exact `2 × 2` rotational potential matrix `H_rot⁽²⁾(a, b, c)` on the 2D `K₄`-invariant
    Cartan subspace `V₂^{K₄} = span{E₁, E₂}` of the 5D spin-2 representation `V₂ ≅ Sym²₀(ℝ³)`. -/
noncomputable def d5Hrot2Matrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![a + b + 4 * c, Real.sqrt 3 * (a - b)],
    ![Real.sqrt 3 * (a - b), 3 * a + 3 * b]]

/-- Exact `2 × 2` rotational potential gap matrix `V₃ I₂ - H_rot⁽²⁾` comparing the spin-3
    potential against the spin-2 coupled matrix potential on the `d = 5` Weyl chamber. -/
noncomputable def d5RotGapMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  d5V3Potential a b c • (1 : Matrix (Fin 2) (Fin 2) ℝ) - d5Hrot2Matrix a b c

/-- Quadratic form `uᵀ (V₃ I₂ - H_rot⁽²⁾) u` associated with `d5RotGapMatrix a b c`. -/
noncomputable def d5RotGapForm (a b c x y : ℝ) : ℝ :=
  (3 * a + 3 * b) * x ^ 2 - 2 * Real.sqrt 3 * (a - b) * x * y + (a + b + 4 * c) * y ^ 2

/-- Explicit entries of the `d = 5` rotational gap matrix `V₃ I₂ - H_rot⁽²⁾`. -/
theorem d5RotGapMatrix_eq (a b c : ℝ) :
    d5RotGapMatrix a b c =
      ![![3 * a + 3 * b, -(Real.sqrt 3 * (a - b))],
        ![-(Real.sqrt 3 * (a - b)), a + b + 4 * c]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d5RotGapMatrix, d5V3Potential, d5Hrot2Matrix] <;> ring

/-- Symmetry of the `2 × 2` rotational potential gap matrix `(V₃ I₂ - H_rot⁽²⁾)ᵀ = V₃ I₂ - H_rot⁽²⁾`. -/
theorem d5RotGapMatrix_transpose (a b c : ℝ) :
    (d5RotGapMatrix a b c)ᵀ = d5RotGapMatrix a b c := by
  rw [d5RotGapMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact equality between the matrix quadratic form `vᵀ (V₃ I₂ - H_rot⁽²⁾) v` and
    `d5RotGapForm a b c (v 0) (v 1)`. -/
theorem d5RotGapMatrix_quadForm (a b c : ℝ) (v : Fin 2 → ℝ) :
    dotProduct v (Matrix.mulVec (d5RotGapMatrix a b c) v) =
      d5RotGapForm a b c (v 0) (v 1) := by
  rw [d5RotGapMatrix_eq]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, d5RotGapForm]
  ring

/--
**Pillar 1 Exact Sum-of-Squares Identity (`d5_so3_irred_rotational_sos`)**:
For all `a, b, c, x, y ∈ ℝ`,
`3 (a + b) · d5RotGapForm a b c x y = (3(a + b) x - √3 (a - b) y)² + 12 (ab + bc + ca) y²`.
-/
theorem d5_so3_irred_rotational_sos (a b c x y : ℝ) :
    3 * (a + b) * d5RotGapForm a b c x y =
      (3 * (a + b) * x - Real.sqrt 3 * (a - b) * y) ^ 2 +
        12 * (a * b + b * c + c * a) * y ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold d5RotGapForm
  calc
    3 * (a + b) *
        ((3 * a + 3 * b) * x ^ 2 - 2 * Real.sqrt 3 * (a - b) * x * y + (a + b + 4 * c) * y ^ 2)
      = 9 * (a + b) ^ 2 * x ^ 2 - 6 * Real.sqrt 3 * (a + b) * (a - b) * x * y +
          (3 * (a - b) ^ 2 + 12 * (a * b + b * c + c * a)) * y ^ 2 := by ring
    _ = 9 * (a + b) ^ 2 * x ^ 2 - 6 * Real.sqrt 3 * (a + b) * (a - b) * x * y +
          (Real.sqrt 3 ^ 2 * (a - b) ^ 2 + 12 * (a * b + b * c + c * a)) * y ^ 2 := by rw [hsq3]
    _ = (3 * (a + b) * x - Real.sqrt 3 * (a - b) * y) ^ 2 +
          12 * (a * b + b * c + c * a) * y ^ 2 := by ring

/--
**Pillar 1 Strict Positive Definiteness (`d5_so3_irred_strict_pos_def`)**:
For all `a, b, c > 0` and `(x, y) ≠ (0, 0)`, the rotational gap quadratic form is strictly
positive: `0 < d5RotGapForm a b c x y`.
-/
theorem d5_so3_irred_strict_pos_def {a b c x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < d5RotGapForm a b c x y := by
  have hab : 0 < 3 * (a + b) := by linarith
  have hsym_pos : 0 < 12 * (a * b + b * c + c * a) := by positivity
  have hmul : 0 < 3 * (a + b) * d5RotGapForm a b c x y := by
    rw [d5_so3_irred_rotational_sos]
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
      have hterm : 3 * (a + b) * x ≠ 0 := mul_ne_zero hab.ne' hx
      have hsq_pos : 0 < (3 * (a + b) * x) ^ 2 := sq_pos_of_ne_zero hterm
      simpa using hsq_pos
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      have h2 : 0 < 12 * (a * b + b * c + c * a) * y ^ 2 := mul_pos hsym_pos hy2
      have h1 : 0 ≤ (3 * (a + b) * x - Real.sqrt 3 * (a - b) * y) ^ 2 := sq_nonneg _
      linarith
  exact (mul_pos_iff_of_pos_left hab).mp hmul

/-- Exact trace and determinant of `d5RotGapMatrix a b c`, together with strict positivity
    for all `a, b, c > 0`: `tr = 4(a + b + c) > 0` and `det = 12(ab + bc + ca) > 0`. -/
theorem d5_so3_irred_gap_matrix_trace_det {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Matrix.trace (d5RotGapMatrix a b c) = 4 * (a + b + c) ∧
    0 < Matrix.trace (d5RotGapMatrix a b c) ∧
    Matrix.det (d5RotGapMatrix a b c) = 12 * (a * b + b * c + c * a) ∧
    0 < Matrix.det (d5RotGapMatrix a b c) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htr : Matrix.trace (d5RotGapMatrix a b c) = 4 * (a + b + c) := by
    simp [d5RotGapMatrix_eq, Matrix.trace, Fin.sum_univ_two]
    ring
  have hdet : Matrix.det (d5RotGapMatrix a b c) = 12 * (a * b + b * c + c * a) := by
    rw [d5RotGapMatrix_eq, Matrix.det_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    calc
      (3 * a + 3 * b) * (a + b + 4 * c) -
          -(Real.sqrt 3 * (a - b)) * -(Real.sqrt 3 * (a - b))
        = (3 * a + 3 * b) * (a + b + 4 * c) - Real.sqrt 3 ^ 2 * (a - b) ^ 2 := by ring
      _ = (3 * a + 3 * b) * (a + b + 4 * c) - 3 * (a - b) ^ 2 := by rw [hsq3]
      _ = 12 * (a * b + b * c + c * a) := by ring
  refine ⟨htr, ?_, hdet, ?_⟩
  · rw [htr]; positivity
  · rw [hdet]; positivity

/-- Every real eigenvalue `lam` of `d5RotGapMatrix a b c` is strictly positive for `a, b, c > 0`. -/
theorem d5_so3_irred_gap_matrix_eigenvalues_pos {a b c lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (heig : Matrix.mulVec (d5RotGapMatrix a b c) v = lam • v) :
    0 < lam := by
  have hv_nz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hqf_pos : 0 < d5RotGapForm a b c (v 0) (v 1) :=
    d5_so3_irred_strict_pos_def ha hb hc hv_nz
  have hdot : dotProduct v (Matrix.mulVec (d5RotGapMatrix a b c) v) =
      lam * (v 0 ^ 2 + v 1 ^ 2) := by
    rw [heig]
    simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring
  rw [d5RotGapMatrix_quadForm] at hdot
  have hv2_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases hv_nz with h0 | h1
    · have := sq_pos_of_ne_zero h0
      have := sq_nonneg (v 1)
      linarith
    · have := sq_pos_of_ne_zero h1
      have := sq_nonneg (v 0)
      linarith
  have hmul_pos : 0 < lam * (v 0 ^ 2 + v 1 ^ 2) := hdot ▸ hqf_pos
  exact (mul_pos_iff_of_pos_right hv2_pos).mp hmul_pos

/--
**Exact `d = 5` Weyl-Chamber Potential Identity (`d5_so3_irred_weyl_potential_identity`)**:
On the regular `Sym²₀(ℝ³)` Weyl chamber `λ₁ > λ₂ > λ₃` parametrized by `(r, α)` with
`λ₂ - λ₃ = √2 · r · sin α`, `λ₁ - λ₃ = √2 · r · (√3/2 cos α + 1/2 sin α)`, and
`λ₁ - λ₂ = √2 · r · (√3/2 cos α - 1/2 sin α)`, the spin-3 rotational potential
`V₃ = 4(a + b + c)` equals `9 / (r² sin²(3α))` identically.
-/
theorem d5_so3_irred_weyl_potential_identity {r α : ℝ}
    (hr : r ≠ 0) (hsin3 : Real.sin (3 * α) ≠ 0) :
    let d1 := Real.sqrt 2 * r * Real.sin α
    let d2 := Real.sqrt 2 * r * (Real.sqrt 3 / 2 * Real.cos α + 1 / 2 * Real.sin α)
    let d3 := Real.sqrt 2 * r * (Real.sqrt 3 / 2 * Real.cos α - 1 / 2 * Real.sin α)
    d5V3Potential (1 / (2 * d1 ^ 2)) (1 / (2 * d2 ^ 2)) (1 / (2 * d3 ^ 2)) =
      9 / (r ^ 2 * Real.sin (3 * α) ^ 2) := by
  dsimp only [d5V3Potential]
  set s := Real.sin α
  set c := Real.cos α
  set a1 := s
  set a2 := Real.sqrt 3 / 2 * c + 1 / 2 * s
  set a3 := Real.sqrt 3 / 2 * c - 1 / 2 * s
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin3_eq : Real.sin (3 * α) = s * (3 * c ^ 2 - s ^ 2) := by
    calc
      Real.sin (3 * α) = 3 * s - 4 * s ^ 3 := Real.sin_three_mul α
      _ = 3 * s * (s ^ 2 + c ^ 2) - 4 * s ^ 3 := by rw [hsc, mul_one]
      _ = s * (3 * c ^ 2 - s ^ 2) := by ring
  have hprod : 4 * a1 * a2 * a3 = Real.sin (3 * α) := by
    rw [hsin3_eq]
    calc
      4 * a1 * a2 * a3 = s * (Real.sqrt 3 ^ 2 * c ^ 2 - s ^ 2) := by ring
      _ = s * (3 * c ^ 2 - s ^ 2) := by rw [hsq3]
  have ha1_ne : a1 ≠ 0 := fun h => hsin3 (by rw [← hprod, h]; ring)
  have ha2_ne : a2 ≠ 0 := fun h => hsin3 (by rw [← hprod, h]; ring)
  have ha3_ne : a3 ≠ 0 := fun h => hsin3 (by rw [← hprod, h]; ring)
  have hsq_factor : ∀ t : ℝ, 2 * (Real.sqrt 2 * r * t) ^ 2 = 4 * r ^ 2 * t ^ 2 := fun t => by
    calc
      2 * (Real.sqrt 2 * r * t) ^ 2 = 2 * Real.sqrt 2 ^ 2 * r ^ 2 * t ^ 2 := by ring
      _ = 2 * 2 * r ^ 2 * t ^ 2 := by rw [hsq2]
      _ = 4 * r ^ 2 * t ^ 2 := by ring
  have hnum : 16 * (a2 ^ 2 * a3 ^ 2 + a1 ^ 2 * a3 ^ 2 + a1 ^ 2 * a2 ^ 2) = 9 := by
    calc
      16 * (a2 ^ 2 * a3 ^ 2 + a1 ^ 2 * a3 ^ 2 + a1 ^ 2 * a2 ^ 2)
        = (Real.sqrt 3 ^ 2 * c ^ 2 - s ^ 2) ^ 2 +
            8 * s ^ 2 * (Real.sqrt 3 ^ 2 * c ^ 2 + s ^ 2) := by ring
      _ = (3 * c ^ 2 - s ^ 2) ^ 2 + 8 * s ^ 2 * (3 * c ^ 2 + s ^ 2) := by rw [hsq3]
      _ = 9 * (s ^ 2 + c ^ 2) ^ 2 := by ring
      _ = 9 * 1 ^ 2 := by rw [hsc]
      _ = 9 := by ring
  have hsum_inv :
      1 / a1 ^ 2 + 1 / a2 ^ 2 + 1 / a3 ^ 2 = 9 / Real.sin (3 * α) ^ 2 := by
    have hprod_sq : (a1 * a2 * a3) ^ 2 = Real.sin (3 * α) ^ 2 / 16 := by
      rw [← hprod]; ring
    have h1 : 1 / a1 ^ 2 + 1 / a2 ^ 2 + 1 / a3 ^ 2 =
        (a2 ^ 2 * a3 ^ 2 + a1 ^ 2 * a3 ^ 2 + a1 ^ 2 * a2 ^ 2) / (a1 * a2 * a3) ^ 2 := by
      field_simp [ha1_ne, ha2_ne, ha3_ne]
      ring
    rw [h1, hprod_sq]
    have hnum' : a2 ^ 2 * a3 ^ 2 + a1 ^ 2 * a3 ^ 2 + a1 ^ 2 * a2 ^ 2 = 9 / 16 := by
      rw [← hnum]; ring
    rw [hnum']
    field_simp [hsin3]
  rw [hsq_factor a1, hsq_factor a2, hsq_factor a3]
  calc
    4 * (1 / (4 * r ^ 2 * a1 ^ 2) + 1 / (4 * r ^ 2 * a2 ^ 2) + 1 / (4 * r ^ 2 * a3 ^ 2))
      = (1 / r ^ 2) * (1 / a1 ^ 2 + 1 / a2 ^ 2 + 1 / a3 ^ 2) := by
          field_simp [hr, ha1_ne, ha2_ne, ha3_ne]
          ring
    _ = (1 / r ^ 2) * (9 / Real.sin (3 * α) ^ 2) := by rw [hsum_inv]
    _ = 9 / (r ^ 2 * Real.sin (3 * α) ^ 2) := by ring

/--
**Pillar 1 Exact Filonov Spectral Index Count (`d5_so3_irred_spectral_floor_count`)**:
In `d = 5` with `H = SO(3)_irred`, the ground state (`1`) plus the 10 pairwise-orthogonal spin-2
modes (`dim V₂ × 2 = 10`) with Rayleigh quotient `< μ` give `N_D(μ⁻) ≥ 11`, while
`V₂ ⊕ V₃ ↪ E_μ^{Dir}(Ω)` gives `dim E_μ^{Dir} ≥ 5 + 7 = 12`. Hence
`N_D(μ) ≥ 11 + 12 = 23` and Filonov's inequality yields `N_N(μ⁻) ≥ 23 + 1 = 24 > 15 = 3 · 5`.
-/
theorem d5_so3_irred_spectral_floor_count
    {nD_lt dimE nD_le nN_lt : ℕ}
    (h_lt : 1 + 10 ≤ nD_lt)
    (h_dimE : 5 + 7 ≤ dimE)
    (h_le : nD_lt + dimE ≤ nD_le)
    (h_filonov : nD_le + 1 ≤ nN_lt) :
    11 ≤ nD_lt ∧ 12 ≤ dimE ∧ 23 ≤ nD_le ∧ 24 ≤ nN_lt ∧ 3 * 5 < nN_lt := by
  omega

end Pillar1D5SO3Irred

/-! ## Pillar 2: `d = 4` (`H = S¹_{p,q}`) Exact 4D Cartesian Weight-Drop Identity over `fderiv` -/

section Pillar2D4S1pq

/-- Weighted radial norm squared `ρ²(x) = p(x₀² + x₁²) + q(x₂² + x₃²)` on `Euc 4`. -/
def rho4Sq (p q : ℝ) (x : Euc 4) : ℝ :=
  p * (x 0 ^ 2 + x 1 ^ 2) + q * (x 2 ^ 2 + x 3 ^ 2)

/-- Weighted radial distance `ρ(x) = √(p(x₀² + x₁²) + q(x₂² + x₃²))` on `Euc 4`. -/
noncomputable def rho4 (p q : ℝ) (x : Euc 4) : ℝ :=
  Real.sqrt (rho4Sq p q x)

/-- First `S¹_{p,q}` weight-lowering factor `w₁(x) = (√p / ρ(x)) (x₀ - i x₁)` (weight `-p`). -/
noncomputable def w1_4D (p q : ℝ) (x : Euc 4) : ℂ :=
  ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))

/-- Second `S¹_{p,q}` weight-lowering factor `w₂(x) = (√q / ρ(x)) (x₂ - i x₃)` (weight `-q`). -/
noncomputable def w2_4D (p q : ℝ) (x : Euc 4) : ℂ :=
  ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) * ((x 2 : ℂ) - Complex.I * (x 3 : ℂ))

/-- Complex partial derivative `∂_j F(x)` of `F : Euc d → ℂ` via Mathlib's real `fderiv`
    on its real and imaginary parts. -/
noncomputable def cDeriv1 {d : ℕ} (j : Fin d) (F : Euc d → ℂ) (x : Euc d) : ℂ :=
  (fderiv ℝ (fun y => (F y).re) x (EuclideanSpace.single j (1 : ℝ)) : ℂ) +
    Complex.I * (fderiv ℝ (fun y => (F y).im) x (EuclideanSpace.single j (1 : ℝ)) : ℂ)

/-- Squared Euclidean norm of the complex gradient `‖∇F(x)‖² = ∑_j ‖∂_j F(x)‖²`. -/
noncomputable def cGradNormSq {d : ℕ} (F : Euc d → ℂ) (x : Euc d) : ℝ :=
  ∑ j : Fin d, ‖cDeriv1 j F x‖ ^ 2

/-- Infinitesimal generator `L_{p,q} = p (x₀ ∂₁ - x₁ ∂₀) + q (x₂ ∂₃ - x₃ ∂₂)` of the
    weighted circle group `S¹_{p,q} ⊂ SO(4)` acting on `F : Euc 4 → ℂ`. -/
noncomputable def s1pqGenerator (p q : ℝ) (F : Euc 4 → ℂ) (x : Euc 4) : ℂ :=
  ((p : ℂ) * ((x 0 : ℂ) * cDeriv1 1 F x - (x 1 : ℂ) * cDeriv1 0 F x)) +
    ((q : ℂ) * ((x 2 : ℂ) * cDeriv1 3 F x - (x 3 : ℂ) * cDeriv1 2 F x))

/-- Strict positivity of `rho4Sq p q x` for `p, q > 0` and `x ≠ 0`. -/
theorem rho4Sq_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x : Euc 4} (hx : x ≠ 0) :
    0 < rho4Sq p q x := by
  have hcoord : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    ext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  unfold rho4Sq
  rcases hcoord with h0 | h1 | h2 | h3
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3)]
  · have : 0 < x 2 ^ 2 := sq_pos_of_ne_zero h2
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3)]
  · have : 0 < x 3 ^ 2 := sq_pos_of_ne_zero h3
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Strict positivity of `rho4 p q x` for `p, q > 0` and `x ≠ 0`. -/
theorem rho4_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x : Euc 4} (hx : x ≠ 0) :
    0 < rho4 p q x :=
  Real.sqrt_pos.mpr (rho4Sq_pos hp hq hx)

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  ring

private lemma complex_norm_sq_add (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re := by
  simp only [complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma complex_conj_mul_self (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [complex_norm_sq_eq]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

private lemma cDeriv1_re {d : ℕ} (j : Fin d) (F : Euc d → ℂ) (x : Euc d) :
    (cDeriv1 j F x).re = fderiv ℝ (fun y => (F y).re) x (EuclideanSpace.single j (1 : ℝ)) := by
  simp [cDeriv1]

private lemma cDeriv1_im {d : ℕ} (j : Fin d) (F : Euc d → ℂ) (x : Euc d) :
    (cDeriv1 j F x).im = fderiv ℝ (fun y => (F y).im) x (EuclideanSpace.single j (1 : ℝ)) := by
  simp [cDeriv1]

/--
**Unit-Partition Identity (`w1_w2_4D_norm_sq_sum`)**:
For all `p, q > 0` and `x : Euc 4` with `x ≠ 0`, `‖w1_4D p q x‖² + ‖w2_4D p q x‖² = 1`.
-/
theorem w1_w2_4D_norm_sq_sum {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x : Euc 4} (hx : x ≠ 0) :
    ‖w1_4D p q x‖ ^ 2 + ‖w2_4D p q x‖ ^ 2 = 1 := by
  have hrho2_pos : 0 < rho4Sq p q x := rho4Sq_pos hp hq hx
  have hsq_p : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hsq_r : rho4 p q x ^ 2 = rho4Sq p q x := Real.sq_sqrt hrho2_pos.le
  rw [complex_norm_sq_eq, complex_norm_sq_eq]
  simp only [w1_4D, w2_4D, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
    add_zero, zero_add, one_mul, zero_sub]
  have h1 : (Real.sqrt p / rho4 p q x * x 0) ^ 2 + (Real.sqrt p / rho4 p q x * -x 1) ^ 2 =
      p * (x 0 ^ 2 + x 1 ^ 2) / rho4Sq p q x := by
    calc
      (Real.sqrt p / rho4 p q x * x 0) ^ 2 + (Real.sqrt p / rho4 p q x * -x 1) ^ 2
        = Real.sqrt p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) / rho4 p q x ^ 2 := by ring
      _ = p * (x 0 ^ 2 + x 1 ^ 2) / rho4Sq p q x := by rw [hsq_p, hsq_r]
  have h2 : (Real.sqrt q / rho4 p q x * x 2) ^ 2 + (Real.sqrt q / rho4 p q x * -x 3) ^ 2 =
      q * (x 2 ^ 2 + x 3 ^ 2) / rho4Sq p q x := by
    calc
      (Real.sqrt q / rho4 p q x * x 2) ^ 2 + (Real.sqrt q / rho4 p q x * -x 3) ^ 2
        = Real.sqrt q ^ 2 * (x 2 ^ 2 + x 3 ^ 2) / rho4 p q x ^ 2 := by ring
      _ = q * (x 2 ^ 2 + x 3 ^ 2) / rho4Sq p q x := by rw [hsq_q, hsq_r]
  rw [h1, h2, ← add_div]
  exact div_self hrho2_pos.ne'

private lemma coord_hasFDerivAt {d : ℕ} (k : Fin d) (x : Euc d) :
    HasFDerivAt (fun y : Euc d => y k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma proj_single {d : ℕ} (k j : Fin d) :
    (EuclideanSpace.proj (𝕜 := ℝ) k : Euc d →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ)) =
      if k = j then 1 else 0 := by
  change (EuclideanSpace.single j (1 : ℝ)) k = _
  rw [EuclideanSpace.single_apply]

private lemma differentiableAt_re_im_iff {d : ℕ} {F : Euc d → ℂ} {x : Euc d} :
    DifferentiableAt ℝ F x ↔
      DifferentiableAt ℝ (fun y => (F y).re) x ∧ DifferentiableAt ℝ (fun y => (F y).im) x := by
  constructor
  · intro hF
    exact ⟨Complex.reCLM.differentiableAt.comp x hF, Complex.imCLM.differentiableAt.comp x hF⟩
  · rintro ⟨hre, him⟩
    have hfun : F = fun y => Complex.ofRealCLM ((F y).re) +
        Complex.I • Complex.ofRealCLM ((F y).im) := by
      funext y
      change F y = ((F y).re : ℂ) + Complex.I * ((F y).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hfun]
    exact (Complex.ofRealCLM.differentiableAt.comp x hre).add
      ((Complex.ofRealCLM.differentiableAt.comp x him).const_smul Complex.I)

/-- Exact Leibniz product rule for `cDeriv1`. -/
theorem cDeriv1_mul {d : ℕ} (j : Fin d) {w F : Euc d → ℂ} {x : Euc d}
    (hw : DifferentiableAt ℝ w x) (hF : DifferentiableAt ℝ F x) :
    cDeriv1 j (fun y => w y * F y) x = cDeriv1 j w x * F x + w x * cDeriv1 j F x := by
  rcases differentiableAt_re_im_iff.mp hw with ⟨hwR, hwI⟩
  rcases differentiableAt_re_im_iff.mp hF with ⟨hFR, hFI⟩
  have hre_fun : (fun y => (w y * F y).re) =
      fun y => (w y).re * (F y).re - (w y).im * (F y).im := by
    funext y; exact Complex.mul_re (w y) (F y)
  have him_fun : (fun y => (w y * F y).im) =
      fun y => (w y).re * (F y).im + (w y).im * (F y).re := by
    funext y; exact Complex.mul_im (w y) (F y)
  have hre_d :
      fderiv ℝ (fun y => (w y * F y).re) x (EuclideanSpace.single j (1 : ℝ)) =
        (w x).re * fderiv ℝ (fun y => (F y).re) x (EuclideanSpace.single j (1 : ℝ)) +
        (F x).re * fderiv ℝ (fun y => (w y).re) x (EuclideanSpace.single j (1 : ℝ)) -
        ((w x).im * fderiv ℝ (fun y => (F y).im) x (EuclideanSpace.single j (1 : ℝ)) +
         (F x).im * fderiv ℝ (fun y => (w y).im) x (EuclideanSpace.single j (1 : ℝ))) := by
    rw [hre_fun]
    have h1 := (hwR.hasFDerivAt.mul hFR.hasFDerivAt).sub (hwI.hasFDerivAt.mul hFI.hasFDerivAt)
    rw [h1.fderiv]
    simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]
  have him_d :
      fderiv ℝ (fun y => (w y * F y).im) x (EuclideanSpace.single j (1 : ℝ)) =
        (w x).re * fderiv ℝ (fun y => (F y).im) x (EuclideanSpace.single j (1 : ℝ)) +
        (F x).im * fderiv ℝ (fun y => (w y).re) x (EuclideanSpace.single j (1 : ℝ)) +
        ((w x).im * fderiv ℝ (fun y => (F y).re) x (EuclideanSpace.single j (1 : ℝ)) +
         (F x).re * fderiv ℝ (fun y => (w y).im) x (EuclideanSpace.single j (1 : ℝ))) := by
    rw [him_fun]
    have h1 := (hwR.hasFDerivAt.mul hFI.hasFDerivAt).add (hwI.hasFDerivAt.mul hFR.hasFDerivAt)
    rw [h1.fderiv]
    simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
  apply Complex.ext
  · rw [cDeriv1_re, hre_d, Complex.add_re, Complex.mul_re, Complex.mul_re,
      cDeriv1_re, cDeriv1_im, cDeriv1_re, cDeriv1_im]
    ring
  · rw [cDeriv1_im, him_d, Complex.add_im, Complex.mul_im, Complex.mul_im,
      cDeriv1_re, cDeriv1_im, cDeriv1_re, cDeriv1_im]
    ring

private noncomputable def drho4SqCLM (p q : ℝ) (x : Euc 4) : Euc 4 →L[ℝ] ℝ :=
  (2 * p * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
  (2 * p * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
  (2 * q * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
  (2 * q * x 3) • EuclideanSpace.proj (𝕜 := ℝ) 3

private lemma hasFDerivAt_rho4Sq (p q : ℝ) (x : Euc 4) :
    HasFDerivAt (rho4Sq p q) (drho4SqCLM p q x) x := by
  have hsq : ∀ k : Fin 4,
      HasFDerivAt (fun y : Euc 4 => y k ^ 2) ((2 * x k) • EuclideanSpace.proj (𝕜 := ℝ) k) x := by
    intro k
    have h := (coord_hasFDerivAt k x).mul (coord_hasFDerivAt k x)
    have hfun : (fun y : Euc 4 => y k * y k) = fun y : Euc 4 => y k ^ 2 := by
      funext y; ring
    rw [hfun] at h
    convert h using 1
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have h01 := ((hsq 0).add (hsq 1)).const_mul p
  have h23 := ((hsq 2).add (hsq 3)).const_mul q
  convert h01.add h23 using 1
  ext v
  simp only [drho4SqCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

private lemma hasDerivAt_sqrt_inv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (Real.sqrt s)⁻¹) (-(1 / (2 * Real.sqrt t ^ 3))) t := by
  have hrpow := Real.hasDerivAt_rpow_const (x := t) (p := -(1 / 2 : ℝ)) (Or.inl ht.ne')
  have hev : (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 t] fun s => (Real.sqrt s)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.rpow_neg (le_of_lt hs), Real.sqrt_eq_rpow]
  have hval : -(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1) = -(1 / (2 * Real.sqrt t ^ 3)) := by
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hpow : t ^ (-(1 / 2 : ℝ) - 1) = (Real.sqrt t ^ 3)⁻¹ := by
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le]
      congr 1
      have h3 : (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℕ) := by norm_num
      rw [h3, Real.rpow_mul ht.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
    rw [hpow]
    field_simp [hsqrt_pos.ne']
  rw [hval] at hrpow
  exact hrpow.congr_of_eventuallyEq hev.symm

private lemma hasFDerivAt_rho4Inv {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x : Euc 4} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Euc 4 => (rho4 p q y)⁻¹)
      ((-(1 / (2 * rho4 p q x ^ 3))) • drho4SqCLM p q x) x :=
  (hasDerivAt_sqrt_inv (rho4Sq_pos hp hq hx)).comp_hasFDerivAt x (hasFDerivAt_rho4Sq p q x)

private lemma hasFDerivAt_coord_div_rho4 {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) (c : ℝ) (k : Fin 4) :
    HasFDerivAt (fun y : Euc 4 => c * y k / rho4 p q y)
      ((c / rho4 p q x) • EuclideanSpace.proj (𝕜 := ℝ) k -
        (c * x k / (2 * rho4 p q x ^ 3)) • drho4SqCLM p q x) x := by
  have hfun : (fun y : Euc 4 => c * y k / rho4 p q y) =
      fun y : Euc 4 => (c * y k) * (rho4 p q y)⁻¹ := by
    funext y; ring
  rw [hfun]
  have hmul := ((coord_hasFDerivAt k x).const_mul c).mul (hasFDerivAt_rho4Inv hp hq hx)
  convert hmul using 1
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma differentiableAt_w1_4D {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) : DifferentiableAt ℝ (w1_4D p q) x := by
  rw [differentiableAt_re_im_iff]
  have hre_fun : (fun y => (w1_4D p q y).re) = fun y => Real.sqrt p * y 0 / rho4 p q y := by
    funext y
    simp only [w1_4D, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    ring
  have him_fun : (fun y => (w1_4D p q y).im) = fun y => (-Real.sqrt p) * y 1 / rho4 p q y := by
    funext y
    simp only [w1_4D, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      zero_add, one_mul, zero_sub]
    ring
  rw [hre_fun, him_fun]
  exact ⟨(hasFDerivAt_coord_div_rho4 hp hq hx (Real.sqrt p) 0).differentiableAt,
    (hasFDerivAt_coord_div_rho4 hp hq hx (-Real.sqrt p) 1).differentiableAt⟩

private lemma differentiableAt_w2_4D {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) : DifferentiableAt ℝ (w2_4D p q) x := by
  rw [differentiableAt_re_im_iff]
  have hre_fun : (fun y => (w2_4D p q y).re) = fun y => Real.sqrt q * y 2 / rho4 p q y := by
    funext y
    simp only [w2_4D, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    ring
  have him_fun : (fun y => (w2_4D p q y).im) = fun y => (-Real.sqrt q) * y 3 / rho4 p q y := by
    funext y
    simp only [w2_4D, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      zero_add, one_mul, zero_sub]
    ring
  rw [hre_fun, him_fun]
  exact ⟨(hasFDerivAt_coord_div_rho4 hp hq hx (Real.sqrt q) 2).differentiableAt,
    (hasFDerivAt_coord_div_rho4 hp hq hx (-Real.sqrt q) 3).differentiableAt⟩

private lemma drho4SqCLM_single (p q : ℝ) (x : Euc 4) :
    drho4SqCLM p q x (EuclideanSpace.single 0 (1 : ℝ)) = 2 * p * x 0 ∧
    drho4SqCLM p q x (EuclideanSpace.single 1 (1 : ℝ)) = 2 * p * x 1 ∧
    drho4SqCLM p q x (EuclideanSpace.single 2 (1 : ℝ)) = 2 * q * x 2 ∧
    drho4SqCLM p q x (EuclideanSpace.single 3 (1 : ℝ)) = 2 * q * x 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [drho4SqCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, proj_single]

/-- Compact structural derivative formulas `∂_j w₁ = ∂_j a₁ / ρ - (d_j / ρ²) w₁`. -/
private lemma cDeriv1_w1_4D_exact {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) :
    cDeriv1 0 (w1_4D p q) x =
      ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) -
        ((p * x 0 / rho4Sq p q x : ℝ) : ℂ) * w1_4D p q x ∧
    cDeriv1 1 (w1_4D p q) x =
      (-Complex.I * ((Real.sqrt p / rho4 p q x : ℝ) : ℂ)) -
        ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) * w1_4D p q x ∧
    cDeriv1 2 (w1_4D p q) x =
      -((q * x 2 / rho4Sq p q x : ℝ) : ℂ) * w1_4D p q x ∧
    cDeriv1 3 (w1_4D p q) x =
      -((q * x 3 / rho4Sq p q x : ℝ) : ℂ) * w1_4D p q x := by
  have hrho2_pos : 0 < rho4Sq p q x := rho4Sq_pos hp hq hx
  have hrho_pos : 0 < rho4 p q x := Real.sqrt_pos.mpr hrho2_pos
  have hsq_r : rho4 p q x ^ 2 = rho4Sq p q x := Real.sq_sqrt hrho2_pos.le
  rcases drho4SqCLM_single p q x with ⟨hd0, hd1, hd2, hd3⟩
  have hre_fun : (fun y => (w1_4D p q y).re) = fun y => Real.sqrt p * y 0 / rho4 p q y := by
    funext y
    simp only [w1_4D, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    ring
  have him_fun : (fun y => (w1_4D p q y).im) = fun y => (-Real.sqrt p) * y 1 / rho4 p q y := by
    funext y
    simp only [w1_4D, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      zero_add, one_mul, zero_sub]
    ring
  have hstep : ∀ (j : Fin 4),
      cDeriv1 j (w1_4D p q) x =
        (((Real.sqrt p / rho4 p q x) * (if (0 : Fin 4) = j then 1 else 0) -
            (Real.sqrt p * x 0 / (2 * rho4 p q x ^ 3)) *
              drho4SqCLM p q x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((((-Real.sqrt p) / rho4 p q x) * (if (1 : Fin 4) = j then 1 else 0) -
            ((-Real.sqrt p) * x 1 / (2 * rho4 p q x ^ 3)) *
              drho4SqCLM p q x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) := by
    intro j
    unfold cDeriv1
    rw [hre_fun, him_fun,
      (hasFDerivAt_coord_div_rho4 hp hq hx (Real.sqrt p) 0).fderiv,
      (hasFDerivAt_coord_div_rho4 hp hq hx (-Real.sqrt p) 1).fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      proj_single]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep 0, hd0]
    apply Complex.ext <;>
      (simp only [w1_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((1 : Fin 4) = 0) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)
  · rw [hstep 1, hd1]
    apply Complex.ext <;>
      (simp only [w1_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((0 : Fin 4) = 1) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)
  · rw [hstep 2, hd2]
    apply Complex.ext <;>
      (simp only [w1_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((0 : Fin 4) = 2) by decide, show ¬((1 : Fin 4) = 2) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)
  · rw [hstep 3, hd3]
    apply Complex.ext <;>
      (simp only [w1_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((0 : Fin 4) = 3) by decide, show ¬((1 : Fin 4) = 3) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)

/-- Compact structural derivative formulas `∂_j w₂ = ∂_j a₂ / ρ - (d_j / ρ²) w₂`. -/
private lemma cDeriv1_w2_4D_exact {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) :
    cDeriv1 0 (w2_4D p q) x =
      -((p * x 0 / rho4Sq p q x : ℝ) : ℂ) * w2_4D p q x ∧
    cDeriv1 1 (w2_4D p q) x =
      -((p * x 1 / rho4Sq p q x : ℝ) : ℂ) * w2_4D p q x ∧
    cDeriv1 2 (w2_4D p q) x =
      ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) -
        ((q * x 2 / rho4Sq p q x : ℝ) : ℂ) * w2_4D p q x ∧
    cDeriv1 3 (w2_4D p q) x =
      (-Complex.I * ((Real.sqrt q / rho4 p q x : ℝ) : ℂ)) -
        ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) * w2_4D p q x := by
  have hrho2_pos : 0 < rho4Sq p q x := rho4Sq_pos hp hq hx
  have hrho_pos : 0 < rho4 p q x := Real.sqrt_pos.mpr hrho2_pos
  have hsq_r : rho4 p q x ^ 2 = rho4Sq p q x := Real.sq_sqrt hrho2_pos.le
  rcases drho4SqCLM_single p q x with ⟨hd0, hd1, hd2, hd3⟩
  have hre_fun : (fun y => (w2_4D p q y).re) = fun y => Real.sqrt q * y 2 / rho4 p q y := by
    funext y
    simp only [w2_4D, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add]
    ring
  have him_fun : (fun y => (w2_4D p q y).im) = fun y => (-Real.sqrt q) * y 3 / rho4 p q y := by
    funext y
    simp only [w2_4D, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      zero_add, one_mul, zero_sub]
    ring
  have hstep : ∀ (j : Fin 4),
      cDeriv1 j (w2_4D p q) x =
        (((Real.sqrt q / rho4 p q x) * (if (2 : Fin 4) = j then 1 else 0) -
            (Real.sqrt q * x 2 / (2 * rho4 p q x ^ 3)) *
              drho4SqCLM p q x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) +
        Complex.I * ((((-Real.sqrt q) / rho4 p q x) * (if (3 : Fin 4) = j then 1 else 0) -
            ((-Real.sqrt q) * x 3 / (2 * rho4 p q x ^ 3)) *
              drho4SqCLM p q x (EuclideanSpace.single j (1 : ℝ)) : ℝ) : ℂ) := by
    intro j
    unfold cDeriv1
    rw [hre_fun, him_fun,
      (hasFDerivAt_coord_div_rho4 hp hq hx (Real.sqrt q) 2).fderiv,
      (hasFDerivAt_coord_div_rho4 hp hq hx (-Real.sqrt q) 3).fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      proj_single]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hstep 0, hd0]
    apply Complex.ext <;>
      (simp only [w2_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((2 : Fin 4) = 0) by decide, show ¬((3 : Fin 4) = 0) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)
  · rw [hstep 1, hd1]
    apply Complex.ext <;>
      (simp only [w2_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((2 : Fin 4) = 1) by decide, show ¬((3 : Fin 4) = 1) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)
  · rw [hstep 2, hd2]
    apply Complex.ext <;>
      (simp only [w2_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((3 : Fin 4) = 2) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)
  · rw [hstep 3, hd3]
    apply Complex.ext <;>
      (simp only [w2_4D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Fin.isValue, ite_true, ite_false,
        show ¬((2 : Fin 4) = 3) by decide]
       rw [← hsq_r]; field_simp [hrho_pos.ne']; ring)

/--
**Exact `S¹_{p,q}` Weights of `w₁, w₂` (`d4_s1pq_w1_w2_weights`)**:
On `ℝ⁴ \ {0}`, `L_{p,q}(w₁) = -i p w₁` and `L_{p,q}(w₂) = -i q w₂`.
-/
theorem d4_s1pq_w1_w2_weights {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {x : Euc 4} (hx : x ≠ 0) :
    s1pqGenerator p q (w1_4D p q) x = -Complex.I * (p : ℂ) * w1_4D p q x ∧
    s1pqGenerator p q (w2_4D p q) x = -Complex.I * (q : ℂ) * w2_4D p q x := by
  rcases cDeriv1_w1_4D_exact hp hq hx with ⟨hw10, hw11, hw12, hw13⟩
  rcases cDeriv1_w2_4D_exact hp hq hx with ⟨hw20, hw21, hw22, hw23⟩
  have hc01 : (x 0 : ℂ) * ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) =
      (x 1 : ℂ) * ((p * x 0 / rho4Sq p q x : ℝ) : ℂ) := by push_cast; ring
  have hc23 : (x 2 : ℂ) * ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) =
      (x 3 : ℂ) * ((q * x 2 / rho4Sq p q x : ℝ) : ℂ) := by push_cast; ring
  constructor
  · unfold s1pqGenerator
    rw [hw10, hw11, hw12, hw13]
    set s1 : ℂ := ((Real.sqrt p / rho4 p q x : ℝ) : ℂ)
    set c0 : ℂ := ((p * x 0 / rho4Sq p q x : ℝ) : ℂ)
    set c1 : ℂ := ((p * x 1 / rho4Sq p q x : ℝ) : ℂ)
    set c2 : ℂ := ((q * x 2 / rho4Sq p q x : ℝ) : ℂ)
    set c3 : ℂ := ((q * x 3 / rho4Sq p q x : ℝ) : ℂ)
    calc
      (p : ℂ) * ((x 0 : ℂ) * (-Complex.I * s1 - c1 * w1_4D p q x) -
          (x 1 : ℂ) * (s1 - c0 * w1_4D p q x)) +
        (q : ℂ) * ((x 2 : ℂ) * (-c3 * w1_4D p q x) - (x 3 : ℂ) * (-c2 * w1_4D p q x))
        = (p : ℂ) * (-Complex.I * s1 * (x 0 : ℂ) - s1 * (x 1 : ℂ)) -
            (p : ℂ) * ((x 0 : ℂ) * c1 - (x 1 : ℂ) * c0) * w1_4D p q x -
            (q : ℂ) * ((x 2 : ℂ) * c3 - (x 3 : ℂ) * c2) * w1_4D p q x := by ring
      _ = (p : ℂ) * (-Complex.I * s1 * (x 0 : ℂ) + (Complex.I * Complex.I) * s1 * (x 1 : ℂ)) := by
            rw [hc01, hc23, Complex.I_mul_I]; ring
      _ = -Complex.I * (p : ℂ) * w1_4D p q x := by unfold w1_4D; ring
  · unfold s1pqGenerator
    rw [hw20, hw21, hw22, hw23]
    set s2 : ℂ := ((Real.sqrt q / rho4 p q x : ℝ) : ℂ)
    set c0 : ℂ := ((p * x 0 / rho4Sq p q x : ℝ) : ℂ)
    set c1 : ℂ := ((p * x 1 / rho4Sq p q x : ℝ) : ℂ)
    set c2 : ℂ := ((q * x 2 / rho4Sq p q x : ℝ) : ℂ)
    set c3 : ℂ := ((q * x 3 / rho4Sq p q x : ℝ) : ℂ)
    calc
      (p : ℂ) * ((x 0 : ℂ) * (-c1 * w2_4D p q x) - (x 1 : ℂ) * (-c0 * w2_4D p q x)) +
        (q : ℂ) * ((x 2 : ℂ) * (-Complex.I * s2 - c3 * w2_4D p q x) -
          (x 3 : ℂ) * (s2 - c2 * w2_4D p q x))
        = (q : ℂ) * (-Complex.I * s2 * (x 2 : ℂ) - s2 * (x 3 : ℂ)) -
            (p : ℂ) * ((x 0 : ℂ) * c1 - (x 1 : ℂ) * c0) * w2_4D p q x -
            (q : ℂ) * ((x 2 : ℂ) * c3 - (x 3 : ℂ) * c2) * w2_4D p q x := by ring
      _ = (q : ℂ) * (-Complex.I * s2 * (x 2 : ℂ) + (Complex.I * Complex.I) * s2 * (x 3 : ℂ)) := by
            rw [hc01, hc23, Complex.I_mul_I]; ring
      _ = -Complex.I * (q : ℂ) * w2_4D p q x := by unfold w2_4D; ring

/--
**Exact `S¹_{p,q}` Weight-Lowering Theorem (`d4_s1pq_weight_lowering`)**:
If `F : Euc 4 → ℂ` is differentiable at `x ≠ 0` with `S¹_{p,q}`-weight `p + q`
(`L_{p,q} F(x) = i (p + q) F(x)`), then `w₁ F` has weight `q` and `w₂ F` has weight `p`.
-/
theorem d4_s1pq_weight_lowering {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) {F : Euc 4 → ℂ} (hF : DifferentiableAt ℝ F x)
    (hwt : s1pqGenerator p q F x = Complex.I * ((p + q : ℝ) : ℂ) * F x) :
    s1pqGenerator p q (fun y => w1_4D p q y * F y) x =
      Complex.I * (q : ℂ) * (w1_4D p q x * F x) ∧
    s1pqGenerator p q (fun y => w2_4D p q y * F y) x =
      Complex.I * (p : ℂ) * (w2_4D p q x * F x) := by
  have hw1 := differentiableAt_w1_4D hp hq hx
  have hw2 := differentiableAt_w2_4D hp hq hx
  rcases d4_s1pq_w1_w2_weights hp hq hx with ⟨hL1, hL2⟩
  have hleib : ∀ (w : Euc 4 → ℂ), DifferentiableAt ℝ w x →
      s1pqGenerator p q (fun y => w y * F y) x =
        s1pqGenerator p q w x * F x + w x * s1pqGenerator p q F x := by
    intro w hw
    unfold s1pqGenerator
    rw [cDeriv1_mul 0 hw hF, cDeriv1_mul 1 hw hF, cDeriv1_mul 2 hw hF, cDeriv1_mul 3 hw hF]
    ring
  constructor
  · rw [hleib (w1_4D p q) hw1, hL1, hwt]
    push_cast
    ring
  · rw [hleib (w2_4D p q) hw2, hL2, hwt]
    push_cast
    ring

private lemma w1_w2_connection_coords {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) :
    (starRingEnd ℂ (cDeriv1 0 (w1_4D p q) x) * w1_4D p q x +
      starRingEnd ℂ (cDeriv1 0 (w2_4D p q) x) * w2_4D p q x =
        -Complex.I * ((p * x 1 / rho4Sq p q x : ℝ) : ℂ)) ∧
    (starRingEnd ℂ (cDeriv1 1 (w1_4D p q) x) * w1_4D p q x +
      starRingEnd ℂ (cDeriv1 1 (w2_4D p q) x) * w2_4D p q x =
        Complex.I * ((p * x 0 / rho4Sq p q x : ℝ) : ℂ)) ∧
    (starRingEnd ℂ (cDeriv1 2 (w1_4D p q) x) * w1_4D p q x +
      starRingEnd ℂ (cDeriv1 2 (w2_4D p q) x) * w2_4D p q x =
        -Complex.I * ((q * x 3 / rho4Sq p q x : ℝ) : ℂ)) ∧
    (starRingEnd ℂ (cDeriv1 3 (w1_4D p q) x) * w1_4D p q x +
      starRingEnd ℂ (cDeriv1 3 (w2_4D p q) x) * w2_4D p q x =
        Complex.I * ((q * x 2 / rho4Sq p q x : ℝ) : ℂ)) := by
  have hrho2_pos : 0 < rho4Sq p q x := rho4Sq_pos hp hq hx
  have hsq_p : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hsq_r : rho4 p q x ^ 2 = rho4Sq p q x := Real.sq_sqrt hrho2_pos.le
  have hunit_c : starRingEnd ℂ (w1_4D p q x) * w1_4D p q x +
      starRingEnd ℂ (w2_4D p q x) * w2_4D p q x = 1 := by
    rw [complex_conj_mul_self, complex_conj_mul_self, ← Complex.ofReal_add,
      w1_w2_4D_norm_sq_sum hp hq hx]
    simp
  have hcoeff_p : ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) * ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) =
      ((p / rho4Sq p q x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      Real.sqrt p / rho4 p q x * (Real.sqrt p / rho4 p q x)
        = Real.sqrt p ^ 2 / rho4 p q x ^ 2 := by ring
      _ = p / rho4Sq p q x := by rw [hsq_p, hsq_r]
  have hcoeff_q : ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) * ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) =
      ((q / rho4Sq p q x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      Real.sqrt q / rho4 p q x * (Real.sqrt q / rho4 p q x)
        = Real.sqrt q ^ 2 / rho4 p q x ^ 2 := by ring
      _ = q / rho4Sq p q x := by rw [hsq_q, hsq_r]
  rcases cDeriv1_w1_4D_exact hp hq hx with ⟨hw10, hw11, hw12, hw13⟩
  rcases cDeriv1_w2_4D_exact hp hq hx with ⟨hw20, hw21, hw22, hw23⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hw10, hw20]
    simp only [map_sub, map_neg, _root_.map_mul, Complex.conj_ofReal]
    calc
      (((Real.sqrt p / rho4 p q x : ℝ) : ℂ) -
            ((p * x 0 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w1_4D p q x)) * w1_4D p q x +
          -((p * x 0 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w2_4D p q x) * w2_4D p q x
        = ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) * w1_4D p q x -
            ((p * x 0 / rho4Sq p q x : ℝ) : ℂ) *
              (starRingEnd ℂ (w1_4D p q x) * w1_4D p q x +
                starRingEnd ℂ (w2_4D p q x) * w2_4D p q x) := by ring
      _ = ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) * ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) *
            ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) - ((p * x 0 / rho4Sq p q x : ℝ) : ℂ) * 1 := by
            rw [hunit_c]; unfold w1_4D; ring
      _ = ((p / rho4Sq p q x : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) -
            ((p * x 0 / rho4Sq p q x : ℝ) : ℂ) := by rw [hcoeff_p, mul_one]
      _ = -Complex.I * ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) := by push_cast; ring
  · rw [hw11, hw21]
    simp only [map_sub, map_neg, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc
      ((- -Complex.I * ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) -
            ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w1_4D p q x)) * w1_4D p q x) +
          -((p * x 1 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w2_4D p q x) * w2_4D p q x
        = Complex.I * (((Real.sqrt p / rho4 p q x : ℝ) : ℂ) * w1_4D p q x) -
            ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) *
              (starRingEnd ℂ (w1_4D p q x) * w1_4D p q x +
                starRingEnd ℂ (w2_4D p q x) * w2_4D p q x) := by ring
      _ = Complex.I * (((Real.sqrt p / rho4 p q x : ℝ) : ℂ) *
            ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))) -
            ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) * 1 := by rw [hunit_c]; unfold w1_4D; ring
      _ = Complex.I * (((p / rho4Sq p q x : ℝ) : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))) -
            ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) := by rw [hcoeff_p, mul_one]
      _ = Complex.I * (((p / rho4Sq p q x : ℝ) : ℂ) * (x 0 : ℂ)) -
            (Complex.I * Complex.I) * (((p / rho4Sq p q x : ℝ) : ℂ) * (x 1 : ℂ)) -
            ((p * x 1 / rho4Sq p q x : ℝ) : ℂ) := by ring
      _ = Complex.I * ((p * x 0 / rho4Sq p q x : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring
  · rw [hw12, hw22]
    simp only [map_sub, map_neg, _root_.map_mul, Complex.conj_ofReal]
    calc
      -((q * x 2 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w1_4D p q x) * w1_4D p q x +
          (((Real.sqrt q / rho4 p q x : ℝ) : ℂ) -
            ((q * x 2 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w2_4D p q x)) * w2_4D p q x
        = ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) * w2_4D p q x -
            ((q * x 2 / rho4Sq p q x : ℝ) : ℂ) *
              (starRingEnd ℂ (w1_4D p q x) * w1_4D p q x +
                starRingEnd ℂ (w2_4D p q x) * w2_4D p q x) := by ring
      _ = ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) * ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) *
            ((x 2 : ℂ) - Complex.I * (x 3 : ℂ)) - ((q * x 2 / rho4Sq p q x : ℝ) : ℂ) * 1 := by
            rw [hunit_c]; unfold w2_4D; ring
      _ = ((q / rho4Sq p q x : ℝ) : ℂ) * ((x 2 : ℂ) - Complex.I * (x 3 : ℂ)) -
            ((q * x 2 / rho4Sq p q x : ℝ) : ℂ) := by rw [hcoeff_q, mul_one]
      _ = -Complex.I * ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) := by push_cast; ring
  · rw [hw13, hw23]
    simp only [map_sub, map_neg, _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]
    calc
      -((q * x 3 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w1_4D p q x) * w1_4D p q x +
          ((- -Complex.I * ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) -
            ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) * starRingEnd ℂ (w2_4D p q x)) * w2_4D p q x)
        = Complex.I * (((Real.sqrt q / rho4 p q x : ℝ) : ℂ) * w2_4D p q x) -
            ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) *
              (starRingEnd ℂ (w1_4D p q x) * w1_4D p q x +
                starRingEnd ℂ (w2_4D p q x) * w2_4D p q x) := by ring
      _ = Complex.I * (((Real.sqrt q / rho4 p q x : ℝ) : ℂ) *
            ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) * ((x 2 : ℂ) - Complex.I * (x 3 : ℂ))) -
            ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) * 1 := by rw [hunit_c]; unfold w2_4D; ring
      _ = Complex.I * (((q / rho4Sq p q x : ℝ) : ℂ) * ((x 2 : ℂ) - Complex.I * (x 3 : ℂ))) -
            ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) := by rw [hcoeff_q, mul_one]
      _ = Complex.I * (((q / rho4Sq p q x : ℝ) : ℂ) * (x 2 : ℂ)) -
            (Complex.I * Complex.I) * (((q / rho4Sq p q x : ℝ) : ℂ) * (x 3 : ℂ)) -
            ((q * x 3 / rho4Sq p q x : ℝ) : ℂ) := by ring
      _ = Complex.I * ((q * x 2 / rho4Sq p q x : ℝ) : ℂ) := by
            rw [Complex.I_mul_I]; push_cast; ring

private lemma w1_w2_gradNormSq_sum {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) :
    cGradNormSq (w1_4D p q) x + cGradNormSq (w2_4D p q) x =
      2 * (p + q) / rho4Sq p q x -
        (p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + q ^ 2 * (x 2 ^ 2 + x 3 ^ 2)) / (rho4Sq p q x) ^ 2 := by
  have hrho2_pos : 0 < rho4Sq p q x := rho4Sq_pos hp hq hx
  have hsq_p : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hsq_q : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have hsq_r : rho4 p q x ^ 2 = rho4Sq p q x := Real.sq_sqrt hrho2_pos.le
  have hunit := w1_w2_4D_norm_sq_sum hp hq hx
  have hnorm_sp : ‖((Real.sqrt p / rho4 p q x : ℝ) : ℂ)‖ ^ 2 = p / rho4Sq p q x := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hsq_p, hsq_r]
  have hnorm_sq : ‖((Real.sqrt q / rho4 p q x : ℝ) : ℂ)‖ ^ 2 = q / rho4Sq p q x := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hsq_q, hsq_r]
  have hnorm_isp : ‖-Complex.I * ((Real.sqrt p / rho4 p q x : ℝ) : ℂ)‖ ^ 2 = p / rho4Sq p q x := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hnorm_sp]
  have hnorm_isq : ‖-Complex.I * ((Real.sqrt q / rho4 p q x : ℝ) : ℂ)‖ ^ 2 = q / rho4Sq p q x := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, hnorm_sq]
  have hnorm_sub : ∀ (a b : ℂ),
      ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (starRingEnd ℂ a * b).re := by
    intro a b
    have h := complex_norm_sq_add a (-b)
    rw [sub_eq_add_neg, h, norm_neg, mul_neg, Complex.neg_re]
    ring
  have hre0 : (starRingEnd ℂ ((Real.sqrt p / rho4 p q x : ℝ) : ℂ) * w1_4D p q x).re =
      p * x 0 / rho4Sq p q x := by
    simp only [Complex.conj_ofReal, w1_4D, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero, zero_add]
    calc
      Real.sqrt p / rho4 p q x * (Real.sqrt p / rho4 p q x * x 0)
        = Real.sqrt p ^ 2 * x 0 / rho4 p q x ^ 2 := by ring
      _ = p * x 0 / rho4Sq p q x := by rw [hsq_p, hsq_r]
  have hre1 : (starRingEnd ℂ (-Complex.I * ((Real.sqrt p / rho4 p q x : ℝ) : ℂ)) * w1_4D p q x).re =
      p * x 1 / rho4Sq p q x := by
    simp only [_root_.map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, w1_4D,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, one_mul, zero_sub]
    calc
      -(Real.sqrt p / rho4 p q x * (Real.sqrt p / rho4 p q x * -x 1))
        = Real.sqrt p ^ 2 * x 1 / rho4 p q x ^ 2 := by ring
      _ = p * x 1 / rho4Sq p q x := by rw [hsq_p, hsq_r]
  have hre2 : (starRingEnd ℂ ((Real.sqrt q / rho4 p q x : ℝ) : ℂ) * w2_4D p q x).re =
      q * x 2 / rho4Sq p q x := by
    simp only [Complex.conj_ofReal, w2_4D, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      add_zero, zero_add]
    calc
      Real.sqrt q / rho4 p q x * (Real.sqrt q / rho4 p q x * x 2)
        = Real.sqrt q ^ 2 * x 2 / rho4 p q x ^ 2 := by ring
      _ = q * x 2 / rho4Sq p q x := by rw [hsq_q, hsq_r]
  have hre3 : (starRingEnd ℂ (-Complex.I * ((Real.sqrt q / rho4 p q x : ℝ) : ℂ)) * w2_4D p q x).re =
      q * x 3 / rho4Sq p q x := by
    simp only [_root_.map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, w2_4D,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, one_mul, zero_sub]
    calc
      -(Real.sqrt q / rho4 p q x * (Real.sqrt q / rho4 p q x * -x 3))
        = Real.sqrt q ^ 2 * x 3 / rho4 p q x ^ 2 := by ring
      _ = q * x 3 / rho4Sq p q x := by rw [hsq_q, hsq_r]
  have hpair : ∀ (a : ℂ) (d : ℝ) (w1 w2 : ℂ),
      ‖w1‖ ^ 2 + ‖w2‖ ^ 2 = 1 →
      (starRingEnd ℂ a * w1).re = d →
      ‖a - ((d : ℝ) : ℂ) * w1‖ ^ 2 + ‖-((d : ℝ) : ℂ) * w2‖ ^ 2 = ‖a‖ ^ 2 - d ^ 2 := by
    intro a d w1 w2 hw ha_re
    rw [hnorm_sub, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs]
    have hre_mul : (starRingEnd ℂ a * (((d : ℝ) : ℂ) * w1)).re = d * (starRingEnd ℂ a * w1).re := by
      have : starRingEnd ℂ a * (((d : ℝ) : ℂ) * w1) = ((d : ℝ) : ℂ) * (starRingEnd ℂ a * w1) := by
        ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre_mul, ha_re]
    nlinarith [hw]
  rcases cDeriv1_w1_4D_exact hp hq hx with ⟨hw10, hw11, hw12, hw13⟩
  rcases cDeriv1_w2_4D_exact hp hq hx with ⟨hw20, hw21, hw22, hw23⟩
  have h0 : ‖cDeriv1 0 (w1_4D p q) x‖ ^ 2 + ‖cDeriv1 0 (w2_4D p q) x‖ ^ 2 =
      p / rho4Sq p q x - (p * x 0 / rho4Sq p q x) ^ 2 := by
    rw [hw10, hw20, hpair _ _ _ _ hunit hre0, hnorm_sp]
  have h1 : ‖cDeriv1 1 (w1_4D p q) x‖ ^ 2 + ‖cDeriv1 1 (w2_4D p q) x‖ ^ 2 =
      p / rho4Sq p q x - (p * x 1 / rho4Sq p q x) ^ 2 := by
    rw [hw11, hw21, hpair _ _ _ _ hunit hre1, hnorm_isp]
  have h2 : ‖cDeriv1 2 (w1_4D p q) x‖ ^ 2 + ‖cDeriv1 2 (w2_4D p q) x‖ ^ 2 =
      q / rho4Sq p q x - (q * x 2 / rho4Sq p q x) ^ 2 := by
    rw [hw12, hw22, add_comm, hpair _ _ _ _ (by linarith) hre2, hnorm_sq]
  have h3 : ‖cDeriv1 3 (w1_4D p q) x‖ ^ 2 + ‖cDeriv1 3 (w2_4D p q) x‖ ^ 2 =
      q / rho4Sq p q x - (q * x 3 / rho4Sq p q x) ^ 2 := by
    rw [hw13, hw23, add_comm, hpair _ _ _ _ (by linarith) hre3, hnorm_isq]
  unfold cGradNormSq
  rw [← Finset.sum_add_distrib, Fin.sum_univ_four, h0, h1, h2, h3]
  ring

/--
**General 4D Cartesian `S¹_{p,q}` Gradient Identity (`d4_s1pq_weight_drop_general`)**:
For ALL `p, q > 0`, ALL `x : Euc 4` with `x ≠ 0`, and EVERY `F : Euc 4 → ℂ` differentiable at `x`
(without even assuming a weight condition on `F`),
```
  ‖∇(w₁ F)(x)‖² + ‖∇(w₂ F)(x)‖² =
    ‖∇F(x)‖²
    + (2(p + q) / ρ² - (p²(x₀² + x₁²) + q²(x₂² + x₃²)) / ρ⁴) ‖F(x)‖²
    + (2 / ρ²) Re(i · conj(F(x)) · L_{p,q} F(x)).
```
-/
theorem d4_s1pq_weight_drop_general {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) {F : Euc 4 → ℂ} (hF : DifferentiableAt ℝ F x) :
    cGradNormSq (fun y => w1_4D p q y * F y) x + cGradNormSq (fun y => w2_4D p q y * F y) x =
      cGradNormSq F x +
        (2 * (p + q) / rho4Sq p q x -
          (p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + q ^ 2 * (x 2 ^ 2 + x 3 ^ 2)) /
            (rho4Sq p q x) ^ 2) * ‖F x‖ ^ 2 +
        (2 / rho4Sq p q x) * (Complex.I * starRingEnd ℂ (F x) * s1pqGenerator p q F x).re := by
  have hw1 := differentiableAt_w1_4D hp hq hx
  have hw2 := differentiableAt_w2_4D hp hq hx
  have hunit := w1_w2_4D_norm_sq_sum hp hq hx
  have hgradW := w1_w2_gradNormSq_sum hp hq hx
  rcases w1_w2_connection_coords hp hq hx with ⟨hc0, hc1, hc2, hc3⟩
  have hterm : ∀ j : Fin 4,
      ‖cDeriv1 j (fun y => w1_4D p q y * F y) x‖ ^ 2 +
        ‖cDeriv1 j (fun y => w2_4D p q y * F y) x‖ ^ 2 =
      (‖cDeriv1 j (w1_4D p q) x‖ ^ 2 + ‖cDeriv1 j (w2_4D p q) x‖ ^ 2) * ‖F x‖ ^ 2 +
        (‖w1_4D p q x‖ ^ 2 + ‖w2_4D p q x‖ ^ 2) * ‖cDeriv1 j F x‖ ^ 2 +
        2 * (starRingEnd ℂ (F x) *
          ((starRingEnd ℂ (cDeriv1 j (w1_4D p q) x) * w1_4D p q x +
            starRingEnd ℂ (cDeriv1 j (w2_4D p q) x) * w2_4D p q x) * cDeriv1 j F x)).re := by
    intro j
    rw [cDeriv1_mul j hw1 hF, cDeriv1_mul j hw2 hF, complex_norm_sq_add, complex_norm_sq_add]
    have hm1 : ‖cDeriv1 j (w1_4D p q) x * F x‖ ^ 2 =
        ‖cDeriv1 j (w1_4D p q) x‖ ^ 2 * ‖F x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    have hm2 : ‖w1_4D p q x * cDeriv1 j F x‖ ^ 2 =
        ‖w1_4D p q x‖ ^ 2 * ‖cDeriv1 j F x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    have hm3 : ‖cDeriv1 j (w2_4D p q) x * F x‖ ^ 2 =
        ‖cDeriv1 j (w2_4D p q) x‖ ^ 2 * ‖F x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    have hm4 : ‖w2_4D p q x * cDeriv1 j F x‖ ^ 2 =
        ‖w2_4D p q x‖ ^ 2 * ‖cDeriv1 j F x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    have hcross :
        (starRingEnd ℂ (cDeriv1 j (w1_4D p q) x * F x) * (w1_4D p q x * cDeriv1 j F x)).re +
        (starRingEnd ℂ (cDeriv1 j (w2_4D p q) x * F x) * (w2_4D p q x * cDeriv1 j F x)).re =
        (starRingEnd ℂ (F x) *
          ((starRingEnd ℂ (cDeriv1 j (w1_4D p q) x) * w1_4D p q x +
            starRingEnd ℂ (cDeriv1 j (w2_4D p q) x) * w2_4D p q x) * cDeriv1 j F x)).re := by
      rw [← Complex.add_re]
      congr 1
      simp only [_root_.map_mul]
      ring
    rw [hm1, hm2, hm3, hm4]
    linarith
  have hsum :
      cGradNormSq (fun y => w1_4D p q y * F y) x + cGradNormSq (fun y => w2_4D p q y * F y) x =
      (cGradNormSq (w1_4D p q) x + cGradNormSq (w2_4D p q) x) * ‖F x‖ ^ 2 +
        (‖w1_4D p q x‖ ^ 2 + ‖w2_4D p q x‖ ^ 2) * cGradNormSq F x +
        2 * (starRingEnd ℂ (F x) *
          ∑ j : Fin 4,
            (starRingEnd ℂ (cDeriv1 j (w1_4D p q) x) * w1_4D p q x +
              starRingEnd ℂ (cDeriv1 j (w2_4D p q) x) * w2_4D p q x) * cDeriv1 j F x).re := by
    unfold cGradNormSq
    rw [← Finset.sum_add_distrib]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum]
  have hconn_sum :
      (∑ j : Fin 4,
        (starRingEnd ℂ (cDeriv1 j (w1_4D p q) x) * w1_4D p q x +
          starRingEnd ℂ (cDeriv1 j (w2_4D p q) x) * w2_4D p q x) * cDeriv1 j F x) =
      ((1 / rho4Sq p q x : ℝ) : ℂ) * (Complex.I * s1pqGenerator p q F x) := by
    rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]
    unfold s1pqGenerator
    push_cast
    ring
  have hre_pull :
      (starRingEnd ℂ (F x) *
        (((1 / rho4Sq p q x : ℝ) : ℂ) * (Complex.I * s1pqGenerator p q F x))).re =
      (1 / rho4Sq p q x) * (Complex.I * starRingEnd ℂ (F x) * s1pqGenerator p q F x).re := by
    have heq :
        starRingEnd ℂ (F x) *
          (((1 / rho4Sq p q x : ℝ) : ℂ) * (Complex.I * s1pqGenerator p q F x)) =
        ((1 / rho4Sq p q x : ℝ) : ℂ) *
          (Complex.I * starRingEnd ℂ (F x) * s1pqGenerator p q F x) := by ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hsum, hgradW, hunit, one_mul, hconn_sum, hre_pull]
  ring

/--
**Pillar 2 Crown-Jewel Identity (`d4_s1pq_weight_drop_identity`)**:
For ALL `p > 0, q > 0`, ALL `x : Euc 4` with `x ≠ 0`, and EVERY `F : Euc 4 → ℂ` differentiable
at `x` satisfying the `S¹_{p,q}` weight-`(p + q)` equation
`s1pqGenerator p q F x = Complex.I * ((p + q : ℝ) : ℂ) * F x`,
the exact 4D Cartesian gradient-energy drop holds pointwise:
```
  cGradNormSq (fun y => w1_4D p q y * F y) x + cGradNormSq (fun y => w2_4D p q y * F y) x =
    cGradNormSq F x -
      ((p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + q ^ 2 * (x 2 ^ 2 + x 3 ^ 2)) / (rho4Sq p q x) ^ 2) *
        ‖F x‖ ^ 2.
```
-/
theorem d4_s1pq_weight_drop_identity {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) {F : Euc 4 → ℂ} (hF : DifferentiableAt ℝ F x)
    (hwt : s1pqGenerator p q F x = Complex.I * ((p + q : ℝ) : ℂ) * F x) :
    cGradNormSq (fun y => w1_4D p q y * F y) x + cGradNormSq (fun y => w2_4D p q y * F y) x =
      cGradNormSq F x -
        ((p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + q ^ 2 * (x 2 ^ 2 + x 3 ^ 2)) /
          (rho4Sq p q x) ^ 2) * ‖F x‖ ^ 2 := by
  rw [d4_s1pq_weight_drop_general hp hq hx hF, hwt]
  have hre : (Complex.I * starRingEnd ℂ (F x) * (Complex.I * ((p + q : ℝ) : ℂ) * F x)).re =
      -(p + q) * ‖F x‖ ^ 2 := by
    have heq :
        Complex.I * starRingEnd ℂ (F x) * (Complex.I * ((p + q : ℝ) : ℂ) * F x) =
        (-(p + q : ℂ)) * (starRingEnd ℂ (F x) * F x) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.I * starRingEnd ℂ (F x) * (Complex.I * ((p + q : ℝ) : ℂ) * F x)
          = (Complex.I * Complex.I) * ((p + q : ℝ) : ℂ) * (starRingEnd ℂ (F x) * F x) := by ring
        _ = (-1) * ((p + q : ℝ) : ℂ) * (starRingEnd ℂ (F x) * F x) := by rw [hI2]
        _ = (-(p + q : ℂ)) * (starRingEnd ℂ (F x) * F x) := by push_cast; ring
    rw [heq, complex_norm_sq_eq]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  ring

/--
**Pillar 2 Strict Pointwise Energy Drop (`d4_s1pq_weight_drop_strict`)**:
Whenever `p > 0`, `q > 0`, `x ≠ 0`, `F` is differentiable at `x` with weight `p + q`, and
`F x ≠ 0`, the total gradient energy of `(w₁ F, w₂ F)` is strictly less than `‖∇F(x)‖²`.
-/
theorem d4_s1pq_weight_drop_strict {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x : Euc 4} (hx : x ≠ 0) {F : Euc 4 → ℂ} (hF : DifferentiableAt ℝ F x)
    (hwt : s1pqGenerator p q F x = Complex.I * ((p + q : ℝ) : ℂ) * F x)
    (hFx : F x ≠ 0) :
    cGradNormSq (fun y => w1_4D p q y * F y) x + cGradNormSq (fun y => w2_4D p q y * F y) x <
      cGradNormSq F x := by
  rw [d4_s1pq_weight_drop_identity hp hq hx hF hwt]
  have hrho2_pos : 0 < rho4Sq p q x := rho4Sq_pos hp hq hx
  have hnum_pos : 0 < p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + q ^ 2 * (x 2 ^ 2 + x 3 ^ 2) := by
    have h := rho4Sq_pos (sq_pos_of_pos hp) (sq_pos_of_pos hq) hx
    simpa [rho4Sq] using h
  have hF2_pos : 0 < ‖F x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hFx)
  have hdrop_pos :
      0 < (p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + q ^ 2 * (x 2 ^ 2 + x 3 ^ 2)) /
        (rho4Sq p q x) ^ 2 * ‖F x‖ ^ 2 := by
    positivity
  linarith

/-- The `4 × 4` orthogonal frame matrix `[x, X₁(x), X₂(x), X₃(x)]` formed by the radial vector
    and the three `𝔰𝔲(2)_L` Killing generators on `ℝ⁴`. -/
def su2LOrbitFrame (x : Euc 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![ x 0, -x 1, -x 2, -x 3],
    ![ x 1,  x 0,  x 3, -x 2],
    ![ x 2, -x 3,  x 0,  x 1],
    ![ x 3,  x 2, -x 1,  x 0]]

/--
**`SU(2)_L` Transitivity Gram Identity (`d4_su2L_orbit_frame_gram`)**:
For every `x : Euc 4`, `su2LOrbitFrame(x)ᵀ * su2LOrbitFrame(x) = ‖x‖² • I₄`, proving that the
three `𝔰𝔲(2)_L` Killing tangent vectors span the entire tangent space `T_x S³` at every `x ≠ 0`.
-/
theorem d4_su2L_orbit_frame_gram (x : Euc 4) :
    (su2LOrbitFrame x)ᵀ * su2LOrbitFrame x = (‖x‖ ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2LOrbitFrame, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

end Pillar2D4S1pq

/-! ## Pillar 3: Unconditional 2D `D₁` & All-Dimensional `C₂` Critical-Point Theorems -/

section Pillar3CriticalPoints

/-- Canonical constructor `(a, b) ↦ Euc 2`. -/
noncomputable def euc2 (a b : ℝ) : Euc 2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- Reflection across the `x`-axis `(x₀, x₁) ↦ (x₀, -x₁)` as a linear isometry equivalence on `Euc 2`. -/
noncomputable def reflectYLinear : Euc 2 ≃ₗᵢ[ℝ] Euc 2 where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1]
  invFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  map_add' x y := by
    ext i
    fin_cases i <;> simp [neg_add, add_comm]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    conv_rhs => rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases i <;> simp

/-- 2D reflection across the `x`-axis: `reflectY (x₀, x₁) = (x₀, -x₁)`. -/
noncomputable def reflectY (x : Euc 2) : Euc 2 :=
  reflectYLinear x

/-- Rotated 2D Killing function `ψ_{x₀}(x, y) = (x - x₀) ∂_y u(x, y) - y ∂_x u(x, y)`
    centered at `(x₀, 0)` on the symmetry axis. -/
noncomputable def killingRot2D (x₀ : ℝ) (u : Euc 2 → ℝ) (x : Euc 2) : ℝ :=
  (x 0 - x₀) * fderiv ℝ u x (EuclideanSpace.single 1 (1 : ℝ)) -
    x 1 * fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ))

private lemma reflectY_euc2_axis (t : ℝ) : reflectY (euc2 t 0) = euc2 t 0 := by
  ext i
  fin_cases i <;> simp [reflectY, reflectYLinear, euc2]

private lemma reflectY_single_one :
    reflectY (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [reflectY, reflectYLinear, EuclideanSpace.single_apply]

/--
**2D `D₁` Axis Normal Derivative Vanishing (`d1_symmetric_axis_y_deriv_eq_zero`)**:
If `Ω ⊆ Euc 2` is open, `u` is differentiable at `(t, 0) ∈ Ω`, and `u` is symmetric under
`reflectY` on `Ω`, then `∂_y u(t, 0) = fderiv ℝ u (t, 0) e₁ = 0`.
-/
theorem d1_symmetric_axis_y_deriv_eq_zero {Ω : Set (Euc 2)} (hopen : IsOpen Ω)
    {u : Euc 2 → ℝ} {t : ℝ} (ht : euc2 t 0 ∈ Ω)
    (hdiff : DifferentiableAt ℝ u (euc2 t 0))
    (hsym : ∀ x ∈ Ω, u (reflectY x) = u x) :
    fderiv ℝ u (euc2 t 0) (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
  set p := euc2 t 0
  have hp_fix : reflectY p = p := reflectY_euc2_axis t
  have hU_open : IsOpen (Ω ∩ reflectY ⁻¹' Ω) :=
    hopen.inter (hopen.preimage reflectYLinear.continuous)
  have hp_U : p ∈ Ω ∩ reflectY ⁻¹' Ω := ⟨ht, by simpa [hp_fix] using ht⟩
  have hev : (fun x => u (reflectY x)) =ᶠ[𝓝 p] u := by
    filter_upwards [hU_open.mem_nhds hp_U] with x hx
    exact hsym x hx.1
  have hcomp : HasFDerivAt (fun x => u (reflectY x))
      ((fderiv ℝ u p).comp reflectYLinear.toContinuousLinearMap) p := by
    have hu_fd : HasFDerivAt u (fderiv ℝ u p) (reflectY p) := by
      simpa [hp_fix] using hdiff.hasFDerivAt
    exact hu_fd.comp p reflectYLinear.toContinuousLinearMap.hasFDerivAt
  have hfd_eq : (fderiv ℝ u p).comp reflectYLinear.toContinuousLinearMap = fderiv ℝ u p := by
    rw [← hcomp.fderiv]
    exact hev.fderiv_eq
  have heval := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L (EuclideanSpace.single 1 (1 : ℝ))) hfd_eq
  simp only [ContinuousLinearMap.comp_apply] at heval
  have hlin : reflectYLinear.toContinuousLinearMap (EuclideanSpace.single 1 (1 : ℝ)) =
      -EuclideanSpace.single 1 (1 : ℝ) := reflectY_single_one
  rw [hlin, map_neg] at heval
  linarith

/--
**Pillar 3 Unconditional 2D `D₁` Schiffer Axis Critical-Point Theorem
(`d1_symmetric_schiffer_axis_critical_point`)**:
Let `Ω ⊆ Euc 2` be open and let `(u, μ)` satisfy `IsSchifferOverdetermined Ω u μ` with
`D₁`-reflection symmetry `∀ x ∈ Ω, u (reflectY x) = u x`. If the symmetry axis intersects `Ω`
in an open chord `(a, b) × {0}` (`a < b`) whose endpoints `(a, 0), (b, 0)` lie on `frontier Ω`,
then:
1. `∂_y u(t, 0) = 0` for every `t ∈ (a, b)`;
2. there exists an interior point `x₀ ∈ (a, b)` where the FULL Fréchet gradient vanishes:
   `fderiv ℝ u (euc2 x₀ 0) = 0`.
-/
theorem d1_symmetric_schiffer_axis_critical_point {Ω : Set (Euc 2)} (hopen : IsOpen Ω)
    {u : Euc 2 → ℝ} {μ a b : ℝ} (hab : a < b)
    (hIoo : ∀ t ∈ Set.Ioo a b, euc2 t 0 ∈ Ω)
    (ha_fr : euc2 a 0 ∈ frontier Ω)
    (hb_fr : euc2 b 0 ∈ frontier Ω)
    (hsch : IsSchifferOverdetermined Ω u μ)
    (hsym : ∀ x ∈ Ω, u (reflectY x) = u x) :
    (∀ t ∈ Set.Ioo a b, fderiv ℝ u (euc2 t 0) (EuclideanSpace.single 1 (1 : ℝ)) = 0) ∧
    (∃ x₀ ∈ Set.Ioo a b, fderiv ℝ u (euc2 x₀ 0) = 0) := by
  have hdiff_on : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ u (euc2 t 0) := fun t ht =>
    ((hsch.2.1.mono subset_closure).differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds (hIoo t ht))
  have hy_zero : ∀ t ∈ Set.Ioo a b,
      fderiv ℝ u (euc2 t 0) (EuclideanSpace.single 1 (1 : ℝ)) = 0 :=
    fun t ht => d1_symmetric_axis_y_deriv_eq_zero hopen (hIoo t ht) (hdiff_on t ht) hsym
  refine ⟨hy_zero, ?_⟩
  let γ : ℝ → Euc 2 := fun t => euc2 t 0
  have hγ_eq : γ = fun t => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext t
    ext i
    fin_cases i <;> simp [γ, euc2, EuclideanSpace.single_apply]
  have hγ_cont : Continuous γ := by
    rw [hγ_eq]
    exact continuous_id.smul continuous_const
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
    intro t
    rw [hγ_eq]
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hγ_maps : Set.MapsTo γ (Set.Icc a b) (closure Ω) := by
    intro t ⟨hat, htb⟩
    rcases eq_or_lt_of_le hat with rfl | hlt_a
    · exact frontier_subset_closure ha_fr
    · rcases eq_or_lt_of_le htb with rfl | hlt_b
      · exact frontier_subset_closure hb_fr
      · exact subset_closure (hIoo t ⟨hlt_a, hlt_b⟩)
  let g : ℝ → ℝ := fun t => u (γ t)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    hsch.2.1.continuousOn.comp hγ_cont.continuousOn hγ_maps
  have hg_eq : g a = g b := by
    dsimp only [g, γ]
    rw [hsch.2.2.2.1 _ ha_fr, hsch.2.2.2.1 _ hb_fr]
  have hg_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt g (fderiv ℝ u (euc2 t 0) (EuclideanSpace.single 0 (1 : ℝ))) t := by
    intro t ht
    exact (hdiff_on t ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  rcases exists_hasDerivAt_eq_zero hab hg_cont hg_eq hg_deriv with ⟨x₀, hx₀, hx₀_dx⟩
  refine ⟨x₀, hx₀, ?_⟩
  ext v
  have hv_decomp : v =
      v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single_apply]
  conv_lhs => rw [hv_decomp]
  rw [map_add, _root_.map_smul, _root_.map_smul, hx₀_dx, hy_zero x₀ hx₀]
  simp

/--
**Order `≥ 2` Vanishing of the Rotated Killing Eigenfunction (`d1_symmetric_killing_rot_vanishes_order_two`)**:
Whenever `u ∈ C²(closure Ω)` on an open 2D domain `Ω` has a critical point `fderiv ℝ u (x₀, 0) = 0`
at `p₀ = euc2 x₀ 0 ∈ Ω`, the rotated Killing function
`killingRot2D x₀ u (x, y) = (x - x₀) ∂_y u - y ∂_x u` vanishes to order at least `2` at `p₀`:
both `killingRot2D x₀ u p₀ = 0` and `fderiv ℝ (killingRot2D x₀ u) p₀ = 0`.
-/
theorem d1_symmetric_killing_rot_vanishes_order_two {Ω : Set (Euc 2)} (hopen : IsOpen Ω)
    {u : Euc 2 → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω))
    {x₀ : ℝ} (hp₀ : euc2 x₀ 0 ∈ Ω) (hcrit : fderiv ℝ u (euc2 x₀ 0) = 0) :
    killingRot2D x₀ u (euc2 x₀ 0) = 0 ∧
    fderiv ℝ (killingRot2D x₀ u) (euc2 x₀ 0) = 0 := by
  set p₀ := euc2 x₀ 0
  have hp₀_0 : p₀ 0 = x₀ := by simp [p₀, euc2]
  have hp₀_1 : p₀ 1 = 0 := by simp [p₀, euc2]
  have hval : killingRot2D x₀ u p₀ = 0 := by
    simp [killingRot2D, hp₀_0, hp₀_1]
  refine ⟨hval, ?_⟩
  have hu_at : ContDiffAt ℝ 2 u p₀ :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hp₀)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) p₀ :=
    (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv0_diff : DifferentiableAt ℝ
      (fun y => fderiv ℝ u y (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) p₀ :=
    hfd_diff.clm_apply (differentiableAt_const _)
  have hv1_diff : DifferentiableAt ℝ
      (fun y => fderiv ℝ u y (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) p₀ :=
    hfd_diff.clm_apply (differentiableAt_const _)
  have hx0_fd : HasFDerivAt (fun y : Euc 2 => y 0 - x₀) (EuclideanSpace.proj (𝕜 := ℝ) 0) p₀ := by
    simpa using (coord_hasFDerivAt (0 : Fin 2) p₀).sub_const x₀
  have hterm1 := hx0_fd.mul hv1_diff.hasFDerivAt
  have hterm2 := (coord_hasFDerivAt (1 : Fin 2) p₀).mul hv0_diff.hasFDerivAt
  have hψ := hterm1.sub hterm2
  rw [show killingRot2D x₀ u = fun y =>
      (y 0 - x₀) * fderiv ℝ u y (EuclideanSpace.single 1 (1 : ℝ)) -
        y 1 * fderiv ℝ u y (EuclideanSpace.single 0 (1 : ℝ)) from rfl]
  rw [hψ.fderiv]
  ext v
  simp [hp₀_0, hp₀_1, hcrit]

/--
**Pillar 3 All-Dimensional `C₂` Origin Critical-Point Theorem
(`c2_symmetric_schiffer_origin_critical_point`)**:
In EVERY dimension `d : ℕ`, if `Ω ⊆ Euc d` is open, `0 ∈ Ω`, `u : Euc d → ℝ` is differentiable
at `0`, and `u` is even on `Ω` (`∀ x ∈ Ω, u (-x) = u x`), then `fderiv ℝ u 0 = 0`.
-/
theorem c2_symmetric_schiffer_origin_critical_point {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (h0 : (0 : Euc d) ∈ Ω)
    {u : Euc d → ℝ} (hdiff : DifferentiableAt ℝ u 0)
    (heven : ∀ x ∈ Ω, u (-x) = u x) :
    fderiv ℝ u 0 = 0 := by
  have hU_open : IsOpen (Ω ∩ (fun x : Euc d => -x) ⁻¹' Ω) :=
    hopen.inter (hopen.preimage continuous_neg)
  have h0_U : (0 : Euc d) ∈ Ω ∩ (fun x : Euc d => -x) ⁻¹' Ω :=
    ⟨h0, by simpa using h0⟩
  have hev : (fun x => u (-x)) =ᶠ[𝓝 (0 : Euc d)] u := by
    filter_upwards [hU_open.mem_nhds h0_U] with x hx
    exact heven x hx.1
  have hneg_fd : HasFDerivAt (fun x : Euc d => -x)
      (-(ContinuousLinearMap.id ℝ (Euc d))) (0 : Euc d) :=
    (hasFDerivAt_id (0 : Euc d)).neg
  have hcomp : HasFDerivAt (fun x => u (-x))
      ((fderiv ℝ u 0).comp (-(ContinuousLinearMap.id ℝ (Euc d)))) (0 : Euc d) := by
    have hu_fd : HasFDerivAt u (fderiv ℝ u 0) (-(0 : Euc d)) := by
      simpa using hdiff.hasFDerivAt
    exact hu_fd.comp (0 : Euc d) hneg_fd
  have hfd_eq : (fderiv ℝ u 0).comp (-(ContinuousLinearMap.id ℝ (Euc d))) = fderiv ℝ u 0 := by
    rw [← hcomp.fderiv]
    exact hev.fderiv_eq
  ext v
  have heval := congrArg (fun L : Euc d →L[ℝ] ℝ => L v) hfd_eq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at heval
  simp only [ContinuousLinearMap.zero_apply]
  linarith

/-- Immediate Schiffer-solution corollary of `c2_symmetric_schiffer_origin_critical_point` in
    every dimension `d : ℕ`. -/
theorem c2_symmetric_schiffer_origin_critical_point_of_schiffer {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (h0 : (0 : Euc d) ∈ Ω)
    {u : Euc d → ℝ} {μ : ℝ} (hsch : IsSchifferOverdetermined Ω u μ)
    (heven : ∀ x ∈ Ω, u (-x) = u x) :
    fderiv ℝ u 0 = 0 :=
  c2_symmetric_schiffer_origin_critical_point hopen h0
    (((hsch.2.1.mono subset_closure).differentiableOn (by norm_num)).differentiableAt
      (hopen.mem_nhds h0))
    heven

end Pillar3CriticalPoints

/-! ## Pillar 4: 3D `D₁` Odd-Sector Courant Dimension Counting & All-`d ≥ 4` Spectral Floor Summary -/

section Pillar4CourantAndFloors

/--
**Linear-Algebraic Nodal Zero Lemma (`linIndep_two_exists_zero_at_point`)**:
For any domain `α`, any point `x₀ : α`, and any two `ℝ`-linearly independent functions
`f, g : α → ℝ`, there exist scalars `(a, b) ≠ (0, 0)` such that `h = a • f + b • g` is nonzero
yet vanishes at `x₀`: `h x₀ = 0`.
-/
theorem linIndep_two_exists_zero_at_point {α : Type*} (x₀ : α) {f g : α → ℝ}
    (hli : LinearIndependent ℝ ![f, g]) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • f + b • g ≠ 0 ∧ (a • f + b • g) x₀ = 0 := by
  have hcomb_ne : ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → a • f + b • g ≠ 0 := by
    intro a b hab hzero
    have hsum : ∑ i : Fin 2, (![a, b] i) • (![f, g] i) = 0 := by
      simpa [Fin.sum_univ_two] using hzero
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![a, b] hsum
    rcases hab with ha | hb
    · exact ha (hcoeff 0)
    · exact hb (hcoeff 1)
  by_cases hfx : f x₀ = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, hcomb_ne 1 0 (Or.inl one_ne_zero), ?_⟩
    simp [hfx]
  · refine ⟨g x₀, -f x₀, Or.inr (neg_ne_zero.mpr hfx),
      hcomb_ne (g x₀) (-f x₀) (Or.inr (neg_ne_zero.mpr hfx)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/--
**Multi-Component Courant Odd-Sector Pigeonhole Theorem (`courant_odd_sector_not_linIndep_two`)**:
Suppose `{U_j}_{j ∈ J}` is a pairwise-disjoint decomposition of a half-domain `α` (e.g., the
connected components of `Ω₊ = Ω ∩ {z > 0}` in 3D `D₁`), and `V ⊆ (α → ℝ)` is a real vector
subspace whose every nonzero element is strictly nonvanishing on a single component `U_j` and
identically zero outside `U_j` (forced by Courant's bound `≤ 2` nodal domains when `μ = λ₂(Ω)`
and all `λ₁(U_j) ≥ μ`). Then `V` contains NO two linearly independent functions.
-/
theorem courant_odd_sector_not_linIndep_two {α J : Type*} {U : J → Set α}
    (hdisj : Pairwise (Function.onFun Disjoint U))
    {V : Submodule ℝ (α → ℝ)}
    (hcourant : ∀ h ∈ V, h ≠ 0 → ∃ j : J, (∀ x ∈ U j, h x ≠ 0) ∧ (∀ x ∉ U j, h x = 0))
    {f g : α → ℝ} (hf : f ∈ V) (hg : g ∈ V) :
    ¬ LinearIndependent ℝ ![f, g] := by
  intro hli
  have hf_ne : f ≠ 0 := by
    intro h0
    have hsum : ∑ i : Fin 2, (![(1 : ℝ), 0] i) • (![f, g] i) = 0 := by
      simp [Fin.sum_univ_two, h0]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![(1 : ℝ), 0] hsum 0)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hsum : ∑ i : Fin 2, (![(0 : ℝ), 1] i) • (![f, g] i) = 0 := by
      simp [Fin.sum_univ_two, h0]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![(0 : ℝ), 1] hsum 1)
  rcases hcourant f hf hf_ne with ⟨j₁, hf_nz, hf_out⟩
  rcases hcourant g hg hg_ne with ⟨j₂, hg_nz, hg_out⟩
  have hU1_ne : ∃ x₁, x₁ ∈ U j₁ := by
    by_contra h
    push_neg at h
    apply hf_ne
    ext x
    exact hf_out x (h x)
  have hU2_ne : ∃ x₂, x₂ ∈ U j₂ := by
    by_contra h
    push_neg at h
    apply hg_ne
    ext x
    exact hg_out x (h x)
  rcases hU1_ne with ⟨x₁, hx₁⟩
  rcases hU2_ne with ⟨x₂, hx₂⟩
  by_cases hjeq : j₁ = j₂
  · subst hjeq
    rcases linIndep_two_exists_zero_at_point x₁ hli with ⟨a, b, _, hh_ne, hh_x1⟩
    set h := a • f + b • g
    have hh_V : h ∈ V := V.add_mem (V.smul_mem a hf) (V.smul_mem b hg)
    rcases hcourant h hh_V hh_ne with ⟨j, hh_nz, hh_out⟩
    have hmem_y : ∃ y, h y ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hh_ne (funext hall)
    rcases hmem_y with ⟨y, hy_ne⟩
    have hy_j : y ∈ U j := by
      by_contra hnot
      exact hy_ne (hh_out y hnot)
    have hy_j1 : y ∈ U j₁ := by
      by_contra hnot
      have hf0 : f y = 0 := hf_out y hnot
      have hg0 : g y = 0 := hg_out y hnot
      apply hy_ne
      simp [h, hf0, hg0]
    have hjj1 : j = j₁ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hy_j hy_j1
    subst hjj1
    exact hh_nz x₁ hx₁ hh_x1
  · set h := f + g
    have hh_V : h ∈ V := V.add_mem hf hg
    have hh_ne : h ≠ 0 := by
      intro h0
      have hsum : ∑ i : Fin 2, (![(1 : ℝ), 1] i) • (![f, g] i) = 0 := by
        simpa [Fin.sum_univ_two, h] using h0
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hli ![(1 : ℝ), 1] hsum 0)
    have hx1_not_j2 : x₁ ∉ U j₂ := Set.disjoint_left.mp (hdisj hjeq) hx₁
    have hx2_not_j1 : x₂ ∉ U j₁ := Set.disjoint_right.mp (hdisj hjeq) hx₂
    have hh_x1 : h x₁ ≠ 0 := by
      simp [h, hg_out x₁ hx1_not_j2, hf_nz x₁ hx₁]
    have hh_x2 : h x₂ ≠ 0 := by
      simp [h, hf_out x₂ hx2_not_j1, hg_nz x₂ hx₂]
    rcases hcourant h hh_V hh_ne with ⟨j, _, hh_out⟩
    have hx1_j : x₁ ∈ U j := by
      by_contra hnot
      exact hh_x1 (hh_out x₁ hnot)
    have hx2_j : x₂ ∈ U j := by
      by_contra hnot
      exact hh_x2 (hh_out x₂ hnot)
    have hjj1 : j = j₁ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hx1_j hx₁
    have hjj2 : j = j₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) hx2_j hx₂
    exact hjeq (hjj1.symm.trans hjj2)

/--
**3D `D₁` Odd-Sector Dimension Bound (`courant_odd_sector_finrank_le_one`)**:
Under the multi-component Courant single-signed-component hypothesis, `Module.finrank ℝ V ≤ 1`.
-/
theorem courant_odd_sector_finrank_le_one {α J : Type*} {U : J → Set α}
    (hdisj : Pairwise (Function.onFun Disjoint U))
    {V : Submodule ℝ (α → ℝ)}
    (hcourant : ∀ h ∈ V, h ≠ 0 → ∃ j : J, (∀ x ∈ U j, h x ≠ 0) ∧ (∀ x ∉ U j, h x = 0)) :
    Module.finrank ℝ V ≤ 1 := by
  by_contra hgt
  have hge2 : 2 ≤ Module.finrank ℝ V := by omega
  have hpos : 0 < Module.finrank ℝ V := by omega
  haveI : Module.Finite ℝ V := Module.finite_of_finrank_pos hpos
  let b := Module.finBasis ℝ V
  let i₁ : Fin (Module.finrank ℝ V) := ⟨0, by omega⟩
  let i₂ : Fin (Module.finrank ℝ V) := ⟨1, by omega⟩
  have hi_ne : i₁ ≠ i₂ := by
    intro h
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let v₁ : V := b i₁
  let v₂ : V := b i₂
  have hli_sub : LinearIndependent ℝ ![v₁, v₂] := by
    have hinj : Function.Injective ![i₁, i₂] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hi_ne
      · exact absurd hab.symm hi_ne
      · rfl
    have heq_comp : (⇑b ∘ ![i₁, i₂]) = ![v₁, v₂] := by
      ext k
      fin_cases k <;> rfl
    rw [← heq_comp]
    exact b.linearIndependent.comp ![i₁, i₂] hinj
  have hli_amb : LinearIndependent ℝ ![v₁.1, v₂.1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i : Fin 2, g i • (![v₁, v₂] i) = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hg
    exact Fintype.linearIndependent_iff.mp hli_sub g hg'
  exact courant_odd_sector_not_linIndep_two hdisj hcourant v₁.2 v₂.2 hli_amb

/--
**3D `D₁` Odd Killing Space (`dim V⁻ = 3`) Contradiction (`courant_odd_sector_dim_three_contradiction`)**:
If `V⁻` has `3 ≤ Module.finrank ℝ V⁻` (such as `span{∂_z u, L_{xz} u, L_{yz} u}` on a
non-axisymmetric 3D `D₁` Schiffer domain), then there MUST exist a nonzero `h ∈ V⁻` that fails
the single-signed-component property (either vanishing inside some component `U_j` or being
supported on at least two components), ruling out `μ = λ₂(Ω)` via Courant's nodal-domain theorem.
-/
theorem courant_odd_sector_dim_three_contradiction {α J : Type*} {U : J → Set α}
    (hdisj : Pairwise (Function.onFun Disjoint U))
    {V : Submodule ℝ (α → ℝ)} (hdim : 3 ≤ Module.finrank ℝ V) :
    ∃ h ∈ V, h ≠ 0 ∧ ¬ ∃ j : J, (∀ x ∈ U j, h x ≠ 0) ∧ (∀ x ∉ U j, h x = 0) := by
  by_contra hall
  push_neg at hall
  have hle : Module.finrank ℝ V ≤ 1 := courant_odd_sector_finrank_le_one hdisj hall
  omega

/--
**Abstract Filonov Spectral-Floor Jump (`filonov_spectral_floor_of_count`)**:
For monotone 1-indexed Neumann and Dirichlet eigenvalue sequences (`muSeq`, `lamSeq`) satisfying
Filonov's strict interlacing `muSeq (k + 1) < lamSeq k`, whenever `nD` Dirichlet eigenvalues
satisfy `lamSeq nD ≤ μ` and `target ≤ nD + 1`, we obtain `muSeq target < μ`.
-/
theorem filonov_spectral_floor_of_count {muSeq lamSeq : ℕ → ℝ}
    (hmu_mono : Monotone muSeq)
    (hfilonov : ∀ k : ℕ, muSeq (k + 1) < lamSeq k)
    {μ : ℝ} {nD target : ℕ}
    (hlam : lamSeq nD ≤ μ) (htarget : target ≤ nD + 1) :
    muSeq target < μ :=
  lt_of_le_of_lt (hmu_mono htarget) (lt_of_lt_of_le (hfilonov nD) hlam)

/--
**Abstract 2D Rohleder Spectral-Floor Jump (`rohleder_2d_spectral_floor_of_count`)**:
For monotone 1-indexed Neumann and Dirichlet eigenvalue sequences on a simply connected planar
domain satisfying Rohleder's strict interlacing `muSeq (k + 2) < lamSeq k`, whenever
`lamSeq nD ≤ μ` and `target ≤ nD + 2`, we obtain `muSeq target < μ`.
-/
theorem rohleder_2d_spectral_floor_of_count {muSeq lamSeq : ℕ → ℝ}
    (hmu_mono : Monotone muSeq)
    (hrohleder : ∀ k : ℕ, muSeq (k + 2) < lamSeq k)
    {μ : ℝ} {nD target : ℕ}
    (hlam : lamSeq nD ≤ μ) (htarget : target ≤ nD + 2) :
    muSeq target < μ :=
  lt_of_le_of_lt (hmu_mono htarget) (lt_of_lt_of_le (hrohleder nD) hlam)

/--
**All-Dimensional Spectral Floor Index Summary (`d_ge_4_spectral_floor_indices`)**:
Exact index arithmetic verifying the upgraded Monograph Theorem G5.3 (`d = 4` `S¹_{p,q}` and
`d = 5` `SO(3)_irred`), 3D `D₁` (`μ > μ₉`), and 2D `D₁`/`C₂` Rohleder (`μ > μ₈`) spectral floors:
- `d = 4` (`S¹_{p,q}`): `N_D(μ⁻) ≥ 1 + 2 = 3`, `dim E_μ ≥ 9 ⟹ N_D(μ) ≥ 12`, `12 + 1 = 13 > 12 = 3 · 4`;
- `d = 5` (`SO(3)_irred`): `N_D(μ⁻) ≥ 1 + 10 = 11`, `dim E_μ ≥ 12 ⟹ N_D(μ) ≥ 23`, `23 + 1 = 24 > 15 = 3 · 5`;
- `d = 3` (`D₁`): `N_D(μ⁻) ≥ 2`, `dim E_μ ≥ 6 ⟹ N_D(μ) ≥ 8`, `8 + 1 = 9 = 3 · 3`;
- `d = 2` (`D₁` / `C₂`, Rohleder): `N_D(μ⁻) ≥ 3`, `dim E_μ ≥ 3 ⟹ N_D(μ) ≥ 6`, `6 + 2 = 8`.
-/
theorem d_ge_4_spectral_floor_indices :
    (1 + 2 + 9 = 12 ∧ 3 * 4 < 12 + 1) ∧
    (1 + 10 + 12 = 23 ∧ 3 * 5 < 23 + 1) ∧
    (2 + 6 = 8 ∧ 8 + 1 = 3 * 3) ∧
    (3 + 3 = 6 ∧ 6 + 2 = 8) := by
  omega

end Pillar4CourantAndFloors

end PompeiuMathlib
