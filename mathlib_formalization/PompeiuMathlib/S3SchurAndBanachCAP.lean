import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.IntervalArithmetic
import PompeiuMathlib.KrawczykAndCurvatureBridge

/-!
# S3 Infinite-Dimensional Banach, Schur-Complement, Weyl & Tail CAP Infrastructure

This module formalizes the foundational infinite-dimensional functional-analytic engine
for the S3 Computer-Assisted Proof (CAP) bridge (`Batch E2 Part 1` in `pompeiu_action_plan.md`):

1. **Neumann-Series Approximate-Inverse Invertibility & Explicit Operator Norm Bound**
   (`neumann_invertibility_of_approx_inv`, `neumann_invertibility_of_unit_approx_inv`,
   `neumann_equiv_of_approx_inv`, `norm_apply_ge_of_approx_inv`):
   On any complete normed ring `R` (and in particular `E →L[ℝ] E` for any real Banach space `E`),
   an approximate inverse `Y` with defect `q < 1` certifies exact invertibility, an explicit
   inverse norm bound `‖A⁻¹‖ ≤ ‖Y‖ / (1 - q)`, injectivity, and a coercive lower bound on `‖A x‖`.

2. **Infinite-Dimensional 2×2 Block-Operator Schur Complement Invertibility**
   (`blockOp`, `blockSchurEquiv`, `block_schur_complement_invertible`,
   `block_schur_invertible_of_tail_bound`):
   Constructs the exact Banachiewicz–Schur inverse of a bounded 2×2 block operator on a product
   `X × Y` of real Banach spaces (finite core `X`, infinite tail `Y`), and proves that a
   certified approximate finite inverse `YA` plus a diagonally dominated tail bound `qS < 1`
   certifies full infinite-dimensional invertibility with an explicit inverse norm bound.

3. **Full Infinite-Dimensional Banach-Space Fréchet-Derivative Radii-Polynomial Theorem**
   (`banach_radii_polynomial_unique_zero`, `banach_radii_polynomial_of_strict_poly`,
   `banach_radii_polynomial_of_lipschitz_fderiv`, `banach_radii_polynomial_uniform_bound`):
   Upgrades 1D Krawczyk and metric-space fixed-point bridges to the full Fréchet-differentiable
   Banach-space Radii-Polynomial / Newton–Kantorovich uniqueness theorem.

4. **Multiplicative Weyl Spectral Isolation Stability & Symmetric Gershgorin SPD Bridge**
   (`rayleigh_quotient_multiplicative_bound`, `eigenvalue_multiplicative_bound`,
   `weyl_multiplicative_spectral_gap`, `weyl_multiplicative_spectral_gap_symmetric`,
   `quadratic_form_multiplicative_of_potential_bound`,
   `quadForm_ge_of_diag_dominant_real`, `spd_of_diag_dominant_real`):
   Formalizes the exact multiplicative potential-perturbation spectral-gap isolation argument
   and symmetric Gershgorin positive-definiteness certification used in CAP-3 (`D₁₀`) and
   CAP-5B (`D₁₈₂`).

5. **Exact Geometric Series & Bessel Power-Series Tail Bounds**
   (`geometric_series_tail_bound`, `partial_sum_sub_tsum_bound`,
   `bessel_power_series_tail_bound`):
   Formalizes the exact geometric ratio truncation certificate `|a_N| * r / (1 - r)` matching
   `iv_besselj_pt` in `cap_certifiers/cap3_d10_rigorous_certifier.py`.

## References

- J. B. van den Berg & J.-P. Lessard, *Rigorous Numerics in Dynamics*,
  Notices of the American Mathematical Society 62(9) (2015), 1057–1061.
- M. T. Nakao, M. Plum, Y. Watanabe, *Numerical Verification Methods and Computer-Assisted
  Proofs for Partial Differential Equations*, Springer Series in Computational Mathematics 53
  (2019).
- F. Wang, K. Mischaikow, M. Gameiro, *A Lean 4 Framework for the Radii Polynomial Method*,
  `arXiv:2610.02335` (Oct 2026).
- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu
  and Schiffer conjectures*, `arXiv:2608.01579` (Aug 2026).

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Metric Finset
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Neumann-Series Approximate-Inverse Invertibility & Explicit Norm Bounds -/

section NeumannSeries

/--
Algebraic norm bound for the inverse of a unit `u` in any normed ring `R` given an approximate
left inverse `Y` with defect `‖1 - Y * u‖ ≤ q < 1`:
`‖(u⁻¹ : R)‖ ≤ ‖Y‖ / (1 - q)`.
-/
private lemma norm_unit_inv_le_of_approx_left_inv
    {R : Type*} [NormedRing R]
    (u : Rˣ) (Y : R) (q : ℝ)
    (hq : q < 1) (hL : ‖(1 : R) - Y * (u : R)‖ ≤ q) :
    ‖((u⁻¹ : Rˣ) : R)‖ ≤ ‖Y‖ / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hid : ((u⁻¹ : Rˣ) : R) = Y + (1 - Y * (u : R)) * ((u⁻¹ : Rˣ) : R) := by
    rw [sub_mul, one_mul, mul_assoc, Units.mul_inv, mul_one, add_sub_cancel]
  have hnorm : ‖((u⁻¹ : Rˣ) : R)‖ ≤ ‖Y‖ + q * ‖((u⁻¹ : Rˣ) : R)‖ := by
    calc ‖((u⁻¹ : Rˣ) : R)‖
        = ‖Y + (1 - Y * (u : R)) * ((u⁻¹ : Rˣ) : R)‖ := by rw [← hid]
      _ ≤ ‖Y‖ + ‖(1 - Y * (u : R)) * ((u⁻¹ : Rˣ) : R)‖ := norm_add_le _ _
      _ ≤ ‖Y‖ + ‖1 - Y * (u : R)‖ * ‖((u⁻¹ : Rˣ) : R)‖ :=
          add_le_add_left (norm_mul_le _ _) _
      _ ≤ ‖Y‖ + q * ‖((u⁻¹ : Rˣ) : R)‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) _
  rw [le_div_iff₀ h1q]
  nlinarith

/--
**Neumann-Series Approximate-Inverse Invertibility Theorem (Two-Sided Defect)**:
On any complete normed ring `R` (e.g. a real Banach algebra or `E →L[ℝ] E` for any Banach space `E`),
if `A Y : R` and `q < 1` satisfy `‖1 - Y * A‖ ≤ q` and `‖1 - A * Y‖ ≤ q`, then:
1. `A` is a unit (`hA : IsUnit A`), and
2. its exact inverse satisfies the explicit bound `‖((hA.unit⁻¹ : Rˣ) : R)‖ ≤ ‖Y‖ / (1 - q)`.
-/
theorem neumann_invertibility_of_approx_inv
    {R : Type*} [NormedRing R] [CompleteSpace R]
    (A Y : R) (q : ℝ)
    (hq : q < 1)
    (hL : ‖(1 : R) - Y * A‖ ≤ q)
    (hR : ‖(1 : R) - A * Y‖ ≤ q) :
    ∃ hA : IsUnit A, ‖((hA.unit⁻¹ : Rˣ) : R)‖ ≤ ‖Y‖ / (1 - q) := by
  have hL_lt : ‖(1 : R) - Y * A‖ < 1 := lt_of_le_of_lt hL hq
  have hR_lt : ‖(1 : R) - A * Y‖ < 1 := lt_of_le_of_lt hR hq
  let uL : Rˣ := Units.oneSub ((1 : R) - Y * A) hL_lt
  let uR : Rˣ := Units.oneSub ((1 : R) - A * Y) hR_lt
  have huL_val : (uL : R) = Y * A := by
    simp [uL, Units.val_oneSub]
  have huR_val : (uR : R) = A * Y := by
    simp [uR, Units.val_oneSub]
  let Linv : R := ((uL⁻¹ : Rˣ) : R) * Y
  let Rinv : R := Y * ((uR⁻¹ : Rˣ) : R)
  have hLA : Linv * A = 1 := by
    calc Linv * A = ((uL⁻¹ : Rˣ) : R) * (Y * A) := mul_assoc _ _ _
      _ = ((uL⁻¹ : Rˣ) : R) * (uL : R) := by rw [← huL_val]
      _ = 1 := uL.inv_mul
  have hAR : A * Rinv = 1 := by
    calc A * Rinv = (A * Y) * ((uR⁻¹ : Rˣ) : R) := (mul_assoc _ _ _).symm
      _ = (uR : R) * ((uR⁻¹ : Rˣ) : R) := by rw [← huR_val]
      _ = 1 := uR.mul_inv
  have hLR : Linv = Rinv := by
    calc Linv = Linv * 1 := (mul_one _).symm
      _ = Linv * (A * Rinv) := by rw [hAR]
      _ = (Linv * A) * Rinv := (mul_assoc _ _ _).symm
      _ = 1 * Rinv := by rw [hLA]
      _ = Rinv := one_mul _
  let uA : Rˣ :=
    { val := A
      inv := Linv
      val_inv := by rw [hLR]; exact hAR
      inv_val := hLA }
  have hA : IsUnit A := ⟨uA, rfl⟩
  refine ⟨hA, ?_⟩
  have hL' : ‖(1 : R) - Y * (hA.unit : R)‖ ≤ q := by simpa [IsUnit.unit_spec] using hL
  exact norm_unit_inv_le_of_approx_left_inv hA.unit Y q hq hL'

/--
**Neumann-Series Approximate-Inverse Invertibility Theorem (Unit Preconditioner)**:
When the approximate inverse `Y` is already known to be a unit (`IsUnit Y`), the single
one-sided defect bound `‖1 - Y * A‖ ≤ q < 1` already implies two-sided invertibility `IsUnit A`
with explicit inverse norm bound `‖((hA.unit⁻¹ : Rˣ) : R)‖ ≤ ‖Y‖ / (1 - q)`.
-/
theorem neumann_invertibility_of_unit_approx_inv
    {R : Type*} [NormedRing R] [CompleteSpace R]
    (A Y : R) (q : ℝ)
    (hY : IsUnit Y)
    (hq : q < 1)
    (hL : ‖(1 : R) - Y * A‖ ≤ q) :
    ∃ hA : IsUnit A, ‖((hA.unit⁻¹ : Rˣ) : R)‖ ≤ ‖Y‖ / (1 - q) := by
  have hL_lt : ‖(1 : R) - Y * A‖ < 1 := lt_of_le_of_lt hL hq
  let uL : Rˣ := Units.oneSub ((1 : R) - Y * A) hL_lt
  let uA : Rˣ := hY.unit⁻¹ * uL
  have huA_val : (uA : R) = A := by
    calc (uA : R) = ((hY.unit⁻¹ : Rˣ) : R) * (uL : R) := rfl
      _ = ((hY.unit⁻¹ : Rˣ) : R) * (Y * A) := by simp [uL, Units.val_oneSub]
      _ = (((hY.unit⁻¹ : Rˣ) : R) * (hY.unit : R)) * A := by
          rw [IsUnit.unit_spec, mul_assoc]
      _ = 1 * A := by rw [Units.inv_mul]
      _ = A := one_mul A
  have hA : IsUnit A := ⟨uA, huA_val⟩
  refine ⟨hA, ?_⟩
  have hL' : ‖(1 : R) - Y * (hA.unit : R)‖ ≤ q := by simpa [IsUnit.unit_spec] using hL
  exact norm_unit_inv_le_of_approx_left_inv hA.unit Y q hq hL'

/--
**Banach-Space Continuous Linear Equivalence via Neumann Series**:
Specialized to the Banach algebra `E →L[ℝ] E` on any real Banach space `E`, an approximate
inverse `Y : E →L[ℝ] E` satisfying `‖id - Y ∘ A‖ ≤ q < 1` and `‖id - A ∘ Y‖ ≤ q < 1`
produces a `ContinuousLinearEquiv` `e : E ≃L[ℝ] E` with `e.toContinuousLinearMap = A`,
`Function.Bijective A`, and `‖e.symm.toContinuousLinearMap‖ ≤ ‖Y‖ / (1 - q)`.
-/
theorem neumann_equiv_of_approx_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A Y : E →L[ℝ] E) (q : ℝ)
    (hq : q < 1)
    (hL : ‖ContinuousLinearMap.id ℝ E - Y.comp A‖ ≤ q)
    (hR : ‖ContinuousLinearMap.id ℝ E - A.comp Y‖ ≤ q) :
    ∃ e : E ≃L[ℝ] E,
      e.toContinuousLinearMap = A ∧
      Function.Bijective A ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ ‖Y‖ / (1 - q) := by
  have hL' : ‖(1 : E →L[ℝ] E) - Y * A‖ ≤ q := hL
  have hR' : ‖(1 : E →L[ℝ] E) - A * Y‖ ≤ q := hR
  rcases neumann_invertibility_of_approx_inv A Y q hq hL' hR' with ⟨hA, hnorm⟩
  let u : (E →L[ℝ] E)ˣ := hA.unit
  have hu_val : (u : E →L[ℝ] E) = A := hA.unit_spec
  let Ainv : E →L[ℝ] E := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
  have hleft : ∀ x : E, Ainv (A x) = x := by
    intro x
    have hmul : Ainv * A = 1 := by
      rw [← hu_val]
      exact u.inv_mul
    have hx := ContinuousLinearMap.ext_iff.mp hmul x
    simpa [ContinuousLinearMap.mul_apply] using hx
  have hright : ∀ x : E, A (Ainv x) = x := by
    intro x
    have hmul : A * Ainv = 1 := by
      rw [← hu_val]
      exact u.mul_inv
    have hx := ContinuousLinearMap.ext_iff.mp hmul x
    simpa [ContinuousLinearMap.mul_apply] using hx
  let e : E ≃L[ℝ] E :=
    { toLinearEquiv :=
        { toFun := A
          invFun := Ainv
          map_add' := A.map_add
          map_smul' := A.map_smul
          left_inv := hleft
          right_inv := hright }
      continuous_toFun := A.continuous
      continuous_invFun := Ainv.continuous }
  refine ⟨e, ?_, ?_, ?_⟩
  · ext x; rfl
  · exact e.bijective
  · have hsymm : e.symm.toContinuousLinearMap = Ainv := by ext x; rfl
    rw [hsymm]
    exact hnorm

/--
**Lower-Bound, Injectivity, and Spectrum-Exclusion Corollary**:
On any real normed space `E` (including any Banach space), if `A Y : E →L[ℝ] E` satisfy the
one-sided defect bound `‖id - Y ∘ A‖ ≤ q < 1`, then:
1. `(1 - q) * ‖x‖ ≤ ‖Y‖ * ‖A x‖` for every `x : E`,
2. `A` is injective (`Function.Injective A`), and
3. if `0 < ‖Y‖`, then `((1 - q) / ‖Y‖) * ‖x‖ ≤ ‖A x‖` for every `x : E`.
-/
theorem norm_apply_ge_of_approx_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A Y : E →L[ℝ] E) (q : ℝ)
    (hq : q < 1)
    (hL : ‖ContinuousLinearMap.id ℝ E - Y.comp A‖ ≤ q) :
    (∀ x : E, (1 - q) * ‖x‖ ≤ ‖Y‖ * ‖A x‖) ∧
    Function.Injective A ∧
    (0 < ‖Y‖ → ∀ x : E, ((1 - q) / ‖Y‖) * ‖x‖ ≤ ‖A x‖) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hbound : ∀ x : E, (1 - q) * ‖x‖ ≤ ‖Y‖ * ‖A x‖ := by
    intro x
    have hx_eq : x = (ContinuousLinearMap.id ℝ E - Y.comp A) x + Y (A x) := by
      simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    have h1 : ‖x‖ ≤ ‖(ContinuousLinearMap.id ℝ E - Y.comp A) x‖ + ‖Y (A x)‖ := by
      calc ‖x‖ = ‖(ContinuousLinearMap.id ℝ E - Y.comp A) x + Y (A x)‖ := by rw [← hx_eq]
        _ ≤ ‖(ContinuousLinearMap.id ℝ E - Y.comp A) x‖ + ‖Y (A x)‖ := norm_add_le _ _
    have h2 : ‖(ContinuousLinearMap.id ℝ E - Y.comp A) x‖ ≤ q * ‖x‖ :=
      le_trans (ContinuousLinearMap.le_opNorm _ x)
        (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
    have h3 : ‖Y (A x)‖ ≤ ‖Y‖ * ‖A x‖ := ContinuousLinearMap.le_opNorm Y (A x)
    nlinarith
  have hinj : Function.Injective A := by
    intro x y hxy
    have hsub : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle := hbound (x - y)
    rw [hsub, norm_zero, mul_zero] at hle
    have hnorm0 : ‖x - y‖ = 0 := by
      nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hdiv : 0 < ‖Y‖ → ∀ x : E, ((1 - q) / ‖Y‖) * ‖x‖ ≤ ‖A x‖ := by
    intro hYpos x
    rw [div_mul_eq_mul_div, div_le_iff₀ hYpos]
    linarith [hbound x]
  exact ⟨hbound, hinj, hdiv⟩

end NeumannSeries

/-! ## 2. Infinite-Dimensional 2×2 Block-Operator Schur Complement Invertibility -/

section BlockSchurComplement

/--
Bounded 2×2 block linear operator `M : (X × Y) →L[ℝ] (X × Y)` acting by
`M (x, y) = (A x + B y, C x + D y)`.
-/
def blockOp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] X) (C : X →L[ℝ] Y) (D : Y →L[ℝ] Y) :
    (X × Y) →L[ℝ] (X × Y) :=
  (A.comp (ContinuousLinearMap.fst ℝ X Y) + B.comp (ContinuousLinearMap.snd ℝ X Y)).prod
    (C.comp (ContinuousLinearMap.fst ℝ X Y) + D.comp (ContinuousLinearMap.snd ℝ X Y))

@[simp]
theorem blockOp_apply {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] X) (C : X →L[ℝ] Y) (D : Y →L[ℝ] Y)
    (x : X) (y : Y) :
    blockOp A B C D (x, y) = (A x + B y, C x + D y) := by
  simp [blockOp]

/--
Explicit operator-norm upper bound for a 2×2 block operator on `X × Y` (with the standard
product max norm `‖(x, y)‖ = max ‖x‖ ‖y‖`):
`‖blockOp P Q R T‖ ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖T‖)`.
-/
theorem norm_blockOp_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] X) (Q : Y →L[ℝ] X) (R : X →L[ℝ] Y) (T : Y →L[ℝ] Y) :
    ‖blockOp P Q R T‖ ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖T‖) := by
  have hC : 0 ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖T‖) :=
    le_trans (add_nonneg (norm_nonneg P) (norm_nonneg Q)) (le_max_left _ _)
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun z => ?_
  rcases z with ⟨x, y⟩
  rw [blockOp_apply, Prod.norm_def, Prod.norm_def]
  have hx : ‖x‖ ≤ max ‖x‖ ‖y‖ := le_max_left _ _
  have hy : ‖y‖ ≤ max ‖x‖ ‖y‖ := le_max_right _ _
  have h1 : ‖P x + Q y‖ ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖T‖) * max ‖x‖ ‖y‖ := by
    calc ‖P x + Q y‖
        ≤ ‖P x‖ + ‖Q y‖ := norm_add_le _ _
      _ ≤ ‖P‖ * ‖x‖ + ‖Q‖ * ‖y‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm P x) (ContinuousLinearMap.le_opNorm Q y)
      _ ≤ ‖P‖ * max ‖x‖ ‖y‖ + ‖Q‖ * max ‖x‖ ‖y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg P))
            (mul_le_mul_of_nonneg_left hy (norm_nonneg Q))
      _ = (‖P‖ + ‖Q‖) * max ‖x‖ ‖y‖ := by ring
      _ ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖T‖) * max ‖x‖ ‖y‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_trans (norm_nonneg x) hx)
  have h2 : ‖R x + T y‖ ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖T‖) * max ‖x‖ ‖y‖ := by
    calc ‖R x + T y‖
        ≤ ‖R x‖ + ‖T y‖ := norm_add_le _ _
      _ ≤ ‖R‖ * ‖x‖ + ‖T‖ * ‖y‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm R x) (ContinuousLinearMap.le_opNorm T y)
      _ ≤ ‖R‖ * max ‖x‖ ‖y‖ + ‖T‖ * max ‖x‖ ‖y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg R))
            (mul_le_mul_of_nonneg_left hy (norm_nonneg T))
      _ = (‖R‖ + ‖T‖) * max ‖x‖ ‖y‖ := by ring
      _ ≤ max (‖P‖ + ‖Q‖) (‖R‖ + ‖T‖) * max ‖x‖ ‖y‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans (norm_nonneg x) hx)
  exact max_le h1 h2

/--
**Explicit Banachiewicz–Schur 2×2 Block-Operator Equivalence**:
Given continuous linear operators `A, B, C, D` on `X × Y`, an inverse equivalence `Ainv` for `A`,
and an inverse equivalence `Sinv` for the Schur complement `S = D - C ∘ A⁻¹ ∘ B`, constructs
explicitly the continuous linear equivalence `Minv : (X × Y) ≃L[ℝ] (X × Y)` whose forward map
is `blockOp A B C D` and whose inverse is given by the Banachiewicz–Schur formula:
```
M⁻¹ = [ A⁻¹ + A⁻¹ B S⁻¹ C A⁻¹,  -A⁻¹ B S⁻¹ ]
      [ -S⁻¹ C A⁻¹,              S⁻¹       ]
```
-/
def blockSchurEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] X) (C : X →L[ℝ] Y) (D : Y →L[ℝ] Y)
    (Ainv : X ≃L[ℝ] X) (hA : Ainv.toContinuousLinearMap = A)
    (Sinv : Y ≃L[ℝ] Y)
    (hS : Sinv.toContinuousLinearMap = D - C.comp (Ainv.symm.toContinuousLinearMap.comp B)) :
    (X × Y) ≃L[ℝ] (X × Y) :=
  let A_inv : X →L[ℝ] X := Ainv.symm.toContinuousLinearMap
  let S_inv : Y →L[ℝ] Y := Sinv.symm.toContinuousLinearMap
  let M : (X × Y) →L[ℝ] (X × Y) := blockOp A B C D
  let inv11 : X →L[ℝ] X := A_inv + A_inv.comp (B.comp (S_inv.comp (C.comp A_inv)))
  let inv12 : Y →L[ℝ] X := -(A_inv.comp (B.comp S_inv))
  let inv21 : X →L[ℝ] Y := -(S_inv.comp (C.comp A_inv))
  let inv22 : Y →L[ℝ] Y := S_inv
  let MinvOp : (X × Y) →L[ℝ] (X × Y) := blockOp inv11 inv12 inv21 inv22
  have hAAinv : ∀ x : X, A (A_inv x) = x := fun x => by
    rw [← hA]
    exact Ainv.apply_symm_apply x
  have hAinvA : ∀ x : X, A_inv (A x) = x := fun x => by
    rw [← hA]
    exact Ainv.symm_apply_apply x
  have hSSinv : ∀ y : Y, D (S_inv y) - C (A_inv (B (S_inv y))) = y := fun y => by
    have hval : (D - C.comp (A_inv.comp B)) (S_inv y) = y := by
      rw [← hS]
      exact Sinv.apply_symm_apply y
    simpa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply] using hval
  have hSinvS : ∀ y : Y, S_inv (D y - C (A_inv (B y))) = y := fun y => by
    have hval : S_inv ((D - C.comp (A_inv.comp B)) y) = y := by
      rw [← hS]
      exact Sinv.symm_apply_apply y
    simpa [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply] using hval
  { toLinearEquiv :=
      { toFun := M
        invFun := MinvOp
        map_add' := M.map_add
        map_smul' := M.map_smul
        left_inv := fun ⟨x, y⟩ => by
          dsimp only [M, MinvOp]
          rw [blockOp_apply, blockOp_apply]
          have hAp : A_inv (A x + B y) = x + A_inv (B y) := by
            rw [map_add, hAinvA]
          have h2 : inv21 (A x + B y) + inv22 (C x + D y) = y := by
            dsimp only [inv21, inv22]
            simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, hAp]
            rw [map_add C x (A_inv (B y)), ← sub_eq_neg_add, ← map_sub S_inv]
            have hsub : C x + D y - (C x + C (A_inv (B y))) = D y - C (A_inv (B y)) := by abel
            rw [hsub, hSinvS]
          have h1 : inv11 (A x + B y) + inv12 (C x + D y) = x := by
            dsimp only [inv11, inv12]
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
              ContinuousLinearMap.comp_apply]
            have hmid :
                S_inv (C (A_inv (A x + B y))) - S_inv (C x + D y) = -y := by
              have hneg := congrArg Neg.neg h2
              dsimp only [inv21, inv22] at hneg
              simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply] at hneg
              rw [neg_add, neg_neg] at hneg
              simpa [sub_eq_add_neg] using hneg
            calc A_inv (A x + B y) + A_inv (B (S_inv (C (A_inv (A x + B y))))) +
                  -(A_inv (B (S_inv (C x + D y))))
                = A_inv (A x + B y) +
                  A_inv (B (S_inv (C (A_inv (A x + B y))) - S_inv (C x + D y))) := by
                  rw [map_sub B, map_sub A_inv]; abel
              _ = (x + A_inv (B y)) + A_inv (B (-y)) := by rw [hmid, hAp]
              _ = x := by rw [map_neg B, map_neg A_inv]; abel
          exact Prod.ext h1 h2
        right_inv := fun ⟨x, y⟩ => by
          dsimp only [M, MinvOp]
          rw [blockOp_apply, blockOp_apply]
          set u : X := A_inv x
          set v : Y := S_inv (y - C u)
          have hv : inv21 x + inv22 y = v := by
            dsimp only [inv21, inv22]
            simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply]
            rw [← sub_eq_neg_add, ← map_sub S_inv]
          have hu : inv11 x + inv12 y = u - A_inv (B v) := by
            dsimp only [inv11, inv12]
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
              ContinuousLinearMap.comp_apply]
            have hsubv : S_inv (C u) - S_inv y = -v := by
              rw [← map_sub S_inv, ← neg_sub y (C u), map_neg S_inv]
            calc u + A_inv (B (S_inv (C u))) + -(A_inv (B (S_inv y)))
                = u + A_inv (B (S_inv (C u) - S_inv y)) := by
                  rw [map_sub B, map_sub A_inv]; abel
              _ = u + A_inv (B (-v)) := by rw [hsubv]
              _ = u - A_inv (B v) := by rw [map_neg B, map_neg A_inv, sub_eq_add_neg]
          have h1 : A (inv11 x + inv12 y) + B (inv21 x + inv22 y) = x := by
            rw [hu, hv, map_sub A, hAAinv, hAAinv]; abel
          have h2 : C (inv11 x + inv12 y) + D (inv21 x + inv22 y) = y := by
            rw [hu, hv, map_sub C]
            have hS_v : D v - C (A_inv (B v)) = y - C u := hSSinv (y - C u)
            calc C u - C (A_inv (B v)) + D v
                = C u + (D v - C (A_inv (B v))) := by abel
              _ = C u + (y - C u) := by rw [hS_v]
              _ = y := by abel
          exact Prod.ext h1 h2 }
    continuous_toFun := M.continuous
    continuous_invFun := MinvOp.continuous }

/--
**Infinite-Dimensional 2×2 Block-Operator Schur Complement Invertibility Theorem**:
Let `X, Y` be real Banach spaces (finite core `X`, infinite tail `Y`), and let
`M = blockOp A B C D : (X × Y) →L[ℝ] (X × Y)`. If `A` has continuous linear inverse `Ainv`
and the Schur complement `S = D - C ∘ A⁻¹ ∘ B` has continuous linear inverse `Sinv`, then
`Minv := blockSchurEquiv A B C D Ainv hA Sinv hS : (X × Y) ≃L[ℝ] (X × Y)` satisfies:
1. `Minv.toContinuousLinearMap = blockOp A B C D`,
2. `Minv.symm.toContinuousLinearMap` equals the explicit Banachiewicz–Schur block operator,
3. `(blockOp A B C D).comp Minv.symm.toContinuousLinearMap = id` and
   `Minv.symm.toContinuousLinearMap.comp (blockOp A B C D) = id`.
-/
theorem block_schur_complement_invertible
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] X) (C : X →L[ℝ] Y) (D : Y →L[ℝ] Y)
    (Ainv : X ≃L[ℝ] X) (hA : Ainv.toContinuousLinearMap = A)
    (Sinv : Y ≃L[ℝ] Y)
    (hS : Sinv.toContinuousLinearMap = D - C.comp (Ainv.symm.toContinuousLinearMap.comp B)) :
    let Minv := blockSchurEquiv A B C D Ainv hA Sinv hS
    let A_inv := Ainv.symm.toContinuousLinearMap
    let S_inv := Sinv.symm.toContinuousLinearMap
    Minv.toContinuousLinearMap = blockOp A B C D ∧
    Minv.symm.toContinuousLinearMap =
      blockOp (A_inv + A_inv.comp (B.comp (S_inv.comp (C.comp A_inv))))
              (-(A_inv.comp (B.comp S_inv)))
              (-(S_inv.comp (C.comp A_inv)))
              S_inv ∧
    (blockOp A B C D).comp Minv.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ (X × Y) ∧
    Minv.symm.toContinuousLinearMap.comp (blockOp A B C D) = ContinuousLinearMap.id ℝ (X × Y) := by
  intro Minv A_inv S_inv
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; rfl
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; rfl
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    exact Minv.apply_symm_apply (x, y)
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    exact Minv.symm_apply_apply (x, y)

/--
**CAP-3 / CAP-5 Diagonal-Dominated Tail Schur Complement Invertibility Theorem**:
Let `X, Y` be arbitrary real Banach spaces, `M = blockOp A B C D : (X × Y) →L[ℝ] (X × Y)`.
Given:
- an approximate finite-block inverse `YA : X →L[ℝ] X` with `‖I - YA ∘ A‖ ≤ qA < 1` and
  `‖I - A ∘ YA‖ ≤ qA < 1`,
- an invertible diagonal/reference tail operator `D0 : Y ≃L[ℝ] Y`,
- norm bounds `‖B‖ ≤ bB`, `‖C‖ ≤ bC`, `‖D - D0‖ ≤ bDD`, `‖D0⁻¹‖ ≤ bDinv`,
if the **Schur contraction number** satisfies
`qS := bDinv * (bDD + bC * (‖YA‖ / (1 - qA)) * bB) < 1`,
then BOTH `A`, the Schur complement `S`, and the FULL infinite-dimensional operator
`M = blockOp A B C D : (X × Y) →L[ℝ] (X × Y)` are invertible, with an explicit equivalence
`M_equiv : (X × Y) ≃L[ℝ] (X × Y)` and certified inverse norm / coercive lower bound:
for all `z : X × Y`, `‖z‖ ≤ C_M * ‖M z‖` where
`C_M = max (aB * (1 + bB * sB * (1 + bC * aB))) (sB * (1 + bC * aB))`,
`aB = ‖YA‖ / (1 - qA)`, `sB = bDinv / (1 - qS)`.
-/
theorem block_schur_invertible_of_tail_bound
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] X) (C : X →L[ℝ] Y) (D : Y →L[ℝ] Y)
    (YA : X →L[ℝ] X) (qA : ℝ)
    (hqA : qA < 1)
    (hAL : ‖ContinuousLinearMap.id ℝ X - YA.comp A‖ ≤ qA)
    (hAR : ‖ContinuousLinearMap.id ℝ X - A.comp YA‖ ≤ qA)
    (D0 : Y ≃L[ℝ] Y)
    (bB bC bDD bDinv : ℝ)
    (hB : ‖B‖ ≤ bB) (hC : ‖C‖ ≤ bC)
    (hDD : ‖D - D0.toContinuousLinearMap‖ ≤ bDD)
    (hDinv : ‖D0.symm.toContinuousLinearMap‖ ≤ bDinv)
    (hqS : bDinv * (bDD + bC * (‖YA‖ / (1 - qA)) * bB) < 1) :
    let aB : ℝ := ‖YA‖ / (1 - qA)
    let qS : ℝ := bDinv * (bDD + bC * aB * bB)
    let sB : ℝ := bDinv / (1 - qS)
    let C_M : ℝ := max (aB * (1 + bB * sB * (1 + bC * aB))) (sB * (1 + bC * aB))
    ∃ (Ainv : X ≃L[ℝ] X) (Sinv : Y ≃L[ℝ] Y) (M_equiv : (X × Y) ≃L[ℝ] (X × Y)),
      Ainv.toContinuousLinearMap = A ∧
      Sinv.toContinuousLinearMap = D - C.comp (Ainv.symm.toContinuousLinearMap.comp B) ∧
      M_equiv.toContinuousLinearMap = blockOp A B C D ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ C_M ∧
      (∀ z : X × Y, ‖z‖ ≤ C_M * ‖blockOp A B C D z‖) := by
  intro aB qS sB C_M
  -- Step 1: Invert the core block A via Neumann series
  rcases neumann_equiv_of_approx_inv A YA qA hqA hAL hAR with ⟨Ainv, hAinv_eq, _, hAinv_norm⟩
  set A_inv : X →L[ℝ] X := Ainv.symm.toContinuousLinearMap
  set S : Y →L[ℝ] Y := D - C.comp (A_inv.comp B)
  set YS : Y →L[ℝ] Y := D0.symm.toContinuousLinearMap
  set ΔD : Y →L[ℝ] Y := D - D0.toContinuousLinearMap
  have h1qA : 0 < 1 - qA := sub_pos.mpr hqA
  have h1qS : 0 < 1 - qS := sub_pos.mpr hqS
  have haB_nn : 0 ≤ aB := div_nonneg (norm_nonneg YA) (le_of_lt h1qA)
  have hbB_nn : 0 ≤ bB := le_trans (norm_nonneg B) hB
  have hbC_nn : 0 ≤ bC := le_trans (norm_nonneg C) hC
  have hbDD_nn : 0 ≤ bDD := le_trans (norm_nonneg ΔD) hDD
  have hbDinv_nn : 0 ≤ bDinv := le_trans (norm_nonneg YS) hDinv
  have hsB_nn : 0 ≤ sB := div_nonneg hbDinv_nn (le_of_lt h1qS)
  -- Step 2: Bound the Schur-complement perturbation norm ‖ΔD - C ∘ A⁻¹ ∘ B‖
  have hS_diff_eq : S - D0.toContinuousLinearMap = ΔD - C.comp (A_inv.comp B) := by
    ext y
    simp only [S, ΔD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    abel
  have hpert_norm : ‖ΔD - C.comp (A_inv.comp B)‖ ≤ bDD + bC * aB * bB := by
    have hCAB : ‖C.comp (A_inv.comp B)‖ ≤ bC * aB * bB := by
      calc ‖C.comp (A_inv.comp B)‖
          ≤ ‖C‖ * ‖A_inv.comp B‖ := ContinuousLinearMap.opNorm_comp_le C (A_inv.comp B)
        _ ≤ ‖C‖ * (‖A_inv‖ * ‖B‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le A_inv B) (norm_nonneg C)
        _ ≤ bC * (aB * bB) :=
            mul_le_mul hC (mul_le_mul hAinv_norm hB (norm_nonneg B) haB_nn)
              (mul_nonneg (norm_nonneg A_inv) (norm_nonneg B)) hbC_nn
        _ = bC * aB * bB := by ring
    calc ‖ΔD - C.comp (A_inv.comp B)‖
        ≤ ‖ΔD‖ + ‖C.comp (A_inv.comp B)‖ := norm_sub_le _ _
      _ ≤ bDD + bC * aB * bB := add_le_add hDD hCAB
  have hSL_eq : ContinuousLinearMap.id ℝ Y - YS.comp S =
      -(YS.comp (ΔD - C.comp (A_inv.comp B))) := by
    ext y
    simp only [YS, S, ΔD, ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, map_sub]
    have hD0 : D0.symm.toContinuousLinearMap (D0.toContinuousLinearMap y) = y :=
      D0.symm_apply_apply y
    rw [hD0]
    abel
  have hSR_eq : ContinuousLinearMap.id ℝ Y - S.comp YS =
      -((ΔD - C.comp (A_inv.comp B)).comp YS) := by
    ext y
    simp only [YS, S, ΔD, ContinuousLinearMap.id_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply]
    have hD0 : D0 (D0.symm y) = y := D0.apply_symm_apply y
    change y - (D (D0.symm y) - C (A_inv (B (D0.symm y)))) =
      -(D (D0.symm y) - D0 (D0.symm y) - C (A_inv (B (D0.symm y))))
    rw [hD0]
    abel
  have hSL : ‖ContinuousLinearMap.id ℝ Y - YS.comp S‖ ≤ qS := by
    rw [hSL_eq, norm_neg]
    calc ‖YS.comp (ΔD - C.comp (A_inv.comp B))‖
        ≤ ‖YS‖ * ‖ΔD - C.comp (A_inv.comp B)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ bDinv * (bDD + bC * aB * bB) :=
          mul_le_mul hDinv hpert_norm (norm_nonneg _) hbDinv_nn
  have hSR : ‖ContinuousLinearMap.id ℝ Y - S.comp YS‖ ≤ qS := by
    rw [hSR_eq, norm_neg]
    calc ‖(ΔD - C.comp (A_inv.comp B)).comp YS‖
        ≤ ‖ΔD - C.comp (A_inv.comp B)‖ * ‖YS‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (bDD + bC * aB * bB) * bDinv :=
          mul_le_mul hpert_norm hDinv (norm_nonneg _)
            (add_nonneg hbDD_nn (mul_nonneg (mul_nonneg hbC_nn haB_nn) hbB_nn))
      _ = qS := by ring
  -- Step 3: Invert the Schur complement S via Neumann series
  rcases neumann_equiv_of_approx_inv S YS qS hqS hSL hSR with ⟨Sinv, hSinv_eq, _, hSinv_norm0⟩
  set S_inv : Y →L[ℝ] Y := Sinv.symm.toContinuousLinearMap
  have hSinv_norm : ‖S_inv‖ ≤ sB :=
    le_trans hSinv_norm0 (div_le_div_of_nonneg_right hDinv (le_of_lt h1qS))
  -- Step 4: Construct the full 2×2 Banachiewicz–Schur inverse and certify its norm bound
  let M_equiv := blockSchurEquiv A B C D Ainv hAinv_eq Sinv hSinv_eq
  have hSchur := block_schur_complement_invertible A B C D Ainv hAinv_eq Sinv hSinv_eq
  have hinv11_le :
      ‖A_inv + A_inv.comp (B.comp (S_inv.comp (C.comp A_inv)))‖ ≤
        aB + aB * bB * sB * bC * aB := by
    have hcomp : ‖A_inv.comp (B.comp (S_inv.comp (C.comp A_inv)))‖ ≤
        aB * bB * sB * bC * aB := by
      have hCA : ‖C.comp A_inv‖ ≤ bC * aB :=
        le_trans (ContinuousLinearMap.opNorm_comp_le C A_inv)
          (mul_le_mul hC hAinv_norm (norm_nonneg A_inv) hbC_nn)
      have hSCA : ‖S_inv.comp (C.comp A_inv)‖ ≤ sB * (bC * aB) :=
        le_trans (ContinuousLinearMap.opNorm_comp_le S_inv _)
          (mul_le_mul hSinv_norm hCA (norm_nonneg _) hsB_nn)
      have hBSCA : ‖B.comp (S_inv.comp (C.comp A_inv))‖ ≤ bB * (sB * (bC * aB)) :=
        le_trans (ContinuousLinearMap.opNorm_comp_le B _)
          (mul_le_mul hB hSCA (norm_nonneg _) hbB_nn)
      have hABSCA : ‖A_inv.comp (B.comp (S_inv.comp (C.comp A_inv)))‖ ≤
          aB * (bB * (sB * (bC * aB))) :=
        le_trans (ContinuousLinearMap.opNorm_comp_le A_inv _)
          (mul_le_mul hAinv_norm hBSCA (norm_nonneg _) haB_nn)
      linarith
    exact le_trans (norm_add_le _ _) (add_le_add hAinv_norm hcomp)
  have hinv12_le : ‖-(A_inv.comp (B.comp S_inv))‖ ≤ aB * bB * sB := by
    rw [norm_neg]
    have hBS : ‖B.comp S_inv‖ ≤ bB * sB :=
      le_trans (ContinuousLinearMap.opNorm_comp_le B S_inv)
        (mul_le_mul hB hSinv_norm (norm_nonneg S_inv) hbB_nn)
    have hABS : ‖A_inv.comp (B.comp S_inv)‖ ≤ aB * (bB * sB) :=
      le_trans (ContinuousLinearMap.opNorm_comp_le A_inv _)
        (mul_le_mul hAinv_norm hBS (norm_nonneg _) haB_nn)
    linarith
  have hinv21_le : ‖-(S_inv.comp (C.comp A_inv))‖ ≤ sB * bC * aB := by
    rw [norm_neg]
    have hCA : ‖C.comp A_inv‖ ≤ bC * aB :=
      le_trans (ContinuousLinearMap.opNorm_comp_le C A_inv)
        (mul_le_mul hC hAinv_norm (norm_nonneg A_inv) hbC_nn)
    have hSCA : ‖S_inv.comp (C.comp A_inv)‖ ≤ sB * (bC * aB) :=
      le_trans (ContinuousLinearMap.opNorm_comp_le S_inv _)
        (mul_le_mul hSinv_norm hCA (norm_nonneg _) hsB_nn)
    linarith
  have hM_inv_norm : ‖M_equiv.symm.toContinuousLinearMap‖ ≤ C_M := by
    rw [hSchur.2.1]
    refine le_trans (norm_blockOp_le _ _ _ _) ?_
    refine max_le ?_ ?_
    · refine le_trans ?_ (le_max_left _ _)
      have hrow1 :
          aB + aB * bB * sB * bC * aB + aB * bB * sB =
            aB * (1 + bB * sB * (1 + bC * aB)) := by ring
      linarith [add_le_add hinv11_le hinv12_le]
    · refine le_trans ?_ (le_max_right _ _)
      have hrow2 : sB * bC * aB + sB = sB * (1 + bC * aB) := by ring
      linarith [add_le_add hinv21_le hSinv_norm]
  refine ⟨Ainv, Sinv, M_equiv, hAinv_eq, hSinv_eq, hSchur.1, hM_inv_norm, ?_⟩
  intro z
  have hz : M_equiv.symm (blockOp A B C D z) = z := by
    have hMz : blockOp A B C D z = M_equiv z := by
      rw [← hSchur.1]; rfl
    rw [hMz]
    exact M_equiv.symm_apply_apply z
  calc ‖z‖ = ‖M_equiv.symm.toContinuousLinearMap (blockOp A B C D z)‖ :=
        congrArg norm hz.symm
    _ ≤ ‖M_equiv.symm.toContinuousLinearMap‖ * ‖blockOp A B C D z‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C_M * ‖blockOp A B C D z‖ :=
        mul_le_mul_of_nonneg_right hM_inv_norm (norm_nonneg _)

end BlockSchurComplement

/-! ## 3. Full Infinite-Dimensional Banach-Space Fréchet-Derivative Radii-Polynomial Theorem -/

section BanachRadiiPolynomial

/--
**Infinite-Dimensional Banach-Space Radii-Polynomial Theorem (Sharp Form)**:
Let `E` be any real Banach space, `F : E → E`, `DF : E → (E →L[ℝ] E)`, `x₀ : E`, and
`A : E →L[ℝ] E` an injective bounded linear operator. Suppose `r ≥ 0`, `Z₂ ≥ 0`, and:
1. `F` is Fréchet-differentiable with derivative `DF x` at every `x ∈ closedBall x₀ r`,
2. `‖A (F x₀)‖ ≤ Y₀`,
3. `‖id - A ∘ DF x‖ ≤ Z₁ + Z₂ * ‖x - x₀‖` for all `x ∈ closedBall x₀ r`,
4. `Z₁ + Z₂ * r < 1` (contraction) and `Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r` (self-mapping).

Then there exists a **UNIQUE** true zero `x* ∈ Metric.closedBall x₀ r` of `F` (`F x* = 0`).
(Matching van den Berg–Lessard 2015, Theorem 2.2, and Wang–Mischaikow–Gameiro, `arXiv:2610.02335`.)
-/
theorem banach_radii_polynomial_unique_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E)
    (r Y₀ Z₁ Z₂ : ℝ)
    (hA_inj : Function.Injective A)
    (hr : 0 ≤ r) (hZ₂ : 0 ≤ Z₂)
    (hDF : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ : ∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤ Z₁ + Z₂ * ‖x - x₀‖)
    (hContr : Z₁ + Z₂ * r < 1)
    (hRadii : Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r) :
    ∃! x : E, x ∈ Metric.closedBall x₀ r ∧ F x = 0 := by
  let T : E → E := fun x => x - A (F x)
  let L : ℝ := Z₁ + Z₂ * r
  have hx₀_mem : x₀ ∈ Metric.closedBall x₀ r := Metric.mem_closedBall_self hr
  have hL_nonneg : 0 ≤ L := by
    have h0 := hZ x₀ hx₀_mem
    rw [sub_self, norm_zero, mul_zero, add_zero] at h0
    have hZ₁_nn : 0 ≤ Z₁ := le_trans (norm_nonneg _) h0
    exact add_nonneg hZ₁_nn (mul_nonneg hZ₂ hr)
  have hT_deriv : ∀ x ∈ Metric.closedBall x₀ r,
      HasFDerivWithinAt T (ContinuousLinearMap.id ℝ E - A.comp (DF x))
        (Metric.closedBall x₀ r) x := by
    intro x hx
    have h1 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
    have h2 : HasFDerivAt (fun y : E => A (F y)) (A.comp (DF x)) x :=
      A.hasFDerivAt.comp x (hDF x hx)
    exact (h1.sub h2).hasFDerivWithinAt
  have hT_deriv_bound : ∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤ L := by
    intro x hx
    have hx_norm : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    calc ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖
        ≤ Z₁ + Z₂ * ‖x - x₀‖ := hZ x hx
      _ ≤ Z₁ + Z₂ * r := add_le_add_left (mul_le_mul_of_nonneg_left hx_norm hZ₂) Z₁
  have hLip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (T x) (T y) ≤ L * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hT_deriv hT_deriv_bound hy hx
  have hdist0 : dist (T x₀) x₀ ≤ Y₀ := by
    simpa [T, dist_eq_norm] using hY₀
  have hRadii' : Y₀ + L * r ≤ r := by
    have hEq : Y₀ + L * r = Y₀ + Z₁ * r + Z₂ * r ^ 2 := by dsimp [L]; ring
    linarith
  have hfp := banach_ball_radii_polynomial_existence T x₀ r Y₀ L hr hL_nonneg hContr
    hdist0 hLip hRadii'
  have hiff : ∀ x : E, T x = x ↔ F x = 0 := by
    intro x
    constructor
    · intro hTx
      have hAF : A (F x) = 0 := by
        have h1 : x - A (F x) = x := hTx
        exact sub_eq_self.mp h1
      exact hA_inj (by rw [hAF, map_zero])
    · intro hFx
      simp [T, hFx]
  rcases hfp with ⟨x_star, ⟨hx_mem, hx_fp⟩, hx_uniq⟩
  refine ⟨x_star, ⟨hx_mem, (hiff x_star).mp hx_fp⟩, ?_⟩
  rintro y ⟨hy_mem, hy_zero⟩
  exact hx_uniq y ⟨hy_mem, (hiff y).mpr hy_zero⟩

/--
**Strict Radii-Polynomial Form (`p(r) < 0` Automatically Implies Contraction)**:
When `0 < r`, `0 ≤ Z₂`, and the quadratic radii polynomial satisfies the single strict inequality
`Z₂ * r ^ 2 - (1 - Z₁) * r + Y₀ < 0`, the contraction bound `Z₁ + Z₂ * r < 1` follows
automatically from `0 ≤ ‖A (F x₀)‖ ≤ Y₀`, yielding a unique zero `x* ∈ closedBall x₀ r`.
-/
theorem banach_radii_polynomial_of_strict_poly
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E)
    (r Y₀ Z₁ Z₂ : ℝ)
    (hA_inj : Function.Injective A)
    (hr : 0 < r) (hZ₂ : 0 ≤ Z₂)
    (hDF : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ : ∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤ Z₁ + Z₂ * ‖x - x₀‖)
    (hPoly : Z₂ * r ^ 2 - (1 - Z₁) * r + Y₀ < 0) :
    ∃! x : E, x ∈ Metric.closedBall x₀ r ∧ F x = 0 := by
  have hY₀_nn : 0 ≤ Y₀ := le_trans (norm_nonneg _) hY₀
  have hContr : Z₁ + Z₂ * r < 1 := by
    have hmul : (Z₁ + Z₂ * r) * r < 1 * r := by nlinarith
    exact lt_of_mul_lt_mul_right hmul (le_of_lt hr)
  have hRadii : Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r := by linarith
  exact banach_radii_polynomial_unique_zero F DF x₀ A r Y₀ Z₁ Z₂ hA_inj
    (le_of_lt hr) hZ₂ hDF hY₀ hZ hContr hRadii

/--
**Newton–Kantorovich / Lipschitz-Derivative Radii-Polynomial Corollary**:
Splits the derivative defect into the frozen point bound `‖I - A ∘ DF x₀‖ ≤ Z₁` and the
Lipschitz-derivative bound `‖A ∘ (DF x - DF x₀)‖ ≤ Z₂ * ‖x - x₀‖` on `closedBall x₀ r`.
-/
theorem banach_radii_polynomial_of_lipschitz_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E)
    (r Y₀ Z₁ Z₂ : ℝ)
    (hA_inj : Function.Injective A)
    (hr : 0 < r) (hZ₂ : 0 ≤ Z₂)
    (hDF : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ₁ : ‖ContinuousLinearMap.id ℝ E - A.comp (DF x₀)‖ ≤ Z₁)
    (hZ₂_lip : ∀ x ∈ Metric.closedBall x₀ r, ‖A.comp (DF x - DF x₀)‖ ≤ Z₂ * ‖x - x₀‖)
    (hPoly : Z₂ * r ^ 2 - (1 - Z₁) * r + Y₀ < 0) :
    ∃! x : E, x ∈ Metric.closedBall x₀ r ∧ F x = 0 := by
  refine banach_radii_polynomial_of_strict_poly F DF x₀ A r Y₀ Z₁ Z₂ hA_inj hr hZ₂ hDF hY₀ ?_ hPoly
  intro x hx
  have hsplit :
      ContinuousLinearMap.id ℝ E - A.comp (DF x) =
        (ContinuousLinearMap.id ℝ E - A.comp (DF x₀)) - A.comp (DF x - DF x₀) := by
    ext v
    simp [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  calc ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖
      = ‖(ContinuousLinearMap.id ℝ E - A.comp (DF x₀)) - A.comp (DF x - DF x₀)‖ := by
        rw [hsplit]
    _ ≤ ‖ContinuousLinearMap.id ℝ E - A.comp (DF x₀)‖ + ‖A.comp (DF x - DF x₀)‖ :=
        norm_sub_le _ _
    _ ≤ Z₁ + Z₂ * ‖x - x₀‖ := add_le_add hZ₁ (hZ₂_lip x hx)

/--
**Classical Uniform-Ball Derivative Bound Form (`Z₁ + 2 * Z₂ * r`)**:
Directly accepts a uniform derivative defect bound `‖I - A ∘ DF x‖ ≤ Z₁ + 2 * Z₂ * r` on
`closedBall x₀ r` together with `Z₁ + 2 * Z₂ * r < 1` and `Y₀ + (Z₁ + 2 * Z₂ * r) * r ≤ r`.
-/
theorem banach_radii_polynomial_uniform_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E)
    (r Y₀ Z₁ Z₂ : ℝ)
    (hA_inj : Function.Injective A)
    (hr : 0 < r)
    (hDF : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ : ∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤ Z₁ + 2 * Z₂ * r)
    (hContr : Z₁ + 2 * Z₂ * r < 1)
    (hRadii : Y₀ + (Z₁ + 2 * Z₂ * r) * r ≤ r) :
    ∃! x : E, x ∈ Metric.closedBall x₀ r ∧ F x = 0 := by
  refine banach_radii_polynomial_unique_zero F DF x₀ A r Y₀ (Z₁ + 2 * Z₂ * r) 0
    hA_inj (le_of_lt hr) (le_refl 0) hDF hY₀ ?_ ?_ ?_
  · intro x hx
    simpa using hZ x hx
  · simpa using hContr
  · simpa using hRadii

end BanachRadiiPolynomial

/-! ## 4. Multiplicative Weyl Spectral Isolation Stability & Gershgorin SPD Bridge -/

section WeylAndGershgorin

/-- Rayleigh quotient `Q(v) / ‖v‖²` of a real quadratic functional `Q : E → ℝ`. -/
noncomputable def rayleighQuotient {E : Type*} [NormedAddCommGroup E]
    (Q : E → ℝ) (v : E) : ℝ :=
  Q v / ‖v‖ ^ 2

/--
**Multiplicative Rayleigh-Quotient Comparison**:
If `(1 - δ) * Q v ≤ Q_tilde v ≤ (1 + δ) * Q v` at a nonzero vector `v`, then the Rayleigh
quotients satisfy `(1 - δ) * R(v) ≤ R_tilde(v) ≤ (1 + δ) * R(v)`.
-/
theorem rayleigh_quotient_multiplicative_bound
    {E : Type*} [NormedAddCommGroup E]
    (Q Q_tilde : E → ℝ) (δ : ℝ) (v : E)
    (hv : v ≠ 0)
    (hlo : (1 - δ) * Q v ≤ Q_tilde v)
    (hhi : Q_tilde v ≤ (1 + δ) * Q v) :
    (1 - δ) * rayleighQuotient Q v ≤ rayleighQuotient Q_tilde v ∧
    rayleighQuotient Q_tilde v ≤ (1 + δ) * rayleighQuotient Q v := by
  have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  unfold rayleighQuotient
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlo (le_of_lt hnorm_pos)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hhi (le_of_lt hnorm_pos)

/--
**Real Inner-Product Operator Multiplicative Eigenvalue Enclosure**:
If `V, V_tilde : E →L[ℝ] E` on a real inner-product space satisfy the quadratic-form comparison
`(1 - δ) * ⟪V v, v⟫ ≤ ⟪V_tilde v, v⟫ ≤ (1 + δ) * ⟪V v, v⟫`, then any eigenvalue `λ_tilde` of
`V_tilde` with nonzero eigenvector `v` satisfies
`(1 - δ) * R_V(v) ≤ λ_tilde ≤ (1 + δ) * R_V(v)`.
-/
theorem eigenvalue_multiplicative_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V V_tilde : E →L[ℝ] E) (δ lam_tilde : ℝ) (v : E)
    (hv : v ≠ 0)
    (heig : V_tilde v = lam_tilde • v)
    (hlo : (1 - δ) * ⟪V v, v⟫ ≤ ⟪V_tilde v, v⟫)
    (hhi : ⟪V_tilde v, v⟫ ≤ (1 + δ) * ⟪V v, v⟫) :
    (1 - δ) * rayleighQuotient (fun w => ⟪V w, w⟫) v ≤ lam_tilde ∧
    lam_tilde ≤ (1 + δ) * rayleighQuotient (fun w => ⟪V w, w⟫) v := by
  have hnorm_ne : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hR_eq : rayleighQuotient (fun w => ⟪V_tilde w, w⟫) v = lam_tilde := by
    unfold rayleighQuotient
    dsimp only
    rw [heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hnorm_ne]
  simpa [hR_eq] using
    rayleigh_quotient_multiplicative_bound (fun w => ⟪V w, w⟫) (fun w => ⟪V_tilde w, w⟫)
      δ v hv hlo hhi

/--
**Pointwise Potential Perturbation to Multiplicative Quadratic-Form Bound**:
If `0 < V_min ≤ V i`, `|V_tilde i - V i| ≤ ε`, and `δ = ε / V_min`, then pointwise
`(1 - δ) * V i ≤ V_tilde i ≤ (1 + δ) * V i`, and for any nonnegative weights `w i ≥ 0` on a
finite index set `s`, `(1 - δ) * ∑ i ∈ s, w i * V i ≤ ∑ i ∈ s, w i * V_tilde i ≤ (1 + δ) * ∑ i ∈ s, w i * V i`.
(Exact algebraic bridge for `‖V - V̄‖_∞ / V_min < δ_rel` in CAP-3 and CAP-5B.)
-/
theorem quadratic_form_multiplicative_of_potential_bound
    {ι : Type*} (s : Finset ι) (V V_tilde w : ι → ℝ) (V_min ε : ℝ)
    (hVmin : 0 < V_min)
    (hV : ∀ i ∈ s, V_min ≤ V i)
    (hpert : ∀ i ∈ s, |V_tilde i - V i| ≤ ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    let δ : ℝ := ε / V_min
    (∀ i ∈ s, (1 - δ) * V i ≤ V_tilde i ∧ V_tilde i ≤ (1 + δ) * V i) ∧
    (1 - δ) * (∑ i ∈ s, w i * V i) ≤ ∑ i ∈ s, w i * V_tilde i ∧
    ∑ i ∈ s, w i * V_tilde i ≤ (1 + δ) * (∑ i ∈ s, w i * V i) := by
  intro δ
  have hpt : ∀ i ∈ s, (1 - δ) * V i ≤ V_tilde i ∧ V_tilde i ≤ (1 + δ) * V i := by
    intro i hi
    have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hpert i hi)
    have hVi_ge : V_min ≤ V i := hV i hi
    have hε_le : ε ≤ δ * V i := by
      have h1 : ε = δ * V_min := by
        dsimp [δ]
        exact (div_mul_cancel₀ ε (ne_of_gt hVmin)).symm
      rw [h1]
      exact mul_le_mul_of_nonneg_left hVi_ge (div_nonneg hε_nn (le_of_lt hVmin))
    have habs := abs_le.mp (hpert i hi)
    constructor <;> linarith
  refine ⟨hpt, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (hpt i hi).1 (hw i hi)
    linarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (hpt i hi).2 (hw i hi)
    linarith

/--
**Multiplicative Weyl Spectral Isolation Stability Theorem (Exact CAP-3 / CAP-5B Form)**:
Let `0 < τ_hi < 1 < τ_lo` be certified spectral enclosure barriers around `1`, and let the
relative potential perturbation satisfy
`0 ≤ δ < min ((τ_lo - 1) / τ_lo) ((1 - τ_hi) / τ_hi)`
(matching `delta_lo = (tau_lo - 1) / tau_lo`, `delta_hi = (1 - tau_hi) / tau_hi` in
`cap3_d10_rigorous_certifier.py:499-501`).
For any `0 ≤ lam` and perturbed eigenvalue `lam_tilde` satisfying the multiplicative Weyl bound
`(1 - δ) * lam ≤ lam_tilde ≤ (1 + δ) * lam`:
1. if `τ_lo ≤ lam`, then `1 < lam_tilde`,
2. if `lam ≤ τ_hi`, then `lam_tilde < 1`,
3. consequently, if `lam ≤ τ_hi ∨ τ_lo ≤ lam`, then `lam_tilde ≠ 1`.
-/
theorem weyl_multiplicative_spectral_gap
    (τ_hi τ_lo δ lam lam_tilde : ℝ)
    (hτ_hi_pos : 0 < τ_hi)
    (hτ_hi_lt : τ_hi < 1)
    (hτ_lo_gt : 1 < τ_lo)
    (hδ_nn : 0 ≤ δ)
    (hδ_lt : δ < min ((τ_lo - 1) / τ_lo) ((1 - τ_hi) / τ_hi))
    (hlam_lo : (1 - δ) * lam ≤ lam_tilde)
    (hlam_hi : lam_tilde ≤ (1 + δ) * lam) :
    (τ_lo ≤ lam → 1 < lam_tilde) ∧
    (lam ≤ τ_hi → lam_tilde < 1) ∧
    ((lam ≤ τ_hi ∨ τ_lo ≤ lam) → lam_tilde ≠ 1) := by
  have hτ_lo_pos : 0 < τ_lo := lt_trans zero_lt_one hτ_lo_gt
  have hδ_lo : δ < (τ_lo - 1) / τ_lo := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_hi : δ < (1 - τ_hi) / τ_hi := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  have h1mδ_pos : 0 < 1 - δ := by
    have hlt1 : (τ_lo - 1) / τ_lo < 1 := by
      rw [div_lt_one hτ_lo_pos]; linarith
    linarith
  have h1pδ_pos : 0 < 1 + δ := by linarith
  have h_above : τ_lo ≤ lam → 1 < lam_tilde := by
    intro hge
    have h1 : 1 < (1 - δ) * τ_lo := by
      have hmul : δ * τ_lo < τ_lo - 1 := (lt_div_iff₀ hτ_lo_pos).mp hδ_lo
      linarith
    have h2 : (1 - δ) * τ_lo ≤ (1 - δ) * lam :=
      mul_le_mul_of_nonneg_left hge (le_of_lt h1mδ_pos)
    linarith
  have h_below : lam ≤ τ_hi → lam_tilde < 1 := by
    intro hle
    have h1 : (1 + δ) * τ_hi < 1 := by
      have hmul : δ * τ_hi < 1 - τ_hi := (lt_div_iff₀ hτ_hi_pos).mp hδ_hi
      linarith
    have h2 : (1 + δ) * lam ≤ (1 + δ) * τ_hi :=
      mul_le_mul_of_nonneg_left hle (le_of_lt h1pδ_pos)
    linarith
  refine ⟨h_above, h_below, ?_⟩
  rintro (hle | hge)
  · exact ne_of_lt (h_below hle)
  · exact ne_of_gt (h_above hge)

/--
**Symmetric Spectral Gap Corollary (`[1 - Δ, 1 + Δ]`)**:
If `0 < Δ < 1`, `0 ≤ δ < Δ / (1 + Δ)`, `(1 - δ) * lam ≤ lam_tilde ≤ (1 + δ) * lam`, and the
frozen eigenvalue `lam` avoids `(1 - Δ, 1 + Δ)` (i.e. `lam ≤ 1 - Δ ∨ 1 + Δ ≤ lam`), then
`lam_tilde ≠ 1`.
-/
theorem weyl_multiplicative_spectral_gap_symmetric
    (Δ δ lam lam_tilde : ℝ)
    (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < 1)
    (hδ_nn : 0 ≤ δ)
    (hδ_lt : δ < Δ / (1 + Δ))
    (hlam_lo : (1 - δ) * lam ≤ lam_tilde)
    (hlam_hi : lam_tilde ≤ (1 + δ) * lam)
    (hgap : lam ≤ 1 - Δ ∨ 1 + Δ ≤ lam) :
    lam_tilde ≠ 1 := by
  have hmin : Δ / (1 + Δ) ≤ min (((1 + Δ) - 1) / (1 + Δ)) ((1 - (1 - Δ)) / (1 - Δ)) := by
    refine le_min ?_ ?_
    · have h1 : (1 + Δ) - 1 = Δ := by ring
      rw [h1]
    · have h1 : 1 - (1 - Δ) = Δ := by ring
      rw [h1]
      exact div_le_div_of_nonneg_left (le_of_lt hΔ_pos) (by linarith) (by linarith)
  have hweyl := weyl_multiplicative_spectral_gap (1 - Δ) (1 + Δ) δ lam lam_tilde
    (by linarith) (by linarith) (by linarith) hδ_nn (lt_of_lt_of_le hδ_lt hmin) hlam_lo hlam_hi
  exact hweyl.2.2 hgap

/--
**Quantitative Symmetric Gershgorin Quadratic-Form Lower Bound**:
For any symmetric real `n × n` matrix `M` (`M.IsSymm`) and any vector `x : Fin n → ℝ`:
`∑ i, (M i i - ∑ j ∈ univ.erase i, |M i j|) * (x i)^2 ≤ ∑ i, ∑ j, x i * M i j * x j`.
In particular, if every Gershgorin floor is at least `c`, then
`c * ∑ i, (x i)^2 ≤ ∑ i, ∑ j, x i * M i j * x j`.
-/
theorem quadForm_ge_of_diag_dominant_real
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : M.IsSymm) (x : Fin n → ℝ) :
    ∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j := by
  -- Step 1: Split the quadratic form into diagonal + off-diagonal sums
  have hsplit :
      ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j =
        (∑ i : Fin n, M i i * (x i) ^ 2) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * M i j * x j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j => x i * M i j * x j) (Finset.mem_univ i)]
    ring
  -- Step 2: Pointwise AM-GM lower bound on each off-diagonal term
  have hoff_pt : ∀ i j : Fin n,
      -(|M i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) ≤ x i * M i j * x j := by
    intro i j
    have hamgm : 2 * |x i * x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by
      have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
      rw [abs_mul]
      nlinarith [sq_abs (x i), sq_abs (x j)]
    have hmul : |x i * M i j * x j| ≤ |M i j| * ((x i) ^ 2 + (x j) ^ 2) / 2 := by
      have hrew : |x i * M i j * x j| = |M i j| * |x i * x j| := by
        rw [abs_mul, abs_mul, abs_mul]; ring
      rw [hrew]
      nlinarith [abs_nonneg (M i j)]
    linarith [(abs_le.mp hmul).1]
  -- Step 3: Double-sum symmetry swap using `M.IsSymm`
  have hswap :
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 := by
    have hrhs : ∀ f : Fin n → Fin n → ℝ,
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then (0 : ℝ) else f i j := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun j => if j = i then (0 : ℝ) else f i j)
        (Finset.mem_univ i)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hne]
    rw [hrhs, hrhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hMji : M j i = M i j := by
      have h := congrFun (congrFun hSymm i) j
      simpa [Matrix.transpose_apply] using h
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji, hMji]
  -- Step 4: Sum the AM-GM bound over all off-diagonal pairs
  have hoff_sum :
      -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * M i j * x j := by
    have hsum1 :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|M i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, x i * M i j * x j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hoff_pt i j
    have hsimp :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|M i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) =
          -(∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2) := by
      have hlin :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * ((x i) ^ 2 + (x j) ^ 2) / 2 =
            (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2) +
            (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hneg :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(|M i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) =
            -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * ((x i) ^ 2 + (x j) ^ 2) / 2) := by
        simp [Finset.sum_neg_distrib]
      rw [hneg, hlin, hswap]
      have hfactor :
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 =
            ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      rw [hfactor]
      ring
    linarith
  have hgoal_eq :
      ∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 =
        (∑ i : Fin n, M i i * (x i) ^ 2) -
          ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  linarith

/--
**Symmetric Diagonally-Dominant Positive-Definite Matrix Theorem (`spd_of_diag_dominant_real`)**:
If `M : Matrix (Fin n) (Fin n) ℝ` is symmetric (`M.IsSymm`) and strictly diagonally dominant
(`∀ i, ∑ j ∈ univ.erase i, |M i j| < M i i`), then `M` is strictly positive definite:
for every nonzero vector `x : Fin n → ℝ`, `0 < ∑ i, ∑ j, x i * M i j * x j`.
-/
theorem spd_of_diag_dominant_real
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hSymm : M.IsSymm)
    (hDiag : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j := by
  have hex : ∃ i₀ : Fin n, x i₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hx (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hpos_sum :
      0 < ∑ i : Fin n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hDiag i))) (sq_nonneg (x i))
    · exact mul_pos (sub_pos.mpr (hDiag i₀)) (sq_pos_of_ne_zero hi₀)
  exact lt_of_lt_of_le hpos_sum (quadForm_ge_of_diag_dominant_real M hSymm x)

end WeylAndGershgorin

/-! ## 5. Exact Geometric Series & Bessel Power-Series Tail Bounds -/

section GeometricTailBounds

/--
**Exact Geometric Series Tail Bound**:
For any real sequence `a : ℕ → ℝ`, truncation index `N : ℕ`, and contraction ratio `0 ≤ r < 1`:
if `∀ k : ℕ, |a (N + k + 1)| ≤ r * |a (N + k)|`, then:
1. `Summable a`,
2. `|∑' k : ℕ, a (N + k)| ≤ |a N| / (1 - r)`, and
3. `|∑' k : ℕ, a (N + k + 1)| ≤ |a N| * r / (1 - r)`.

Directly matches the truncation certificate `rem = th * ratio / (1 - ratio)` in
`cap_certifiers/cap3_d10_rigorous_certifier.py` (`iv_besselj_pt`).
-/
theorem geometric_series_tail_bound
    (a : ℕ → ℝ) (N : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k : ℕ, |a (N + k + 1)| ≤ r * |a (N + k)|) :
    Summable a ∧
    |∑' k : ℕ, a (N + k)| ≤ |a N| / (1 - r) ∧
    |∑' k : ℕ, a (N + k + 1)| ≤ |a N| * r / (1 - r) := by
  have hpow : ∀ k : ℕ, |a (N + k)| ≤ |a N| * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |a (N + (k + 1))|
          = |a (N + k + 1)| := by rw [Nat.add_assoc]
        _ ≤ r * |a (N + k)| := hstep k
        _ ≤ r * (|a N| * r ^ k) := mul_le_mul_of_nonneg_left ih hr0
        _ = |a N| * r ^ (k + 1) := by rw [pow_succ]; ring
  have hhas0 : HasSum (fun k : ℕ => |a N| * r ^ k) (|a N| * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left |a N|
  have hhas1 : HasSum (fun k : ℕ => (|a N| * r) * r ^ k) ((|a N| * r) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left (|a N| * r)
  have hsum_shift : Summable (fun k : ℕ => a (k + N)) := by
    refine Summable.of_norm_bounded (fun k : ℕ => |a N| * r ^ k) hhas0.summable fun k => ?_
    simpa [Real.norm_eq_abs, Nat.add_comm] using hpow k
  have hsum_a : Summable a := (summable_nat_add_iff N).mp hsum_shift
  have hbound0 : |∑' k : ℕ, a (N + k)| ≤ |a N| / (1 - r) := by
    have h := tsum_of_norm_bounded (f := fun k : ℕ => a (N + k)) hhas0 fun k => by
      simpa [Real.norm_eq_abs] using hpow k
    simpa [Real.norm_eq_abs, div_eq_mul_inv] using h
  have hbound1 : |∑' k : ℕ, a (N + k + 1)| ≤ |a N| * r / (1 - r) := by
    have h := tsum_of_norm_bounded (f := fun k : ℕ => a (N + k + 1)) hhas1 fun k => by
      have hk := hpow (k + 1)
      have hrew : |a N| * r ^ (k + 1) = (|a N| * r) * r ^ k := by rw [pow_succ]; ring
      rw [Real.norm_eq_abs, ← hrew]
      simpa [Nat.add_assoc] using hk
    simpa [Real.norm_eq_abs, div_eq_mul_inv] using h
  exact ⟨hsum_a, hbound0, hbound1⟩

/--
**Partial-Sum Truncation Error Certificate**:
Under the geometric tail ratio hypothesis `∀ k, |a (N + k + 1)| ≤ r * |a (N + k)|` (`0 ≤ r < 1`),
the difference between the exact infinite series `∑' n, a n` and its `(N + 1)`-term partial sum
`∑ n ∈ range (N + 1), a n` satisfies
`|(∑' n : ℕ, a n) - (∑ n ∈ Finset.range (N + 1), a n)| ≤ |a N| * r / (1 - r)`.
-/
theorem partial_sum_sub_tsum_bound
    (a : ℕ → ℝ) (N : ℕ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k : ℕ, |a (N + k + 1)| ≤ r * |a (N + k)|) :
    |(∑' n : ℕ, a n) - (∑ n ∈ Finset.range (N + 1), a n)| ≤ |a N| * r / (1 - r) := by
  rcases geometric_series_tail_bound a N r hr0 hr1 hstep with ⟨hsum, _, htail⟩
  have hsplit := sum_add_tsum_nat_add (N + 1) hsum
  have hdiff : (∑' n : ℕ, a n) - (∑ n ∈ Finset.range (N + 1), a n) =
      ∑' k : ℕ, a (N + k + 1) := by
    have heq : (fun k : ℕ => a (k + (N + 1))) = (fun k : ℕ => a (N + k + 1)) := by
      ext k
      congr 1
      omega
    rw [← hsplit, add_sub_cancel_left, heq]
  rw [hdiff]
  exact htail

/--
**Bessel Power-Series Tail Truncation Corollary (`iv_besselj_pt` Certificate)**:
For any sequence `a : ℕ → ℝ` satisfying the Bessel `J_m(x)` power-series recurrence
`|a (N + k + 1)| = (x^2 / (4 * (N + k + 1) * (m + N + k + 1))) * |a (N + k)|`
with `ratio := x^2 / (4 * (N + 1) * (m + N + 1)) < 1`, the exact infinite series is summable
and its truncation error after term `N` is strictly bounded by `|a N| * ratio / (1 - ratio)`.
-/
theorem bessel_power_series_tail_bound
    (a : ℕ → ℝ) (m N : ℕ) (x : ℝ)
    (hratio_lt : x ^ 2 / (4 * ((N + 1 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ)) < 1)
    (hrec : ∀ k : ℕ,
      |a (N + k + 1)| =
        (x ^ 2 / (4 * ((N + k + 1 : ℕ) : ℝ) * ((m + N + k + 1 : ℕ) : ℝ))) * |a (N + k)|) :
    let ratio : ℝ := x ^ 2 / (4 * ((N + 1 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))
    Summable a ∧
    |(∑' n : ℕ, a n) - (∑ n ∈ Finset.range (N + 1), a n)| ≤ |a N| * ratio / (1 - ratio) := by
  intro ratio
  have hden0_pos : (0 : ℝ) < 4 * ((N + 1 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ) := by positivity
  have hratio_nn : 0 ≤ ratio := div_nonneg (sq_nonneg x) (le_of_lt hden0_pos)
  have hstep : ∀ k : ℕ, |a (N + k + 1)| ≤ ratio * |a (N + k)| := by
    intro k
    rw [hrec k]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine div_le_div_of_nonneg_left (sq_nonneg x) hden0_pos ?_
    have h1 : ((N + 1 : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ N + k + 1)
    have h2 : ((m + N + 1 : ℕ) : ℝ) ≤ ((m + N + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + N + 1 ≤ m + N + k + 1)
    have hmul : ((N + 1 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ) ≤
        ((N + k + 1 : ℕ) : ℝ) * ((m + N + k + 1 : ℕ) : ℝ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  exact ⟨(geometric_series_tail_bound a N ratio hratio_nn hratio_lt hstep).1,
    partial_sum_sub_tsum_bound a N ratio hratio_nn hratio_lt hstep⟩

end GeometricTailBounds

end PompeiuMathlib
