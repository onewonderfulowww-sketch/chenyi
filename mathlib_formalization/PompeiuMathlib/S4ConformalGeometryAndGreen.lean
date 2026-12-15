import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S3CAP3AndCAP5Bridge

/-!
# S4 Module: Conformal `IsC2Domain` Geometry, Exact 2D Conformal Laplacian Pullback,
# Unit-Disk Green's Second Identity & `Target 3 → Target 1`

This module formalizes four major analytic and geometric pillars for the planar Pompeiu–Schiffer
program inside Mathlib 4 (with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, and ZERO custom
`axiom`s):

1. **Conformal `IsC2Domain` & Boundary Correspondence Theorem (`isC2Domain_of_conformal_near_id`)**:
   For any holomorphic map `Φ : ℂ → ℂ` analytic across the closed unit disk
   `Metric.closedBall (0 : ℂ) 1` with `Φ 0 = 0` and uniform derivative control
   `∀ z ∈ Metric.closedBall 0 1, ‖deriv Φ z - 1‖ ≤ c` (`0 ≤ c < 1 / 4`), the conformal image
   `Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1` satisfies:
   - `IsC2Domain Ω` (open, nonempty, bounded, connected, connected exterior `(closure Ω)ᶜ` via
     radial transversality of the local defining function `g(x) = ‖Φ⁻¹(x)‖² - 1` along outward
     rays, and full `IsC2Boundary Ω` via Mathlib's `C²` Inverse Function Theorem), and
   - exact boundary correspondence
     `frontier Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1`.

2. **Unconditional Geometry Certificates for the Machine-Generated CAP-5 (`D₁₈₂`) Domain
   (`cap5TruncatedDomain`, `cap5TruncatedDomain_isC2Domain`, `cap5TruncatedDomain_frontier`,
   `cap5TruncatedDomain_not_ball`, `cap5TruncatedDomain_geometry_cert`)**:
   Applying `isC2Domain_of_conformal_near_id` to `cap5TruncatedPhi` (built directly from the
   machine-generated rational coefficients in `GeneratedCertificates.lean`) proves unconditionally:
   - `IsC2Domain cap5TruncatedDomain`,
   - `frontier cap5TruncatedDomain = (fun z => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.sphere 0 1`,
   - `¬ CongruentToBall cap5TruncatedDomain` (via odd symmetry at `z = ±1, ±i` forcing center
     `c = 0` and strict radius separation `‖Φ(i)‖ < 1 < ‖Φ(1)‖`), and
   - `IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100)`.
   Together these certify all five geometric clauses of `Target_StrictlyConvex2DCounterexample`
   unconditionally.

3. **Exact 2D Conformal Laplacian Pullback (`laplacian_comp_conformal`)**:
   For any `Φ : ℂ → ℂ` analytic at `z` and any `u : Euc 2 → ℝ` with `ContDiffAt ℝ 2 u (complexToEuc2 (Φ z))`:
   `Δ(u ∘ F)(complexToEuc2 z) = ‖deriv Φ z‖ ^ 2 * Δu(complexToEuc2 (Φ z))`,
   where `F x = complexToEuc2 (Φ (complexToEuc2.symm x))`.

4. **Unit-Disk Green's Second Identity via Fubini + 1D FTC, Conformal Pullback, and Unconditional
   `Target 3 → Target 1` (`greenSecondId_unitDisk`, `greenSecondId_of_strictlyConvexConformal`,
   `satisfiesGreenSecondId_unitDisk`, `satisfiesGreenSecondId_of_strictlyConvexConformal`,
   `target3_implies_target1`)**:
   - Proves the genuine 2D Green's second identity on `Metric.ball (0 : Euc 2) 1` via Fubini's
     theorem (`MeasureTheory.integral_prod_symm`) and 1D FTC on horizontal/vertical chords
     `(-√(1 - y²), √(1 - y²))` with zero polar coordinate singularity.
   - Pulls Green's second identity forward to any injective analytic conformal image
     `Ω = (complexToEuc2 ∘ Φ) '' Metric.ball (0 : ℂ) 1` via `laplacian_comp_conformal` and
     Mathlib's change-of-variables formula `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`
     (with exact Jacobian `|det DF(x)| = ‖deriv Φ z‖ ^ 2`).
   - Discharges `SatisfiesGreenSecondId (Metric.ball (0 : Euc 2) 1)` and
     `SatisfiesGreenSecondId Ω` for every strictly convex conformal open domain under the
     intrinsic `HasFDerivWithinAt u 0 (closure Ω) x` boundary-gradient definition in
     `CoreDefinitions.IsSchifferOverdetermined` and `S2GreenAndSpectral.SatisfiesGreenSecondId`.
   - Proves `target3_implies_target1 : ChallengeSpecs.Target_StrictlyConvex2DCounterexample →
     ChallengeSpecs.Target_MainPompeiuCounterexample2D` unconditionally with zero extra hypotheses
     by combining `satisfiesGreenSecondId_of_strictlyConvexConformal` with
     `schiffer_implies_not_pompeiu_of_green`.

## References
- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu and
  Schiffer conjectures*, `arXiv:2608.01579` (2026) / `MColbrook/Pompeiu_Schiffer`
  (`PompeiuWitness.lean`).
- J. Guo, *Convex counterexamples to the Schiffer and Pompeiu conjectures in dimensions two to
  eighteen*, `arXiv:2609.35419` (2026).
- L. C. Evans, *Partial Differential Equations* (2nd ed., AMS, 2010), Appendix C.1 & §2.2.
- K. Noshiro, *On the theory of schlicht functions*,
  J. Fac. Sci. Hokkaido Imp. Univ. Ser. I 2 (1934), 129–155.
- S. E. Warschawski, *On the higher derivatives at the boundary in conformal mapping*,
  Trans. AMS 38 (1935), 310–340.
- L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  Ann. Inst. Fourier 23(3) (1973), 125–154.
-/

namespace PompeiuMathlib

open Set Filter MeasureTheory Topology Metric
open scoped BigOperators RealInnerProductSpace

/-! ## 0. Complex–Euclidean Linear Algebra, Fréchet Derivatives & Jacobian Determinant -/

section ComplexEucLinear

/-- Real-linear multiplication by `a : ℂ` on `ℂ` as a continuous `ℝ`-linear map. -/
noncomputable def complexMulCLM (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (a • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

@[simp]
lemma complexMulCLM_apply (a h : ℂ) : complexMulCLM a h = a * h := rfl

/-- For `a ≠ 0`, multiplication by `a` is an `ℝ`-linear homeomorphism `ℂ ≃L[ℝ] ℂ`. -/
noncomputable def complexMulCLE {a : ℂ} (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun h => a * h
      invFun := fun h => a⁻¹ * h
      left_inv := fun h => by simp [← mul_assoc, inv_mul_cancel₀ ha]
      right_inv := fun h => by simp [← mul_assoc, mul_inv_cancel₀ ha]
      map_add' := fun x y => mul_add a x y
      map_smul' := fun r x => by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring }
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

@[simp]
lemma complexMulCLE_apply {a : ℂ} (ha : a ≠ 0) (h : ℂ) :
    complexMulCLE ha h = a * h := rfl

@[simp]
lemma complexMulCLE_symm_apply {a : ℂ} (ha : a ≠ 0) (h : ℂ) :
    (complexMulCLE ha).symm h = a⁻¹ * h := rfl

lemma complexMulCLE_toContinuousLinearMap {a : ℂ} (ha : a ≠ 0) :
    (complexMulCLE ha).toContinuousLinearMap = complexMulCLM a := by
  ext h
  rfl

/-- Real-linear equivalence `ℂ ≃L[ℝ] Euc 2` corresponding to `h ↦ complexToEuc2 (a * h)` for `a ≠ 0`. -/
noncomputable def conformalDerivCLE {a : ℂ} (ha : a ≠ 0) : ℂ ≃L[ℝ] Euc 2 :=
  (complexMulCLE ha).trans complexToEuc2.toContinuousLinearEquiv

@[simp]
lemma conformalDerivCLE_apply {a : ℂ} (ha : a ≠ 0) (h : ℂ) :
    conformalDerivCLE ha h = complexToEuc2 (a * h) := rfl

@[simp]
lemma conformalDerivCLE_symm_apply {a : ℂ} (ha : a ≠ 0) (v : Euc 2) :
    (conformalDerivCLE ha).symm v = a⁻¹ * complexToEuc2.symm v := rfl

/-- Real Fréchet derivative of `x ↦ complexToEuc2 (Φ (complexToEuc2.symm x))` at a point with
    complex derivative `a = deriv Φ z`. -/
noncomputable def conformalMapDeriv (a : ℂ) : Euc 2 →L[ℝ] Euc 2 :=
  complexToEuc2.toContinuousLinearMap.comp
    ((complexMulCLM a).comp complexToEuc2.symm.toContinuousLinearMap)

@[simp]
lemma conformalMapDeriv_apply (a : ℂ) (v : Euc 2) :
    conformalMapDeriv a v = complexToEuc2 (a * complexToEuc2.symm v) := rfl

lemma hasFDerivAt_of_hasDerivAt_complex {Φ : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt Φ a z) :
    HasFDerivAt Φ (complexMulCLM a) z := by
  have h1 : HasFDerivAt Φ ((1 : ℂ →L[ℂ] ℂ).smulRight a) z := h.hasFDerivAt
  have h2 : ((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ = complexMulCLM a := by
    ext w
    simp [complexMulCLM, mul_comm]
  rw [← h2]
  exact h1.restrictScalars ℝ

lemma hasFDerivAt_complexToEuc2_comp {Φ : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt Φ a z) :
    HasFDerivAt (fun w : ℂ => complexToEuc2 (Φ w))
      (complexToEuc2.toContinuousLinearMap.comp (complexMulCLM a)) z :=
  complexToEuc2.toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_of_hasDerivAt_complex h)

lemma hasFDerivAt_conformalEuc2 {Φ : ℂ → ℂ} {a z : ℂ} (h : HasDerivAt Φ a z) :
    HasFDerivAt (fun x : Euc 2 => complexToEuc2 (Φ (complexToEuc2.symm x)))
      (conformalMapDeriv a) (complexToEuc2 z) := by
  have h1 : HasFDerivAt (fun w : ℂ => complexToEuc2 (Φ w))
      (complexToEuc2.toContinuousLinearMap.comp (complexMulCLM a))
      (complexToEuc2.symm (complexToEuc2 z)) := by
    simpa using hasFDerivAt_complexToEuc2_comp h
  simpa [conformalMapDeriv, Function.comp, ContinuousLinearMap.comp_assoc] using
    h1.comp (complexToEuc2 z) complexToEuc2.symm.toContinuousLinearMap.hasFDerivAt

lemma complexToEuc2_symm_single_zero :
    complexToEuc2.symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = (1 : ℂ) := by
  apply Complex.ext
  · change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1
    simp [EuclideanSpace.single_apply]
  · change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
    simp [EuclideanSpace.single_apply]

lemma complexToEuc2_symm_single_one :
    complexToEuc2.symm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = Complex.I := by
  apply Complex.ext
  · change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0
    simp [EuclideanSpace.single_apply]
  · change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1
    simp [EuclideanSpace.single_apply]

lemma complexToEuc2_apply_zero (z : ℂ) : complexToEuc2 z 0 = z.re := rfl

lemma complexToEuc2_apply_one (z : ℂ) : complexToEuc2 z 1 = z.im := rfl

lemma complexToEuc2_eq_lincomb (z : ℂ) :
    complexToEuc2 z =
      z.re • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      z.im • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i
  · simp [complexToEuc2_apply_zero, EuclideanSpace.single_apply]
  · simp [complexToEuc2_apply_one, EuclideanSpace.single_apply]

/-- Exact real Jacobian determinant of a complex-linear map `h ↦ a * h` transported to `Euc 2`:
    `det (conformalMapDeriv a) = ‖a‖ ^ 2`. -/
theorem det_conformalMapDeriv (a : ℂ) :
    (conformalMapDeriv a).det = ‖a‖ ^ 2 := by
  change LinearMap.det (conformalMapDeriv a).toLinearMap = ‖a‖ ^ 2
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b (conformalMapDeriv a).toLinearMap 0 0 = a.re := by
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      complexToEuc2_symm_single_zero, complexToEuc2_apply_zero]
  have h10 : LinearMap.toMatrix b b (conformalMapDeriv a).toLinearMap 1 0 = a.im := by
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      complexToEuc2_symm_single_zero, complexToEuc2_apply_one]
  have h01 : LinearMap.toMatrix b b (conformalMapDeriv a).toLinearMap 0 1 = -a.im := by
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      complexToEuc2_symm_single_one, complexToEuc2_apply_zero]
  have h11 : LinearMap.toMatrix b b (conformalMapDeriv a).toLinearMap 1 1 = a.re := by
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      complexToEuc2_symm_single_one, complexToEuc2_apply_one]
  rw [h00, h11, h01, h10]
  have hnorm : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    ring
  rw [hnorm]
  ring

end ComplexEucLinear

/-! ## 1. Conformal `IsC2Domain` & Boundary Correspondence Theorem -/

section ConformalIsC2Domain

private lemma norm_sub_le_of_deriv_sub_one_le
    {Φ : ℂ → ℂ} {c : ℝ}
    (hΦ0 : Φ 0 = 0)
    (hdiff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ Φ z)
    (hΦ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ z - 1‖ ≤ c)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖Φ z - z‖ ≤ c * ‖z‖ := by
  let R : ℂ → ℂ := fun w => Φ w - w
  have hRdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      HasFDerivWithinAt R ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv Φ w - 1))
        (Metric.closedBall (0 : ℂ) 1) w := by
    intro w hw
    have h1 : HasDerivAt R (deriv Φ w - 1) w :=
      ((hdiff w hw).hasDerivAt).sub (hasDerivAt_id w)
    exact h1.hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ‖(1 : ℂ →L[ℂ] ℂ).smulRight (deriv Φ w - 1)‖ ≤ c := by
    intro w hw
    rw [ContinuousLinearMap.norm_smulRight_apply]
    simpa [norm_one] using hΦ_deriv w hw
  have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hmvt := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hRdiff hbound h0_mem hz
  simpa [R, hΦ0] using hmvt

private lemma exterior_ball_isPreconnected :
    IsPreconnected {y : Euc 2 | (2 : ℝ) < ‖y‖} := by
  let g : ℝ × ℝ → Euc 2 :=
    fun p => complexToEuc2 ((p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
  have hg_cont : Continuous g := by
    refine complexToEuc2.continuous.comp ?_
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hS_pre : IsPreconnected (Set.Ioi (2 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    isPreconnected_Ioi.prod isPreconnected_univ
  have himg : g '' (Set.Ioi (2 : ℝ) ×ˢ (Set.univ : Set ℝ)) = {y : Euc 2 | (2 : ℝ) < ‖y‖} := by
    ext y
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true,
      Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨r, θ⟩, hr, rfl⟩
      have heq : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
      simp only [g, norm_complexToEuc2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        heq, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos (lt_trans (by norm_num) hr)]
      exact hr
    · intro hy
      let z : ℂ := complexToEuc2.symm y
      have hznorm : ‖z‖ = ‖y‖ := by
        simp [z]
      refine ⟨(‖z‖, Complex.arg z), hznorm.symm ▸ hy, ?_⟩
      dsimp only [g]
      have hcomm : Complex.I * (Complex.arg z : ℂ) = (Complex.arg z : ℂ) * Complex.I :=
        mul_comm _ _
      rw [hcomm, Complex.norm_eq_abs, Complex.abs_mul_exp_arg_mul_I z]
      exact complexToEuc2.apply_symm_apply y
  rw [← himg]
  exact hS_pre.image g hg_cont.continuousOn

private lemma radial_transversality_pos
    {Φ : ℂ → ℂ} {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 4)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hR : ‖Φ z₀ - z₀‖ ≤ c * ‖z₀‖)
    (hd : ‖deriv Φ z₀ - 1‖ ≤ c) :
    0 < ⟪z₀, (deriv Φ z₀)⁻¹ * Φ z₀⟫ := by
  set a : ℂ := deriv Φ z₀
  set δ : ℂ := a - 1
  set r : ℂ := Φ z₀ - z₀
  have hδ_le : ‖δ‖ ≤ c := hd
  have hr_le : ‖r‖ ≤ c := by simpa [r, hz₀] using hR
  have ha_norm_lo : 1 - c ≤ ‖a‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖a‖ ≤ ‖(1 : ℂ) - a‖ := norm_sub_norm_le 1 a
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have ha_pos : 0 < ‖a‖ := by linarith
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  have hmul_eq : ‖a‖ ^ 2 * ⟪z₀, a⁻¹ * Φ z₀⟫ =
      (starRingEnd ℂ (z₀ * a) * Φ z₀).re := by
    rw [Complex.inner]
    have hconj_a : a⁻¹ = starRingEnd ℂ a / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]
      have hsq_ne : ((‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast pow_ne_zero 2 ha_pos.ne'
      rw [eq_div_iff hsq_ne, ← h1, ← mul_assoc, inv_mul_cancel₀ ha_ne, one_mul]
    have hterm :
        starRingEnd ℂ z₀ * (a⁻¹ * Φ z₀) =
          (starRingEnd ℂ (z₀ * a) * Φ z₀) / ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [hconj_a, map_mul]
      ring
    rw [hterm, Complex.div_ofReal_re, mul_div_cancel₀ _ (pow_ne_zero 2 ha_pos.ne')]
  have hexpand :
      starRingEnd ℂ (z₀ * a) * Φ z₀ =
        1 + (starRingEnd ℂ z₀ * r + starRingEnd ℂ δ + starRingEnd ℂ (z₀ * δ) * r) := by
    have ha_eq : a = 1 + δ := by simp [δ]
    have hΦ_eq : Φ z₀ = z₀ + r := by simp [r]
    have hz0_sq : starRingEnd ℂ z₀ * z₀ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hz₀]
      norm_num
    have hza : starRingEnd ℂ (z₀ * a) = starRingEnd ℂ z₀ + starRingEnd ℂ z₀ * starRingEnd ℂ δ := by
      rw [ha_eq, mul_add, mul_one, map_add, map_mul]
    rw [hza, hΦ_eq, map_mul]
    calc
      (starRingEnd ℂ z₀ + starRingEnd ℂ z₀ * starRingEnd ℂ δ) * (z₀ + r)
          = (starRingEnd ℂ z₀ * z₀) + starRingEnd ℂ z₀ * r +
            (starRingEnd ℂ z₀ * z₀) * starRingEnd ℂ δ +
            starRingEnd ℂ z₀ * starRingEnd ℂ δ * r := by ring
      _ = 1 + (starRingEnd ℂ z₀ * r + starRingEnd ℂ δ +
            starRingEnd ℂ z₀ * starRingEnd ℂ δ * r) := by
            rw [hz0_sq]
            ring
  have herr_norm :
      ‖starRingEnd ℂ z₀ * r + starRingEnd ℂ δ + starRingEnd ℂ (z₀ * δ) * r‖ ≤
        2 * c + c ^ 2 := by
    have h1 : ‖starRingEnd ℂ z₀ * r‖ ≤ c := by
      rw [norm_mul, RCLike.norm_conj, hz₀, one_mul]
      exact hr_le
    have h2 : ‖starRingEnd ℂ δ‖ ≤ c := by
      rw [RCLike.norm_conj]
      exact hδ_le
    have h3 : ‖starRingEnd ℂ (z₀ * δ) * r‖ ≤ c ^ 2 := by
      rw [norm_mul, RCLike.norm_conj, norm_mul, hz₀, one_mul, sq]
      exact mul_le_mul hδ_le hr_le (norm_nonneg r) hc0
    calc
      ‖starRingEnd ℂ z₀ * r + starRingEnd ℂ δ + starRingEnd ℂ (z₀ * δ) * r‖
          ≤ ‖starRingEnd ℂ z₀ * r + starRingEnd ℂ δ‖ + ‖starRingEnd ℂ (z₀ * δ) * r‖ :=
            norm_add_le _ _
      _ ≤ (‖starRingEnd ℂ z₀ * r‖ + ‖starRingEnd ℂ δ‖) + ‖starRingEnd ℂ (z₀ * δ) * r‖ :=
            add_le_add_right (norm_add_le _ _) _
      _ ≤ (c + c) + c ^ 2 := add_le_add (add_le_add h1 h2) h3
      _ = 2 * c + c ^ 2 := by ring
  have hre_pos : 0 < (starRingEnd ℂ (z₀ * a) * Φ z₀).re := by
    rw [hexpand, Complex.add_re, Complex.one_re]
    have habs :
        |(starRingEnd ℂ z₀ * r + starRingEnd ℂ δ + starRingEnd ℂ (z₀ * δ) * r).re| ≤
          ‖starRingEnd ℂ z₀ * r + starRingEnd ℂ δ + starRingEnd ℂ (z₀ * δ) * r‖ := by
      rw [Complex.norm_eq_abs]
      exact Complex.abs_re_le_abs _
    have hlo : -(2 * c + c ^ 2) ≤
        (starRingEnd ℂ z₀ * r + starRingEnd ℂ δ + starRingEnd ℂ (z₀ * δ) * r).re := by
      have := (abs_le.mp (le_trans habs herr_norm)).1
      exact this
    nlinarith
  have hsq_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha_pos
  have hprod_pos : 0 < ‖a‖ ^ 2 * ⟪z₀, a⁻¹ * Φ z₀⟫ := hmul_eq.symm ▸ hre_pos
  exact pos_of_mul_pos_right hprod_pos hsq_pos.le

/--
**Conformal `IsC2Domain` & Boundary Correspondence Theorem (`isC2Domain_of_conformal_near_id`)**:
Let `Φ : ℂ → ℂ` be complex-analytic on a neighborhood of the closed unit disk
`Metric.closedBall (0 : ℂ) 1` with `Φ 0 = 0` and uniform derivative control
`‖deriv Φ z - 1‖ ≤ c` (`0 ≤ c < 1 / 4`) on `Metric.closedBall (0 : ℂ) 1`.
Then the image `Ω := (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1` is a
genuine `C²` bounded domain with connected exterior (`IsC2Domain Ω`) and satisfies exact
boundary correspondence `frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1`.
-/
theorem isC2Domain_of_conformal_near_id
    {Φ : ℂ → ℂ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / 4)
    (hΦ0 : Φ 0 = 0)
    (hΦ_an : AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1))
    (hΦ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ z - 1‖ ≤ c) :
    let Ω : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1
    IsC2Domain Ω ∧
      frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1 := by
  dsimp only
  set ψMap : ℂ → Euc 2 := fun z => complexToEuc2 (Φ z)
  set Ω : Set (Euc 2) := ψMap '' Metric.ball (0 : ℂ) 1
  -- Step 1: Differentiability, nonvanishing derivative, and global univalence on closedBall 0 1.
  have hΦ_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ Φ z :=
    fun z hz => (hΦ_an z hz).differentiableAt
  have hΦ_deriv_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv Φ z ≠ 0 := by
    intro z hz hzero
    have h1 := hΦ_deriv z hz
    rw [hzero, zero_sub, norm_neg, norm_one] at h1
    linarith
  have hΦ_inj : Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1) :=
    power_series_domination_injOn_closedBall hΦ_diff
      (fun z hz => lt_of_le_of_lt (hΦ_deriv z hz) (by linarith))
  have hψ_inj : Set.InjOn ψMap (Metric.closedBall (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    exact hΦ_inj hz₁ hz₂ (complexToEuc2.injective hEq)
  have hψ_c2 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 ψMap z := by
    intro z hz
    have h1 : ContDiffAt ℂ 2 Φ z := (hΦ_an z hz).contDiffAt
    exact complexToEuc2.toContinuousLinearMap.contDiff.contDiffAt.comp z (h1.restrict_scalars ℝ)
  have hψ_cont : ContinuousOn ψMap (Metric.closedBall (0 : ℂ) 1) :=
    fun z hz => (hψ_c2 z hz).continuousAt.continuousWithinAt
  have hψ_fd : ∀ (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1),
      HasFDerivAt ψMap ((conformalDerivCLE (hΦ_deriv_ne z hz)) : ℂ →L[ℝ] Euc 2) z := by
    intro z hz
    have h1 := hasFDerivAt_complexToEuc2_comp (hΦ_diff z hz).hasDerivAt
    convert h1 using 1
  -- Step 2: Openness of Ω via local inverse homeomorphisms on ball 0 1.
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨z, hz_ball, rfl⟩
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz_ball
    let e := (hψ_c2 z hz_cl).toPartialHomeomorph ψMap (hψ_fd z hz_cl) (by norm_num)
    have hp_t : ψMap z ∈ e.target :=
      (hψ_c2 z hz_cl).image_mem_toPartialHomeomorph_target (hψ_fd z hz_cl) (by norm_num)
    have hopen_V : IsOpen (e.target ∩ e.symm ⁻¹' Metric.ball (0 : ℂ) 1) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target Metric.isOpen_ball
    have hp_V : ψMap z ∈ e.target ∩ e.symm ⁻¹' Metric.ball (0 : ℂ) 1 := by
      refine ⟨hp_t, ?_⟩
      change e.symm (ψMap z) ∈ Metric.ball (0 : ℂ) 1
      have hleft : e.symm (ψMap z) = z :=
        (hψ_c2 z hz_cl).localInverse_apply_image (hψ_fd z hz_cl) (by norm_num)
      rwa [hleft]
    refine Filter.mem_of_superset (hopen_V.mem_nhds hp_V) ?_
    rintro y ⟨hy_t, hy_ball⟩
    refine ⟨e.symm y, hy_ball, ?_⟩
    exact e.right_inv hy_t
  -- Step 3: Exact closure and frontier characterization.
  have hΩ_closure : closure Ω = ψMap '' Metric.closedBall (0 : ℂ) 1 := by
    apply Subset.antisymm
    · have hcomp : IsCompact (ψMap '' Metric.closedBall (0 : ℂ) 1) :=
        (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hψ_cont
      exact closure_minimal (image_subset ψMap Metric.ball_subset_closedBall) hcomp.isClosed
    · rintro _ ⟨z, hz_cl, rfl⟩
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun n : ℕ => ψMap (((1 - (1 / ((n : ℝ) + 2))) : ℝ) • z), ?_, ?_⟩
      · intro n
        refine ⟨((1 - (1 / ((n : ℝ) + 2))) : ℝ) • z, ?_, rfl⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
        have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one hn_pos]
          linarith
        have hcoeff_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by linarith
        have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cl
        rw [abs_of_pos hcoeff_pos]
        calc
          (1 - 1 / ((n : ℝ) + 2)) * ‖z‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 :=
            mul_le_mul_of_nonneg_left hzn hcoeff_pos.le
          _ < 1 := by linarith
      · have htend_coeff : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
            refine h1.congr fun n => ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
          simpa using tendsto_const_nhds.sub hinv
        have htend_z :
            Tendsto (fun n : ℕ => ((1 - (1 / ((n : ℝ) + 2))) : ℝ) • z) atTop (𝓝 z) := by
          simpa using htend_coeff.smul_const z
        exact ((hψ_c2 z hz_cl).continuousAt.tendsto).comp htend_z
  have hΩ_frontier : frontier Ω = ψMap '' Metric.sphere (0 : ℂ) 1 := by
    rw [frontier, hΩ_open.interior_eq, hΩ_closure]
    ext y
    simp only [Set.mem_diff, Set.mem_image]
    constructor
    · rintro ⟨⟨z, hz_cl, rfl⟩, hnot⟩
      refine ⟨z, ?_, rfl⟩
      have hz_not_ball : z ∉ Metric.ball (0 : ℂ) 1 := fun hb => hnot ⟨z, hb, rfl⟩
      have hdiff : z ∈ Metric.closedBall (0 : ℂ) 1 \ Metric.ball (0 : ℂ) 1 := ⟨hz_cl, hz_not_ball⟩
      rwa [Metric.closedBall_diff_ball] at hdiff
    · rintro ⟨z, hz_sph, rfl⟩
      have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz_sph
      refine ⟨⟨z, hz_cl, rfl⟩, ?_⟩
      rintro ⟨w, hw_ball, hw_eq⟩
      have hw_cl : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw_ball
      have heq : w = z := hψ_inj hw_cl hz_cl hw_eq
      subst heq
      rw [Metric.mem_sphere, dist_zero_right] at hz_sph
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      linarith
  -- Step 4: Local C² defining function with positive radial derivative at every boundary point.
  have hlocal_def : ∀ p ∈ frontier Ω,
      ∃ (U : Set (Euc 2)) (g : Euc 2 → ℝ),
        IsOpen U ∧
        p ∈ U ∧
        ContDiffOn ℝ 2 g U ∧
        fderiv ℝ g p ≠ 0 ∧
        0 < fderiv ℝ g p p ∧
        Ω ∩ U = {x ∈ U | g x < 0} ∧
        frontier Ω ∩ U = {x ∈ U | g x = 0} := by
    intro p hp
    rw [hΩ_frontier] at hp
    rcases hp with ⟨z₀, hz₀_sph, rfl⟩
    have hz₀_norm : ‖z₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀_sph
    have hz₀_cl : z₀ ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz₀_sph
    let L : ℂ ≃L[ℝ] Euc 2 := conformalDerivCLE (hΦ_deriv_ne z₀ hz₀_cl)
    let e := (hψ_c2 z₀ hz₀_cl).toPartialHomeomorph ψMap (hψ_fd z₀ hz₀_cl) (by norm_num)
    let g : Euc 2 → ℝ := fun x => ‖e.symm x‖ ^ 2 - 1
    have he_c2 : ContDiffAt ℝ 2 e.symm (ψMap z₀) :=
      (hψ_c2 z₀ hz₀_cl).to_localInverse (hψ_fd z₀ hz₀_cl) (by norm_num)
    have hg_c2_at : ContDiffAt ℝ 2 g (ψMap z₀) := by
      have hsq : ContDiff ℝ 2 (fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ)) := by
        have hinner : ContDiff ℝ 2 (fun w : ℂ => ⟪w, w⟫) := contDiff_id.inner ℝ contDiff_id
        have heq : (fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ)) = fun w => ⟪w, w⟫ - 1 := by
          ext w
          rw [real_inner_self_eq_norm_sq]
        rw [heq]
        exact hinner.sub contDiff_const
      exact hsq.contDiffAt.comp (ψMap z₀) he_c2
    -- Open neighborhood V on which g is ContDiffOn ℝ 2.
    rcases _root_.mem_nhds_iff.mp (hg_c2_at.eventually (by norm_num)) with ⟨V, hV_sub, hV_open, hp_V⟩
    have hg_c2_V : ContDiffOn ℝ 2 g V := fun x hx =>
      (show ContDiffAt ℝ 2 g x from hV_sub hx).contDiffWithinAt
    -- Compact exclusion K = closedBall 0 1 \ e.source so e.symm matches global inverse on closure Ω ∩ U.
    let K : Set ℂ := Metric.closedBall (0 : ℂ) 1 \ e.source
    have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).diff e.open_source
    have hψK_closed : IsClosed (ψMap '' K) :=
      (hK_comp.image_of_continuousOn (hψ_cont.mono diff_subset)).isClosed
    have hp_not_ψK : ψMap z₀ ∉ ψMap '' K := by
      rintro ⟨z, ⟨hz_cl, hz_not_src⟩, hz_eq⟩
      have heq : z = z₀ := hψ_inj hz_cl hz₀_cl hz_eq
      subst heq
      exact hz_not_src ((hψ_c2 z hz₀_cl).mem_toPartialHomeomorph_source (hψ_fd z hz₀_cl) (by norm_num))
    let U : Set (Euc 2) := e.target ∩ V ∩ (ψMap '' K)ᶜ
    have hU_open : IsOpen U := (e.open_target.inter hV_open).inter hψK_closed.isOpen_compl
    have hp_t : ψMap z₀ ∈ e.target :=
      (hψ_c2 z₀ hz₀_cl).image_mem_toPartialHomeomorph_target (hψ_fd z₀ hz₀_cl) (by norm_num)
    have hp_U : ψMap z₀ ∈ U := ⟨⟨hp_t, hp_V⟩, hp_not_ψK⟩
    have hg_c2_U : ContDiffOn ℝ 2 g U :=
      hg_c2_V.mono (fun x hx => hx.1.2)
    -- Compute exact Fréchet derivative of g at ψMap z₀.
    have he_symm_fd : HasFDerivAt e.symm (L.symm : Euc 2 →L[ℝ] ℂ) (ψMap z₀) :=
      (((hψ_c2 z₀ hz₀_cl).hasStrictFDerivAt' (hψ_fd z₀ hz₀_cl) (by norm_num)).to_localInverse).hasFDerivAt
    have he_symm_p : e.symm (ψMap z₀) = z₀ :=
      (hψ_c2 z₀ hz₀_cl).localInverse_apply_image (hψ_fd z₀ hz₀_cl) (by norm_num)
    have hnormsq_fd : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ)) ((2 : ℝ) • innerSL ℝ z₀) z₀ := by
      have h1 : HasFDerivAt (fun w : ℂ => ⟪w, w⟫) ((2 : ℝ) • innerSL ℝ z₀) z₀ := by
        have h := hasFDerivAt_id (𝕜 := ℝ) z₀
        have hprod := h.inner ℝ h
        convert hprod using 1
        ext v
        simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smul_apply, innerSL_apply, real_inner_comm v z₀,
          smul_eq_mul, id_eq]
        ring
      have h2 : (fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ)) = fun w => ⟪w, w⟫ - 1 := by
        ext w; rw [real_inner_self_eq_norm_sq]
      rw [h2]
      simpa using h1.sub_const (1 : ℝ)
    have hg_fd : HasFDerivAt g (((2 : ℝ) • innerSL ℝ z₀).comp (L.symm : Euc 2 →L[ℝ] ℂ)) (ψMap z₀) := by
      have h1 : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2 - (1 : ℝ)) ((2 : ℝ) • innerSL ℝ z₀) (e.symm (ψMap z₀)) := by
        rwa [he_symm_p]
      exact h1.comp (ψMap z₀) he_symm_fd
    have hg_fderiv_ne : fderiv ℝ g (ψMap z₀) ≠ 0 := by
      intro hzero
      have hval : fderiv ℝ g (ψMap z₀) (L z₀) = 0 := by rw [hzero]; simp
      rw [hg_fd.fderiv] at hval
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
        innerSL_apply, real_inner_self_eq_norm_sq, hz₀_norm, one_pow, smul_eq_mul] at hval
      norm_num at hval
    have hg_fderiv_radial : 0 < fderiv ℝ g (ψMap z₀) (ψMap z₀) := by
      rw [hg_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearEquiv.coe_coe, innerSL_apply, smul_eq_mul]
      have hLsymm : L.symm (ψMap z₀) = (deriv Φ z₀)⁻¹ * Φ z₀ := by
        simp [L, ψMap]
      rw [hLsymm]
      have hrad := radial_transversality_pos hc0 hc hz₀_norm
        (norm_sub_le_of_deriv_sub_one_le hΦ0 hΦ_diff hΦ_deriv hz₀_cl)
        (hΦ_deriv z₀ hz₀_cl)
      linarith
    -- Verify Ω ∩ U = {x ∈ U | g x < 0} and frontier Ω ∩ U = {x ∈ U | g x = 0}.
    have hmem_inv : ∀ x ∈ U, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ψMap z = x → e.symm x = z := by
      intro x hxU z hz_cl hzx
      have hz_src : z ∈ e.source := by
        by_contra hns
        exact hxU.2 ⟨z, ⟨hz_cl, hns⟩, hzx⟩
      rw [← hzx]
      exact e.left_inv hz_src
    have hΩ_inter : Ω ∩ U = {x ∈ U | g x < 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨z, hz_ball, hzx⟩, hxU⟩
        refine ⟨hxU, ?_⟩
        have hinv := hmem_inv x hxU z (Metric.ball_subset_closedBall hz_ball) hzx
        rw [Metric.mem_ball, dist_zero_right] at hz_ball
        dsimp only [g]
        rw [hinv]
        have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
        linarith
      · rintro ⟨hxU, hgx⟩
        refine ⟨?_, hxU⟩
        have hlt1 : ‖e.symm x‖ < 1 := by
          dsimp only [g] at hgx
          nlinarith [norm_nonneg (e.symm x)]
        refine ⟨e.symm x, by simpa [Metric.mem_ball, dist_zero_right] using hlt1, ?_⟩
        exact e.right_inv hxU.1.1
    have hfr_inter : frontier Ω ∩ U = {x ∈ U | g x = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · rintro ⟨hx_fr, hxU⟩
        rw [hΩ_frontier] at hx_fr
        rcases hx_fr with ⟨z, hz_sph, hzx⟩
        refine ⟨hxU, ?_⟩
        have hinv := hmem_inv x hxU z (Metric.sphere_subset_closedBall hz_sph) hzx
        rw [Metric.mem_sphere, dist_zero_right] at hz_sph
        dsimp only [g]
        rw [hinv, hz_sph]
        norm_num
      · rintro ⟨hxU, hgx⟩
        refine ⟨?_, hxU⟩
        have heq1 : ‖e.symm x‖ = 1 := by
          dsimp only [g] at hgx
          nlinarith [norm_nonneg (e.symm x)]
        rw [hΩ_frontier]
        refine ⟨e.symm x, by simpa [Metric.mem_sphere, dist_zero_right] using heq1, ?_⟩
        exact e.right_inv hxU.1.1
    exact ⟨U, g, hU_open, hp_U, hg_c2_U, hg_fderiv_ne, hg_fderiv_radial, hΩ_inter, hfr_inter⟩
  -- Step 5: Boundedness of closure Ω inside ball 0 2, and outward ray invariance of (closure Ω)ᶜ.
  have hcl_norm_lt_two : ∀ y ∈ closure Ω, ‖y‖ < 2 := by
    intro y hy
    rw [hΩ_closure] at hy
    rcases hy with ⟨z, hz_cl, rfl⟩
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_cl
    have hR := norm_sub_le_of_deriv_sub_one_le hΦ0 hΦ_diff hΦ_deriv hz_cl
    have htri : ‖Φ z‖ ≤ ‖Φ z - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (Φ z - z) z
    have hψn : ‖ψMap z‖ = ‖Φ z‖ := norm_complexToEuc2 (Φ z)
    rw [hψn]
    nlinarith
  have hout_ray : ∀ x ∈ (closure Ω)ᶜ, ∀ t : ℝ, 1 ≤ t → t • x ∈ (closure Ω)ᶜ := by
    intro x hx
    by_contra hnot
    push_neg at hnot
    let A : Set ℝ := {s : ℝ | 1 ≤ s ∧ s • x ∈ closure Ω}
    have hA_ne : A.Nonempty := by
      rcases hnot with ⟨t, ht1, ht_mem⟩
      exact ⟨t, ht1, not_not.mp ht_mem⟩
    have hA_bdd : BddBelow A := ⟨1, fun s hs => hs.1⟩
    set s₀ : ℝ := sInf A
    have hs₀_ge : 1 ≤ s₀ := le_csInf hA_ne (fun s hs => hs.1)
    have hA_closed : IsClosed A := by
      have hcont_smul : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
      exact isClosed_Ici.inter (isClosed_closure.preimage hcont_smul)
    have hs₀_mem : s₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
    have hs₀_gt : 1 < s₀ := by
      refine lt_of_le_of_ne hs₀_ge ?_
      intro heq
      have h1mem : (1 : ℝ) • x ∈ closure Ω := heq ▸ hs₀_mem.2
      rw [one_smul] at h1mem
      exact hx h1mem
    have hs₀_not_open : s₀ • x ∉ Ω := by
      intro hmem_open
      have hcont_smul : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
      have hpre : IsOpen ((fun s : ℝ => s • x) ⁻¹' Ω) := hΩ_open.preimage hcont_smul
      rcases Metric.isOpen_iff.mp hpre s₀ hmem_open with ⟨ε, hε_pos, hε_sub⟩
      set s₁ : ℝ := max 1 (s₀ - ε / 2)
      have hs₁_lt : s₁ < s₀ := max_lt hs₀_gt (by linarith)
      have hs₁_ge : 1 ≤ s₁ := le_max_left _ _
      have hs₁_ball : s₁ ∈ Metric.ball s₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs₁_ge2 : s₀ - ε / 2 ≤ s₁ := le_max_right _ _
        constructor <;> linarith
      have hs₁_A : s₁ ∈ A := ⟨hs₁_ge, subset_closure (hε_sub hs₁_ball)⟩
      exact not_lt_of_ge (csInf_le hA_bdd hs₁_A) hs₁_lt
    have hs₀_fr : s₀ • x ∈ frontier Ω := by
      rw [frontier, hΩ_open.interior_eq]
      exact ⟨hs₀_mem.2, hs₀_not_open⟩
    rcases hlocal_def (s₀ • x) hs₀_fr with
      ⟨U, g, hU_open, hp_U, hg_c2_U, _, hg_rad_pos, hΩ_inter, hfr_inter⟩
    -- 1D function φ(s) = g (s • x) has strictly positive derivative at s₀, yet φ(s) > 0 = φ(s₀) for s < s₀.
    let φ : ℝ → ℝ := fun s => g (s • x)
    have hφ_s0 : φ s₀ = 0 := by
      have hmem : s₀ • x ∈ {y ∈ U | g y = 0} := hfr_inter ▸ ⟨hs₀_fr, hp_U⟩
      exact hmem.2
    have hg_diff_at : DifferentiableAt ℝ g (s₀ • x) :=
      (hg_c2_U.contDiffAt (hU_open.mem_nhds hp_U)).differentiableAt (by norm_num)
    have hφ_deriv : HasDerivAt φ (fderiv ℝ g (s₀ • x) x) s₀ := by
      have hray : HasDerivAt (fun s : ℝ => s • x) x s₀ := by
        simpa using (hasDerivAt_id s₀).smul_const x
      exact hg_diff_at.hasFDerivAt.comp_hasDerivAt s₀ hray
    have hderiv_pos : 0 < fderiv ℝ g (s₀ • x) x := by
      have hlin : fderiv ℝ g (s₀ • x) (s₀ • x) = s₀ * fderiv ℝ g (s₀ • x) x := by
        rw [_root_.map_smul, smul_eq_mul]
      have hs₀_pos : 0 < s₀ := by linarith
      nlinarith
    -- Use slope tendsto to produce s < s₀ with φ s < 0, contradicting s • x ∉ closure Ω.
    have htend := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
    have hmem_pos : {s : ℝ | 0 < slope φ s₀ s} ∈ 𝓝[≠] s₀ := htend (Ioi_mem_nhds hderiv_pos)
    rcases Metric.mem_nhdsWithin_iff.mp hmem_pos with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
    have hU_pre : IsOpen ((fun s : ℝ => s • x) ⁻¹' U) :=
      hU_open.preimage (continuous_id.smul continuous_const)
    rcases Metric.isOpen_iff.mp hU_pre s₀ hp_U with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
    set δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) ((s₀ - 1) / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
      (half_pos (sub_pos.mpr hs₀_gt))
    set s : ℝ := s₀ - δ with hs_def
    have hs_lt : s < s₀ := by linarith
    have hs_ge1 : 1 ≤ s := by
      have : δ ≤ (s₀ - 1) / 2 := min_le_right _ _
      linarith
    have hs_ball1 : s ∈ Metric.ball s₀ δ₁ ∩ ({s₀}ᶜ : Set ℝ) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        constructor <;> linarith
      · simp [hs_lt.ne]
    have hsl_pos : 0 < slope φ s₀ s := hδ₁_sub hs_ball1
    rw [slope_def_field, hφ_s0, sub_zero] at hsl_pos
    have hφ_neg : φ s < 0 := by
      have hden_neg : s - s₀ < 0 := by linarith
      have hmul := mul_neg_of_pos_of_neg hsl_pos hden_neg
      rw [div_mul_cancel₀ _ hden_neg.ne] at hmul
      exact hmul
    have hs_U : s • x ∈ U := by
      refine hδ₂_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : δ ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      constructor <;> linarith
    have hs_Ω : s • x ∈ Ω := by
      have hmem : s • x ∈ Ω ∩ U := hΩ_inter.symm ▸ ⟨hs_U, hφ_neg⟩
      exact hmem.1
    have hs_A : s ∈ A := ⟨hs_ge1, subset_closure hs_Ω⟩
    exact not_lt_of_ge (csInf_le hA_bdd hs_A) hs_lt
  -- Step 6: Connectedness of (closure Ω)ᶜ.
  have hE_sub : {y : Euc 2 | (2 : ℝ) < ‖y‖} ⊆ (closure Ω)ᶜ := by
    intro y hy hcl
    exact not_lt_of_ge (hcl_norm_lt_two y hcl).le hy
  have hp0_mem : (3 : ℝ) • complexToEuc2 1 ∈ {y : Euc 2 | (2 : ℝ) < ‖y‖} := by
    simp only [Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs, norm_complexToEuc2, norm_one,
      mul_one]
    norm_num
  have hExt_conn : IsConnected (closure Ω)ᶜ := by
    refine ⟨⟨(3 : ℝ) • complexToEuc2 1, hE_sub hp0_mem⟩, ?_⟩
    let S : Euc 2 → Set (Euc 2) := fun x =>
      {y : Euc 2 | (2 : ℝ) < ‖y‖} ∪ (fun t : ℝ => t • x) '' Set.Ici (1 : ℝ)
    have hUnion : (⋃ x ∈ (closure Ω)ᶜ, S x) = (closure Ω)ᶜ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image, Set.mem_Ici, S]
      constructor
      · rintro ⟨x, hx, hy_out | ⟨t, ht1, rfl⟩⟩
        · exact hE_sub hy_out
        · exact hout_ray x hx t ht1
      · intro hy
        exact ⟨y, hy, Or.inr ⟨1, le_rfl, one_smul ℝ y⟩⟩
    rw [← hUnion, ← Set.sUnion_image]
    refine isPreconnected_sUnion ((3 : ℝ) • complexToEuc2 1) (S '' (closure Ω)ᶜ) ?_ ?_
    · rintro _ ⟨_, _, rfl⟩
      exact Or.inl hp0_mem
    · rintro _ ⟨x, hx, rfl⟩
      have hx_ne : x ≠ 0 := by
        intro h0
        have h0_mem : (0 : Euc 2) ∈ Ω := by
          refine ⟨0, by simp, ?_⟩
          simp [ψMap, hΦ0]
        exact hx (h0.symm ▸ subset_closure h0_mem)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hray_pre : IsPreconnected ((fun t : ℝ => t • x) '' Set.Ici (1 : ℝ)) :=
        isPreconnected_Ici.image _ (continuous_id.smul continuous_const).continuousOn
      refine exterior_ball_isPreconnected.union' ?_ hray_pre
      set t : ℝ := max 1 (3 / ‖x‖)
      have ht_ge1 : (1 : ℝ) ≤ t := le_max_left 1 (3 / ‖x‖)
      refine ⟨t • x, ?_, ⟨t, ht_ge1, rfl⟩⟩
      simp only [Set.mem_setOf_eq, norm_smul, Real.norm_eq_abs]
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
      have ht_ge : 3 / ‖x‖ ≤ t := le_max_right 1 (3 / ‖x‖)
      rw [abs_of_pos ht_pos]
      have hmul : 3 ≤ t * ‖x‖ := by
        calc
          (3 : ℝ) = (3 / ‖x‖) * ‖x‖ := by field_simp [hx_pos.ne']
          _ ≤ t * ‖x‖ := mul_le_mul_of_nonneg_right ht_ge hx_pos.le
      linarith
  -- Step 7: Assemble IsC2Domain Ω ∧ frontier Ω = ψMap '' sphere 0 1.
  have hΩ_ne : Ω.Nonempty := ⟨ψMap 0, 0, by simp, rfl⟩
  have hΩ_bdd : Bornology.IsBounded Ω := by
    refine (Metric.isBounded_ball (x := (0 : Euc 2)) (r := 2)).subset ?_
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    exact hcl_norm_lt_two y (subset_closure hy)
  have hΩ_conn : IsConnected Ω := by
    refine ⟨hΩ_ne, ?_⟩
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image ψMap
      (hψ_cont.mono Metric.ball_subset_closedBall)
  have hΩ_c2bd : IsC2Boundary Ω := by
    intro p hp
    rcases hlocal_def p hp with ⟨U, g, h1, h2, h3, h4, _, h5, h6⟩
    exact ⟨U, g, h1, h2, h3, h4, h5, h6⟩
  exact ⟨⟨⟨hΩ_open, hΩ_ne, hΩ_bdd, hΩ_conn, hExt_conn⟩, hΩ_c2bd⟩, hΩ_frontier⟩

end ConformalIsC2Domain

/-! ## 2. Unconditional Geometry Certificates for the Machine-Generated CAP-5 Domain -/

section CAP5DomainGeometry

/--
The concrete 2D planar domain parametrized by the machine-generated 5-term `D₁₈₂`-symmetric
CAP-5 conformal map `cap5TruncatedPhi`.
-/
noncomputable def cap5TruncatedDomain : Set (Euc 2) :=
  (fun z : ℂ => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.ball (0 : ℂ) 1

private lemma cap5TruncatedPhi_zero : cap5TruncatedPhi 0 = 0 := by
  unfold cap5TruncatedPhi
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp [cap5Coeff]

private lemma cap5TruncatedPhi_expand (z : ℂ) :
    cap5TruncatedPhi z =
      z +
      ((cap5_alpha_bar_norm_1.lo : ℝ) / (183 : ℝ) : ℂ) * z ^ 183 +
      ((cap5_alpha_bar_norm_2.lo : ℝ) / (365 : ℝ) : ℂ) * z ^ 365 +
      ((cap5_alpha_bar_norm_3.lo : ℝ) / (547 : ℝ) : ℂ) * z ^ 547 +
      ((cap5_alpha_bar_norm_4.lo : ℝ) / (729 : ℝ) : ℂ) * z ^ 729 := by
  unfold cap5TruncatedPhi
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [cap5Coeff, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    pow_one, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma cap5TruncatedPhi_neg (z : ℂ) :
    cap5TruncatedPhi (-z) = -cap5TruncatedPhi z := by
  rw [cap5TruncatedPhi_expand (-z), cap5TruncatedPhi_expand z]
  have h183 : (-z) ^ 183 = -(z ^ 183) := Odd.neg_pow ⟨91, rfl⟩ z
  have h365 : (-z) ^ 365 = -(z ^ 365) := Odd.neg_pow ⟨182, rfl⟩ z
  have h547 : (-z) ^ 547 = -(z ^ 547) := Odd.neg_pow ⟨273, rfl⟩ z
  have h729 : (-z) ^ 729 = -(z ^ 729) := Odd.neg_pow ⟨364, rfl⟩ z
  rw [h183, h365, h547, h729]
  ring

/-- Unconditional `IsC2Domain` certificate for `cap5TruncatedDomain` (ZERO hypotheses). -/
theorem cap5TruncatedDomain_isC2Domain : IsC2Domain cap5TruncatedDomain :=
  (isC2Domain_of_conformal_near_id (c := 4 / 1000) (by norm_num) (by norm_num)
    cap5TruncatedPhi_zero cap5TruncatedPhi_strictly_convex.2.1
    (fun _ hz => (cap5TruncatedPhi_deriv_sub_one_lt hz).le)).1

/-- Unconditional boundary correspondence for `cap5TruncatedDomain` (ZERO hypotheses). -/
theorem cap5TruncatedDomain_frontier :
    frontier cap5TruncatedDomain =
      (fun z : ℂ => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.sphere (0 : ℂ) 1 :=
  (isC2Domain_of_conformal_near_id (c := 4 / 1000) (by norm_num) (by norm_num)
    cap5TruncatedPhi_zero cap5TruncatedPhi_strictly_convex.2.1
    (fun _ hz => (cap5TruncatedPhi_deriv_sub_one_lt hz).le)).2

/--
**Unconditional Non-Circularity of `cap5TruncatedDomain` (`cap5TruncatedDomain_not_ball`)**:
Proves with ZERO hypotheses that `cap5TruncatedDomain` is NOT congruent to any Euclidean ball.
-/
theorem cap5TruncatedDomain_not_ball : ¬ CongruentToBall cap5TruncatedDomain := by
  rintro ⟨c, r, hr_pos, hball⟩
  have hfr_ball : frontier cap5TruncatedDomain = Metric.sphere c r := by
    rw [hball, frontier, Metric.isOpen_ball.interior_eq, closure_ball c hr_pos.ne',
      Metric.closedBall_diff_ball]
  have hmem_sph : ∀ z : ℂ, ‖z‖ = 1 →
      ‖complexToEuc2 (cap5TruncatedPhi z) - c‖ = r := by
    intro z hz
    have hmem : complexToEuc2 (cap5TruncatedPhi z) ∈ frontier cap5TruncatedDomain := by
      rw [cap5TruncatedDomain_frontier]
      exact ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz, rfl⟩
    rw [hfr_ball, Metric.mem_sphere, dist_eq_norm] at hmem
    exact hmem
  have horth : ∀ z : ℂ, ‖z‖ = 1 →
      ⟪complexToEuc2 (cap5TruncatedPhi z), c⟫ = 0 := by
    intro z hz
    set p : Euc 2 := complexToEuc2 (cap5TruncatedPhi z)
    have hp1 : ‖p - c‖ = r := hmem_sph z hz
    have hp2 : ‖p + c‖ = r := by
      have hneg := hmem_sph (-z) (by simpa using hz)
      rw [cap5TruncatedPhi_neg, map_neg] at hneg
      have hrew : -p - c = -(p + c) := by abel
      rw [hrew, norm_neg] at hneg
      exact hneg
    have hsq : ‖p - c‖ ^ 2 = ‖p + c‖ ^ 2 := by rw [hp1, hp2]
    rw [norm_sub_sq_real, norm_add_sq_real] at hsq
    linarith
  set A : ℝ :=
    1 + (cap5_alpha_bar_norm_1.lo : ℝ) / 183 +
        (cap5_alpha_bar_norm_2.lo : ℝ) / 365 +
        (cap5_alpha_bar_norm_3.lo : ℝ) / 547 +
        (cap5_alpha_bar_norm_4.lo : ℝ) / 729
  set B : ℝ :=
    1 - (cap5_alpha_bar_norm_1.lo : ℝ) / 183 +
        (cap5_alpha_bar_norm_2.lo : ℝ) / 365 -
        (cap5_alpha_bar_norm_3.lo : ℝ) / 547 +
        (cap5_alpha_bar_norm_4.lo : ℝ) / 729
  have hA_gt : (1 : ℝ) < A := by
    dsimp only [A, cap5_alpha_bar_norm_1, cap5_alpha_bar_norm_2,
      cap5_alpha_bar_norm_3, cap5_alpha_bar_norm_4]
    norm_num
  have hB_pos : (0 : ℝ) < B := by
    dsimp only [B, cap5_alpha_bar_norm_1, cap5_alpha_bar_norm_2,
      cap5_alpha_bar_norm_3, cap5_alpha_bar_norm_4]
    norm_num
  have hB_lt : B < (1 : ℝ) := by
    dsimp only [B, cap5_alpha_bar_norm_1, cap5_alpha_bar_norm_2,
      cap5_alpha_bar_norm_3, cap5_alpha_bar_norm_4]
    norm_num
  have hΦ1 : cap5TruncatedPhi 1 = (A : ℂ) := by
    rw [cap5TruncatedPhi_expand 1]
    simp only [A, one_pow, mul_one, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat]
  have hΦI : cap5TruncatedPhi Complex.I = (B : ℂ) * Complex.I := by
    rw [cap5TruncatedPhi_expand Complex.I]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    have hI183 : Complex.I ^ 183 = -Complex.I := by
      calc Complex.I ^ 183 = (Complex.I ^ 4) ^ 45 * (Complex.I ^ 2 * Complex.I) := by ring
        _ = 1 ^ 45 * (-1 * Complex.I) := by rw [hI4, Complex.I_sq]
        _ = -Complex.I := by ring
    have hI365 : Complex.I ^ 365 = Complex.I := by
      calc Complex.I ^ 365 = (Complex.I ^ 4) ^ 91 * Complex.I := by ring
        _ = 1 ^ 91 * Complex.I := by rw [hI4]
        _ = Complex.I := by ring
    have hI547 : Complex.I ^ 547 = -Complex.I := by
      calc Complex.I ^ 547 = (Complex.I ^ 4) ^ 136 * (Complex.I ^ 2 * Complex.I) := by ring
        _ = 1 ^ 136 * (-1 * Complex.I) := by rw [hI4, Complex.I_sq]
        _ = -Complex.I := by ring
    have hI729 : Complex.I ^ 729 = Complex.I := by
      calc Complex.I ^ 729 = (Complex.I ^ 4) ^ 182 * Complex.I := by ring
        _ = 1 ^ 182 * Complex.I := by rw [hI4]
        _ = Complex.I := by ring
    rw [hI183, hI365, hI547, hI729]
    simp only [B, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hc0 : c 0 = 0 := by
    have h := horth 1 (by simp)
    rw [hΦ1, PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [complexToEuc2_apply_zero, complexToEuc2_apply_one,
      Complex.ofReal_re, Complex.ofReal_im, RCLike.inner_apply, conj_trivial,
      zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by linarith)
  have hc1 : c 1 = 0 := by
    have h := horth Complex.I (by simp)
    rw [hΦI, PiLp.inner_apply, Fin.sum_univ_two] at h
    simp only [complexToEuc2_apply_zero, complexToEuc2_apply_one,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im, mul_zero, sub_self, mul_one, zero_mul, add_zero,
      RCLike.inner_apply, conj_trivial, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by linarith)
  have hc_zero : c = 0 := by
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
  have hrA : r = A := by
    have h := hmem_sph 1 (by simp)
    rw [hc_zero, sub_zero, norm_complexToEuc2, hΦ1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h
    exact h.symm
  have hrB : r = B := by
    have h := hmem_sph Complex.I (by simp)
    rw [hc_zero, sub_zero, norm_complexToEuc2, hΦI, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hB_pos, Complex.norm_I, mul_one] at h
    exact h.symm
  linarith

/--
**Flagship Unconditional CAP-5 Geometry Certificate (`cap5TruncatedDomain_geometry_cert`)**:
Certifies with ZERO hypotheses and ZERO `sorry` all five geometric clauses of
`ChallengeSpecs.Target_StrictlyConvex2DCounterexample` for the machine-generated `D₁₈₂` domain
`cap5TruncatedDomain`:
1. `IsC2Domain cap5TruncatedDomain`,
2. `¬ CongruentToBall cap5TruncatedDomain`,
3. `cap5TruncatedDomain = (fun z => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.ball (0 : ℂ) 1`,
4. `frontier cap5TruncatedDomain = (fun z => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.sphere (0 : ℂ) 1`,
5. `IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100)`.
-/
theorem cap5TruncatedDomain_geometry_cert :
    IsC2Domain cap5TruncatedDomain ∧
    ¬ CongruentToBall cap5TruncatedDomain ∧
    cap5TruncatedDomain =
      (fun z : ℂ => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.ball (0 : ℂ) 1 ∧
    frontier cap5TruncatedDomain =
      (fun z : ℂ => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.sphere (0 : ℂ) 1 ∧
    IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100) :=
  ⟨cap5TruncatedDomain_isC2Domain,
   cap5TruncatedDomain_not_ball,
   rfl,
   cap5TruncatedDomain_frontier,
   cap5TruncatedPhi_strictly_convex⟩

end CAP5DomainGeometry

/-! ## 3. Exact 2D Conformal Laplacian Pullback (`laplacian_comp_conformal`) -/

section ConformalLaplacian

/--
**Exact 2D Conformal Laplacian Pullback (`laplacian_comp_conformal`)**:
If `Φ : ℂ → ℂ` is complex-analytic at `z : ℂ` and `u : Euc 2 → ℝ` is `C²` at `complexToEuc2 (Φ z)`,
then the pulled-back function `v(x) = u(complexToEuc2 (Φ (complexToEuc2.symm x)))` satisfies
`Δv(complexToEuc2 z) = ‖deriv Φ z‖ ^ 2 * Δu(complexToEuc2 (Φ z))`.
-/
theorem laplacian_comp_conformal
    {Φ : ℂ → ℂ} {u : Euc 2 → ℝ} {z : ℂ}
    (hΦ : AnalyticAt ℂ Φ z)
    (hu : ContDiffAt ℝ 2 u (complexToEuc2 (Φ z))) :
    laplacian (fun x : Euc 2 => u (complexToEuc2 (Φ (complexToEuc2.symm x)))) (complexToEuc2 z) =
      ‖deriv Φ z‖ ^ 2 * laplacian u (complexToEuc2 (Φ z)) := by
  set x₀ : Euc 2 := complexToEuc2 z
  set F : Euc 2 → Euc 2 := fun x => complexToEuc2 (Φ (complexToEuc2.symm x))
  set q₀ : Euc 2 := F x₀
  have hq₀ : q₀ = complexToEuc2 (Φ z) := by simp [q₀, F, x₀]
  have hu' : ContDiffAt ℝ 2 u q₀ := hq₀ ▸ hu
  set e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  -- Neighborhoods on which Φ and u are differentiable.
  have hΦ_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ Φ w :=
    hΦ.eventually_analyticAt.mono fun _ hw => hw.differentiableAt
  have hF_ev_diff : ∀ᶠ y in 𝓝 x₀,
      HasFDerivAt F (conformalMapDeriv (deriv Φ (complexToEuc2.symm y))) y := by
    have hcont_symm : ContinuousAt complexToEuc2.symm x₀ := complexToEuc2.symm.continuous.continuousAt
    have hmem : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℂ Φ (complexToEuc2.symm y) := by
      have h1 := hcont_symm.tendsto.eventually hΦ_ev
      simpa [x₀] using h1
    filter_upwards [hmem] with y hy
    simpa [F, complexToEuc2.apply_symm_apply] using hasFDerivAt_conformalEuc2 hy.hasDerivAt
  have hF_cont : ContinuousAt F x₀ := by
    have h1 := (hF_ev_diff.self_of_nhds).continuousAt
    exact h1
  have hu_ev_diff : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ u q :=
    (hu'.eventually (by norm_num)).mono fun _ hq => hq.differentiableAt (by norm_num)
  have hu_ev_F : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ u (F y) :=
    hF_cont.tendsto.eventually hu_ev_diff
  -- First directional derivatives of u ∘ F near x₀.
  have hfirst : ∀ v : Euc 2,
      (fun y : Euc 2 => fderiv ℝ (fun x => u (F x)) y v) =ᶠ[𝓝 x₀]
      (fun y : Euc 2 => fderiv ℝ u (F y) (conformalMapDeriv (deriv Φ (complexToEuc2.symm y)) v)) := by
    intro v
    filter_upwards [hF_ev_diff, hu_ev_F] with y hyF hyu
    have hcomp := hyu.hasFDerivAt.comp y hyF
    change fderiv ℝ (u ∘ F) y v = _
    rw [hcomp.fderiv]
    rfl
  -- Differentiability of fderiv ℝ u at q₀ and of deriv Φ at z.
  have hdu_fd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) q₀) q₀ :=
    ((hu'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hduF_fd : HasFDerivAt (fun y : Euc 2 => fderiv ℝ u (F y))
      ((fderiv ℝ (fderiv ℝ u) q₀).comp (conformalMapDeriv (deriv Φ z))) x₀ := by
    have hFx₀ : HasFDerivAt F (conformalMapDeriv (deriv Φ z)) x₀ := by
      simpa [x₀] using hF_ev_diff.self_of_nhds
    exact hdu_fd.comp x₀ hFx₀
  have hΦ'_diff : DifferentiableAt ℂ (deriv Φ) z := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => fderiv ℂ Φ w 1) z :=
      (((hΦ.contDiffAt (n := 2)).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).clm_apply (differentiableAt_const (1 : ℂ))
    have heq : deriv Φ = fun w : ℂ => fderiv ℂ Φ w 1 := by
      ext w
      exact (fderiv_deriv (𝕜 := ℂ) (f := Φ) (x := w)).symm
    rwa [heq]
  set a : ℂ := deriv Φ z
  set b : ℂ := deriv (deriv Φ) z
  -- Second derivative in direction e0.
  have hG0_fd : HasFDerivAt
      (fun y : Euc 2 => conformalMapDeriv (deriv Φ (complexToEuc2.symm y)) e0)
      (conformalMapDeriv b) x₀ := by
    have heq : (fun y : Euc 2 => conformalMapDeriv (deriv Φ (complexToEuc2.symm y)) e0) =
        fun y => complexToEuc2 (deriv Φ (complexToEuc2.symm y)) := by
      ext y
      simp [conformalMapDeriv_apply, e0, complexToEuc2_symm_single_zero]
    rw [heq]
    exact hasFDerivAt_conformalEuc2 hΦ'_diff.hasDerivAt
  have hsec0 :
      fderiv ℝ (fun y : Euc 2 => fderiv ℝ (fun x => u (F x)) y e0) x₀ e0 =
        fderiv ℝ (fderiv ℝ u) q₀ (complexToEuc2 a) (complexToEuc2 a) +
        fderiv ℝ u q₀ (complexToEuc2 b) := by
    rw [(hfirst e0).fderiv_eq]
    have hclm := hduF_fd.clm_apply hG0_fd
    rw [hclm.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, conformalMapDeriv_apply, e0,
      complexToEuc2_symm_single_zero, mul_one, x₀, q₀, a, b, complexToEuc2.symm_apply_apply]
    ring
  -- Second derivative in direction e1.
  have hG1_fd : HasFDerivAt
      (fun y : Euc 2 => conformalMapDeriv (deriv Φ (complexToEuc2.symm y)) e1)
      (conformalMapDeriv (b * Complex.I)) x₀ := by
    have heq : (fun y : Euc 2 => conformalMapDeriv (deriv Φ (complexToEuc2.symm y)) e1) =
        fun y => complexToEuc2 ((fun w => deriv Φ w * Complex.I) (complexToEuc2.symm y)) := by
      ext y
      simp [conformalMapDeriv_apply, e1, complexToEuc2_symm_single_one]
    rw [heq]
    exact hasFDerivAt_conformalEuc2 (hΦ'_diff.hasDerivAt.mul_const Complex.I)
  have hsec1 :
      fderiv ℝ (fun y : Euc 2 => fderiv ℝ (fun x => u (F x)) y e1) x₀ e1 =
        fderiv ℝ (fderiv ℝ u) q₀ (complexToEuc2 (a * Complex.I)) (complexToEuc2 (a * Complex.I)) -
        fderiv ℝ u q₀ (complexToEuc2 b) := by
    rw [(hfirst e1).fderiv_eq]
    have hclm := hduF_fd.clm_apply hG1_fd
    rw [hclm.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, conformalMapDeriv_apply, e1,
      complexToEuc2_symm_single_one, x₀, q₀, a, b, complexToEuc2.symm_apply_apply,
      mul_assoc, Complex.I_mul_I, mul_neg_one, map_neg]
    ring
  -- Express laplacian u q₀ in terms of H := fderiv ℝ (fderiv ℝ u) q₀.
  set H : Euc 2 →L[ℝ] Euc 2 →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) q₀
  have hlap_u : laplacian u q₀ = H e0 e0 + H e1 e1 := by
    unfold laplacian
    rw [Fin.sum_univ_two]
    have hpart : ∀ v : Euc 2,
        fderiv ℝ (fun y : Euc 2 => fderiv ℝ u y v) q₀ v = H v v := by
      intro v
      have h1 := hdu_fd.clm_apply (hasFDerivAt_const v q₀)
      rw [h1.fderiv]
      simp [H]
    rw [hpart e0, hpart e1]
  -- Expand H (complexToEuc2 a) (complexToEuc2 a) + H (complexToEuc2 (a * I)) (complexToEuc2 (a * I)).
  have hA0 : complexToEuc2 a = a.re • e0 + a.im • e1 := complexToEuc2_eq_lincomb a
  have hA1 : complexToEuc2 (a * Complex.I) = (-a.im) • e0 + a.re • e1 := by
    rw [complexToEuc2_eq_lincomb (a * Complex.I)]
    simp [Complex.mul_re, Complex.mul_im, e0, e1]
  have hH_sum :
      H (complexToEuc2 a) (complexToEuc2 a) +
        H (complexToEuc2 (a * Complex.I)) (complexToEuc2 (a * Complex.I)) =
      ‖a‖ ^ 2 * (H e0 e0 + H e1 e1) := by
    rw [hA0, hA1]
    simp only [map_add, _root_.map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hnorm : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
      ring
    rw [hnorm]
    ring
  -- Combine both directions of laplacian (u ∘ F) x₀.
  change laplacian (fun x : Euc 2 => u (F x)) x₀ = ‖a‖ ^ 2 * laplacian u q₀
  unfold laplacian
  rw [Fin.sum_univ_two]
  change fderiv ℝ (fun y : Euc 2 => fderiv ℝ (fun x => u (F x)) y e0) x₀ e0 +
      fderiv ℝ (fun y : Euc 2 => fderiv ℝ (fun x => u (F x)) y e1) x₀ e1 =
      ‖a‖ ^ 2 * laplacian u q₀
  rw [hsec0, hsec1, hlap_u, ← hH_sum]
  ring

end ConformalLaplacian

/-! ## 4. Unit-Disk Green's Second Identity (Fubini + 1D FTC), Conformal Pullback & `Target 3 → Target 1` -/

section GreenSecondIdAndTarget3To1

/-- Coordinate-swap linear isometry `(x₀, x₁) ↦ (x₁, x₀)` on `Euc 2`. -/
noncomputable def swapEuc2 : Euc 2 ≃ₗᵢ[ℝ] Euc 2 where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 1, x 0]
  invFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 1, x 0]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    congr 1
    change x 1 ^ 2 + x 0 ^ 2 = x 0 ^ 2 + x 1 ^ 2
    ring

private lemma swapEuc2_single_zero :
    swapEuc2 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [swapEuc2, EuclideanSpace.single_apply]

private lemma swapEuc2_single_one :
    swapEuc2 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [swapEuc2, EuclideanSpace.single_apply]

/-- Canonical measurable equivalence `ℝ × ℝ ≃ᵐ Euc 2` preserving Lebesgue measure. -/
noncomputable def prodToEuc2 : ℝ × ℝ ≃ᵐ Euc 2 :=
  (MeasurableEquiv.finTwoArrow.symm).trans
    (EuclideanSpace.measurableEquiv (Fin 2)).symm

private lemma prodToEuc2_apply (p : ℝ × ℝ) :
    prodToEuc2 p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

private lemma volume_preserving_prodToEuc2 :
    MeasurePreserving prodToEuc2 (volume.prod volume) volume := by
  have h1 : MeasurePreserving MeasurableEquiv.finTwoArrow.symm (volume.prod volume) volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin 2)).symm volume volume :=
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
  exact h2.comp h1

private lemma norm_prodToEuc2_sq (x y : ℝ) :
    ‖prodToEuc2 (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [prodToEuc2_apply, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  rfl

private lemma uniqueDiffOn_closedBall_euc2 :
    UniqueDiffOn ℝ (Metric.closedBall (0 : Euc 2) 1) := by
  refine uniqueDiffOn_convex (convex_closedBall (0 : Euc 2) 1) ?_
  refine ⟨0, interior_mono Metric.ball_subset_closedBall ?_⟩
  rw [Metric.isOpen_ball.interior_eq]
  simp

/-- Closed-ball first directional partial derivative `∂_{e_i} f` on `Metric.closedBall (0 : Euc 2) 1`. -/
private noncomputable def diskPartial1 (f : Euc 2 → ℝ) (i : Fin 2) (x : Euc 2) : ℝ :=
  fderivWithin ℝ f (Metric.closedBall (0 : Euc 2) 1) x (EuclideanSpace.single i (1 : ℝ))

/-- Closed-ball second directional partial derivative `∂_{e_i}^2 f` on `Metric.closedBall (0 : Euc 2) 1`. -/
private noncomputable def diskPartial2 (f : Euc 2 → ℝ) (i : Fin 2) (x : Euc 2) : ℝ :=
  fderivWithin ℝ (diskPartial1 f i) (Metric.closedBall (0 : Euc 2) 1) x
    (EuclideanSpace.single i (1 : ℝ))

private lemma diskPartial1_contDiffOn {f : Euc 2 → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.closedBall (0 : Euc 2) 1)) (i : Fin 2) :
    ContDiffOn ℝ 1 (diskPartial1 f i) (Metric.closedBall (0 : Euc 2) 1) :=
  (hf.fderivWithin uniqueDiffOn_closedBall_euc2 (by norm_num)).clm_apply contDiffOn_const

private lemma diskPartial2_continuousOn {f : Euc 2 → ℝ}
    (hf : ContDiffOn ℝ 2 f (Metric.closedBall (0 : Euc 2) 1)) (i : Fin 2) :
    ContinuousOn (diskPartial2 f i) (Metric.closedBall (0 : Euc 2) 1) :=
  (((diskPartial1_contDiffOn hf i).fderivWithin uniqueDiffOn_closedBall_euc2
    (m := 0) (by norm_num)).clm_apply contDiffOn_const).continuousOn

private lemma diskPartial1_eq_on_ball {f : Euc 2 → ℝ} (i : Fin 2)
    {x : Euc 2} (hx : x ∈ Metric.ball (0 : Euc 2) 1) :
    diskPartial1 f i x = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
  unfold diskPartial1
  have hmem : Metric.closedBall (0 : Euc 2) 1 ∈ 𝓝 x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
  rw [fderivWithin_of_mem_nhds hmem]

private lemma diskPartial2_eq_on_ball {f : Euc 2 → ℝ} (i : Fin 2)
    {x : Euc 2} (hx : x ∈ Metric.ball (0 : Euc 2) 1) :
    diskPartial2 f i x =
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) := by
  unfold diskPartial2
  have hmem : Metric.closedBall (0 : Euc 2) 1 ∈ 𝓝 x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
  rw [fderivWithin_of_mem_nhds hmem]
  have hev : diskPartial1 f i =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact diskPartial1_eq_on_ball i hy
  rw [hev.fderiv_eq]

private lemma laplacian_eq_sum_diskPartial2 {f : Euc 2 → ℝ}
    {x : Euc 2} (hx : x ∈ Metric.ball (0 : Euc 2) 1) :
    laplacian f x = diskPartial2 f 0 x + diskPartial2 f 1 x := by
  unfold laplacian
  rw [Fin.sum_univ_two, diskPartial2_eq_on_ball 0 hx, diskPartial2_eq_on_ball 1 hx]

/-- Horizontal-chord Green's second identity (`i = 0`) on the unit disk via Fubini + 1D FTC. -/
private lemma greenSecondId_unitDisk_coord0
    {V W : Euc 2 → ℝ}
    (hV : ContDiffOn ℝ 2 V (Metric.closedBall (0 : Euc 2) 1))
    (hV_bd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, V x = 0)
    (hV_grad : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, diskPartial1 V 0 x = 0)
    (hW : ContDiffOn ℝ 2 W (Metric.closedBall (0 : Euc 2) 1)) :
    ∫ x in Metric.ball (0 : Euc 2) 1,
      (V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x) = 0 := by
  set S : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  set g : Euc 2 → ℝ := fun x => V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x
  have hg_cont : ContinuousOn g S :=
    (hV.continuousOn.mul (diskPartial2_continuousOn hW 0)).sub
      (hW.continuousOn.mul (diskPartial2_continuousOn hV 0))
  have hg_int_ball : IntegrableOn g (Metric.ball (0 : Euc 2) 1) volume :=
    (hg_cont.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
      Metric.ball_subset_closedBall
  -- Pull integral back to ℝ × ℝ via prodToEuc2.
  set D : Set (ℝ × ℝ) := prodToEuc2 ⁻¹' Metric.ball (0 : Euc 2) 1
  have hD_meas : MeasurableSet D := Metric.isOpen_ball.measurableSet.preimage prodToEuc2.measurable
  have hpull_eq : ∫ x in Metric.ball (0 : Euc 2) 1, g x =
      ∫ p : ℝ × ℝ, D.indicator (g ∘ prodToEuc2) p ∂(volume.prod volume) := by
    have h1 := volume_preserving_prodToEuc2.setIntegral_preimage_emb
      prodToEuc2.measurableEmbedding g (Metric.ball (0 : Euc 2) 1)
    rw [← h1, MeasureTheory.integral_indicator hD_meas]
    rfl
  have hint_prod : Integrable (D.indicator (g ∘ prodToEuc2)) (volume.prod volume) := by
    rw [integrable_indicator_iff hD_meas]
    exact (volume_preserving_prodToEuc2.integrableOn_comp_preimage
      prodToEuc2.measurableEmbedding).mpr hg_int_ball
  rw [hpull_eq, MeasureTheory.integral_prod_symm _ hint_prod]
  -- Prove the inner x-integral vanishes for every y : ℝ.
  have hinner_zero : ∀ y : ℝ, ∫ x : ℝ, D.indicator (g ∘ prodToEuc2) (x, y) = 0 := by
    intro y
    by_cases hy : y ^ 2 < 1
    · -- Slice (-a, a) where a = √(1 - y²) > 0.
      set a : ℝ := Real.sqrt (1 - y ^ 2)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hy)
      have ha_sq : a ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hy.le)
      have hslice : ∀ x : ℝ, (x, y) ∈ D ↔ x ∈ Set.Ioo (-a) a := by
        intro x
        simp only [D, Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_Ioo]
        constructor
        · intro hlt
          have hsq : x ^ 2 + y ^ 2 < 1 := by
            rw [← norm_prodToEuc2_sq]
            nlinarith [norm_nonneg (prodToEuc2 (x, y))]
          have hxsq : x ^ 2 < a ^ 2 := by linarith
          have habs : |x| < a := by
            have := sq_lt_sq.mp hxsq
            rwa [abs_of_pos ha_pos] at this
          exact abs_lt.mp habs
        · intro hx_ioo
          have habs : |x| < a := abs_lt.mpr hx_ioo
          have hxsq : x ^ 2 < a ^ 2 := by
            have := sq_lt_sq.mpr (by rwa [abs_of_pos ha_pos] : |x| < |a|)
            exact this
          have hsq : ‖prodToEuc2 (x, y)‖ ^ 2 < 1 := by
            rw [norm_prodToEuc2_sq]
            linarith
          nlinarith [norm_nonneg (prodToEuc2 (x, y))]
      have hind_eq : (fun x : ℝ => D.indicator (g ∘ prodToEuc2) (x, y)) =
          (Set.Ioo (-a) a).indicator (fun x : ℝ => g (prodToEuc2 (x, y))) := by
        ext x
        by_cases hx : (x, y) ∈ D
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hslice x).mp hx)]
          rfl
        · rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem (mt (hslice x).mpr hx)]
      rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
      -- Apply 1D FTC on [-a, a].
      let γ : ℝ → Euc 2 := fun t => prodToEuc2 (t, y)
      have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
        intro t
        have hlin : γ = fun s => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext s i
          fin_cases i <;> simp [γ, prodToEuc2_apply, EuclideanSpace.single_apply]
        rw [hlin]
        simpa using ((hasDerivAt_id t).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
          (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      have hγ_cont : Continuous γ :=
        continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
      have hγ_cl : ∀ t ∈ Set.Icc (-a) a, γ t ∈ S := by
        intro t ht
        rw [Metric.mem_closedBall, dist_zero_right]
        have habs : |t| ≤ a := abs_le.mpr ht
        have hsq : ‖γ t‖ ^ 2 ≤ 1 := by
          rw [norm_prodToEuc2_sq]
          have : t ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp habs]
          linarith
        nlinarith [norm_nonneg (γ t)]
      have hγ_ball : ∀ t ∈ Set.Ioo (-a) a, γ t ∈ Metric.ball (0 : Euc 2) 1 :=
        fun t ht => (hslice t).mpr ht
      have hγ_sph_pos : γ a ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖γ a‖ ^ 2 = 1 := by rw [norm_prodToEuc2_sq]; linarith
        nlinarith [norm_nonneg (γ a)]
      have hγ_sph_neg : γ (-a) ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖γ (-a)‖ ^ 2 = 1 := by
          rw [norm_prodToEuc2_sq]
          nlinarith
        nlinarith [norm_nonneg (γ (-a))]
      let H : ℝ → ℝ := fun t => V (γ t) * diskPartial1 W 0 (γ t) - W (γ t) * diskPartial1 V 0 (γ t)
      have hH_cont : ContinuousOn H (Set.Icc (-a) a) := by
        have hVc : ContinuousOn (V ∘ γ) (Set.Icc (-a) a) :=
          hV.continuousOn.comp hγ_cont.continuousOn hγ_cl
        have hWc : ContinuousOn (W ∘ γ) (Set.Icc (-a) a) :=
          hW.continuousOn.comp hγ_cont.continuousOn hγ_cl
        have hdVc : ContinuousOn (diskPartial1 V 0 ∘ γ) (Set.Icc (-a) a) :=
          (diskPartial1_contDiffOn hV 0).continuousOn.comp hγ_cont.continuousOn hγ_cl
        have hdWc : ContinuousOn (diskPartial1 W 0 ∘ γ) (Set.Icc (-a) a) :=
          (diskPartial1_contDiffOn hW 0).continuousOn.comp hγ_cont.continuousOn hγ_cl
        exact (hVc.mul hdWc).sub (hWc.mul hdVc)
      have hH_deriv : ∀ t ∈ Set.Ioo (-a) a, HasDerivAt H (g (γ t)) t := by
        intro t ht
        have hmem_ball : γ t ∈ Metric.ball (0 : Euc 2) 1 := hγ_ball t ht
        have hnhds : S ∈ 𝓝 (γ t) :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ball) Metric.ball_subset_closedBall
        have hV_fd : HasFDerivAt V (fderivWithin ℝ V S (γ t)) (γ t) := by
          have h1 := ((hV.contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt
          rwa [fderivWithin_of_mem_nhds hnhds]
        have hW_fd : HasFDerivAt W (fderivWithin ℝ W S (γ t)) (γ t) := by
          have h1 := ((hW.contDiffAt hnhds).differentiableAt (by norm_num)).hasFDerivAt
          rwa [fderivWithin_of_mem_nhds hnhds]
        have hdV_fd : HasFDerivAt (diskPartial1 V 0) (fderivWithin ℝ (diskPartial1 V 0) S (γ t)) (γ t) := by
          have h1 := (((diskPartial1_contDiffOn hV 0).contDiffAt hnhds).differentiableAt
            (by norm_num)).hasFDerivAt
          rwa [fderivWithin_of_mem_nhds hnhds]
        have hdW_fd : HasFDerivAt (diskPartial1 W 0) (fderivWithin ℝ (diskPartial1 W 0) S (γ t)) (γ t) := by
          have h1 := (((diskPartial1_contDiffOn hW 0).contDiffAt hnhds).differentiableAt
            (by norm_num)).hasFDerivAt
          rwa [fderivWithin_of_mem_nhds hnhds]
        have h1 : HasDerivAt (fun s => V (γ s)) (diskPartial1 V 0 (γ t)) t :=
          hV_fd.comp_hasDerivAt t (hγ_deriv t)
        have h2 : HasDerivAt (fun s => W (γ s)) (diskPartial1 W 0 (γ t)) t :=
          hW_fd.comp_hasDerivAt t (hγ_deriv t)
        have h3 : HasDerivAt (fun s => diskPartial1 V 0 (γ s)) (diskPartial2 V 0 (γ t)) t :=
          hdV_fd.comp_hasDerivAt t (hγ_deriv t)
        have h4 : HasDerivAt (fun s => diskPartial1 W 0 (γ s)) (diskPartial2 W 0 (γ t)) t :=
          hdW_fd.comp_hasDerivAt t (hγ_deriv t)
        have hcomb := (h1.mul h4).sub (h2.mul h3)
        convert hcomb using 1
        dsimp only [g]
        ring
      have hint_slice : IntervalIntegrable (fun t => g (γ t)) volume (-a) a :=
        (hg_cont.comp hγ_cont.continuousOn hγ_cl).intervalIntegrable_of_Icc (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (by linarith : -a ≤ a) hH_cont hH_deriv hint_slice
      rw [hftc]
      dsimp only [H]
      rw [hV_bd (γ a) hγ_sph_pos, hV_grad (γ a) hγ_sph_pos,
        hV_bd (γ (-a)) hγ_sph_neg, hV_grad (γ (-a)) hγ_sph_neg]
      ring
    · -- Slice is empty when y² ≥ 1.
      have hzero : (fun x : ℝ => D.indicator (g ∘ prodToEuc2) (x, y)) = fun _ => 0 := by
        ext x
        have hnot : (x, y) ∉ D := by
          intro hmem
          simp only [D, Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hmem
          have hsq : x ^ 2 + y ^ 2 < 1 := by
            rw [← norm_prodToEuc2_sq]
            nlinarith [norm_nonneg (prodToEuc2 (x, y))]
          nlinarith [sq_nonneg x]
        exact Set.indicator_of_not_mem hnot _
      rw [hzero, integral_zero]
  simp [hinner_zero]

/-- Vertical-chord Green's second identity (`i = 1`) via coordinate-swap symmetry `swapEuc2`. -/
private lemma greenSecondId_unitDisk_coord1
    {V W : Euc 2 → ℝ}
    (hV : ContDiffOn ℝ 2 V (Metric.closedBall (0 : Euc 2) 1))
    (hV_bd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, V x = 0)
    (hV_grad : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, diskPartial1 V 1 x = 0)
    (hW : ContDiffOn ℝ 2 W (Metric.closedBall (0 : Euc 2) 1)) :
    ∫ x in Metric.ball (0 : Euc 2) 1,
      (V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x) = 0 := by
  set S : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  have hswap_maps_cl : MapsTo swapEuc2 S S := by
    intro x hx
    simpa [S, Metric.mem_closedBall, dist_zero_right, swapEuc2.norm_map] using hx
  have hswap_maps_sph : ∀ x ∈ Metric.sphere (0 : Euc 2) 1,
      swapEuc2 x ∈ Metric.sphere (0 : Euc 2) 1 := by
    intro x hx
    simpa [Metric.mem_sphere, dist_zero_right, swapEuc2.norm_map] using hx
  have hswap_pre_ball : swapEuc2 ⁻¹' Metric.ball (0 : Euc 2) 1 = Metric.ball (0 : Euc 2) 1 := by
    ext x
    simp [Metric.mem_ball, dist_zero_right, swapEuc2.norm_map]
  have hV' : ContDiffOn ℝ 2 (V ∘ swapEuc2) S :=
    hV.comp swapEuc2.toContinuousLinearMap.contDiff.contDiffOn hswap_maps_cl
  have hW' : ContDiffOn ℝ 2 (W ∘ swapEuc2) S :=
    hW.comp swapEuc2.toContinuousLinearMap.contDiff.contDiffOn hswap_maps_cl
  have hd1_swap : ∀ {f : Euc 2 → ℝ}, ContDiffOn ℝ 2 f S → ∀ x ∈ S,
      diskPartial1 (f ∘ swapEuc2) 0 x = diskPartial1 f 1 (swapEuc2 x) := by
    intro f hf x hx
    unfold diskPartial1
    have hf_diff : DifferentiableWithinAt ℝ f S (swapEuc2 x) :=
      (hf (swapEuc2 x) (hswap_maps_cl hx)).differentiableWithinAt (by norm_num)
    have hcomp := (hf_diff.hasFDerivWithinAt).comp x
      swapEuc2.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt hswap_maps_cl
    rw [hcomp.fderivWithin (uniqueDiffOn_closedBall_euc2 x hx)]
    simp [swapEuc2_single_zero, S]
  have hd2_swap : ∀ {f : Euc 2 → ℝ}, ContDiffOn ℝ 2 f S → ∀ x ∈ S,
      diskPartial2 (f ∘ swapEuc2) 0 x = diskPartial2 f 1 (swapEuc2 x) := by
    intro f hf x hx
    unfold diskPartial2
    have hcongr : EqOn (diskPartial1 (f ∘ swapEuc2) 0) (diskPartial1 f 1 ∘ swapEuc2) S :=
      fun y hy => hd1_swap hf y hy
    rw [fderivWithin_congr hcongr (hcongr hx)]
    have hf1_diff : DifferentiableWithinAt ℝ (diskPartial1 f 1) S (swapEuc2 x) :=
      ((diskPartial1_contDiffOn hf 1) (swapEuc2 x) (hswap_maps_cl hx)).differentiableWithinAt
        (by norm_num)
    have hcomp := (hf1_diff.hasFDerivWithinAt).comp x
      swapEuc2.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt hswap_maps_cl
    rw [hcomp.fderivWithin (uniqueDiffOn_closedBall_euc2 x hx)]
    simp [swapEuc2_single_zero, S]
  have hpull :
      ∫ x in Metric.ball (0 : Euc 2) 1,
        (V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x) =
      ∫ x in Metric.ball (0 : Euc 2) 1,
        ((V ∘ swapEuc2) x * diskPartial2 (W ∘ swapEuc2) 0 x -
          (W ∘ swapEuc2) x * diskPartial2 (V ∘ swapEuc2) 0 x) := by
    have hmp := swapEuc2.measurePreserving.setIntegral_preimage_emb
      swapEuc2.toHomeomorph.measurableEmbedding
      (fun x => V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x)
      (Metric.ball (0 : Euc 2) 1)
    rw [hswap_pre_ball] at hmp
    rw [← hmp]
    refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet ?_
    intro x hx
    have hxS : x ∈ S := Metric.ball_subset_closedBall hx
    simp only [Function.comp_apply, hd2_swap hW x hxS, hd2_swap hV x hxS]
  rw [hpull]
  exact greenSecondId_unitDisk_coord0 hV'
    (fun x hx => hV_bd (swapEuc2 x) (hswap_maps_sph x hx))
    (fun x hx => by
      rw [hd1_swap hV x (Metric.sphere_subset_closedBall hx)]
      exact hV_grad (swapEuc2 x) (hswap_maps_sph x hx))
    hW'

/--
**2D Green's Second Identity on the Unit Disk (`greenSecondId_unitDisk`)**:
For any `U, W ∈ C²(closedBall 0 1)` such that `U = 1` and `fderivWithin ℝ U (closedBall 0 1) = 0`
on `Metric.sphere (0 : Euc 2) 1`:
`∫ x in Metric.ball (0 : Euc 2) 1, (U x * laplacian W x - W x * laplacian U x) = ∫ x in Metric.ball (0 : Euc 2) 1, laplacian W x`.
Proved via Fubini's theorem (`MeasureTheory.integral_prod_symm`) and 1D FTC on horizontal and
vertical chords with zero polar coordinate singularity.
-/
theorem greenSecondId_unitDisk
    {U W : Euc 2 → ℝ}
    (hU : ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1))
    (hU_bd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, U x = 1)
    (hU_grad : ∀ x ∈ Metric.sphere (0 : Euc 2) 1,
      fderivWithin ℝ U (Metric.closedBall (0 : Euc 2) 1) x = 0)
    (hW : ContDiffOn ℝ 2 W (Metric.closedBall (0 : Euc 2) 1)) :
    ∫ x in Metric.ball (0 : Euc 2) 1, (U x * laplacian W x - W x * laplacian U x) =
      ∫ x in Metric.ball (0 : Euc 2) 1, laplacian W x := by
  set S : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  let V : Euc 2 → ℝ := fun x => U x - 1
  have hV : ContDiffOn ℝ 2 V S := hU.sub contDiffOn_const
  have hV_bd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, V x = 0 := fun x hx => by
    simp [V, hU_bd x hx]
  have hV_grad : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, fderivWithin ℝ V S x = 0 := by
    intro x hx
    have hxS : x ∈ S := Metric.sphere_subset_closedBall hx
    have hU_fd : HasFDerivWithinAt U (0 : Euc 2 →L[ℝ] ℝ) S x := by
      have h1 := ((hU x hxS).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
      rwa [hU_grad x hx] at h1
    have hV_fd : HasFDerivWithinAt V (0 : Euc 2 →L[ℝ] ℝ) S x := by
      simpa using hU_fd.sub (hasFDerivWithinAt_const (1 : ℝ) x S)
    exact hV_fd.fderivWithin (uniqueDiffOn_closedBall_euc2 x hxS)
  have hV_lap : ∀ x ∈ Metric.ball (0 : Euc 2) 1, laplacian V x = laplacian U x := by
    intro x hx
    have hnhds : S ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    have hU_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ U y :=
      ((hU.contDiffAt hnhds).eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
    unfold laplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fun y : Euc 2 => fderiv ℝ V y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
        (fun y : Euc 2 => fderiv ℝ U y (EuclideanSpace.single i (1 : ℝ))) := by
      filter_upwards [hU_ev] with y hy
      have hsub := hy.hasFDerivAt.sub_const (1 : ℝ)
      rw [hsub.fderiv]
    rw [h1.fderiv_eq]
  have hint0 : IntegrableOn (fun x => V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x)
      (Metric.ball (0 : Euc 2) 1) volume :=
    (((hV.continuousOn.mul (diskPartial2_continuousOn hW 0)).sub
      (hW.continuousOn.mul (diskPartial2_continuousOn hV 0))).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have hint1 : IntegrableOn (fun x => V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x)
      (Metric.ball (0 : Euc 2) 1) volume :=
    (((hV.continuousOn.mul (diskPartial2_continuousOn hW 1)).sub
      (hW.continuousOn.mul (diskPartial2_continuousOn hV 1))).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have hintW : IntegrableOn (fun x => diskPartial2 W 0 x + diskPartial2 W 1 x)
      (Metric.ball (0 : Euc 2) 1) volume :=
    (((diskPartial2_continuousOn hW 0).add
      (diskPartial2_continuousOn hW 1)).integrableOn_compact
      (isCompact_closedBall (0 : Euc 2) 1)).mono_set Metric.ball_subset_closedBall
  have hcongr_lhs :
      ∫ x in Metric.ball (0 : Euc 2) 1, (U x * laplacian W x - W x * laplacian U x) =
      ∫ x in Metric.ball (0 : Euc 2) 1,
        (((V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x) +
          (V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x)) +
         (diskPartial2 W 0 x + diskPartial2 W 1 x)) := by
    refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet ?_
    intro x hx
    dsimp only
    rw [← hV_lap x hx, laplacian_eq_sum_diskPartial2 hx, laplacian_eq_sum_diskPartial2 hx]
    dsimp only [V]
    ring
  have hcongr_rhs :
      ∫ x in Metric.ball (0 : Euc 2) 1, laplacian W x =
      ∫ x in Metric.ball (0 : Euc 2) 1, (diskPartial2 W 0 x + diskPartial2 W 1 x) :=
    MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet
      (fun _ hx => laplacian_eq_sum_diskPartial2 hx)
  have hadd1 :
      ∫ x in Metric.ball (0 : Euc 2) 1,
        (((V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x) +
          (V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x)) +
         (diskPartial2 W 0 x + diskPartial2 W 1 x)) =
      (∫ x in Metric.ball (0 : Euc 2) 1,
        ((V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x) +
         (V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x))) +
      ∫ x in Metric.ball (0 : Euc 2) 1, (diskPartial2 W 0 x + diskPartial2 W 1 x) :=
    MeasureTheory.integral_add (hint0.add hint1) hintW
  have hadd2 :
      ∫ x in Metric.ball (0 : Euc 2) 1,
        ((V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x) +
         (V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x)) =
      (∫ x in Metric.ball (0 : Euc 2) 1, (V x * diskPartial2 W 0 x - W x * diskPartial2 V 0 x)) +
      ∫ x in Metric.ball (0 : Euc 2) 1, (V x * diskPartial2 W 1 x - W x * diskPartial2 V 1 x) :=
    MeasureTheory.integral_add hint0 hint1
  rw [hcongr_lhs, hcongr_rhs, hadd1, hadd2,
    greenSecondId_unitDisk_coord0 hV hV_bd (fun x hx => by
      change fderivWithin ℝ V S x (EuclideanSpace.single 0 1) = 0
      rw [hV_grad x hx]; rfl) hW,
    greenSecondId_unitDisk_coord1 hV hV_bd (fun x hx => by
      change fderivWithin ℝ V S x (EuclideanSpace.single 1 1) = 0
      rw [hV_grad x hx]; rfl) hW,
    add_zero, zero_add]

/-- Corollary of `greenSecondId_unitDisk` when the boundary gradient vanishes via unrestricted
    `HasFDerivAt U (0 : Euc 2 →L[ℝ] ℝ) x`. -/
theorem greenSecondId_unitDisk_of_hasFDerivAt
    {U W : Euc 2 → ℝ}
    (hU : ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1))
    (hU_bd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, U x = 1)
    (hU_grad : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, HasFDerivAt U (0 : Euc 2 →L[ℝ] ℝ) x)
    (hW : ContDiffOn ℝ 2 W (Metric.closedBall (0 : Euc 2) 1)) :
    ∫ x in Metric.ball (0 : Euc 2) 1, (U x * laplacian W x - W x * laplacian U x) =
      ∫ x in Metric.ball (0 : Euc 2) 1, laplacian W x :=
  greenSecondId_unitDisk hU hU_bd
    (fun x hx => (hU_grad x hx).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_closedBall_euc2 x (Metric.sphere_subset_closedBall hx)))
    hW

/--
**Conformal Pullback of Green's Second Identity (`greenSecondId_of_conformal`)**:
For any planar domain `Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1` with
`IsOpen Ω`, `frontier Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1`,
`AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1)`, and `Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1)`,
any `u ∈ C²(closure Ω)` satisfying `u = 1` and `HasFDerivWithinAt u (0 : Euc 2 →L[ℝ] ℝ) (closure Ω) x`
on `frontier Ω`, and any `w ∈ C²(ℝ²)`:
`∫ y in Ω, (u y * laplacian w y - w y * laplacian u y) = ∫ y in Ω, laplacian w y`.
-/
theorem greenSecondId_of_conformal
    {Φ : ℂ → ℂ} {Ω : Set (Euc 2)}
    (hΩ_open : IsOpen Ω)
    (hΦ_an : AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1))
    (hΦ_inj : Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1))
    (hΩ_eq : Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1)
    (hfr_eq : frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1)
    {u w : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_bd : ∀ y ∈ frontier Ω, u y = 1)
    (hu_grad : ∀ y ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc 2 →L[ℝ] ℝ) (closure Ω) y)
    (hw : ContDiff ℝ 2 w) :
    ∫ y in Ω, (u y * laplacian w y - w y * laplacian u y) = ∫ y in Ω, laplacian w y := by
  let F : Euc 2 → Euc 2 := fun x => complexToEuc2 (Φ (complexToEuc2.symm x))
  have hF_img_ball : F '' Metric.ball (0 : Euc 2) 1 = Ω := by
    rw [hΩ_eq]
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, F]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨complexToEuc2.symm x, ?_, rfl⟩
      simpa using hx
    · rintro ⟨z, hz, rfl⟩
      refine ⟨complexToEuc2 z, ?_, ?_⟩
      · simpa [norm_complexToEuc2] using hz
      · simp
  have hF_img_sph : F '' Metric.sphere (0 : Euc 2) 1 = frontier Ω := by
    rw [hfr_eq]
    ext y
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, F]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨complexToEuc2.symm x, ?_, rfl⟩
      simpa using hx
    · rintro ⟨z, hz, rfl⟩
      refine ⟨complexToEuc2 z, ?_, ?_⟩
      · simpa [norm_complexToEuc2] using hz
      · simp
  have hF_c2 : ContDiffOn ℝ 2 F (Metric.closedBall (0 : Euc 2) 1) := by
    intro x hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h1 : ContDiffAt ℝ 2 Φ (complexToEuc2.symm x) :=
      ((hΦ_an _ hzx).contDiffAt (n := 2)).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ 2 F x :=
      complexToEuc2.toContinuousLinearMap.contDiff.contDiffAt.comp x
        (h1.comp x complexToEuc2.symm.toContinuousLinearMap.contDiff.contDiffAt)
    exact h2.contDiffWithinAt
  have hF_maps_cl : MapsTo F (Metric.closedBall (0 : Euc 2) 1) (closure Ω) := by
    intro x hx
    rw [← hF_img_ball, mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ => F (((1 - 1 / ((n : ℝ) + 2)) : ℝ) • x), ?_, ?_⟩
    · intro n
      refine ⟨((1 - 1 / ((n : ℝ) + 2)) : ℝ) • x, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
      have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn_pos]; linarith
      have hcoeff_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by linarith
      have hxn : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      rw [abs_of_pos hcoeff_pos]
      calc (1 - 1 / ((n : ℝ) + 2)) * ‖x‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 :=
            mul_le_mul_of_nonneg_left hxn hcoeff_pos.le
        _ < 1 := by linarith
    · have htend_coeff : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          refine h1.congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        simpa using tendsto_const_nhds.sub hinv
      have htend_x : Tendsto (fun n : ℕ => ((1 - 1 / ((n : ℝ) + 2)) : ℝ) • x) atTop (𝓝 x) := by
        simpa using htend_coeff.smul_const x
      have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hF_cont_at : ContinuousAt F x :=
        complexToEuc2.continuous.continuousAt.comp
          ((hΦ_an _ hzx).continuousAt.comp complexToEuc2.symm.continuous.continuousAt)
      exact hF_cont_at.tendsto.comp htend_x
  have hF_fd : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
      HasFDerivWithinAt F (conformalMapDeriv (deriv Φ (complexToEuc2.symm x)))
        (Metric.ball (0 : Euc 2) 1) x := by
    intro x hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      have hxcl : x ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hx
      simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
    have h1 := hasFDerivAt_conformalEuc2 (hΦ_an _ hzx).differentiableAt.hasDerivAt
    simpa [F, complexToEuc2.apply_symm_apply] using h1.hasFDerivWithinAt
  have hF_inj : Set.InjOn F (Metric.ball (0 : Euc 2) 1) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hz₁ : complexToEuc2.symm x₁ ∈ Metric.closedBall (0 : ℂ) 1 := by
      have h1 := Metric.ball_subset_closedBall hx₁
      simpa [Metric.mem_closedBall, dist_zero_right] using h1
    have hz₂ : complexToEuc2.symm x₂ ∈ Metric.closedBall (0 : ℂ) 1 := by
      have h2 := Metric.ball_subset_closedBall hx₂
      simpa [Metric.mem_closedBall, dist_zero_right] using h2
    have hΦeq : Φ (complexToEuc2.symm x₁) = Φ (complexToEuc2.symm x₂) :=
      complexToEuc2.injective hEq
    exact complexToEuc2.symm.injective (hΦ_inj hz₁ hz₂ hΦeq)
  -- Define pulled-back functions U = u ∘ F and W = w ∘ F on the unit disk.
  let U : Euc 2 → ℝ := fun x => u (F x)
  let W : Euc 2 → ℝ := fun x => w (F x)
  have hU_c2 : ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1) :=
    hu.comp hF_c2 hF_maps_cl
  have hW_c2 : ContDiffOn ℝ 2 W (Metric.closedBall (0 : Euc 2) 1) :=
    hw.contDiffOn.comp hF_c2 (mapsTo_univ _ _)
  have hU_bd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, U x = 1 := by
    intro x hx
    exact hu_bd (F x) (hF_img_sph ▸ ⟨x, hx, rfl⟩)
  have hU_grad : ∀ x ∈ Metric.sphere (0 : Euc 2) 1,
      fderivWithin ℝ U (Metric.closedBall (0 : Euc 2) 1) x = 0 := by
    intro x hx
    have hxcl : x ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.sphere_subset_closedBall hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
    have hFx_fr : F x ∈ frontier Ω := hF_img_sph ▸ ⟨x, hx, rfl⟩
    have hF_fd_cl : HasFDerivWithinAt F (conformalMapDeriv (deriv Φ (complexToEuc2.symm x)))
        (Metric.closedBall (0 : Euc 2) 1) x := by
      have h1 := hasFDerivAt_conformalEuc2 (hΦ_an _ hzx).differentiableAt.hasDerivAt
      simpa [F, complexToEuc2.apply_symm_apply] using h1.hasFDerivWithinAt
    have hcomp := (hu_grad (F x) hFx_fr).comp x hF_fd_cl hF_maps_cl
    simpa [U] using hcomp.fderivWithin (uniqueDiffOn_closedBall_euc2 x hxcl)
  -- Apply change of variables on both sides + laplacian_comp_conformal + greenSecondId_unitDisk.
  have hlhs_pull :
      ∫ y in Ω, (u y * laplacian w y - w y * laplacian u y) =
      ∫ x in Metric.ball (0 : Euc 2) 1, (U x * laplacian W x - W x * laplacian U x) := by
    rw [← hF_img_ball,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        Metric.isOpen_ball.measurableSet hF_fd hF_inj]
    refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet ?_
    intro x hx
    have hxcl : x ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
    have hFx_Ω : F x ∈ Ω := hF_img_ball ▸ ⟨x, hx, rfl⟩
    have hu_at : ContDiffAt ℝ 2 u (complexToEuc2 (Φ (complexToEuc2.symm x))) :=
      (hu.mono subset_closure).contDiffAt (hΩ_open.mem_nhds hFx_Ω)
    have hw_at : ContDiffAt ℝ 2 w (complexToEuc2 (Φ (complexToEuc2.symm x))) :=
      hw.contDiffAt
    have hlapU : laplacian U x = ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * laplacian u (F x) := by
      have h1 := laplacian_comp_conformal (hΦ_an _ hzx) hu_at
      simpa [U, F, complexToEuc2.apply_symm_apply] using h1
    have hlapW : laplacian W x = ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * laplacian w (F x) := by
      have h1 := laplacian_comp_conformal (hΦ_an _ hzx) hw_at
      simpa [W, F, complexToEuc2.apply_symm_apply] using h1
    dsimp only
    rw [det_conformalMapDeriv, abs_of_nonneg (sq_nonneg _), smul_eq_mul, hlapU, hlapW]
    dsimp only [U, W]
    ring
  have hrhs_pull :
      ∫ y in Ω, laplacian w y = ∫ x in Metric.ball (0 : Euc 2) 1, laplacian W x := by
    rw [← hF_img_ball,
      MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        Metric.isOpen_ball.measurableSet hF_fd hF_inj]
    refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet ?_
    intro x hx
    have hxcl : x ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
    have hlapW : laplacian W x = ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * laplacian w (F x) := by
      have h1 := laplacian_comp_conformal (hΦ_an _ hzx) hw.contDiffAt
      simpa [W, F, complexToEuc2.apply_symm_apply] using h1
    dsimp only
    rw [det_conformalMapDeriv, abs_of_nonneg (sq_nonneg _), smul_eq_mul, hlapW]
  rw [hlhs_pull, hrhs_pull]
  exact greenSecondId_unitDisk hU_c2 hU_bd hU_grad hW_c2

/--
**Green's Second Identity on Any Strictly Convex Conformal Domain
(`greenSecondId_of_strictlyConvexConformal`)**:
Applies `greenSecondId_of_conformal` directly to any domain `Ω` coupled to a strictly convex
conformal map `(Φ, κ_min)` satisfying `IsStrictlyConvexConformalBoundary Φ κ_min`.
-/
theorem greenSecondId_of_strictlyConvexConformal
    {Φ : ℂ → ℂ} {κ_min : ℝ} {Ω : Set (Euc 2)}
    (hΩ_open : IsOpen Ω)
    (hΦ_sc : IsStrictlyConvexConformalBoundary Φ κ_min)
    (hΩ_eq : Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1)
    (hfr_eq : frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1)
    {u w : Euc 2 → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_bd : ∀ y ∈ frontier Ω, u y = 1)
    (hu_grad : ∀ y ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc 2 →L[ℝ] ℝ) (closure Ω) y)
    (hw : ContDiff ℝ 2 w) :
    ∫ y in Ω, (u y * laplacian w y - w y * laplacian u y) = ∫ y in Ω, laplacian w y :=
  greenSecondId_of_conformal hΩ_open hΦ_sc.2.1 hΦ_sc.2.2.1 hΩ_eq hfr_eq hu hu_bd hu_grad hw

/--
**Unit-Disk Green's Second Identity (`satisfiesGreenSecondId_unitDisk`)**:
The Euclidean unit disk `Metric.ball (0 : Euc 2) 1` satisfies `SatisfiesGreenSecondId`.
-/
theorem satisfiesGreenSecondId_unitDisk :
    SatisfiesGreenSecondId (Metric.ball (0 : Euc 2) 1) := by
  intro u w hu hu_bd hu_grad hw
  have hcl : closure (Metric.ball (0 : Euc 2) 1) = Metric.closedBall (0 : Euc 2) 1 :=
    closure_ball (0 : Euc 2) one_ne_zero
  have hfr : frontier (Metric.ball (0 : Euc 2) 1) = Metric.sphere (0 : Euc 2) 1 := by
    rw [frontier, Metric.isOpen_ball.interior_eq, hcl, Metric.closedBall_diff_ball]
  rw [hcl] at hu
  refine greenSecondId_unitDisk hu (fun x hx => hu_bd x (hfr ▸ hx)) ?_ hw.contDiffOn
  intro x hx
  have h1 := hu_grad x (hfr ▸ hx)
  rw [hcl] at h1
  exact h1.fderivWithin (uniqueDiffOn_closedBall_euc2 x (Metric.sphere_subset_closedBall hx))

/--
**Conformal Green's Second Identity (`satisfiesGreenSecondId_of_strictlyConvexConformal`)**:
Every strictly convex conformal open domain `Ω = (complexToEuc2 ∘ Φ) '' Metric.ball (0 : ℂ) 1`
satisfies `SatisfiesGreenSecondId Ω`.
-/
theorem satisfiesGreenSecondId_of_strictlyConvexConformal
    {Φ : ℂ → ℂ} {κ_min : ℝ} {Ω : Set (Euc 2)}
    (hΩ_open : IsOpen Ω)
    (hΦ_sc : IsStrictlyConvexConformalBoundary Φ κ_min)
    (hΩ_eq : Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1)
    (hfr_eq : frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1) :
    SatisfiesGreenSecondId Ω :=
  fun _ _ hu hu_bd hu_grad hw =>
    greenSecondId_of_strictlyConvexConformal hΩ_open hΦ_sc hΩ_eq hfr_eq hu hu_bd hu_grad hw

/--
**Unconditional `Target 3 → Target 1` Bridge (`target3_implies_target1`)**:
Any strictly convex real-analytic 2D conformal Schiffer counterexample
(`ChallengeSpecs.Target_StrictlyConvex2DCounterexample`) unconditionally yields a 2D Pompeiu
counterexample (`ChallengeSpecs.Target_MainPompeiuCounterexample2D`), with zero extra hypotheses,
by combining `satisfiesGreenSecondId_of_strictlyConvexConformal` with
`schiffer_implies_not_pompeiu_of_green`.
-/
theorem target3_implies_target1 :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample →
    ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  rintro ⟨Ω, u, μ, Φ, κ_min, hdom, hnotball, hsch, hΩ_eq, hfr_eq, hΦ_sc⟩
  refine ⟨Ω, hdom.1, hnotball, ?_⟩
  exact schiffer_implies_not_pompeiu_of_green (by norm_num) hsch
    (satisfiesGreenSecondId_of_strictlyConvexConformal hdom.1.1 hΦ_sc hΩ_eq hfr_eq)

end GreenSecondIdAndTarget3To1

end PompeiuMathlib

