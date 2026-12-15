import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S4ConformalGeometryAndGreen

/-!
# S4 Module: Chiral Conformal Domain, Full `E(2)` Symmetry Exclusion (`Sym(Ω) = {I}`),
# Moment-Asymmetry Criterion & Open-Ball Asymmetry Stability

This module advances Part I Target 4 (`ChallengeSpecs.Target_ChiralAsymmetric2D`) inside Mathlib 4
by proving unconditionally (with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, and ZERO custom
`axiom`s) the existence of a concrete bounded `C²` strictly convex real-analytic non-ball planar
domain `chiralDomain ⊂ ℝ²` with completely trivial full Euclidean symmetry group
`Sym(chiralDomain) = {I}` (`HasTrivialSymmetry chiralDomain`, excluding all shifts, all nontrivial
rotations, and all orientation-reversing reflections in `E(2) = ℝ² ⋊ O(2)`), together with a
general complex-moment asymmetry criterion and open-ball asymmetry preservation under both moment
perturbations and `C¹`-small holomorphic conformal deformations.

## Main Results

1. **Classification of 2D Linear Isometries & Universal Ball-Symmetry Exclusion
   (`euc2_linearIsometry_classification`, `not_congruentToBall_of_hasTrivialSymmetry`)**:
   - Every linear isometry `L : Euc 2 ≃ₗᵢ[ℝ] Euc 2` corresponds via `complexToEuc2` to either a
     rotation `z ↦ α * z` or a reflection `z ↦ α * starRingEnd ℂ z` with `‖α‖ = 1`.
   - In every dimension `d ≥ 1`, any set `Ω ⊂ ℝ^d` with `HasTrivialSymmetry Ω` satisfies
     `¬ CongruentToBall Ω` (point reflection across the ball center lies in `Sym(B(c, r))`).

2. **General Complex-Moment Asymmetry Criterion & Open-Ball Moment Stability
   (`complexMoment`, `complexCentroid`, `centeredMoment`, `chiralMomentInvariant`,
   `hasTrivialSymmetry_of_chiralMomentInvariant`, `hasTrivialSymmetry_of_moments`,
   `hasTrivialSymmetry_of_near_moments`)**:
   - Defines complex moments `M_k(Ω) = ∫ x in Ω, z(x)^k`, the complex centroid `c(Ω)`, centered
     moments `M_k^c(Ω) = ∫ x in Ω, (z(x) - c(Ω))^k`, and the rotation-invariant, reflection-odd
     chiral moment invariant `J(Ω) = Im((M_3^c(Ω))^5 · conj((M_5^c(Ω))^3))`.
   - Proves that for ANY bounded `Ω ⊂ ℝ²` with `0 < volume Ω`:
     - every `σ ∈ SymmetryGroup Ω` fixes the centroid `c(Ω)`,
     - if `J(Ω) ≠ 0`, then `HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω`,
     - in particular (`hasTrivialSymmetry_of_moments`), if `M_1(Ω) = 0`, `M_3(Ω) = c₃` (`c₃ ∈ ℝ`,
       `c₃ ≠ 0`), and `M_5(Ω) = c₅ · i` (`c₅ ∈ ℝ`, `c₅ ≠ 0`), then
       `HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω`,
     - and (`hasTrivialSymmetry_of_near_moments`) trivial symmetry persists on an explicit open
       neighborhood in centered-moment space `(M_3^c, M_5^c) ∈ ℂ × ℂ`.

3. **Concrete Chiral Conformal Map `chiralPhi`, Exact Moments & Unconditional Geometry Certificate
   (`chiralPhi`, `chiralDomain`, `chiralDomain_isC2Domain`, `chiralDomain_frontier`,
   `chiralPhi_strictly_convex`, `chiralDomain_moment_one`, `chiralDomain_moment_three`,
   `chiralDomain_moment_five`, `chiralDomain_hasTrivialSymmetry`, `chiralDomain_not_ball`,
   `exists_chiral_c2_strictly_convex_nonball_domain`,
   `chiralDomain_conformal_perturbation_stability`)**:
   - For the explicit polynomial `chiralPhi(z) = z + (1/100) z⁴ + (i/100) z⁶`:
     - `‖deriv chiralPhi z - 1‖ ≤ 10 / 100 < 1 / 4` on `Metric.closedBall (0 : ℂ) 1`, yielding
       `IsC2Domain chiralDomain`, exact boundary correspondence
       `frontier chiralDomain = (complexToEuc2 ∘ chiralPhi) '' Metric.sphere 0 1`, and strict
       convexity `IsStrictlyConvexConformalBoundary chiralPhi (4 / 10)`.
     - Exact disk monomial integration (`diskMonomialIntegral_eq_zero_of_ne` via rotation
       invariance and `diskMonomialIntegral_diag` via `Complex.integral_comp_polarCoord_symm`)
       computes exact moments:
       `M_1(chiralDomain) = 0`, `M_3(chiralDomain) = π / 100`,
       `M_5(chiralDomain) = -(π / 100) * i`.
     - Instantiating `hasTrivialSymmetry_of_moments` yields unconditionally:
       `exists_chiral_c2_strictly_convex_nonball_domain`.
     - Proves `chiralDomain_conformal_perturbation_stability`: there exists `ε > 0` such that
       EVERY holomorphic `Ψ` on `closedBall 0 1` with `Ψ 0 = 0`, `‖Ψ - chiralPhi‖ < ε`, and
       `‖Ψ' - chiralPhi'‖ < ε` on `closedBall 0 1` generates a `C²` non-ball domain with trivial
       full symmetry group `Sym(Ω_Ψ) = {I}` (Monograph Frontier G3).

## References
- K. Noshiro, *On the theory of schlicht functions*,
  J. Fac. Sci. Hokkaido Imp. Univ. Ser. I 2 (1934), 129–155.
- S. E. Warschawski, *On the higher derivatives at the boundary in conformal mapping*,
  Trans. AMS 38 (1935), 310–340.
- Monograph Frontiers F2 & G3 (`Sym(Ω) = {I}` chiral symmetry breaking and open-ball asymmetry
  preservation).

## Honest Scope Note (Open Mathematical Problem — Stage-2 CAP-7)
While this module proves unconditionally that
`IsC2Domain Ω ∧ ¬ CongruentToBall Ω ∧ HasTrivialSymmetry Ω ∧ IsStrictlyConvexConformalBoundary Φ κ_min`
is inhabited (and establishes full `E(2)` symmetry exclusion and `C¹` open-ball asymmetry
preservation), the existence of a Schiffer overdetermined eigenfunction `(u, μ)` solving
`IsSchifferOverdetermined Ω u μ` on a completely asymmetric `Sym(Ω) = {I}` domain
(`ChallengeSpecs.Target_ChiralAsymmetric2D`) remains a genuine open mathematical problem
(Stage-2 CAP-7).
-/

namespace PompeiuMathlib

open Set Filter MeasureTheory Topology Metric
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Classification of 2D Linear Isometries & Ball Symmetry Exclusion -/

section IsometryClassification

/--
**Classification of 2D Linear Isometries (`euc2_linearIsometry_classification`)**:
Every linear isometry `L : Euc 2 ≃ₗᵢ[ℝ] Euc 2` corresponds via `complexToEuc2` to either:
- an orientation-preserving rotation `z ↦ α * z` with `‖α‖ = 1`, or
- an orientation-reversing reflection `z ↦ α * starRingEnd ℂ z` with `‖α‖ = 1`.
-/
theorem euc2_linearIsometry_classification (L : Euc 2 ≃ₗᵢ[ℝ] Euc 2) :
    (∃ α : ℂ, ‖α‖ = 1 ∧ ∀ z : ℂ, complexToEuc2.symm (L (complexToEuc2 z)) = α * z) ∨
    (∃ α : ℂ, ‖α‖ = 1 ∧ ∀ z : ℂ,
      complexToEuc2.symm (L (complexToEuc2 z)) = α * starRingEnd ℂ z) := by
  let T : ℂ ≃ₗᵢ[ℝ] ℂ := complexToEuc2.trans (L.trans complexToEuc2.symm)
  set α : ℂ := T 1
  set β : ℂ := T Complex.I
  have hα_norm : ‖α‖ = 1 := by
    change ‖T 1‖ = 1
    rw [T.norm_map, norm_one]
  have hβ_norm : ‖β‖ = 1 := by
    change ‖T Complex.I‖ = 1
    rw [T.norm_map, Complex.norm_I]
  have hinner0 : ⟪α, β⟫ = 0 := by
    have h := T.inner_map_map (1 : ℂ) Complex.I
    rw [h, Complex.inner]
    simp
  set w : ℂ := β * starRingEnd ℂ α
  have hw_re : w.re = 0 := by
    have h1 : ⟪α, β⟫ = (starRingEnd ℂ α * β).re := by
      rw [Complex.inner, mul_comm]
    have h2 : w = starRingEnd ℂ α * β := mul_comm β (starRingEnd ℂ α)
    rw [h2, ← h1]
    exact hinner0
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_mul, RCLike.norm_conj, hβ_norm, hα_norm, mul_one]
  have hw_im_sq : w.im ^ 2 = 1 := by
    have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
      ring
    rw [hw_re, hw_norm] at hsq
    nlinarith
  have hw_cases : w = Complex.I ∨ w = -Complex.I := by
    have him : w.im = 1 ∨ w.im = -1 := sq_eq_one_iff.mp hw_im_sq
    rcases him with h1 | hm1
    · left
      apply Complex.ext
      · simp [hw_re]
      · simp [h1]
    · right
      apply Complex.ext
      · simp [hw_re]
      · simp [hm1]
  have hα_conj : starRingEnd ℂ α * α = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hα_norm]
    norm_num
  have hT_decomp : ∀ z : ℂ, T z = (z.re : ℂ) * α + (z.im : ℂ) * β := by
    intro z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, _root_.map_smul, _root_.map_smul, Complex.real_smul, Complex.real_smul]
  rcases hw_cases with hwI | hwNegI
  · left
    have hβ_eq : β = Complex.I * α := by
      calc
        β = β * (starRingEnd ℂ α * α) := by rw [hα_conj, mul_one]
        _ = w * α := by simp [w, mul_assoc]
        _ = Complex.I * α := by rw [hwI]
    refine ⟨α, hα_norm, fun z => ?_⟩
    change T z = α * z
    rw [hT_decomp z, hβ_eq]
    apply Complex.ext <;> simp <;> ring
  · right
    have hβ_eq : β = -Complex.I * α := by
      calc
        β = β * (starRingEnd ℂ α * α) := by rw [hα_conj, mul_one]
        _ = w * α := by simp [w, mul_assoc]
        _ = -Complex.I * α := by rw [hwNegI]
    refine ⟨α, hα_norm, fun z => ?_⟩
    change T z = α * starRingEnd ℂ z
    rw [hT_decomp z, hβ_eq]
    apply Complex.ext <;> simp <;> ring

/--
**Universal Ball-Symmetry Exclusion (`not_congruentToBall_of_hasTrivialSymmetry`)**:
In every dimension `d ≥ 1`, any set `Ω ⊂ ℝ^d` with trivial full symmetry group
`HasTrivialSymmetry Ω` cannot be congruent to a Euclidean ball (`¬ CongruentToBall Ω`),
because every ball `B(c, r)` is invariant under point reflection `x ↦ -x + 2 • c`.
-/
theorem not_congruentToBall_of_hasTrivialSymmetry {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} (htriv : HasTrivialSymmetry Ω) :
    ¬ CongruentToBall Ω := by
  rintro ⟨c, r, _, hball⟩
  let negL : Euc d ≃ₗᵢ[ℝ] Euc d :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := fun x y => neg_add x y
      map_smul' := fun a x => by simp
      norm_map' := fun x => norm_neg x }
  let σ : RigidMotion d := ⟨negL, (2 : ℝ) • c⟩
  have hσ_c : σ.apply c = c := by
    change -c + (2 : ℝ) • c = c
    rw [two_smul]
    abel
  have hσ_mem : σ ∈ SymmetryGroup Ω := by
    change σ.image Ω = Ω
    rw [hball, RigidMotion.image_ball, hσ_c]
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : Euc d := EuclideanSpace.single i0 (1 : ℝ)
  have hfix := htriv σ hσ_mem (c + e0)
  have hcoord := congrArg (fun v : Euc d => v i0) hfix
  change (- (c + e0) + (2 : ℝ) • c) i0 = (c + e0) i0 at hcoord
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    e0, EuclideanSpace.single_apply, ↓reduceIte] at hcoord
  linarith

end IsometryClassification

/-! ## 2. Complex Moments, Centroid & General Moment-Asymmetry Criterion -/

section MomentAsymmetryCriterion

/-- The `k`-th complex geometric moment `M_k(Ω) = ∫ x in Ω, (complexToEuc2.symm x) ^ k`. -/
noncomputable def complexMoment (Ω : Set (Euc 2)) (k : ℕ) : ℂ :=
  ∫ x in Ω, (complexToEuc2.symm x) ^ k

/-- The complex centroid `c(Ω) = (vol(Ω))⁻¹ · M_1(Ω)` of a 2D set `Ω`. -/
noncomputable def complexCentroid (Ω : Set (Euc 2)) : ℂ :=
  (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * complexMoment Ω 1

/-- The `k`-th centered complex moment `M_k^c(Ω) = ∫ x in Ω, (z(x) - c(Ω)) ^ k`. -/
noncomputable def centeredMoment (Ω : Set (Euc 2)) (k : ℕ) : ℂ :=
  ∫ x in Ω, (complexToEuc2.symm x - complexCentroid Ω) ^ k

/-- Rotation-invariant, reflection-odd chiral moment invariant
    `J(Ω) = Im((M_3^c(Ω))^5 · conj((M_5^c(Ω))^3))`. -/
noncomputable def chiralMomentInvariant (Ω : Set (Euc 2)) : ℝ :=
  ((centeredMoment Ω 3) ^ 5 * starRingEnd ℂ ((centeredMoment Ω 5) ^ 3)).im

private lemma volume_lt_top_of_isBounded_euc2 {Ω : Set (Euc 2)}
    (hbdd : Bornology.IsBounded Ω) : volume Ω < ⊤ := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  exact lt_of_le_of_lt (measure_mono subset_closure) hcomp.measure_lt_top

private lemma integrableOn_of_continuous_of_isBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (Euc 2)} (hbdd : Bornology.IsBounded Ω)
    {f : Euc 2 → E} (hf : Continuous f) :
    IntegrableOn f Ω volume := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set subset_closure

/-- Rigid motions preserve Bochner integrals of `ℂ`-valued functions on `Euc 2`. -/
theorem rigidMotion_setIntegral_image_complex (σ : RigidMotion 2) (Ω : Set (Euc 2))
    (f : Euc 2 → ℂ) :
    ∫ x in σ.image Ω, f x = ∫ x in Ω, f (σ.apply x) := by
  have hmp : MeasurePreserving σ.apply volume volume := by
    have hlin : MeasurePreserving σ.linear volume volume := σ.linear.measurePreserving
    have hshift : MeasurePreserving (fun y : Euc 2 => y + σ.shift) volume volume :=
      measurePreserving_add_right volume σ.shift
    simpa [RigidMotion.apply, Function.comp] using hshift.comp hlin
  have hemb : MeasurableEmbedding σ.apply := by
    let hhomeo : Euc 2 ≃ₜ Euc 2 :=
      σ.linear.toHomeomorph.trans (Homeomorph.addRight σ.shift)
    have heq : σ.apply = hhomeo := by
      ext x
      rfl
    rw [heq]
    exact hhomeo.measurableEmbedding
  unfold RigidMotion.image
  exact hmp.setIntegral_image_emb hemb f Ω

private lemma integral_starRingEnd_comm {Ω : Set (Euc 2)} {f : Euc 2 → ℂ}
    (hf : IntegrableOn f Ω volume) :
    ∫ x in Ω, starRingEnd ℂ (f x) = starRingEnd ℂ (∫ x in Ω, f x) := by
  simpa [Complex.conjCLE_apply] using
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf

/-- Every rigid symmetry `σ ∈ Sym(Ω)` of a bounded positive-volume set `Ω ⊂ ℝ²` fixes its
    complex centroid `complexCentroid Ω`. -/
theorem symmetryGroup_fixes_centroid {Ω : Set (Euc 2)}
    (hbdd : Bornology.IsBounded Ω) (hvol : 0 < volume Ω)
    {σ : RigidMotion 2} (hσ : σ ∈ SymmetryGroup Ω) :
    complexToEuc2.symm (σ.apply (complexToEuc2 (complexCentroid Ω))) = complexCentroid Ω := by
  have hvol_lt : volume Ω < ⊤ := volume_lt_top_of_isBounded_euc2 hbdd
  have hvol_pos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hvol.ne' hvol_lt.ne
  have hvol_ne : (((volume Ω).toReal : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hvol_pos.ne'
  set b : ℂ := complexToEuc2.symm σ.shift
  have hM1_eq : complexMoment Ω 1 =
      ∫ x in Ω, (complexToEuc2.symm (σ.linear (complexToEuc2 (complexToEuc2.symm x))) + b) := by
    unfold complexMoment
    have himg : σ.image Ω = Ω := hσ
    conv_lhs => rw [← himg]
    rw [rigidMotion_setIntegral_image_complex]
    congr 1
    ext x
    simp only [pow_one, RigidMotion.apply, map_add, complexToEuc2.apply_symm_apply, b]
  have hint_id : IntegrableOn (fun x : Euc 2 => complexToEuc2.symm x) Ω volume :=
    integrableOn_of_continuous_of_isBounded hbdd complexToEuc2.symm.continuous
  have hint_b : IntegrableOn (fun _ : Euc 2 => b) Ω volume :=
    integrableOn_of_continuous_of_isBounded hbdd continuous_const
  have hint_const_b : ∫ _ in Ω, b = (((volume Ω).toReal : ℝ) : ℂ) * b := by
    rw [setIntegral_const, Complex.real_smul]
  rcases euc2_linearIsometry_classification σ.linear with ⟨α, _, hrot⟩ | ⟨α, _, hrefl⟩
  · have hM1_lin : complexMoment Ω 1 = α * complexMoment Ω 1 +
        (((volume Ω).toReal : ℝ) : ℂ) * b := by
      conv_lhs => rw [hM1_eq]
      have hrew : (fun x : Euc 2 =>
          complexToEuc2.symm (σ.linear (complexToEuc2 (complexToEuc2.symm x))) + b) =
          fun x => α * complexToEuc2.symm x + b := by
        ext x; rw [hrot]
      rw [hrew, integral_add (hint_id.const_mul α) hint_b, integral_mul_left, hint_const_b]
      have hp1 : (∫ x in Ω, complexToEuc2.symm x) = complexMoment Ω 1 := by
        simp [complexMoment]
      rw [hp1]
    have hstep : complexToEuc2.symm (σ.apply (complexToEuc2 (complexCentroid Ω))) =
        α * complexCentroid Ω + b := by
      simp only [RigidMotion.apply, map_add, hrot, b]
    rw [hstep]
    unfold complexCentroid
    have hdiv := congrArg (fun w : ℂ => (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * w) hM1_lin
    dsimp only at hdiv
    rw [mul_add] at hdiv
    have hcancel : (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * ((((volume Ω).toReal : ℝ) : ℂ) * b) = b := by
      rw [← mul_assoc, inv_mul_cancel₀ hvol_ne, one_mul]
    rw [hcancel] at hdiv
    calc
      α * ((((volume Ω).toReal : ℝ) : ℂ)⁻¹ * complexMoment Ω 1) + b
          = (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * (α * complexMoment Ω 1) + b := by ring
      _ = (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * complexMoment Ω 1 := hdiv.symm
  · have hM1_lin : complexMoment Ω 1 = α * starRingEnd ℂ (complexMoment Ω 1) +
        (((volume Ω).toReal : ℝ) : ℂ) * b := by
      conv_lhs => rw [hM1_eq]
      have hrew : (fun x : Euc 2 =>
          complexToEuc2.symm (σ.linear (complexToEuc2 (complexToEuc2.symm x))) + b) =
          fun x => α * starRingEnd ℂ (complexToEuc2.symm x) + b := by
        ext x; rw [hrefl]
      have hint_conj : IntegrableOn (fun x : Euc 2 => starRingEnd ℂ (complexToEuc2.symm x))
          Ω volume :=
        integrableOn_of_continuous_of_isBounded hbdd
          (Complex.conjCLE.continuous.comp complexToEuc2.symm.continuous)
      rw [hrew, integral_add (hint_conj.const_mul α) hint_b, integral_mul_left,
        integral_starRingEnd_comm hint_id, hint_const_b]
      have hp1 : (∫ x in Ω, complexToEuc2.symm x) = complexMoment Ω 1 := by
        simp [complexMoment]
      rw [hp1]
    have hstep : complexToEuc2.symm (σ.apply (complexToEuc2 (complexCentroid Ω))) =
        α * starRingEnd ℂ (complexCentroid Ω) + b := by
      simp only [RigidMotion.apply, map_add, hrefl, b]
    rw [hstep]
    unfold complexCentroid
    have hdiv := congrArg (fun w : ℂ => (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * w) hM1_lin
    dsimp only at hdiv
    rw [mul_add] at hdiv
    have hcancel : (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * ((((volume Ω).toReal : ℝ) : ℂ) * b) = b := by
      rw [← mul_assoc, inv_mul_cancel₀ hvol_ne, one_mul]
    rw [hcancel] at hdiv
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    calc
      α * ((((volume Ω).toReal : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (complexMoment Ω 1)) + b
          = (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * (α * starRingEnd ℂ (complexMoment Ω 1)) + b := by
            ring
      _ = (((volume Ω).toReal : ℝ) : ℂ)⁻¹ * complexMoment Ω 1 := hdiv.symm

/--
**General Chiral Moment-Invariant Asymmetry Theorem (`hasTrivialSymmetry_of_chiralMomentInvariant`)**:
For ANY bounded set `Ω ⊂ ℝ²` with `0 < volume Ω`, if its rotation-invariant, reflection-odd
chiral moment invariant `chiralMomentInvariant Ω = Im((M_3^c(Ω))^5 · conj((M_5^c(Ω))^3))` is
nonzero, then `HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω`.
-/
theorem hasTrivialSymmetry_of_chiralMomentInvariant {Ω : Set (Euc 2)}
    (hbdd : Bornology.IsBounded Ω) (hvol : 0 < volume Ω)
    (hinv : chiralMomentInvariant Ω ≠ 0) :
    HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω := by
  have htriv : HasTrivialSymmetry Ω := by
    intro σ hσ
    set c : ℂ := complexCentroid Ω
    have hfix_c : complexToEuc2.symm (σ.apply (complexToEuc2 c)) = c :=
      symmetryGroup_fixes_centroid hbdd hvol hσ
    have hshift_eq : ∀ x : Euc 2,
        complexToEuc2.symm (σ.apply x) - c =
          complexToEuc2.symm (σ.linear (complexToEuc2 (complexToEuc2.symm x - c))) := by
      intro x
      have h1 : complexToEuc2.symm (σ.apply x) - c =
          complexToEuc2.symm (σ.apply x) - complexToEuc2.symm (σ.apply (complexToEuc2 c)) := by
        rw [hfix_c]
      rw [h1, ← map_sub]
      simp only [RigidMotion.apply, add_sub_add_right_eq_sub, ← map_sub, map_sub,
        complexToEuc2.apply_symm_apply]
    have hM3_ne : centeredMoment Ω 3 ≠ 0 := by
      intro h0
      apply hinv
      simp [chiralMomentInvariant, h0]
    have hM5_ne : centeredMoment Ω 5 ≠ 0 := by
      intro h0
      apply hinv
      simp [chiralMomentInvariant, h0]
    rcases euc2_linearIsometry_classification σ.linear with ⟨α, _, hrot⟩ | ⟨α, _, hrefl⟩
    · -- Case 1: Orientation-preserving rotation `z ↦ α * z`.
      have hMk : ∀ k : ℕ, centeredMoment Ω k = α ^ k * centeredMoment Ω k := by
        intro k
        have hrew : (fun x : Euc 2 => (complexToEuc2.symm (σ.apply x) - c) ^ k) =
            fun x => α ^ k * (complexToEuc2.symm x - c) ^ k := by
          ext x
          rw [hshift_eq x, hrot, mul_pow]
        calc
          centeredMoment Ω k
              = ∫ x in σ.image Ω, (complexToEuc2.symm x - c) ^ k := by
                  have himg : σ.image Ω = Ω := hσ
                  rw [himg]; rfl
          _ = ∫ x in Ω, (complexToEuc2.symm (σ.apply x) - c) ^ k :=
                rigidMotion_setIntegral_image_complex σ Ω _
          _ = ∫ x in Ω, α ^ k * (complexToEuc2.symm x - c) ^ k := by rw [hrew]
          _ = α ^ k * centeredMoment Ω k := integral_mul_left _ _
      have hα3 : α ^ 3 = 1 := by
        have h3 := hMk 3
        have hsub : (α ^ 3 - 1) * centeredMoment Ω 3 = 0 := by
          linear_combination -h3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hM3_ne)
      have hα5 : α ^ 5 = 1 := by
        have h5 := hMk 5
        have hsub : (α ^ 5 - 1) * centeredMoment Ω 5 = 0 := by
          linear_combination -h5
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hM5_ne)
      have hα1 : α = 1 := by
        calc
          α = α * α ^ 5 := by rw [hα5, mul_one]
          _ = (α ^ 3) ^ 2 := by ring
          _ = 1 := by rw [hα3]; norm_num
      intro x
      apply complexToEuc2.symm.injective
      have hx := hshift_eq x
      rw [hrot, hα1, one_mul] at hx
      exact sub_left_inj.mp hx
    · -- Case 2: Orientation-reversing reflection `z ↦ α * conj z` contradicts `J(Ω) ≠ 0`.
      exfalso
      have hMk : ∀ k : ℕ, centeredMoment Ω k = α ^ k * starRingEnd ℂ (centeredMoment Ω k) := by
        intro k
        have hrew : (fun x : Euc 2 => (complexToEuc2.symm (σ.apply x) - c) ^ k) =
            fun x => α ^ k * starRingEnd ℂ ((complexToEuc2.symm x - c) ^ k) := by
          ext x
          rw [hshift_eq x, hrefl, mul_pow, map_pow]
        have hint : IntegrableOn (fun x : Euc 2 => (complexToEuc2.symm x - c) ^ k) Ω volume :=
          integrableOn_of_continuous_of_isBounded hbdd
            ((complexToEuc2.symm.continuous.sub continuous_const).pow k)
        calc
          centeredMoment Ω k
              = ∫ x in σ.image Ω, (complexToEuc2.symm x - c) ^ k := by
                  have himg : σ.image Ω = Ω := hσ
                  rw [himg]; rfl
          _ = ∫ x in Ω, (complexToEuc2.symm (σ.apply x) - c) ^ k :=
                rigidMotion_setIntegral_image_complex σ Ω _
          _ = ∫ x in Ω, α ^ k * starRingEnd ℂ ((complexToEuc2.symm x - c) ^ k) := by rw [hrew]
          _ = α ^ k * ∫ x in Ω, starRingEnd ℂ ((complexToEuc2.symm x - c) ^ k) :=
                integral_mul_left _ _
          _ = α ^ k * starRingEnd ℂ (centeredMoment Ω k) := by
                rw [integral_starRingEnd_comm hint]; rfl
      set M3 : ℂ := centeredMoment Ω 3
      set M5 : ℂ := centeredMoment Ω 5
      have h3_pow : M3 ^ 5 = α ^ 15 * starRingEnd ℂ (M3 ^ 5) := by
        calc
          M3 ^ 5 = (α ^ 3 * starRingEnd ℂ M3) ^ 5 := by rw [← hMk 3]
          _ = α ^ 15 * (starRingEnd ℂ M3) ^ 5 := by ring
          _ = α ^ 15 * starRingEnd ℂ (M3 ^ 5) := by rw [map_pow]
      have h5_pow : M5 ^ 3 = α ^ 15 * starRingEnd ℂ (M5 ^ 3) := by
        calc
          M5 ^ 3 = (α ^ 5 * starRingEnd ℂ M5) ^ 3 := by rw [← hMk 5]
          _ = α ^ 15 * (starRingEnd ℂ M5) ^ 3 := by ring
          _ = α ^ 15 * starRingEnd ℂ (M5 ^ 3) := by rw [map_pow]
      set P : ℂ := M3 ^ 5 * starRingEnd ℂ (M5 ^ 3)
      have hP_real : starRingEnd ℂ P = P := by
        have h1 : P = α ^ 15 * starRingEnd ℂ (M3 ^ 5) * starRingEnd ℂ (M5 ^ 3) :=
          congrArg (fun w => w * starRingEnd ℂ (M5 ^ 3)) h3_pow
        have h2 : starRingEnd ℂ P = M5 ^ 3 * starRingEnd ℂ (M3 ^ 5) := by
          dsimp only [P]
          rw [map_mul, Complex.conj_conj, mul_comm]
        rw [h2, h5_pow, h1]
        ring
      have hP_im : P.im = 0 := by
        have him := congrArg Complex.im hP_real
        simp only [Complex.conj_im] at him
        linarith
      exact hinv hP_im
  exact ⟨htriv, not_congruentToBall_of_hasTrivialSymmetry (by norm_num) htriv⟩

/--
**General Moment-Asymmetry Criterion (`hasTrivialSymmetry_of_moments`)**:
For ANY bounded set `Ω ⊂ ℝ²` with `0 < volume Ω`, if its first three odd complex moments satisfy:
- `∫ x in Ω, complexToEuc2.symm x = 0` (zero centroid),
- `∫ x in Ω, (complexToEuc2.symm x) ^ 3 = (c₃ : ℂ)` with `c₃ : ℝ`, `c₃ ≠ 0`, and
- `∫ x in Ω, (complexToEuc2.symm x) ^ 5 = (c₅ : ℂ) * Complex.I` with `c₅ : ℝ`, `c₅ ≠ 0`,
then `HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω`.
-/
theorem hasTrivialSymmetry_of_moments
    {Ω : Set (Euc 2)}
    (hbdd : Bornology.IsBounded Ω)
    (hvol : 0 < volume Ω)
    {c₃ c₅ : ℝ} (hc₃ : c₃ ≠ 0) (hc₅ : c₅ ≠ 0)
    (hM1 : ∫ x in Ω, complexToEuc2.symm x = 0)
    (hM3 : ∫ x in Ω, (complexToEuc2.symm x) ^ 3 = (c₃ : ℂ))
    (hM5 : ∫ x in Ω, (complexToEuc2.symm x) ^ 5 = (c₅ : ℂ) * Complex.I) :
    HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω := by
  have hc0 : complexCentroid Ω = 0 := by
    unfold complexCentroid complexMoment
    simp [pow_one, hM1]
  have hcm3 : centeredMoment Ω 3 = (c₃ : ℂ) := by
    unfold centeredMoment
    simp [hc0, hM3]
  have hcm5 : centeredMoment Ω 5 = (c₅ : ℂ) * Complex.I := by
    unfold centeredMoment
    simp [hc0, hM5]
  refine hasTrivialSymmetry_of_chiralMomentInvariant hbdd hvol ?_
  unfold chiralMomentInvariant
  rw [hcm3, hcm5]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc
      Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = (-1 : ℂ) * Complex.I := by rw [Complex.I_sq]
      _ = -Complex.I := by ring
  have hprod : ((c₃ : ℂ) ^ 5 * starRingEnd ℂ (((c₅ : ℂ) * Complex.I) ^ 3)) =
      ((c₃ ^ 5 * c₅ ^ 3 : ℝ) : ℂ) * Complex.I := by
    rw [mul_pow, hI3, map_mul, map_neg, Complex.conj_I, map_pow, Complex.conj_ofReal]
    push_cast
    ring
  rw [hprod]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, zero_mul, add_zero]
  exact mul_ne_zero (pow_ne_zero 5 hc₃) (pow_ne_zero 3 hc₅)

private lemma norm_pow_sub_pow_le (a b : ℂ) (R : ℝ) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) :
    ∀ k : ℕ, ‖a ^ k - b ^ k‖ ≤ (k : ℝ) * R ^ (k - 1) * ‖a - b‖
  | 0 => by simp
  | k + 1 => by
      have hR : 0 ≤ R := le_trans (norm_nonneg a) ha
      have hsplit : a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
      rw [hsplit]
      have h1 : ‖(a - b) * a ^ k‖ ≤ R ^ k * ‖a - b‖ := by
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg a) ha k) (norm_nonneg _)
      have h2 : ‖b * (a ^ k - b ^ k)‖ ≤ (k : ℝ) * R ^ k * ‖a - b‖ := by
        rw [norm_mul]
        have ih := norm_pow_sub_pow_le a b R ha hb k
        cases k with
        | zero => simp
        | succ m =>
            calc
              ‖b‖ * ‖a ^ (m + 1) - b ^ (m + 1)‖
                  ≤ R * (((m + 1 : ℕ) : ℝ) * R ^ m * ‖a - b‖) :=
                    mul_le_mul hb ih (norm_nonneg _) hR
              _ = ((m + 1 : ℕ) : ℝ) * R ^ (m + 1) * ‖a - b‖ := by
                    rw [pow_succ']
                    ring
      calc
        ‖(a - b) * a ^ k + b * (a ^ k - b ^ k)‖
            ≤ ‖(a - b) * a ^ k‖ + ‖b * (a ^ k - b ^ k)‖ := norm_add_le _ _
        _ ≤ R ^ k * ‖a - b‖ + (k : ℝ) * R ^ k * ‖a - b‖ := add_le_add h1 h2
        _ = ((k + 1 : ℕ) : ℝ) * R ^ k * ‖a - b‖ := by push_cast; ring

/--
**Open-Ball Moment-Space Asymmetry Stability (Monograph Frontier G3,
`hasTrivialSymmetry_of_near_moments`)**:
For any target centered-moment pair `(z₃₀, z₅₀ : ℂ)` with nonzero chiral invariant
`Im(z₃₀^5 · conj(z₅₀^3)) ≠ 0`, there exists `δ > 0` such that EVERY bounded positive-volume set
`Ω ⊂ ℝ²` satisfying `‖centeredMoment Ω 3 - z₃₀‖ < δ` and `‖centeredMoment Ω 5 - z₅₀‖ < δ`
has `HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω`.
-/
theorem hasTrivialSymmetry_of_near_moments
    {z₃₀ z₅₀ : ℂ}
    (hinv₀ : (z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)).im ≠ 0) :
    ∃ δ > 0, ∀ Ω : Set (Euc 2),
      Bornology.IsBounded Ω →
      0 < volume Ω →
      ‖centeredMoment Ω 3 - z₃₀‖ < δ →
      ‖centeredMoment Ω 5 - z₅₀‖ < δ →
      HasTrivialSymmetry Ω ∧ ¬ CongruentToBall Ω := by
  set η : ℝ := |(z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)).im|
  have hη_pos : 0 < η := abs_pos.mpr hinv₀
  set R : ℝ := max ‖z₃₀‖ ‖z₅₀‖ + 1 with hR_def
  have hR_ge1 : 1 ≤ R := by
    have : 0 ≤ max ‖z₃₀‖ ‖z₅₀‖ := le_trans (norm_nonneg z₃₀) (le_max_left _ _)
    linarith [hR_def]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hz₃₀_le : ‖z₃₀‖ ≤ R := by linarith [hR_def, le_max_left ‖z₃₀‖ ‖z₅₀‖]
  have hz₅₀_le : ‖z₅₀‖ ≤ R := by linarith [hR_def, le_max_right ‖z₃₀‖ ‖z₅₀‖]
  set δ : ℝ := min 1 (η / (16 * R ^ 7))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη_pos (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_eta : δ ≤ η / (16 * R ^ 7) := min_le_right _ _
  refine ⟨δ, hδ_pos, fun Ω hbdd hvol h3 h5 => ?_⟩
  refine hasTrivialSymmetry_of_chiralMomentInvariant hbdd hvol ?_
  unfold chiralMomentInvariant
  set z₃ : ℂ := centeredMoment Ω 3
  set z₅ : ℂ := centeredMoment Ω 5
  have hz₃_le : ‖z₃‖ ≤ R := by
    have htri := norm_add_le (z₃ - z₃₀) z₃₀
    rw [sub_add_cancel] at htri
    linarith [hR_def, le_max_left ‖z₃₀‖ ‖z₅₀‖, h3.le, hδ_le1]
  have hz₅_le : ‖z₅‖ ≤ R := by
    have htri := norm_add_le (z₅ - z₅₀) z₅₀
    rw [sub_add_cancel] at htri
    linarith [hR_def, le_max_right ‖z₃₀‖ ‖z₅₀‖, h5.le, hδ_le1]
  have hpow3 : ‖z₃ ^ 5 - z₃₀ ^ 5‖ ≤ 5 * R ^ 4 * δ := by
    have h1 := norm_pow_sub_pow_le z₃ z₃₀ R hz₃_le hz₃₀_le 5
    have h1' : ‖z₃ ^ 5 - z₃₀ ^ 5‖ ≤ 5 * R ^ 4 * ‖z₃ - z₃₀‖ := by simpa using h1
    exact le_trans h1' (mul_le_mul_of_nonneg_left h3.le (by positivity))
  have hpow5 : ‖starRingEnd ℂ (z₅ ^ 3) - starRingEnd ℂ (z₅₀ ^ 3)‖ ≤ 3 * R ^ 2 * δ := by
    rw [← map_sub, RCLike.norm_conj]
    have h1 := norm_pow_sub_pow_le z₅ z₅₀ R hz₅_le hz₅₀_le 3
    have h1' : ‖z₅ ^ 3 - z₅₀ ^ 3‖ ≤ 3 * R ^ 2 * ‖z₅ - z₅₀‖ := by simpa using h1
    exact le_trans h1' (mul_le_mul_of_nonneg_left h5.le (by positivity))
  have hprod_diff :
      ‖z₃ ^ 5 * starRingEnd ℂ (z₅ ^ 3) - z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)‖ ≤
        8 * R ^ 7 * δ := by
    have hsplit :
        z₃ ^ 5 * starRingEnd ℂ (z₅ ^ 3) - z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3) =
          (z₃ ^ 5 - z₃₀ ^ 5) * starRingEnd ℂ (z₅ ^ 3) +
          z₃₀ ^ 5 * (starRingEnd ℂ (z₅ ^ 3) - starRingEnd ℂ (z₅₀ ^ 3)) := by ring
    rw [hsplit]
    have hA : ‖(z₃ ^ 5 - z₃₀ ^ 5) * starRingEnd ℂ (z₅ ^ 3)‖ ≤ 5 * R ^ 7 * δ := by
      rw [norm_mul, RCLike.norm_conj, norm_pow]
      have hz5p : ‖z₅‖ ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (norm_nonneg z₅) hz₅_le 3
      calc
        ‖z₃ ^ 5 - z₃₀ ^ 5‖ * ‖z₅‖ ^ 3 ≤ (5 * R ^ 4 * δ) * R ^ 3 :=
          mul_le_mul hpow3 hz5p (by positivity) (by positivity)
        _ = 5 * R ^ 7 * δ := by ring
    have hB : ‖z₃₀ ^ 5 * (starRingEnd ℂ (z₅ ^ 3) - starRingEnd ℂ (z₅₀ ^ 3))‖ ≤ 3 * R ^ 7 * δ := by
      rw [norm_mul, norm_pow]
      have hz3p : ‖z₃₀‖ ^ 5 ≤ R ^ 5 := pow_le_pow_left₀ (norm_nonneg z₃₀) hz₃₀_le 5
      calc
        ‖z₃₀‖ ^ 5 * ‖starRingEnd ℂ (z₅ ^ 3) - starRingEnd ℂ (z₅₀ ^ 3)‖
            ≤ R ^ 5 * (3 * R ^ 2 * δ) :=
              mul_le_mul hz3p hpow5 (norm_nonneg _) (by positivity)
        _ = 3 * R ^ 7 * δ := by ring
    calc
      ‖(z₃ ^ 5 - z₃₀ ^ 5) * starRingEnd ℂ (z₅ ^ 3) +
          z₃₀ ^ 5 * (starRingEnd ℂ (z₅ ^ 3) - starRingEnd ℂ (z₅₀ ^ 3))‖
          ≤ ‖(z₃ ^ 5 - z₃₀ ^ 5) * starRingEnd ℂ (z₅ ^ 3)‖ +
            ‖z₃₀ ^ 5 * (starRingEnd ℂ (z₅ ^ 3) - starRingEnd ℂ (z₅₀ ^ 3))‖ := norm_add_le _ _
      _ ≤ 5 * R ^ 7 * δ + 3 * R ^ 7 * δ := add_le_add hA hB
      _ = 8 * R ^ 7 * δ := by ring
  have him_diff :
      |(z₃ ^ 5 * starRingEnd ℂ (z₅ ^ 3)).im - (z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)).im| ≤
        η / 2 := by
    have hsub : (z₃ ^ 5 * starRingEnd ℂ (z₅ ^ 3) - z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)).im =
        (z₃ ^ 5 * starRingEnd ℂ (z₅ ^ 3)).im - (z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)).im :=
      Complex.sub_im _ _
    have hle1 : |(z₃ ^ 5 * starRingEnd ℂ (z₅ ^ 3)).im - (z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)).im| ≤
        ‖z₃ ^ 5 * starRingEnd ℂ (z₅ ^ 3) - z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)‖ := by
      rw [← hsub, Complex.norm_eq_abs]
      exact Complex.abs_im_le_abs _
    have hle2 : 8 * R ^ 7 * δ ≤ η / 2 := by
      have hpos : 0 < (16 * R ^ 7 : ℝ) := by positivity
      calc
        8 * R ^ 7 * δ ≤ 8 * R ^ 7 * (η / (16 * R ^ 7)) :=
          mul_le_mul_of_nonneg_left hδ_le_eta (by positivity)
        _ = η / 2 := by field_simp [hpos.ne']; ring
    exact le_trans (le_trans hle1 hprod_diff) hle2
  intro hzero
  rw [hzero, zero_sub, abs_neg] at him_diff
  linarith

end MomentAsymmetryCriterion

/-! ## 3. Exact Unit-Disk Monomial Integrals `∫_𝔻 w^p conj(w)^q dA` -/

section UnitDiskMonomialIntegrals

/-- Unit-disk complex monomial integral `∫ x in ball 0 1, w^p * conj(w)^q` (`w = complexToEuc2.symm x`). -/
noncomputable def diskMonomialIntegral (p q : ℕ) : ℂ :=
  ∫ x in Metric.ball (0 : Euc 2) 1,
    (complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q

/-- Linear isometry on `Euc 2` induced by complex rotation `z ↦ α * z` for `‖α‖ = 1`. -/
private noncomputable def rotEuc2 {α : ℂ} (hα : ‖α‖ = 1) : Euc 2 ≃ₗᵢ[ℝ] Euc 2 :=
  let rotC : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => α * z
      invFun := fun z => starRingEnd ℂ α * z
      left_inv := fun z => by
        dsimp only
        have h1 : starRingEnd ℂ α * α = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hα]
          norm_num
        rw [← mul_assoc, h1, one_mul]
      right_inv := fun z => by
        dsimp only
        have h1 : α * starRingEnd ℂ α = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs, hα]
          norm_num
        rw [← mul_assoc, h1, one_mul]
      map_add' := fun x y => mul_add α x y
      map_smul' := fun r x => by simp [Complex.real_smul]; ring
      norm_map' := fun z => by
        change ‖α * z‖ = ‖z‖
        rw [norm_mul, hα, one_mul] }
  complexToEuc2.symm.trans (rotC.trans complexToEuc2)

/-- Off-diagonal unit-disk monomial integrals vanish identically by rotational invariance. -/
theorem diskMonomialIntegral_eq_zero_of_ne {p q : ℕ} (hpq : p ≠ q) :
    diskMonomialIntegral p q = 0 := by
  have hdiff_ne : ((p : ℝ) - (q : ℝ)) ≠ 0 := by
    intro h
    apply hpq
    exact Nat.cast_injective (sub_eq_zero.mp h)
  set θ : ℝ := Real.pi / ((p : ℝ) - (q : ℝ))
  set α : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hα_norm : ‖α‖ = 1 := by
    have hcomm : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    simp [α, hcomm, Complex.norm_exp_ofReal_mul_I]
  let R : Euc 2 ≃ₗᵢ[ℝ] Euc 2 := rotEuc2 hα_norm
  have hR_img : R '' Metric.ball (0 : Euc 2) 1 = Metric.ball (0 : Euc 2) 1 := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [R.norm_map] using hx
    · intro hy
      refine ⟨R.symm y, ?_, R.apply_symm_apply y⟩
      simpa [R.symm.norm_map] using hy
  have hsymm_R : ∀ x : Euc 2, complexToEuc2.symm (R x) = α * complexToEuc2.symm x := by
    intro x
    simp [R, rotEuc2]
  have hrot_eq : diskMonomialIntegral p q =
      (α ^ p * (starRingEnd ℂ α) ^ q) * diskMonomialIntegral p q := by
    unfold diskMonomialIntegral
    conv_lhs => rw [← hR_img]
    have hmp := R.measurePreserving.setIntegral_image_emb R.toHomeomorph.measurableEmbedding
      (fun x : Euc 2 => (complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q)
      (Metric.ball (0 : Euc 2) 1)
    rw [hmp]
    have hrew : (fun x : Euc 2 =>
        (complexToEuc2.symm (R x)) ^ p * (starRingEnd ℂ (complexToEuc2.symm (R x))) ^ q) =
        fun x => (α ^ p * (starRingEnd ℂ α) ^ q) *
          ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q) := by
      ext x
      rw [hsymm_R x, mul_pow, map_mul, mul_pow]
      ring
    rw [hrew, integral_mul_left]
  have hphase : α ^ p * (starRingEnd ℂ α) ^ q = -1 := by
    have hconj_α : starRingEnd ℂ α = Complex.exp (-(Complex.I * (θ : ℂ))) := by
      simp only [α, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [hconj_α, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (p : ℂ) * (Complex.I * (θ : ℂ)) + (q : ℂ) * -(Complex.I * (θ : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by
      have hreal : ((p : ℝ) - (q : ℝ)) * θ = Real.pi := by
        dsimp only [θ]
        field_simp [hdiff_ne]
      have hcast : (((p : ℝ) - (q : ℝ)) : ℂ) * (θ : ℂ) = (Real.pi : ℂ) := by
        exact_mod_cast hreal
      calc
        (p : ℂ) * (Complex.I * (θ : ℂ)) + (q : ℂ) * -(Complex.I * (θ : ℂ))
            = ((((p : ℝ) - (q : ℝ)) : ℂ) * (θ : ℂ)) * Complex.I := by push_cast; ring
        _ = (Real.pi : ℂ) * Complex.I := by rw [hcast]
    rw [hexp, Complex.exp_pi_mul_I]
  rw [hphase, neg_one_mul] at hrot_eq
  have h2 : (2 : ℂ) * diskMonomialIntegral p q = 0 := by linear_combination hrot_eq
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Canonical `complexToEuc2` preserves Lebesgue measure (`ℂ → Euc 2`). -/
private lemma volume_preserving_complexToEuc2 :
    MeasurePreserving complexToEuc2 volume volume := by
  have h2 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin 2)).symm volume volume :=
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
  have h1 := h2.comp Complex.volume_preserving_equiv_pi
  have hfun : ((EuclideanSpace.measurableEquiv (Fin 2)).symm ∘ Complex.measurableEquivPi) =
      (complexToEuc2 : ℂ → Euc 2) := by
    ext z i
    fin_cases i <;> rfl
  rwa [hfun] at h1

/-- Diagonal unit-disk monomial integral:
    `∫ x in Metric.ball (0 : Euc 2) 1, w^p * conj(w)^p = π / (p + 1)`. -/
theorem diskMonomialIntegral_diag (p : ℕ) :
    diskMonomialIntegral p p = ((Real.pi / ((p : ℝ) + 1) : ℝ) : ℂ) := by
  have hrew : diskMonomialIntegral p p =
      ((∫ x in Metric.ball (0 : Euc 2) 1, ‖complexToEuc2.symm x‖ ^ (2 * p) : ℝ) : ℂ) := by
    unfold diskMonomialIntegral
    have hpt : (fun x : Euc 2 =>
        (complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ p) =
        fun x => ((‖complexToEuc2.symm x‖ ^ (2 * p) : ℝ) : ℂ) := by
      ext x
      set w : ℂ := complexToEuc2.symm x
      calc
        w ^ p * (starRingEnd ℂ w) ^ p = (w * starRingEnd ℂ w) ^ p := (mul_pow w _ p).symm
        _ = (((‖w‖ ^ 2 : ℝ) : ℂ)) ^ p := by
              rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
        _ = ((‖w‖ ^ (2 * p) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_pow, ← pow_mul]
    rw [hpt]
    have hint : IntegrableOn (fun x : Euc 2 => ‖complexToEuc2.symm x‖ ^ (2 * p))
        (Metric.ball (0 : Euc 2) 1) volume :=
      integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
        ((complexToEuc2.symm.continuous.norm).pow (2 * p))
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint
  rw [hrew]
  congr 1
  -- Transport real integral from `Metric.ball (0 : Euc 2) 1` to `Metric.ball (0 : ℂ) 1`.
  have htoC : ∫ x in Metric.ball (0 : Euc 2) 1, ‖complexToEuc2.symm x‖ ^ (2 * p) =
      ∫ z in Metric.ball (0 : ℂ) 1, ‖z‖ ^ (2 * p) := by
    have hball : complexToEuc2 '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : Euc 2) 1 :=
      id_conformal_gives_ball
    rw [← hball,
      volume_preserving_complexToEuc2.setIntegral_image_emb
        complexToEuc2.toHomeomorph.measurableEmbedding]
    simp
  rw [htoC]
  -- Evaluate `∫ z in Metric.ball (0 : ℂ) 1, ‖z‖ ^ (2 * p)` via `Complex.integral_comp_polarCoord_symm`.
  rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  have hind_eq :
      ∫ q : ℝ × ℝ in polarCoord.target,
        q.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z : ℂ => ‖z‖ ^ (2 * p))
          (Complex.polarCoord.symm q) =
      ∫ q : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, q.1 ^ (2 * p + 1) := by
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨hr.1, hθ⟩
    have hmeas_rect : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    have hcongr :
        Set.EqOn
          (fun q : ℝ × ℝ =>
            q.1 • (Metric.ball (0 : ℂ) 1).indicator (fun z : ℂ => ‖z‖ ^ (2 * p))
              (Complex.polarCoord.symm q))
          ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun q : ℝ × ℝ => q.1 ^ (2 * p + 1)))
          polarCoord.target := by
      rintro ⟨r, θ⟩ ⟨hr_pos, hθ⟩
      have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [Complex.norm_eq_abs, Complex.polarCoord_symm_abs, abs_of_pos hr_pos]
      dsimp only
      by_cases hr1 : r < 1
      · have hmem_ball : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]
          exact hr1
        have hmem_rect : (r, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
          ⟨⟨hr_pos, hr1⟩, hθ⟩
        rw [Set.indicator_of_mem hmem_ball, Set.indicator_of_mem hmem_rect, hnorm, smul_eq_mul]
        ring
      · have hnot_ball : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, hnorm]
          exact hr1
        have hnot_rect : (r, θ) ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
          intro hm
          exact hr1 hm.1.2
        rw [Set.indicator_of_not_mem hnot_ball, Set.indicator_of_not_mem hnot_rect, smul_zero]
    rw [MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr,
      MeasureTheory.setIntegral_indicator hmeas_rect, Set.inter_eq_right.mpr hsub]
  rw [hind_eq]
  have hprod :
      ∫ q : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, q.1 ^ (2 * p + 1) =
      (∫ r in Set.Ioo (0 : ℝ) 1, r ^ (2 * p + 1)) *
      (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    have hmul : (fun q : ℝ × ℝ => q.1 ^ (2 * p + 1)) =
        fun q => q.1 ^ (2 * p + 1) * (1 : ℝ) := by
      ext q; ring
    rw [hmul]
    exact MeasureTheory.setIntegral_prod_mul (fun r : ℝ => r ^ (2 * p + 1)) (fun _ : ℝ => (1 : ℝ))
      (Set.Ioo (0 : ℝ) 1) (Set.Ioo (-Real.pi) Real.pi)
  rw [hprod]
  have hrad : ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (2 * p + 1) = 1 / ((2 * p + 1 : ℕ) + 1 : ℝ) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hden_ne : (((2 * p + 1 : ℕ) + 1 : ℝ)) ≠ 0 := by positivity
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r : ℝ => r ^ (2 * p + 2) / (((2 * p + 1 : ℕ) + 1 : ℝ)))
      (f' := fun r : ℝ => r ^ (2 * p + 1)) (a := (0 : ℝ)) (b := 1)
      (fun r _ => by
        have h1 := (hasDerivAt_pow (2 * p + 2) r).div_const (((2 * p + 1 : ℕ) + 1 : ℝ))
        convert h1 using 1
        have hcast : ((2 * p + 2 : ℕ) : ℝ) = ((2 * p + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
        rw [hcast]
        field_simp [hden_ne])
      ((continuous_pow (2 * p + 1)).intervalIntegrable 0 1)
    rw [hftc]
    simp [zero_pow (Nat.succ_ne_zero _)]
  have hang : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, Real.volume_Ioo, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  rw [hrad, hang]
  have hden : ((p : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hden]
  ring

/-! ### Degree-Threshold Polynomial Orthogonality on the Unit Disk -/

/-- `IsPolyMinDeg N f` states that `f : ℂ → ℂ` is a finite complex polynomial whose monomials
    all have degree at least `N`. -/
private def IsPolyMinDeg (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℂ), (∀ p ∈ s, N ≤ p) ∧ ∀ z : ℂ, f z = ∑ p ∈ s, c p * z ^ p

private lemma isPolyMinDeg_mono {M N : ℕ} {f : ℂ → ℂ} (hMN : M ≤ N) (hf : IsPolyMinDeg N f) :
    IsPolyMinDeg M f := by
  rcases hf with ⟨s, c, hs, hfeq⟩
  exact ⟨s, c, fun p hp => le_trans hMN (hs p hp), hfeq⟩

private lemma isPolyMinDeg_monomial (n : ℕ) (a : ℂ) :
    IsPolyMinDeg n (fun z : ℂ => a * z ^ n) :=
  ⟨{n}, fun _ => a, fun p hp => by simp only [Finset.mem_singleton] at hp; omega,
    fun z => by simp⟩

private lemma isPolyMinDeg_add {N : ℕ} {f g : ℂ → ℂ}
    (hf : IsPolyMinDeg N f) (hg : IsPolyMinDeg N g) :
    IsPolyMinDeg N (fun z => f z + g z) := by
  classical
  rcases hf with ⟨sf, cf, hsf, hfeq⟩
  rcases hg with ⟨sg, cg, hsg, hgeq⟩
  refine ⟨sf ∪ sg, fun p => (if p ∈ sf then cf p else 0) + (if p ∈ sg then cg p else 0), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hpf | hpg
    · exact hsf p hpf
    · exact hsg p hpg
  · intro z
    dsimp only
    rw [hfeq z, hgeq z]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun p hp => by simp [hp]
      · intro p _ hnot; simp [hnot]
    · rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun p hp => by simp [hp]
      · intro p _ hnot; simp [hnot]

private lemma isPolyMinDeg_mul {N₁ N₂ : ℕ} {f g : ℂ → ℂ}
    (hf : IsPolyMinDeg N₁ f) (hg : IsPolyMinDeg N₂ g) :
    IsPolyMinDeg (N₁ + N₂) (fun z => f z * g z) := by
  classical
  rcases hf with ⟨sf, cf, hsf, hfeq⟩
  rcases hg with ⟨sg, cg, hsg, hgeq⟩
  let s : Finset ℕ := (sf ×ˢ sg).image (fun pq => pq.1 + pq.2)
  let c : ℕ → ℂ := fun k => ∑ pq ∈ (sf ×ˢ sg).filter (fun pq => pq.1 + pq.2 = k),
    cf pq.1 * cg pq.2
  refine ⟨s, c, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    exact Nat.add_le_add (hsf p hp) (hsg q hq)
  · intro z
    dsimp only
    rw [hfeq z, hgeq z, Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm : ∀ pq : ℕ × ℕ,
        cf pq.1 * z ^ pq.1 * (cg pq.2 * z ^ pq.2) =
          (cf pq.1 * cg pq.2) * z ^ (pq.1 + pq.2) := by
      intro pq
      rw [pow_add]
      ring
    simp_rw [hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := sf ×ˢ sg) (t := s)
      (g := fun pq : ℕ × ℕ => pq.1 + pq.2)
      (f := fun pq : ℕ × ℕ => (cf pq.1 * cg pq.2) * z ^ (pq.1 + pq.2))
      (fun pq hpq => Finset.mem_image.mpr ⟨pq, hpq, rfl⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [c]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    rw [(Finset.mem_filter.mp hpq).2]

/-- Any holomorphic polynomial of minimum degree `N` integrates to `0` against `conj(w)^q`
    on the unit disk whenever `q < N`. -/
private lemma integral_isPolyMinDeg_mul_conj_pow_eq_zero {N q : ℕ} {f : ℂ → ℂ}
    (hf : IsPolyMinDeg N f) (hqN : q < N) :
    ∫ x in Metric.ball (0 : Euc 2) 1,
      f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q = 0 := by
  rcases hf with ⟨s, c, hs, hfeq⟩
  have hrew : (fun x : Euc 2 =>
      f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q) =
      fun x => ∑ p ∈ s,
        c p * ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q) := by
    ext x
    rw [hfeq (complexToEuc2.symm x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hrew, MeasureTheory.integral_finset_sum]
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [integral_mul_left]
    have hne : p ≠ q := by
      have := hs p hp
      omega
    have hz : diskMonomialIntegral p q = 0 := diskMonomialIntegral_eq_zero_of_ne hne
    unfold diskMonomialIntegral at hz
    rw [hz, mul_zero]
  · intro p _
    exact integrableOn_of_continuous_of_isBounded (Metric.isBounded_ball)
      (continuous_const.mul ((complexToEuc2.symm.continuous.pow p).mul
        ((Complex.conjCLE.continuous.comp complexToEuc2.symm.continuous).pow q)))

/-- Conformal pullback formula for the `k`-th complex moment of `Ω = (complexToEuc2 ∘ Φ) '' 𝔻`. -/
theorem complexMoment_conformal_image
    {Φ : ℂ → ℂ}
    (hΦ_an : AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1))
    (hΦ_inj : Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1))
    (k : ℕ) :
    complexMoment ((fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1) k =
      ∫ x in Metric.ball (0 : Euc 2) 1,
        (Φ (complexToEuc2.symm x)) ^ k *
          (deriv Φ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Φ (complexToEuc2.symm x))) := by
  let F : Euc 2 → Euc 2 := fun x => complexToEuc2 (Φ (complexToEuc2.symm x))
  have hF_img : F '' Metric.ball (0 : Euc 2) 1 =
      (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1 := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, F]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨complexToEuc2.symm x, by simpa using hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨complexToEuc2 z, by simpa [norm_complexToEuc2] using hz, by simp⟩
  have hF_fd : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
      HasFDerivWithinAt F (conformalMapDeriv (deriv Φ (complexToEuc2.symm x)))
        (Metric.ball (0 : Euc 2) 1) x := by
    intro x hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      have hxcl := Metric.ball_subset_closedBall hx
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
    exact complexToEuc2.symm.injective (hΦ_inj hz₁ hz₂ (complexToEuc2.injective hEq))
  unfold complexMoment
  rw [← hF_img,
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      Metric.isOpen_ball.measurableSet hF_fd hF_inj]
  refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet ?_
  intro x _
  dsimp only [F]
  rw [det_conformalMapDeriv, abs_of_nonneg (sq_nonneg _), Complex.real_smul,
    complexToEuc2.symm_apply_apply]
  have hjac : ((‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 : ℝ) : ℂ) =
      deriv Φ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Φ (complexToEuc2.symm x)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
  rw [hjac, mul_comm]

end UnitDiskMonomialIntegrals

/-! ## 4. Concrete Chiral Conformal Map `chiralPhi`, Exact Moments & Trivial Symmetry -/

section ConcreteChiralDomain

/-- Explicit concrete chiral polynomial conformal map:
    `chiralPhi(z) = z + (1/100) z⁴ + (i/100) z⁶`. -/
noncomputable def chiralPhi (z : ℂ) : ℂ :=
  z + ((1 : ℂ) / 100) * z ^ 4 + (Complex.I / 100) * z ^ 6

/-- Concrete bounded `C²` strictly convex chiral planar domain
    `chiralDomain = (complexToEuc2 ∘ chiralPhi) '' 𝔻`. -/
noncomputable def chiralDomain : Set (Euc 2) :=
  (fun z : ℂ => complexToEuc2 (chiralPhi z)) '' Metric.ball (0 : ℂ) 1

lemma chiralPhi_zero : chiralPhi 0 = 0 := by
  simp [chiralPhi]

lemma chiralPhi_analyticOnNhd :
    AnalyticOnNhd ℂ chiralPhi (Metric.closedBall (0 : ℂ) 1) := by
  unfold chiralPhi
  exact (analyticOnNhd_id.add (analyticOnNhd_const.mul (analyticOnNhd_id.pow 4))).add
    (analyticOnNhd_const.mul (analyticOnNhd_id.pow 6))

lemma chiralPhi_hasDerivAt (z : ℂ) :
    HasDerivAt chiralPhi
      (1 + ((4 : ℂ) / 100) * z ^ 3 + ((6 : ℂ) * Complex.I / 100) * z ^ 5) z := by
  unfold chiralPhi
  have h1 : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
  have h2 : HasDerivAt (fun w : ℂ => ((1 : ℂ) / 100) * w ^ 4)
      (((1 : ℂ) / 100) * ((4 : ℂ) * z ^ 3)) z := by
    simpa using (hasDerivAt_pow 4 z).const_mul ((1 : ℂ) / 100)
  have h3 : HasDerivAt (fun w : ℂ => (Complex.I / 100) * w ^ 6)
      ((Complex.I / 100) * ((6 : ℂ) * z ^ 5)) z := by
    simpa using (hasDerivAt_pow 6 z).const_mul (Complex.I / 100)
  convert (h1.add h2).add h3 using 1
  ring

lemma chiralPhi_deriv (z : ℂ) :
    deriv chiralPhi z = 1 + ((4 : ℂ) / 100) * z ^ 3 + ((6 : ℂ) * Complex.I / 100) * z ^ 5 :=
  (chiralPhi_hasDerivAt z).deriv

lemma chiralPhi_deriv_deriv (z : ℂ) :
    deriv (deriv chiralPhi) z =
      ((12 : ℂ) / 100) * z ^ 2 + ((30 : ℂ) * Complex.I / 100) * z ^ 4 := by
  have hfun : deriv chiralPhi =
      fun w : ℂ => 1 + ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5 :=
    funext chiralPhi_deriv
  rw [hfun]
  have h1 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 z := hasDerivAt_const z 1
  have h2 : HasDerivAt (fun w : ℂ => ((4 : ℂ) / 100) * w ^ 3)
      (((4 : ℂ) / 100) * ((3 : ℂ) * z ^ 2)) z := by
    simpa using (hasDerivAt_pow 3 z).const_mul ((4 : ℂ) / 100)
  have h3 : HasDerivAt (fun w : ℂ => ((6 : ℂ) * Complex.I / 100) * w ^ 5)
      (((6 : ℂ) * Complex.I / 100) * ((5 : ℂ) * z ^ 4)) z := by
    simpa using (hasDerivAt_pow 5 z).const_mul ((6 : ℂ) * Complex.I / 100)
  have hsum := (h1.add h2).add h3
  rw [hsum.deriv]
  ring

/-- Uniform derivative proximity `‖deriv chiralPhi z - 1‖ ≤ 10 / 100 < 1 / 4` on `closedBall 0 1`. -/
theorem chiralPhi_deriv_sub_one_le :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv chiralPhi z - 1‖ ≤ 10 / 100 := by
  intro z hz
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [chiralPhi_deriv z]
  have hsub :
      1 + ((4 : ℂ) / 100) * z ^ 3 + ((6 : ℂ) * Complex.I / 100) * z ^ 5 - 1 =
        ((4 : ℂ) / 100) * z ^ 3 + ((6 : ℂ) * Complex.I / 100) * z ^ 5 := by ring
  rw [hsub]
  have h1 : ‖((4 : ℂ) / 100) * z ^ 3‖ ≤ 4 / 100 := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow]
    have hpow : ‖z‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg z) hzn
    nlinarith
  have h2 : ‖((6 : ℂ) * Complex.I / 100) * z ^ 5‖ ≤ 6 / 100 := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      Complex.norm_ofNat, norm_pow]
    have hpow : ‖z‖ ^ 5 ≤ 1 := pow_le_one₀ (norm_nonneg z) hzn
    nlinarith
  calc
    ‖((4 : ℂ) / 100) * z ^ 3 + ((6 : ℂ) * Complex.I / 100) * z ^ 5‖
        ≤ ‖((4 : ℂ) / 100) * z ^ 3‖ + ‖((6 : ℂ) * Complex.I / 100) * z ^ 5‖ := norm_add_le _ _
    _ ≤ 4 / 100 + 6 / 100 := add_le_add h1 h2
    _ = 10 / 100 := by norm_num

/-- Global univalence of `chiralPhi` on the closed unit disk via Noshiro–Warschawski. -/
theorem chiralPhi_injOn : Set.InjOn chiralPhi (Metric.closedBall (0 : ℂ) 1) :=
  power_series_domination_injOn_closedBall
    (fun z hz => (chiralPhi_analyticOnNhd z hz).differentiableAt)
    (fun z hz => lt_of_le_of_lt (chiralPhi_deriv_sub_one_le z hz) (by norm_num))

/-- Unconditional `IsC2Domain` certificate for `chiralDomain`. -/
theorem chiralDomain_isC2Domain : IsC2Domain chiralDomain :=
  (isC2Domain_of_conformal_near_id (c := 10 / 100) (by norm_num) (by norm_num)
    chiralPhi_zero chiralPhi_analyticOnNhd chiralPhi_deriv_sub_one_le).1

/-- Unconditional boundary correspondence for `chiralDomain`. -/
theorem chiralDomain_frontier :
    frontier chiralDomain =
      (fun z : ℂ => complexToEuc2 (chiralPhi z)) '' Metric.sphere (0 : ℂ) 1 :=
  (isC2Domain_of_conformal_near_id (c := 10 / 100) (by norm_num) (by norm_num)
    chiralPhi_zero chiralPhi_analyticOnNhd chiralPhi_deriv_sub_one_le).2

/-- Unconditional uniform strict convexity certificate for `chiralPhi` (`κ_min = 4 / 10`). -/
theorem chiralPhi_strictly_convex :
    IsStrictlyConvexConformalBoundary chiralPhi (4 / 10) := by
  refine ⟨by norm_num, chiralPhi_analyticOnNhd, chiralPhi_injOn, fun θ => ?_⟩
  set eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have heθ_norm : ‖eθ‖ = 1 := by
    have hcomm : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    simp [eθ, hcomm, Complex.norm_exp_ofReal_mul_I]
  have heθ_cl : eθ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, heθ_norm]
  have hd_sub : ‖deriv chiralPhi eθ - 1‖ ≤ 10 / 100 := chiralPhi_deriv_sub_one_le eθ heθ_cl
  have hd_lo : (90 / 100 : ℝ) ≤ ‖deriv chiralPhi eθ‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (deriv chiralPhi eθ)
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hd_hi : ‖deriv chiralPhi eθ‖ ≤ 110 / 100 := by
    have h1 := norm_add_le (deriv chiralPhi eθ - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h1
    linarith
  have hd_pos : 0 < ‖deriv chiralPhi eθ‖ := by linarith
  have hd_ne : deriv chiralPhi eθ ≠ 0 := norm_ne_zero_iff.mp hd_pos.ne'
  refine ⟨hd_ne, ?_⟩
  have hdd_bound : ‖eθ * deriv (deriv chiralPhi) eθ‖ ≤ 42 / 100 := by
    rw [norm_mul, heθ_norm, one_mul, chiralPhi_deriv_deriv eθ]
    have h1 : ‖((12 : ℂ) / 100) * eθ ^ 2‖ ≤ 12 / 100 := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_pow, heθ_norm]
      norm_num
    have h2 : ‖((30 : ℂ) * Complex.I / 100) * eθ ^ 4‖ ≤ 30 / 100 := by
      rw [norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        Complex.norm_ofNat, norm_pow, heθ_norm]
      norm_num
    calc
      ‖((12 : ℂ) / 100) * eθ ^ 2 + ((30 : ℂ) * Complex.I / 100) * eθ ^ 4‖
          ≤ ‖((12 : ℂ) / 100) * eθ ^ 2‖ + ‖((30 : ℂ) * Complex.I / 100) * eθ ^ 4‖ :=
            norm_add_le _ _
      _ ≤ 12 / 100 + 30 / 100 := add_le_add h1 h2
      _ = 42 / 100 := by norm_num
  have hratio_bound : ‖eθ * deriv (deriv chiralPhi) eθ / deriv chiralPhi eθ‖ ≤ 42 / 90 := by
    rw [norm_div]
    calc
      ‖eθ * deriv (deriv chiralPhi) eθ‖ / ‖deriv chiralPhi eθ‖
          ≤ (42 / 100) / (90 / 100) := by
            refine div_le_div₀ (by norm_num) hdd_bound (by norm_num) hd_lo
      _ = 42 / 90 := by norm_num
  have hre_lo : -(42 / 90 : ℝ) ≤ (eθ * deriv (deriv chiralPhi) eθ / deriv chiralPhi eθ).re := by
    have habs : |(eθ * deriv (deriv chiralPhi) eθ / deriv chiralPhi eθ).re| ≤
        ‖eθ * deriv (deriv chiralPhi) eθ / deriv chiralPhi eθ‖ := by
      rw [Complex.norm_eq_abs]
      exact Complex.abs_re_le_abs _
    exact (abs_le.mp (le_trans habs hratio_bound)).1
  unfold conformalCurvature
  have hinv_lo : (100 / 110 : ℝ) ≤ 1 / ‖deriv chiralPhi eθ‖ := by
    calc
      (100 / 110 : ℝ) = 1 / (110 / 100) := by norm_num
      _ ≤ 1 / ‖deriv chiralPhi eθ‖ := one_div_le_one_div_of_le hd_pos hd_hi
  have hfac_lo : (48 / 90 : ℝ) ≤ 1 + (eθ * deriv (deriv chiralPhi) eθ / deriv chiralPhi eθ).re := by
    linarith
  calc
    (4 / 10 : ℝ) ≤ (100 / 110) * (48 / 90) := by norm_num
    _ ≤ (1 / ‖deriv chiralPhi eθ‖) *
          (1 + (eθ * deriv (deriv chiralPhi) eθ / deriv chiralPhi eθ).re) :=
      mul_le_mul hinv_lo hfac_lo (by norm_num) (one_div_nonneg.mpr hd_pos.le)

/-- Helper: integrating `f(w) * conj(chiralPhi'(w))` over the unit disk vanishes whenever
    `IsPolyMinDeg 6 f`. -/
private lemma integral_isPolyMinDeg6_mul_conj_chiralPhi_deriv {f : ℂ → ℂ}
    (hf : IsPolyMinDeg 6 f) :
    ∫ x in Metric.ball (0 : Euc 2) 1,
      f (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) = 0 := by
  have hconj : ∀ w : ℂ, starRingEnd ℂ (deriv chiralPhi w) =
      1 + ((4 : ℂ) / 100) * (starRingEnd ℂ w) ^ 3 +
        (-((6 : ℂ) * Complex.I / 100)) * (starRingEnd ℂ w) ^ 5 := by
    intro w
    rw [chiralPhi_deriv w]
    simp only [map_add, map_one, map_mul, map_div₀, map_ofNat, Complex.conj_I, map_pow]
    ring
  have hf_cont : Continuous f := by
    rcases hf with ⟨s, c, _, hfeq⟩
    have hfun : f = fun z => ∑ p ∈ s, c p * z ^ p := funext hfeq
    rw [hfun]
    exact continuous_finset_sum s fun p _ => continuous_const.mul (continuous_id.pow p)
  have hint_q : ∀ (a : ℂ) (q : ℕ),
      IntegrableOn
        (fun x : Euc 2 => a * (f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q))
        (Metric.ball (0 : Euc 2) 1) volume := fun a q =>
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      (continuous_const.mul ((hf_cont.comp complexToEuc2.symm.continuous).mul
        ((Complex.conjCLE.continuous.comp complexToEuc2.symm.continuous).pow q)))
  have hrew : (fun x : Euc 2 =>
      f (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))) =
      fun x =>
        ((1 : ℂ) * (f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 0) +
         ((4 : ℂ) / 100) * (f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 3)) +
        (-((6 : ℂ) * Complex.I / 100)) *
          (f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 5) := by
    ext x
    rw [hconj (complexToEuc2.symm x), pow_zero]
    ring
  have hint03 : IntegrableOn
      (fun x : Euc 2 =>
        (1 : ℂ) * (f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 0) +
        ((4 : ℂ) / 100) * (f (complexToEuc2.symm x) * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 3))
      (Metric.ball (0 : Euc 2) 1) volume :=
    (hint_q 1 0).add (hint_q ((4 : ℂ) / 100) 3)
  rw [hrew, integral_add hint03 (hint_q (-((6 : ℂ) * Complex.I / 100)) 5),
    integral_add (hint_q 1 0) (hint_q ((4 : ℂ) / 100) 3),
    integral_mul_left, integral_mul_left, integral_mul_left,
    integral_isPolyMinDeg_mul_conj_pow_eq_zero hf (by norm_num),
    integral_isPolyMinDeg_mul_conj_pow_eq_zero hf (by norm_num),
    integral_isPolyMinDeg_mul_conj_pow_eq_zero hf (by norm_num)]
  ring

/-- Helper: integrating `w^p * conj(chiralPhi'(w))` over the unit disk expands into three
    explicit disk monomial integrals. -/
private lemma integral_pow_mul_conj_chiralPhi_deriv (p : ℕ) :
    ∫ x in Metric.ball (0 : Euc 2) 1,
      (complexToEuc2.symm x) ^ p * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) =
    diskMonomialIntegral p 0 +
      ((4 : ℂ) / 100) * diskMonomialIntegral p 3 +
      (-((6 : ℂ) * Complex.I / 100)) * diskMonomialIntegral p 5 := by
  have hconj : ∀ w : ℂ, starRingEnd ℂ (deriv chiralPhi w) =
      1 + ((4 : ℂ) / 100) * (starRingEnd ℂ w) ^ 3 +
        (-((6 : ℂ) * Complex.I / 100)) * (starRingEnd ℂ w) ^ 5 := by
    intro w
    rw [chiralPhi_deriv w]
    simp only [map_add, map_one, map_mul, map_div₀, map_ofNat, Complex.conj_I, map_pow]
    ring
  have hint_q : ∀ (a : ℂ) (q : ℕ),
      IntegrableOn
        (fun x : Euc 2 => a * ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ q))
        (Metric.ball (0 : Euc 2) 1) volume := fun a q =>
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      (continuous_const.mul ((complexToEuc2.symm.continuous.pow p).mul
        ((Complex.conjCLE.continuous.comp complexToEuc2.symm.continuous).pow q)))
  have hrew : (fun x : Euc 2 =>
      (complexToEuc2.symm x) ^ p * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))) =
      fun x =>
        ((1 : ℂ) * ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 0) +
         ((4 : ℂ) / 100) * ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 3)) +
        (-((6 : ℂ) * Complex.I / 100)) *
          ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 5) := by
    ext x
    rw [hconj (complexToEuc2.symm x), pow_zero]
    ring
  have hint03 : IntegrableOn
      (fun x : Euc 2 =>
        (1 : ℂ) * ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 0) +
        ((4 : ℂ) / 100) * ((complexToEuc2.symm x) ^ p * (starRingEnd ℂ (complexToEuc2.symm x)) ^ 3))
      (Metric.ball (0 : Euc 2) 1) volume :=
    (hint_q 1 0).add (hint_q ((4 : ℂ) / 100) 3)
  rw [hrew, integral_add hint03 (hint_q (-((6 : ℂ) * Complex.I / 100)) 5),
    integral_add (hint_q 1 0) (hint_q ((4 : ℂ) / 100) 3),
    integral_mul_left, integral_mul_left, integral_mul_left, one_mul]
  rfl

private lemma isPolyMinDeg_chiralQ :
    IsPolyMinDeg 4 (fun w : ℂ => ((1 : ℂ) / 100) * w ^ 4 + (Complex.I / 100) * w ^ 6) :=
  isPolyMinDeg_add (isPolyMinDeg_monomial 4 _)
    (isPolyMinDeg_mono (by norm_num) (isPolyMinDeg_monomial 6 _))

private lemma isPolyMinDeg_chiralD :
    IsPolyMinDeg 3 (fun w : ℂ => ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5) :=
  isPolyMinDeg_add (isPolyMinDeg_monomial 3 _)
    (isPolyMinDeg_mono (by norm_num) (isPolyMinDeg_monomial 5 _))

private lemma isPolyMinDeg_chiralDeriv :
    IsPolyMinDeg 0 (fun w : ℂ => deriv chiralPhi w) := by
  have hfun : (fun w : ℂ => deriv chiralPhi w) =
      fun w => (1 : ℂ) * w ^ 0 +
        (((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5) := by
    ext w
    rw [chiralPhi_deriv w, pow_zero, one_mul]
    ring
  rw [hfun]
  exact isPolyMinDeg_add (isPolyMinDeg_monomial 0 1)
    (isPolyMinDeg_mono (by norm_num) isPolyMinDeg_chiralD)

/-- Exact first complex moment (zero centroid) of `chiralDomain`: `M_1(chiralDomain) = 0`. -/
theorem chiralDomain_moment_one :
    ∫ x in chiralDomain, complexToEuc2.symm x = 0 := by
  have hpull := complexMoment_conformal_image chiralPhi_analyticOnNhd chiralPhi_injOn 1
  unfold complexMoment at hpull
  simp only [pow_one] at hpull
  change ∫ x in chiralDomain, complexToEuc2.symm x = _ at hpull
  rw [hpull]
  let Q : ℂ → ℂ := fun w => ((1 : ℂ) / 100) * w ^ 4 + (Complex.I / 100) * w ^ 6
  let D : ℂ → ℂ := fun w => ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5
  let R1 : ℂ → ℂ := fun w =>
    ((7 : ℂ) * Complex.I / 100) * w ^ 6 + Q w * D w
  have hR1_deg : IsPolyMinDeg 6 R1 := by
    refine isPolyMinDeg_add (isPolyMinDeg_monomial 6 _) ?_
    exact isPolyMinDeg_mono (by norm_num) (isPolyMinDeg_mul isPolyMinDeg_chiralQ isPolyMinDeg_chiralD)
  have hsplit : ∀ w : ℂ,
      chiralPhi w * deriv chiralPhi w = w + ((5 : ℂ) / 100) * w ^ 4 + R1 w := by
    intro w
    simp only [chiralPhi, chiralPhi_deriv, R1, Q, D]
    ring
  have hint_conj_deriv : Continuous (fun x : Euc 2 => starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))) := by
    have hcont_d : Continuous (deriv chiralPhi) := by
      have hf : deriv chiralPhi = fun w => 1 + ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5 :=
        funext chiralPhi_deriv
      rw [hf]
      exact (continuous_const.add (continuous_const.mul (continuous_id.pow 3))).add
        (continuous_const.mul (continuous_id.pow 5))
    exact Complex.conjCLE.continuous.comp (hcont_d.comp complexToEuc2.symm.continuous)
  have hR1_cont : Continuous R1 := by
    dsimp only [R1, Q, D]
    exact (continuous_const.mul (continuous_id.pow 6)).add
      (((continuous_const.mul (continuous_id.pow 4)).add
        (continuous_const.mul (continuous_id.pow 6))).mul
       ((continuous_const.mul (continuous_id.pow 3)).add
        (continuous_const.mul (continuous_id.pow 5))))
  have hint1 : IntegrableOn
      (fun x : Euc 2 => (complexToEuc2.symm x) ^ 1 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      ((complexToEuc2.symm.continuous.pow 1).mul hint_conj_deriv)
  have hint4 : IntegrableOn
      (fun x : Euc 2 => ((5 : ℂ) / 100) * ((complexToEuc2.symm x) ^ 4 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))))
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      (continuous_const.mul ((complexToEuc2.symm.continuous.pow 4).mul hint_conj_deriv))
  have hintR : IntegrableOn
      (fun x : Euc 2 => R1 (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      ((hR1_cont.comp complexToEuc2.symm.continuous).mul hint_conj_deriv)
  have hrew : (fun x : Euc 2 =>
      chiralPhi (complexToEuc2.symm x) *
        (deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))) =
      fun x =>
        ((complexToEuc2.symm x) ^ 1 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) +
         ((5 : ℂ) / 100) * ((complexToEuc2.symm x) ^ 4 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))) +
        R1 (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) := by
    ext x
    rw [← mul_assoc, hsplit (complexToEuc2.symm x), pow_one]
    ring
  have hint14 : IntegrableOn
      (fun x : Euc 2 =>
        (complexToEuc2.symm x) ^ 1 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) +
        ((5 : ℂ) / 100) * ((complexToEuc2.symm x) ^ 4 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))))
      (Metric.ball (0 : Euc 2) 1) volume :=
    hint1.add hint4
  rw [hrew, integral_add hint14 hintR, integral_add hint1 hint4,
    integral_mul_left, integral_pow_mul_conj_chiralPhi_deriv 1,
    integral_pow_mul_conj_chiralPhi_deriv 4,
    integral_isPolyMinDeg6_mul_conj_chiralPhi_deriv hR1_deg,
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (1 : ℕ) ≠ 0),
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (1 : ℕ) ≠ 3),
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (1 : ℕ) ≠ 5),
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (4 : ℕ) ≠ 0),
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (4 : ℕ) ≠ 3),
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (4 : ℕ) ≠ 5)]
  ring

/-- Exact third complex moment of `chiralDomain`: `M_3(chiralDomain) = π / 100` (real positive). -/
theorem chiralDomain_moment_three :
    ∫ x in chiralDomain, (complexToEuc2.symm x) ^ 3 = ((Real.pi / 100 : ℝ) : ℂ) := by
  have hpull := complexMoment_conformal_image chiralPhi_analyticOnNhd chiralPhi_injOn 3
  unfold complexMoment at hpull
  change ∫ x in chiralDomain, (complexToEuc2.symm x) ^ 3 = _ at hpull
  rw [hpull]
  let Q : ℂ → ℂ := fun w => ((1 : ℂ) / 100) * w ^ 4 + (Complex.I / 100) * w ^ 6
  let D : ℂ → ℂ := fun w => ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5
  let R3 : ℂ → ℂ := fun w =>
    (1 : ℂ) * w ^ 3 * D w +
      (((3 : ℂ) * w ^ 2 * Q w + (3 : ℂ) * w ^ 1 * (Q w * Q w)) + Q w * (Q w * Q w)) * deriv chiralPhi w
  have hQ2 : IsPolyMinDeg 8 (fun w => Q w * Q w) :=
    isPolyMinDeg_mul isPolyMinDeg_chiralQ isPolyMinDeg_chiralQ
  have hQ3 : IsPolyMinDeg 12 (fun w => Q w * (Q w * Q w)) :=
    isPolyMinDeg_mul isPolyMinDeg_chiralQ hQ2
  have hR3_deg : IsPolyMinDeg 6 R3 := by
    refine isPolyMinDeg_add ?_ ?_
    · exact isPolyMinDeg_mul (isPolyMinDeg_monomial 3 1) isPolyMinDeg_chiralD
    · refine isPolyMinDeg_mul ?_ isPolyMinDeg_chiralDeriv
      refine isPolyMinDeg_add (isPolyMinDeg_add ?_ ?_) (isPolyMinDeg_mono (by norm_num) hQ3)
      · exact isPolyMinDeg_mul (isPolyMinDeg_monomial 2 3) isPolyMinDeg_chiralQ
      · exact isPolyMinDeg_mono (by norm_num)
          (isPolyMinDeg_mul (isPolyMinDeg_monomial 1 3) hQ2)
  have hsplit : ∀ w : ℂ, chiralPhi w ^ 3 * deriv chiralPhi w = w ^ 3 + R3 w := by
    intro w
    have hphi : chiralPhi w = w + Q w := by simp [chiralPhi, Q, add_assoc]
    have hder : deriv chiralPhi w = 1 + D w := by simp [chiralPhi_deriv, D, add_assoc]
    dsimp only [R3]
    rw [hphi]
    calc
      (w + Q w) ^ 3 * deriv chiralPhi w
          = w ^ 3 * deriv chiralPhi w +
              ((3 * w ^ 2 * Q w + 3 * w ^ 1 * (Q w * Q w)) + Q w * (Q w * Q w)) *
                deriv chiralPhi w := by ring
      _ = w ^ 3 * (1 + D w) +
            ((3 * w ^ 2 * Q w + 3 * w ^ 1 * (Q w * Q w)) + Q w * (Q w * Q w)) *
              deriv chiralPhi w := by rw [hder]
      _ = w ^ 3 +
            (1 * w ^ 3 * D w +
              ((3 * w ^ 2 * Q w + 3 * w ^ 1 * (Q w * Q w)) + Q w * (Q w * Q w)) *
                deriv chiralPhi w) := by ring
  have hcont_d : Continuous (deriv chiralPhi) := by
    have hf : deriv chiralPhi = fun w => 1 + ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5 :=
      funext chiralPhi_deriv
    rw [hf]
    exact (continuous_const.add (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 5))
  have hint_conj_deriv : Continuous (fun x : Euc 2 => starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))) :=
    Complex.conjCLE.continuous.comp (hcont_d.comp complexToEuc2.symm.continuous)
  have hR3_cont : Continuous R3 := by
    have hR3_eq : R3 = fun w => chiralPhi w ^ 3 * deriv chiralPhi w - w ^ 3 := by
      ext w
      linear_combination -(hsplit w)
    rw [hR3_eq]
    have hcont_phi : Continuous chiralPhi := by
      unfold chiralPhi
      exact (continuous_id.add (continuous_const.mul (continuous_id.pow 4))).add
        (continuous_const.mul (continuous_id.pow 6))
    exact ((hcont_phi.pow 3).mul hcont_d).sub (continuous_id.pow 3)
  have hint3 : IntegrableOn
      (fun x : Euc 2 => (complexToEuc2.symm x) ^ 3 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      ((complexToEuc2.symm.continuous.pow 3).mul hint_conj_deriv)
  have hintR : IntegrableOn
      (fun x : Euc 2 => R3 (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      ((hR3_cont.comp complexToEuc2.symm.continuous).mul hint_conj_deriv)
  have hrew : (fun x : Euc 2 =>
      chiralPhi (complexToEuc2.symm x) ^ 3 *
        (deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))) =
      fun x =>
        (complexToEuc2.symm x) ^ 3 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) +
        R3 (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) := by
    ext x
    rw [← mul_assoc, hsplit (complexToEuc2.symm x), add_mul]
  rw [hrew, integral_add hint3 hintR, integral_pow_mul_conj_chiralPhi_deriv 3,
    integral_isPolyMinDeg6_mul_conj_chiralPhi_deriv hR3_deg,
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (3 : ℕ) ≠ 0),
    diskMonomialIntegral_diag 3,
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (3 : ℕ) ≠ 5)]
  push_cast
  ring

/-- Exact fifth complex moment of `chiralDomain`: `M_5(chiralDomain) = -(π / 100) * i`
    (pure imaginary nonzero). -/
theorem chiralDomain_moment_five :
    ∫ x in chiralDomain, (complexToEuc2.symm x) ^ 5 = ((-(Real.pi / 100) : ℝ) : ℂ) * Complex.I := by
  have hpull := complexMoment_conformal_image chiralPhi_analyticOnNhd chiralPhi_injOn 5
  unfold complexMoment at hpull
  change ∫ x in chiralDomain, (complexToEuc2.symm x) ^ 5 = _ at hpull
  rw [hpull]
  let Q : ℂ → ℂ := fun w => ((1 : ℂ) / 100) * w ^ 4 + (Complex.I / 100) * w ^ 6
  let D : ℂ → ℂ := fun w => ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5
  let S5 : ℂ → ℂ := fun w =>
    ((((5 : ℂ) * w ^ 4 + (10 : ℂ) * w ^ 3 * Q w) +
      (10 : ℂ) * w ^ 2 * (Q w * Q w)) +
      (5 : ℂ) * w ^ 1 * (Q w * (Q w * Q w))) +
      (Q w * Q w) * (Q w * Q w)
  let R5 : ℂ → ℂ := fun w =>
    (1 : ℂ) * w ^ 5 * D w + (Q w * S5 w) * deriv chiralPhi w
  have hQ2 : IsPolyMinDeg 8 (fun w => Q w * Q w) :=
    isPolyMinDeg_mul isPolyMinDeg_chiralQ isPolyMinDeg_chiralQ
  have hQ3 : IsPolyMinDeg 12 (fun w => Q w * (Q w * Q w)) :=
    isPolyMinDeg_mul isPolyMinDeg_chiralQ hQ2
  have hQ4 : IsPolyMinDeg 16 (fun w => (Q w * Q w) * (Q w * Q w)) :=
    isPolyMinDeg_mul hQ2 hQ2
  have hS5_deg : IsPolyMinDeg 4 S5 := by
    refine isPolyMinDeg_add (isPolyMinDeg_add (isPolyMinDeg_add (isPolyMinDeg_add ?_ ?_) ?_) ?_) ?_
    · exact isPolyMinDeg_monomial 4 5
    · exact isPolyMinDeg_mono (by norm_num)
        (isPolyMinDeg_mul (isPolyMinDeg_monomial 3 10) isPolyMinDeg_chiralQ)
    · exact isPolyMinDeg_mono (by norm_num)
        (isPolyMinDeg_mul (isPolyMinDeg_monomial 2 10) hQ2)
    · exact isPolyMinDeg_mono (by norm_num)
        (isPolyMinDeg_mul (isPolyMinDeg_monomial 1 5) hQ3)
    · exact isPolyMinDeg_mono (by norm_num) hQ4
  have hR5_deg : IsPolyMinDeg 6 R5 := by
    refine isPolyMinDeg_add ?_ ?_
    · exact isPolyMinDeg_mono (by norm_num)
        (isPolyMinDeg_mul (isPolyMinDeg_monomial 5 1) isPolyMinDeg_chiralD)
    · exact isPolyMinDeg_mono (by norm_num)
        (isPolyMinDeg_mul (isPolyMinDeg_mul isPolyMinDeg_chiralQ hS5_deg) isPolyMinDeg_chiralDeriv)
  have hsplit : ∀ w : ℂ, chiralPhi w ^ 5 * deriv chiralPhi w = w ^ 5 + R5 w := by
    intro w
    have hphi : chiralPhi w = w + Q w := by simp [chiralPhi, Q, add_assoc]
    have hder : deriv chiralPhi w = 1 + D w := by simp [chiralPhi_deriv, D, add_assoc]
    dsimp only [R5, S5]
    rw [hphi]
    calc
      (w + Q w) ^ 5 * deriv chiralPhi w
          = w ^ 5 * deriv chiralPhi w +
              (Q w * ((((5 * w ^ 4 + 10 * w ^ 3 * Q w) +
                10 * w ^ 2 * (Q w * Q w)) +
                5 * w ^ 1 * (Q w * (Q w * Q w))) +
                (Q w * Q w) * (Q w * Q w))) * deriv chiralPhi w := by ring
      _ = w ^ 5 * (1 + D w) +
            (Q w * ((((5 * w ^ 4 + 10 * w ^ 3 * Q w) +
              10 * w ^ 2 * (Q w * Q w)) +
              5 * w ^ 1 * (Q w * (Q w * Q w))) +
              (Q w * Q w) * (Q w * Q w))) * deriv chiralPhi w := by rw [hder]
      _ = w ^ 5 +
            (1 * w ^ 5 * D w +
              (Q w * ((((5 * w ^ 4 + 10 * w ^ 3 * Q w) +
                10 * w ^ 2 * (Q w * Q w)) +
                5 * w ^ 1 * (Q w * (Q w * Q w))) +
                (Q w * Q w) * (Q w * Q w))) * deriv chiralPhi w) := by ring
  have hcont_d : Continuous (deriv chiralPhi) := by
    have hf : deriv chiralPhi = fun w => 1 + ((4 : ℂ) / 100) * w ^ 3 + ((6 : ℂ) * Complex.I / 100) * w ^ 5 :=
      funext chiralPhi_deriv
    rw [hf]
    exact (continuous_const.add (continuous_const.mul (continuous_id.pow 3))).add
      (continuous_const.mul (continuous_id.pow 5))
  have hint_conj_deriv : Continuous (fun x : Euc 2 => starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))) :=
    Complex.conjCLE.continuous.comp (hcont_d.comp complexToEuc2.symm.continuous)
  have hR5_cont : Continuous R5 := by
    have hR5_eq : R5 = fun w => chiralPhi w ^ 5 * deriv chiralPhi w - w ^ 5 := by
      ext w
      linear_combination -(hsplit w)
    rw [hR5_eq]
    have hcont_phi : Continuous chiralPhi := by
      unfold chiralPhi
      exact (continuous_id.add (continuous_const.mul (continuous_id.pow 4))).add
        (continuous_const.mul (continuous_id.pow 6))
    exact ((hcont_phi.pow 5).mul hcont_d).sub (continuous_id.pow 5)
  have hint5 : IntegrableOn
      (fun x : Euc 2 => (complexToEuc2.symm x) ^ 5 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      ((complexToEuc2.symm.continuous.pow 5).mul hint_conj_deriv)
  have hintR : IntegrableOn
      (fun x : Euc 2 => R5 (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_of_continuous_of_isBounded Metric.isBounded_ball
      ((hR5_cont.comp complexToEuc2.symm.continuous).mul hint_conj_deriv)
  have hrew : (fun x : Euc 2 =>
      chiralPhi (complexToEuc2.symm x) ^ 5 *
        (deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))) =
      fun x =>
        (complexToEuc2.symm x) ^ 5 * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) +
        R5 (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)) := by
    ext x
    rw [← mul_assoc, hsplit (complexToEuc2.symm x), add_mul]
  rw [hrew, integral_add hint5 hintR, integral_pow_mul_conj_chiralPhi_deriv 5,
    integral_isPolyMinDeg6_mul_conj_chiralPhi_deriv hR5_deg,
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (5 : ℕ) ≠ 0),
    diskMonomialIntegral_eq_zero_of_ne (by norm_num : (5 : ℕ) ≠ 3),
    diskMonomialIntegral_diag 5]
  push_cast
  ring

/-- Unconditional full `E(2)` symmetry exclusion and non-circularity for `chiralDomain`. -/
theorem chiralDomain_hasTrivialSymmetry_and_not_ball :
    HasTrivialSymmetry chiralDomain ∧ ¬ CongruentToBall chiralDomain := by
  have hdom := chiralDomain_isC2Domain.1
  have hvol : 0 < volume chiralDomain := hdom.1.measure_pos volume hdom.2.1
  have hc3 : (Real.pi / 100 : ℝ) ≠ 0 := div_ne_zero Real.pi_pos.ne' (by norm_num)
  have hc5 : (-(Real.pi / 100) : ℝ) ≠ 0 := neg_ne_zero.mpr hc3
  exact hasTrivialSymmetry_of_moments hdom.2.2.1 hvol hc3 hc5
    chiralDomain_moment_one chiralDomain_moment_three chiralDomain_moment_five

/-- Unconditional trivial full symmetry group `Sym(chiralDomain) = {I}`. -/
theorem chiralDomain_hasTrivialSymmetry : HasTrivialSymmetry chiralDomain :=
  chiralDomain_hasTrivialSymmetry_and_not_ball.1

/-- Unconditional non-circularity `¬ CongruentToBall chiralDomain`. -/
theorem chiralDomain_not_ball : ¬ CongruentToBall chiralDomain :=
  chiralDomain_hasTrivialSymmetry_and_not_ball.2

/--
**Flagship Unconditional Chiral Domain Existence Theorem
(`exists_chiral_c2_strictly_convex_nonball_domain`)**:
Proves with ZERO hypotheses and ZERO `sorry` that there exists a bounded open connected `C²`
domain `Ω ⊂ ℝ²` with connected exterior, coupled to a real-analytic globally univalent conformal
map `Φ` on the closed unit disk with strictly positive boundary curvature floor `κ_min > 0`, that
is NOT congruent to a ball and has completely trivial full Euclidean symmetry group
`Sym(Ω) = {I}` (`HasTrivialSymmetry Ω`).
-/
theorem exists_chiral_c2_strictly_convex_nonball_domain :
    ∃ (Ω : Set (Euc 2)) (Φ : ℂ → ℂ) (κ_min : ℝ),
      IsC2Domain Ω ∧
      ¬ CongruentToBall Ω ∧
      HasTrivialSymmetry Ω ∧
      Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1 ∧
      frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1 ∧
      IsStrictlyConvexConformalBoundary Φ κ_min :=
  ⟨chiralDomain, chiralPhi, 4 / 10,
   chiralDomain_isC2Domain,
   chiralDomain_not_ball,
   chiralDomain_hasTrivialSymmetry,
   rfl,
   chiralDomain_frontier,
   chiralPhi_strictly_convex⟩

end ConcreteChiralDomain

/-! ## 5. Open-Ball Conformal Perturbation Stability of `Sym(Ω) = {I}` (Monograph Frontier G3) -/

section OpenBallPerturbationStability

private lemma continuousOn_deriv_of_analyticOnNhd {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) :
    ContinuousOn (deriv f) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  have h1 : ContinuousAt (fun w : ℂ => fderiv ℂ f w 1) z :=
    ((((hf z hz).contDiffAt (n := 2)).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).continuousAt
  have heq : deriv f = fun w : ℂ => fderiv ℂ f w 1 := by
    ext w
    exact (fderiv_deriv (𝕜 := ℂ) (f := f) (x := w)).symm
  rw [heq]
  exact h1.continuousWithinAt

private lemma volume_unitBall_euc2_eq_pi :
    (volume (Metric.ball (0 : Euc 2) 1)).toReal = Real.pi := by
  have hdiag := diskMonomialIntegral_diag 0
  unfold diskMonomialIntegral at hdiag
  simp only [pow_zero, mul_one, setIntegral_const, Complex.real_smul, Nat.cast_zero,
    zero_add, div_one] at hdiag
  exact Complex.ofReal_injective hdiag

/--
**Open-Ball Conformal Perturbation Stability of Complete Asymmetry (Monograph Frontier G3,
`chiralDomain_conformal_perturbation_stability`)**:
There exists an explicit `ε > 0` such that for EVERY holomorphic map `Ψ : ℂ → ℂ` analytic on the
closed unit disk `Metric.closedBall (0 : ℂ) 1` with `Ψ 0 = 0` and uniform `C¹` proximity
`‖Ψ z - chiralPhi z‖ < ε` and `‖deriv Ψ z - deriv chiralPhi z‖ < ε` on `Metric.closedBall 0 1`,
the deformed conformal domain `Ω_Ψ = (complexToEuc2 ∘ Ψ) '' Metric.ball (0 : ℂ) 1` satisfies:
1. `IsC2Domain Ω_Ψ`,
2. `HasTrivialSymmetry Ω_Ψ` (complete asymmetry `Sym(Ω_Ψ) = {I}`),
3. `¬ CongruentToBall Ω_Ψ`, and
4. `frontier Ω_Ψ = (fun z : ℂ => complexToEuc2 (Ψ z)) '' Metric.sphere (0 : ℂ) 1`.
-/
theorem chiralDomain_conformal_perturbation_stability :
    ∃ ε > 0, ∀ Ψ : ℂ → ℂ,
      Ψ 0 = 0 →
      AnalyticOnNhd ℂ Ψ (Metric.closedBall (0 : ℂ) 1) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Ψ z - chiralPhi z‖ < ε) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Ψ z - deriv chiralPhi z‖ < ε) →
      let Ω := (fun z : ℂ => complexToEuc2 (Ψ z)) '' Metric.ball (0 : ℂ) 1
      IsC2Domain Ω ∧
      HasTrivialSymmetry Ω ∧
      ¬ CongruentToBall Ω ∧
      frontier Ω = (fun z : ℂ => complexToEuc2 (Ψ z)) '' Metric.sphere (0 : ℂ) 1 := by
  set z₃₀ : ℂ := ((Real.pi / 100 : ℝ) : ℂ)
  set z₅₀ : ℂ := ((-(Real.pi / 100) : ℝ) : ℂ) * Complex.I
  have hinv₀ : (z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3)).im ≠ 0 := by
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = (-1 : ℂ) * Complex.I := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    have hprod : z₃₀ ^ 5 * starRingEnd ℂ (z₅₀ ^ 3) =
        (((Real.pi / 100) ^ 5 * (-(Real.pi / 100)) ^ 3 : ℝ) : ℂ) * Complex.I := by
      dsimp only [z₃₀, z₅₀]
      rw [mul_pow, hI3, map_mul, map_neg, Complex.conj_I, map_pow, Complex.conj_ofReal]
      push_cast
      ring
    rw [hprod]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, zero_mul, add_zero]
    have hpi : (Real.pi / 100 : ℝ) ≠ 0 := div_ne_zero Real.pi_pos.ne' (by norm_num)
    exact mul_ne_zero (pow_ne_zero 5 hpi) (pow_ne_zero 3 (neg_ne_zero.mpr hpi))
  rcases hasTrivialSymmetry_of_near_moments hinv₀ with ⟨δ, hδ_pos, hnear⟩
  -- Choose ε small enough for both IsC2Domain (c = 20/100 < 1/4) and centered-moment tolerance δ.
  set C : ℝ := 400000 * Real.pi
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := min (1 / 10) (δ / C)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos hC_pos)
  have hε_le_tenth : ε ≤ 1 / 10 := min_le_left _ _
  have hε_le_del : ε ≤ δ / C := min_le_right _ _
  refine ⟨ε, hε_pos, fun Ψ hΨ0 hΨ_an hΨ_c0 hΨ_c1 => ?_⟩
  dsimp only
  set Ω : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Ψ z)) '' Metric.ball (0 : ℂ) 1
  -- Step 1: Derivative control yields IsC2Domain, frontier, and InjOn on closedBall 0 1.
  have hΨ_deriv_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Ψ z - 1‖ ≤ 20 / 100 := by
    intro z hz
    have h1 := hΨ_c1 z hz
    have h2 := chiralPhi_deriv_sub_one_le z hz
    calc
      ‖deriv Ψ z - 1‖ = ‖(deriv Ψ z - deriv chiralPhi z) + (deriv chiralPhi z - 1)‖ := by
        congr 1; ring
      _ ≤ ‖deriv Ψ z - deriv chiralPhi z‖ + ‖deriv chiralPhi z - 1‖ := norm_add_le _ _
      _ ≤ ε + 10 / 100 := add_le_add h1.le h2
      _ ≤ 20 / 100 := by linarith
  have hgeo := isC2Domain_of_conformal_near_id (c := 20 / 100) (by norm_num) (by norm_num)
    hΨ0 hΨ_an hΨ_deriv_bound
  have hΩ_c2 : IsC2Domain Ω := hgeo.1
  have hΩ_fr : frontier Ω = (fun z : ℂ => complexToEuc2 (Ψ z)) '' Metric.sphere (0 : ℂ) 1 := hgeo.2
  have hΨ_inj : Set.InjOn Ψ (Metric.closedBall (0 : ℂ) 1) :=
    power_series_domination_injOn_closedBall
      (fun z hz => (hΨ_an z hz).differentiableAt)
      (fun z hz => lt_of_le_of_lt (hΨ_deriv_bound z hz) (by norm_num))
  have hΩ_vol_pos : 0 < volume Ω := hΩ_c2.1.1.measure_pos volume hΩ_c2.1.2.1
  -- Step 2: Uniform pointwise bounds on closedBall 0 1.
  have hΦ_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖chiralPhi z‖ ≤ 2 := by
    intro z hz
    have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    unfold chiralPhi
    have h1 : ‖((1 : ℂ) / 100) * z ^ 4‖ ≤ 1 / 100 := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow]
      have hpow : ‖z‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg z) hzn
      nlinarith
    have h2 : ‖(Complex.I / 100) * z ^ 6‖ ≤ 1 / 100 := by
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, norm_pow]
      have hpow : ‖z‖ ^ 6 ≤ 1 := pow_le_one₀ (norm_nonneg z) hzn
      nlinarith
    calc
      ‖z + ((1 : ℂ) / 100) * z ^ 4 + (Complex.I / 100) * z ^ 6‖
          ≤ ‖z + ((1 : ℂ) / 100) * z ^ 4‖ + ‖(Complex.I / 100) * z ^ 6‖ := norm_add_le _ _
      _ ≤ (‖z‖ + ‖((1 : ℂ) / 100) * z ^ 4‖) + ‖(Complex.I / 100) * z ^ 6‖ :=
            add_le_add_right (norm_add_le _ _) _
      _ ≤ 2 := by linarith
  have hΨ_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Ψ z‖ ≤ 3 := by
    intro z hz
    have h1 := norm_add_le (Ψ z - chiralPhi z) (chiralPhi z)
    rw [sub_add_cancel] at h1
    linarith [hΨ_c0 z hz, hΦ_bound z hz]
  have hΦd_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv chiralPhi z‖ ≤ 2 := by
    intro z hz
    have h1 := norm_add_le (deriv chiralPhi z - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h1
    linarith [chiralPhi_deriv_sub_one_le z hz]
  have hΨd_lo : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (8 / 10 : ℝ) ≤ ‖deriv Ψ z‖ := by
    intro z hz
    have h1 := norm_sub_norm_le (1 : ℂ) (deriv Ψ z)
    rw [norm_one, norm_sub_rev] at h1
    linarith [hΨ_deriv_bound z hz]
  have hΨd_hi : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Ψ z‖ ≤ 2 := by
    intro z hz
    have h1 := norm_add_le (deriv Ψ z - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h1
    linarith [hΨ_deriv_bound z hz]
  have hjac_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv Ψ z * starRingEnd ℂ (deriv Ψ z) -
        deriv chiralPhi z * starRingEnd ℂ (deriv chiralPhi z)‖ ≤ 4 * ε := by
    intro z hz
    set a := deriv Ψ z
    set b := deriv chiralPhi z
    have hsplit : a * starRingEnd ℂ a - b * starRingEnd ℂ b =
        (a - b) * starRingEnd ℂ a + b * starRingEnd ℂ (a - b) := by
      rw [map_sub]; ring
    rw [hsplit]
    have h1 : ‖(a - b) * starRingEnd ℂ a‖ ≤ 2 * ε := by
      rw [norm_mul, RCLike.norm_conj]
      calc
        ‖a - b‖ * ‖a‖ ≤ ε * 2 := mul_le_mul (hΨ_c1 z hz).le (hΨd_hi z hz) (norm_nonneg a) hε_pos.le
        _ = 2 * ε := by ring
    have h2 : ‖b * starRingEnd ℂ (a - b)‖ ≤ 2 * ε := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hΦd_bound z hz) (hΨ_c1 z hz).le (norm_nonneg _) (by norm_num)
    calc
      ‖(a - b) * starRingEnd ℂ a + b * starRingEnd ℂ (a - b)‖
          ≤ ‖(a - b) * starRingEnd ℂ a‖ + ‖b * starRingEnd ℂ (a - b)‖ := norm_add_le _ _
      _ ≤ 2 * ε + 2 * ε := add_le_add h1 h2
      _ = 4 * ε := by ring
  -- Step 3: Lower bound on `volume Ω` via conformal Jacobian `‖Ψ'‖² ≥ (8/10)²`.
  have hvol_lo : (64 / 100 : ℝ) * Real.pi ≤ (volume Ω).toReal := by
    have h0 := complexMoment_conformal_image hΨ_an hΨ_inj 0
    unfold complexMoment at h0
    simp only [pow_zero, one_mul, setIntegral_const, Complex.real_smul, mul_one] at h0
    have hint_Ψd : IntegrableOn
        (fun x : Euc 2 => ‖deriv Ψ (complexToEuc2.symm x)‖ ^ 2)
        (Metric.ball (0 : Euc 2) 1) volume := by
      have hcont_d : ContinuousOn (deriv Ψ) (Metric.closedBall (0 : ℂ) 1) :=
        continuousOn_deriv_of_analyticOnNhd hΨ_an
      have hcont_x : ContinuousOn (fun x : Euc 2 => ‖deriv Ψ (complexToEuc2.symm x)‖ ^ 2)
          (Metric.closedBall (0 : Euc 2) 1) := by
        have hcomp : ContinuousOn (fun x : Euc 2 => deriv Ψ (complexToEuc2.symm x))
            (Metric.closedBall (0 : Euc 2) 1) :=
          hcont_d.comp complexToEuc2.symm.continuous.continuousOn
            (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
        exact (hcomp.norm).pow 2
      exact (hcont_x.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
        Metric.ball_subset_closedBall
    have hreal : (volume Ω).toReal =
        ∫ x in Metric.ball (0 : Euc 2) 1, ‖deriv Ψ (complexToEuc2.symm x)‖ ^ 2 := by
      apply Complex.ofReal_injective
      have hcomm : ∫ x in Metric.ball (0 : Euc 2) 1,
          ((‖deriv Ψ (complexToEuc2.symm x)‖ ^ 2 : ℝ) : ℂ) =
          ((∫ x in Metric.ball (0 : Euc 2) 1, ‖deriv Ψ (complexToEuc2.symm x)‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_Ψd
      rw [h0, ← hcomm]
      congr 1
      ext x
      rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
    rw [hreal]
    have hconst_int : IntegrableOn (fun _ : Euc 2 => (64 / 100 : ℝ))
        (Metric.ball (0 : Euc 2) 1) volume :=
      integrableOn_of_continuous_of_isBounded Metric.isBounded_ball continuous_const
    have hle : ∫ _ in Metric.ball (0 : Euc 2) 1, (64 / 100 : ℝ) ≤
        ∫ x in Metric.ball (0 : Euc 2) 1, ‖deriv Ψ (complexToEuc2.symm x)‖ ^ 2 := by
      refine MeasureTheory.setIntegral_mono_on hconst_int hint_Ψd
        Metric.isOpen_ball.measurableSet ?_
      intro x hx
      have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
        have hxcl := Metric.ball_subset_closedBall hx
        simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
      have hlo := hΨd_lo _ hzx
      nlinarith
    rw [setIntegral_const, smul_eq_mul, volume_unitBall_euc2_eq_pi, mul_comm] at hle
    exact hle
  -- Step 4: Bound on `complexCentroid Ω`.
  have hM1_bound : ‖complexMoment Ω 1‖ ≤ 12 * Real.pi * ε := by
    have hM1_diff : complexMoment Ω 1 = complexMoment Ω 1 - complexMoment chiralDomain 1 := by
      have h0 : complexMoment chiralDomain 1 = 0 := by
        unfold complexMoment
        simpa [pow_one] using chiralDomain_moment_one
      rw [h0, sub_zero]
    have hpull_Φ1 : complexMoment chiralDomain 1 =
        ∫ x in Metric.ball (0 : Euc 2) 1,
          (chiralPhi (complexToEuc2.symm x)) ^ 1 *
            (deriv chiralPhi (complexToEuc2.symm x) *
              starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))) :=
      complexMoment_conformal_image chiralPhi_analyticOnNhd chiralPhi_injOn 1
    rw [hM1_diff, complexMoment_conformal_image hΨ_an hΨ_inj 1, hpull_Φ1]
    have hcont_Ψ : ContinuousOn (fun x : Euc 2 =>
        (Ψ (complexToEuc2.symm x)) ^ 1 *
          (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))))
        (Metric.closedBall (0 : Euc 2) 1) := by
      have hmaps : MapsTo complexToEuc2.symm (Metric.closedBall (0 : Euc 2) 1)
          (Metric.closedBall (0 : ℂ) 1) :=
        fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hc1 : ContinuousOn Ψ (Metric.closedBall (0 : ℂ) 1) :=
        fun z hz => (hΨ_an z hz).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (deriv Ψ) (Metric.closedBall (0 : ℂ) 1) :=
        continuousOn_deriv_of_analyticOnNhd hΨ_an
      exact ((hc1.comp complexToEuc2.symm.continuous.continuousOn hmaps).pow 1).mul
        ((hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps).mul
          (Complex.conjCLE.continuous.continuousOn.comp
            (hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps) (mapsTo_univ _ _)))
    have hint_Ψ : IntegrableOn (fun x : Euc 2 =>
        (Ψ (complexToEuc2.symm x)) ^ 1 *
          (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))))
        (Metric.ball (0 : Euc 2) 1) volume :=
      (hcont_Ψ.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
        Metric.ball_subset_closedBall
    have hcont_Φ : ContinuousOn (fun x : Euc 2 =>
        (chiralPhi (complexToEuc2.symm x)) ^ 1 *
          (deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))))
        (Metric.closedBall (0 : Euc 2) 1) := by
      have hmaps : MapsTo complexToEuc2.symm (Metric.closedBall (0 : Euc 2) 1)
          (Metric.closedBall (0 : ℂ) 1) :=
        fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hc1 : ContinuousOn chiralPhi (Metric.closedBall (0 : ℂ) 1) :=
        fun z hz => (chiralPhi_analyticOnNhd z hz).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (deriv chiralPhi) (Metric.closedBall (0 : ℂ) 1) :=
        continuousOn_deriv_of_analyticOnNhd chiralPhi_analyticOnNhd
      exact ((hc1.comp complexToEuc2.symm.continuous.continuousOn hmaps).pow 1).mul
        ((hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps).mul
          (Complex.conjCLE.continuous.continuousOn.comp
            (hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps) (mapsTo_univ _ _)))
    have hint_Φ : IntegrableOn (fun x : Euc 2 =>
        (chiralPhi (complexToEuc2.symm x)) ^ 1 *
          (deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))))
        (Metric.ball (0 : Euc 2) 1) volume :=
      (hcont_Φ.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
        Metric.ball_subset_closedBall
    rw [← integral_sub hint_Ψ hint_Φ]
    have hpt : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
        ‖(Ψ (complexToEuc2.symm x)) ^ 1 *
            (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))) -
          (chiralPhi (complexToEuc2.symm x)) ^ 1 *
            (deriv chiralPhi (complexToEuc2.symm x) *
              starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))‖ ≤ 12 * ε := by
      intro x hx
      have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
        have hxcl := Metric.ball_subset_closedBall hx
        simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
      set a := Ψ (complexToEuc2.symm x)
      set b := chiralPhi (complexToEuc2.symm x)
      set ja := deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))
      set jb := deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))
      have hsplit : a ^ 1 * ja - b ^ 1 * jb = (a - b) * ja + b * (ja - jb) := by ring
      rw [hsplit]
      have hja_le : ‖ja‖ ≤ 4 := by
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [hΨd_hi _ hzx, norm_nonneg (deriv Ψ (complexToEuc2.symm x))]
      have h1 : ‖(a - b) * ja‖ ≤ 4 * ε := by
        rw [norm_mul]
        calc ‖a - b‖ * ‖ja‖ ≤ ε * 4 := mul_le_mul (hΨ_c0 _ hzx).le hja_le (norm_nonneg _) hε_pos.le
          _ = 4 * ε := by ring
      have h2 : ‖b * (ja - jb)‖ ≤ 8 * ε := by
        rw [norm_mul]
        calc ‖b‖ * ‖ja - jb‖ ≤ 2 * (4 * ε) :=
              mul_le_mul (hΦ_bound _ hzx) (hjac_diff _ hzx) (norm_nonneg _) (by norm_num)
          _ = 8 * ε := by ring
      calc
        ‖(a - b) * ja + b * (ja - jb)‖ ≤ ‖(a - b) * ja‖ + ‖b * (ja - jb)‖ := norm_add_le _ _
        _ ≤ 4 * ε + 8 * ε := add_le_add h1 h2
        _ = 12 * ε := by ring
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (hs := by
        exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          (isCompact_closedBall (0 : Euc 2) 1).measure_lt_top)
      (C := 12 * ε) hpt (hint_Ψ.sub hint_Φ).aestronglyMeasurable
    rw [volume_unitBall_euc2_eq_pi] at hnorm
    linarith
  set cΩ : ℂ := complexCentroid Ω
  have hcΩ_bound : ‖cΩ‖ ≤ 20 * ε := by
    unfold cΩ complexCentroid
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hvol_pos : 0 < (volume Ω).toReal := by linarith [Real.pi_pos]
    rw [abs_of_pos hvol_pos, inv_mul_eq_div, div_le_iff₀ hvol_pos]
    calc
      ‖complexMoment Ω 1‖ ≤ 12 * Real.pi * ε := hM1_bound
      _ ≤ 20 * ε * ((64 / 100 : ℝ) * Real.pi) := by nlinarith [Real.pi_pos, hε_pos]
      _ ≤ 20 * ε * (volume Ω).toReal := mul_le_mul_of_nonneg_left hvol_lo (by positivity)
  -- Step 5: General perturbation bound on centered moments `k ∈ {3, 5}`.
  have hcentered_diff : ∀ k : ℕ, k ≤ 5 →
      ‖centeredMoment Ω k - complexMoment chiralDomain k‖ < δ := by
    intro k hk
    -- Express `centeredMoment Ω k` via conformal change of variables on the unit disk.
    have hpull_c : centeredMoment Ω k =
        ∫ x in Metric.ball (0 : Euc 2) 1,
          (Ψ (complexToEuc2.symm x) - cΩ) ^ k *
            (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))) := by
      let F : Euc 2 → Euc 2 := fun x => complexToEuc2 (Ψ (complexToEuc2.symm x))
      have hF_img : F '' Metric.ball (0 : Euc 2) 1 = Ω := by
        ext y
        simp only [Ω, Set.mem_image, Metric.mem_ball, dist_zero_right, F]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨complexToEuc2.symm x, by simpa using hx, rfl⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨complexToEuc2 z, by simpa [norm_complexToEuc2] using hz, by simp⟩
      have hF_fd : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
          HasFDerivWithinAt F (conformalMapDeriv (deriv Ψ (complexToEuc2.symm x)))
            (Metric.ball (0 : Euc 2) 1) x := by
        intro x hx
        have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
          have hxcl := Metric.ball_subset_closedBall hx
          simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
        have h1 := hasFDerivAt_conformalEuc2 (hΨ_an _ hzx).differentiableAt.hasDerivAt
        simpa [F, complexToEuc2.apply_symm_apply] using h1.hasFDerivWithinAt
      have hF_inj : Set.InjOn F (Metric.ball (0 : Euc 2) 1) := by
        intro x₁ hx₁ x₂ hx₂ hEq
        have hz₁ : complexToEuc2.symm x₁ ∈ Metric.closedBall (0 : ℂ) 1 := by
          have h1 := Metric.ball_subset_closedBall hx₁
          simpa [Metric.mem_closedBall, dist_zero_right] using h1
        have hz₂ : complexToEuc2.symm x₂ ∈ Metric.closedBall (0 : ℂ) 1 := by
          have h2 := Metric.ball_subset_closedBall hx₂
          simpa [Metric.mem_closedBall, dist_zero_right] using h2
        exact complexToEuc2.symm.injective (hΨ_inj hz₁ hz₂ (complexToEuc2.injective hEq))
      unfold centeredMoment
      rw [← hF_img,
        MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
          Metric.isOpen_ball.measurableSet hF_fd hF_inj]
      refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet ?_
      intro x _
      dsimp only [F, cΩ]
      rw [det_conformalMapDeriv, abs_of_nonneg (sq_nonneg _), Complex.real_smul,
        complexToEuc2.symm_apply_apply]
      have hjac : ((‖deriv Ψ (complexToEuc2.symm x)‖ ^ 2 : ℝ) : ℂ) =
          deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_abs, ← Complex.norm_eq_abs]
      rw [hjac, mul_comm]
      have himg_eq : (fun x : Euc 2 => complexToEuc2 (Ψ (complexToEuc2.symm x))) '' Metric.ball (0 : Euc 2) 1 = Ω :=
        hF_img
      rw [himg_eq]
    have hpull_Φk : complexMoment chiralDomain k =
        ∫ x in Metric.ball (0 : Euc 2) 1,
          (chiralPhi (complexToEuc2.symm x)) ^ k *
            (deriv chiralPhi (complexToEuc2.symm x) *
              starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))) :=
      complexMoment_conformal_image chiralPhi_analyticOnNhd chiralPhi_injOn k
    rw [hpull_c, hpull_Φk]
    have hmaps : MapsTo complexToEuc2.symm (Metric.closedBall (0 : Euc 2) 1)
        (Metric.closedBall (0 : ℂ) 1) :=
      fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hint_Ψc : IntegrableOn (fun x : Euc 2 =>
        (Ψ (complexToEuc2.symm x) - cΩ) ^ k *
          (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))))
        (Metric.ball (0 : Euc 2) 1) volume := by
      have hc1 : ContinuousOn Ψ (Metric.closedBall (0 : ℂ) 1) :=
        fun z hz => (hΨ_an z hz).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (deriv Ψ) (Metric.closedBall (0 : ℂ) 1) :=
        continuousOn_deriv_of_analyticOnNhd hΨ_an
      have hcont : ContinuousOn (fun x : Euc 2 =>
          (Ψ (complexToEuc2.symm x) - cΩ) ^ k *
            (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))))
          (Metric.closedBall (0 : Euc 2) 1) :=
        (((hc1.comp complexToEuc2.symm.continuous.continuousOn hmaps).sub continuousOn_const).pow k).mul
          ((hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps).mul
            (Complex.conjCLE.continuous.continuousOn.comp
              (hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps) (mapsTo_univ _ _)))
      exact (hcont.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
        Metric.ball_subset_closedBall
    have hint_Φk : IntegrableOn (fun x : Euc 2 =>
        (chiralPhi (complexToEuc2.symm x)) ^ k *
          (deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))))
        (Metric.ball (0 : Euc 2) 1) volume := by
      have hc1 : ContinuousOn chiralPhi (Metric.closedBall (0 : ℂ) 1) :=
        fun z hz => (chiralPhi_analyticOnNhd z hz).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn (deriv chiralPhi) (Metric.closedBall (0 : ℂ) 1) :=
        continuousOn_deriv_of_analyticOnNhd chiralPhi_analyticOnNhd
      have hcont : ContinuousOn (fun x : Euc 2 =>
          (chiralPhi (complexToEuc2.symm x)) ^ k *
            (deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))))
          (Metric.closedBall (0 : Euc 2) 1) :=
        ((hc1.comp complexToEuc2.symm.continuous.continuousOn hmaps).pow k).mul
          ((hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps).mul
            (Complex.conjCLE.continuous.continuousOn.comp
              (hc2.comp complexToEuc2.symm.continuous.continuousOn hmaps) (mapsTo_univ _ _)))
      exact (hcont.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
        Metric.ball_subset_closedBall
    rw [← integral_sub hint_Ψc hint_Φk]
    have hpt : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
        ‖(Ψ (complexToEuc2.symm x) - cΩ) ^ k *
            (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))) -
          (chiralPhi (complexToEuc2.symm x)) ^ k *
            (deriv chiralPhi (complexToEuc2.symm x) *
              starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x)))‖ ≤ 300000 * ε := by
      intro x hx
      have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
        have hxcl := Metric.ball_subset_closedBall hx
        simpa [Metric.mem_closedBall, dist_zero_right] using hxcl
      set a := Ψ (complexToEuc2.symm x) - cΩ
      set b := chiralPhi (complexToEuc2.symm x)
      set ja := deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))
      set jb := deriv chiralPhi (complexToEuc2.symm x) * starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))
      have ha_le : ‖a‖ ≤ 5 := by
        have h1 := norm_sub_le (Ψ (complexToEuc2.symm x)) cΩ
        linarith [hΨ_bound _ hzx, hcΩ_bound, hε_le_tenth]
      have hb_le : ‖b‖ ≤ 5 := le_trans (hΦ_bound _ hzx) (by norm_num)
      have hab_le : ‖a - b‖ ≤ 21 * ε := by
        have hrew : a - b = (Ψ (complexToEuc2.symm x) - chiralPhi (complexToEuc2.symm x)) - cΩ := by
          dsimp only [a, b]; ring
        rw [hrew]
        have h1 := norm_sub_le (Ψ (complexToEuc2.symm x) - chiralPhi (complexToEuc2.symm x)) cΩ
        linarith [hΨ_c0 _ hzx, hcΩ_bound]
      have hpow_diff : ‖a ^ k - b ^ k‖ ≤ 5 * 5 ^ 4 * (21 * ε) := by
        have h1 := norm_pow_sub_pow_le a b 5 ha_le hb_le k
        have hk_le : (k : ℝ) ≤ 5 := by exact_mod_cast hk
        have hpow_le : (5 : ℝ) ^ (k - 1) ≤ (5 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hcoef : (k : ℝ) * (5 : ℝ) ^ (k - 1) ≤ 5 * (5 : ℝ) ^ 4 :=
          mul_le_mul hk_le hpow_le (by positivity) (by norm_num)
        exact le_trans h1 (mul_le_mul hcoef hab_le (norm_nonneg _) (by positivity))
      have hja_le : ‖ja‖ ≤ 4 := by
        rw [norm_mul, RCLike.norm_conj]
        nlinarith [hΨd_hi _ hzx, norm_nonneg (deriv Ψ (complexToEuc2.symm x))]
      have hbk_le : ‖b ^ k‖ ≤ 32 := by
        rw [norm_pow]
        calc
          ‖b‖ ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg b) (hΦ_bound _ hzx) k
          _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hk
          _ = 32 := by norm_num
      have hsplit : a ^ k * ja - b ^ k * jb = (a ^ k - b ^ k) * ja + b ^ k * (ja - jb) := by ring
      rw [hsplit]
      have h1 : ‖(a ^ k - b ^ k) * ja‖ ≤ (5 * 5 ^ 4 * (21 * ε)) * 4 := by
        rw [norm_mul]
        exact mul_le_mul hpow_diff hja_le (norm_nonneg _) (by positivity)
      have h2 : ‖b ^ k * (ja - jb)‖ ≤ 32 * (4 * ε) := by
        rw [norm_mul]
        exact mul_le_mul hbk_le (hjac_diff _ hzx) (norm_nonneg _) (by norm_num)
      calc
        ‖(a ^ k - b ^ k) * ja + b ^ k * (ja - jb)‖
            ≤ ‖(a ^ k - b ^ k) * ja‖ + ‖b ^ k * (ja - jb)‖ := norm_add_le _ _
        _ ≤ (5 * 5 ^ 4 * (21 * ε)) * 4 + 32 * (4 * ε) := add_le_add h1 h2
        _ ≤ 300000 * ε := by linarith
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := volume) (hs := by
        exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
          (isCompact_closedBall (0 : Euc 2) 1).measure_lt_top)
      (C := 300000 * ε) hpt (hint_Ψc.sub hint_Φk).aestronglyMeasurable
    rw [volume_unitBall_euc2_eq_pi] at hnorm
    calc
      ‖∫ x in Metric.ball (0 : Euc 2) 1,
          ((Ψ (complexToEuc2.symm x) - cΩ) ^ k *
              (deriv Ψ (complexToEuc2.symm x) * starRingEnd ℂ (deriv Ψ (complexToEuc2.symm x))) -
            (chiralPhi (complexToEuc2.symm x)) ^ k *
              (deriv chiralPhi (complexToEuc2.symm x) *
                starRingEnd ℂ (deriv chiralPhi (complexToEuc2.symm x))))‖
          ≤ 300000 * ε * Real.pi := hnorm
      _ < C * ε := by
          dsimp only [C]
          nlinarith [Real.pi_pos, hε_pos]
      _ ≤ δ := by
          have := mul_le_mul_of_nonneg_left hε_le_del hC_pos.le
          rwa [mul_div_cancel₀ _ hC_pos.ne'] at this
  have h3_near : ‖centeredMoment Ω 3 - z₃₀‖ < δ := by
    have hM3 : complexMoment chiralDomain 3 = z₃₀ := chiralDomain_moment_three
    simpa [hM3] using hcentered_diff 3 (by norm_num)
  have h5_near : ‖centeredMoment Ω 5 - z₅₀‖ < δ := by
    have hM5 : complexMoment chiralDomain 5 = z₅₀ := chiralDomain_moment_five
    simpa [hM5] using hcentered_diff 5 (by norm_num)
  have hsym := hnear Ω hΩ_c2.1.2.2.1 hΩ_vol_pos h3_near h5_near
  exact ⟨hΩ_c2, hsym.1, hsym.2, hΩ_fr⟩

end OpenBallPerturbationStability

end PompeiuMathlib
