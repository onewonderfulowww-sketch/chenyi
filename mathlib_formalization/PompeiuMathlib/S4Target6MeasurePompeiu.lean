import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular

/-!
# S4 Module: Unconditional Proof of Part I Target 6 (`Target_FiniteMeasurePompeiu`) & Full Signed `L¹` / Finite Measure Fourier Pompeiu Theorem

This module resolves Part I **Target 6** (`ChallengeSpecs.Target_FiniteMeasurePompeiu`)
unconditionally inside Mathlib 4 and proves the complete harmonic-analysis Theorem B2a.1 for
both signed `L¹(ℝ^d)` functions and finite positive/signed Borel measures:

1. **Unconditional Proof of Part I Target 6 (`target6_finite_measure_pompeiu`)**:
   - Defines pure Euclidean translations `RigidMotion.translation b` and proves they are
     orientation-preserving (`det id = 1`).
   - Proves `open_nonempty_hasPositiveFiniteMeasurePompeiuProperty`: for every dimension `d`
     and every open nonempty set `Ω ⊂ ℝ^d`, every finite positive Borel measure `ν` vanishing
     on all orientation-preserving rigid-motion images `σ(Ω)` must be the zero measure `ν = 0`
     (by covering `ℝ^d` with countably many translates `(q - x₀) + Ω` over a countable dense
     subset `D ⊂ ℝ^d`).
   - Discharges the exact unweakened challenge specification
     `ChallengeSpecs.Target_FiniteMeasurePompeiu d` for EVERY dimension `d : ℕ` (note: Target 6 is
     the lightest, measure-theoretic covering target among the 7 Part I targets, whereas Sections
     2–4 below establish the genuinely Fourier-analytic signed `L¹` and signed finite Borel measure
     Pompeiu theorems).

2. **Entire Analyticity & Dense Non-Vanishing of `fourierChar Ω` (`differentiable_fourierCharRay`,
   `fourierChar_nonzero_dense`)**:
   - For every open, nonempty, bounded `Ω ⊂ ℝ^d`, `fourierChar Ω 0 = (volume Ω).toReal ≠ 0`.
   - For every frequency vector `ξ : Euc d`, the complexified 1D ray function
     `fourierCharRay Ω ξ z = ∫ x in Ω, exp(-i z ⟪ξ, x⟫)` is entire holomorphic
     (`Differentiable ℂ` / `IsEntireComplex`) by differentiation under the integral sign
     (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
   - Applying the complex identity theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`)
     along rays proves that `{ξ : Euc d | fourierChar Ω ξ ≠ 0}` is dense in `Euc d`.

3. **Signed `L¹(ℝ^d)` Universal Pompeiu Theorem (`l1_pompeiu_fourier_product_zero`,
   `signed_l1_fourier_identically_zero`, `signed_l1_universal_pompeiu_ae`,
   `signed_l1_continuous_universal_pompeiu`)**:
   - Defines `eucFourier f ξ = ∫ x, exp(-i ⟪ξ, x⟫) f(x)` and establishes its exact scaling
     equivalence with Mathlib's `Real.fourierIntegral` (`𝓕 f`).
   - Proves via Fubini's theorem that for any `f ∈ L¹(ℝ^d)` whose translation Pompeiu integrals
     over bounded `Ω` vanish, `eucFourier f ξ * fourierChar Ω (-ξ) = 0` for all `ξ`.
   - Combines continuity of `eucFourier f` with `fourierChar_nonzero_dense` to force
     `eucFourier f ≡ 0` (and `𝓕 f ≡ 0`).
   - Proves `L¹` Fourier uniqueness via Gaussian mollification (`Real.tendsto_integral_gaussian_smul'`),
     `VectorFourier.integral_fourierIntegral_smul_eq_flip`, compactly supported `L¹` approximation
     (`Integrable.exists_hasCompactSupport_integral_sub_le`), Tonelli's theorem, and Fatou's lemma,
     yielding unconditionally `f =ᵐ[volume] 0`, and `∀ x, f x = 0` when `f` is continuous.

4. **Finite Borel Measure Fourier & Uniqueness Theorem (`signed_measure_fourier_eq_of_pompeiu_eq`,
   `finite_measure_eq_of_fourier_eq`, `finite_measure_eq_of_pompeiu_eq`)**:
   - Proves that if two finite positive Borel measures `ν₁, ν₂` on `ℝ^d` assign equal mass to
     every translate `b + Ω` of a bounded open nonempty set `Ω`, then their Fourier transforms
     agree everywhere (`∀ ξ, ∫ x, exp(-i ⟪ξ, x⟫) ∂ν₁ = ∫ x, exp(-i ⟪ξ, x⟫) ∂ν₂`), and in fact
     `ν₁ = ν₂` (via Gaussian mollification, compact distance-cutoff approximation, and Borel
     measure regularity). Equivalently, every signed finite Borel measure `μ = ν₁ - ν₂` with
     vanishing Pompeiu translates over `Ω` vanishes identically.

## References
- L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  Ann. Inst. Fourier 23(3) (1973), 125–154.
- S. A. Williams, *A partial solution of the Pompeiu problem*,
  Math. Ann. 223 (1976), 183–190.
- L. Zalcman, *A bibliographic survey of the Pompeiu problem*,
  in *Approximation by Solutions of Partial Differential Equations* (Kluwer, 1992), 185–194.
- Monograph Theorem B2a.1 (universal finite Radon measure & `L¹` Pompeiu property).

All theorems in this file are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace FourierTransform ENNReal

/-! ## 1. Translations & Unconditional Proof of Part I Target 6 -/

namespace RigidMotion

/-- Pure translation rigid motion `x ↦ x + b` on `Euc d`. -/
noncomputable def translation {d : ℕ} (b : Euc d) : RigidMotion d where
  linear := LinearIsometryEquiv.refl ℝ (Euc d)
  shift := b

@[simp]
lemma apply_translation {d : ℕ} (b x : Euc d) :
    (RigidMotion.translation b).apply x = x + b := rfl

lemma image_translation {d : ℕ} (b : Euc d) (Ω : Set (Euc d)) :
    (RigidMotion.translation b).image Ω = (fun x : Euc d => x + b) '' Ω := rfl

/-- Every pure translation is orientation-preserving (`det id = 1`). -/
theorem translation_isOrientationPreserving {d : ℕ} (b : Euc d) :
    (RigidMotion.translation b).IsOrientationPreserving := by
  change LinearMap.det (LinearIsometryEquiv.refl ℝ (Euc d)).toLinearMap = 1
  exact LinearMap.det_id

end RigidMotion

/--
**Universal Positive Finite Measure Pompeiu Property for Open Nonempty Sets**:
In every dimension `d`, every open nonempty set `Ω ⊂ ℝ^d` satisfies
`HasPositiveFiniteMeasurePompeiuProperty Ω`: any finite positive Borel measure `ν` assigning
measure `0` to every orientation-preserving rigid-motion image `σ(Ω)` (in fact, even just to
every translate `b + Ω`) must be the zero measure `ν = 0`.
-/
theorem open_nonempty_hasPositiveFiniteMeasurePompeiuProperty {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    HasPositiveFiniteMeasurePompeiuProperty Ω := by
  intro ν _ hvanish
  rcases hne with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r, hr, hball⟩
  rcases TopologicalSpace.exists_countable_dense (Euc d) with ⟨D, hD_count, hD_dense⟩
  have hcov : (Set.univ : Set (Euc d)) ⊆
      ⋃ q ∈ D, (RigidMotion.translation (q - x₀)).image Ω := by
    intro y _
    rcases hD_dense.inter_open_nonempty (Metric.ball y r) Metric.isOpen_ball
        ⟨y, Metric.mem_ball_self hr⟩ with ⟨q, hq_ball, hq_D⟩
    refine Set.mem_iUnion₂.mpr ⟨q, hq_D, ?_⟩
    refine ⟨y - (q - x₀), hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - (q - x₀) - x₀ = -(q - y) := by abel
      rw [hsub, norm_neg, ← dist_eq_norm]
      exact Metric.mem_ball.mp hq_ball
    · simp [RigidMotion.apply_translation]
  have hunion_null : ν (⋃ q ∈ D, (RigidMotion.translation (q - x₀)).image Ω) = 0 := by
    rw [measure_biUnion_null_iff hD_count]
    intro q _
    exact hvanish (RigidMotion.translation (q - x₀))
      (RigidMotion.translation_isOrientationPreserving (q - x₀))
  have huniv_null : ν Set.univ = 0 := measure_mono_null hcov hunion_null
  exact Measure.measure_univ_eq_zero.mp huniv_null

/--
**Unconditional Proof of Part I Target 6 (`ChallengeSpecs.Target_FiniteMeasurePompeiu`)**:
For every dimension `d : ℕ`, every bounded open connected domain `Ω ⊂ ℝ^d` with connected
exterior (`IsBoundedDomain Ω`) satisfies `HasPositiveFiniteMeasurePompeiuProperty Ω`.

*Difficulty note*: Among the 7 Part I targets, this positive-measure target is the lightest
measure-theoretic corollary (requiring only countable dense translation covering of `ℝ^d`),
whereas the genuinely Fourier-analytic **signed** finite Borel measure uniqueness theorem
(`finite_measure_eq_of_pompeiu_eq`) and **signed** `L¹(ℝ^d)` Pompeiu theorem
(`signed_l1_universal_pompeiu_ae`) are proved in Sections 2–4 below.
-/
theorem target6_finite_measure_pompeiu (d : ℕ) :
    ChallengeSpecs.Target_FiniteMeasurePompeiu d :=
  fun _ hdom => open_nonempty_hasPositiveFiniteMeasurePompeiuProperty hdom.1 hdom.2.1

/-! ## 2. Entire Analyticity & Dense Non-Vanishing of `fourierChar Ω` -/

private lemma volume_lt_top_of_bounded {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) : volume Ω < ⊤ :=
  hbdd.measure_lt_top

/-- At frequency `0`, `fourierChar Ω 0` equals the Lebesgue volume `(volume Ω).toReal`. -/
theorem fourierChar_zero_eq_volume {d : ℕ} (Ω : Set (Euc d)) :
    fourierChar Ω 0 = ((volume Ω).toReal : ℂ) := by
  unfold fourierChar
  simp [setIntegral_const]

/-- For every open, nonempty, bounded set `Ω ⊂ ℝ^d`, `fourierChar Ω 0 ≠ 0`. -/
theorem fourierChar_zero_ne_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    fourierChar Ω 0 ≠ 0 := by
  rw [fourierChar_zero_eq_volume]
  have hpos : 0 < volume Ω := hopen.measure_pos volume hne
  have htop : volume Ω ≠ ⊤ := (volume_lt_top_of_bounded hbdd).ne
  have hrpos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' htop
  exact Complex.ofReal_ne_zero.mpr hrpos.ne'

/-- Complexified 1D ray function `z ↦ ∫ x in Ω, exp(-i z ⟪ξ, x⟫)` along frequency direction `ξ`. -/
noncomputable def fourierCharRay {d : ℕ} (Ω : Set (Euc d)) (ξ : Euc d) (z : ℂ) : ℂ :=
  ∫ x in Ω, Complex.exp (-Complex.I * z * (⟪ξ, x⟫ : ℂ))

/-- On the real axis, `fourierCharRay Ω ξ (t : ℂ) = fourierChar Ω (t • ξ)`. -/
theorem fourierCharRay_ofReal {d : ℕ} (Ω : Set (Euc d)) (ξ : Euc d) (t : ℝ) :
    fourierCharRay Ω ξ (t : ℂ) = fourierChar Ω (t • ξ) := by
  unfold fourierCharRay fourierChar
  congr 1
  ext x
  rw [real_inner_smul_left, Complex.ofReal_mul]
  ring_nf

/-- At `z = 0`, `fourierCharRay Ω ξ 0 = fourierChar Ω 0`. -/
theorem fourierCharRay_zero {d : ℕ} (Ω : Set (Euc d)) (ξ : Euc d) :
    fourierCharRay Ω ξ 0 = fourierChar Ω 0 := by
  have h := fourierCharRay_ofReal Ω ξ 0
  simpa using h

/--
**Entire Differentiability of Complexified Ray Fourier Transform**:
For every bounded set `Ω ⊂ ℝ^d` and every `ξ : Euc d`, `fourierCharRay Ω ξ : ℂ → ℂ` is entire
holomorphic (`Differentiable ℂ`).
-/
theorem differentiable_fourierCharRay {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    Differentiable ℂ (fourierCharRay Ω ξ) := by
  intro z₀
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using volume_lt_top_of_bounded hbdd⟩
  rcases hbdd.subset_closedBall (0 : Euc d) with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : Euc d) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hae_norm : ∀ᵐ x ∂(volume.restrict Ω), ‖x‖ ≤ R := by
    rw [ae_iff]
    have hsub : {x : Euc d | ¬ ‖x‖ ≤ R} ∩ Ω = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hnot hx
      have hx_ball : x ∈ Metric.closedBall (0 : Euc d) R := hΩ_sub hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx_ball
      exact hnot hx_ball
    have hmeas_set : MeasurableSet {x : Euc d | ¬ ‖x‖ ≤ R} :=
      (isClosed_le continuous_norm continuous_const).measurableSet.compl
    rw [Measure.restrict_apply hmeas_set, hsub, measure_empty]
  let F : ℂ → Euc d → ℂ := fun z x => Complex.exp (-Complex.I * z * (⟪ξ, x⟫ : ℂ))
  let F' : ℂ → Euc d → ℂ :=
    fun z x => (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Complex.exp (-Complex.I * z * (⟪ξ, x⟫ : ℂ))
  set C : ℝ := (‖ξ‖ * R) * Real.exp ((‖z₀‖ + 1) * (‖ξ‖ * R))
  have hcontF : ∀ z : ℂ, Continuous (F z) := fun z =>
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hcontF' : Continuous (F' z₀) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))).mul
      (hcontF z₀)
  have hF_int : Integrable (F z₀) (volume.restrict Ω) := by
    refine (integrable_const (Real.exp (‖z₀‖ * (‖ξ‖ * R)))).mono' (hcontF z₀).aestronglyMeasurable ?_
    filter_upwards [hae_norm] with x hx
    simp only [F, Complex.norm_eq_abs, Complex.abs_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-Complex.I * z₀ * (⟪ξ, x⟫ : ℂ)).re
          ≤ ‖-Complex.I * z₀ * (⟪ξ, x⟫ : ℂ)‖ := by
            rw [Complex.norm_eq_abs]; exact Complex.re_le_abs _
      _ = ‖z₀‖ * |⟪ξ, x⟫| := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs]
      _ ≤ ‖z₀‖ * (‖ξ‖ * ‖x‖) := by
            gcongr
            exact abs_real_inner_le_norm ξ x
      _ ≤ ‖z₀‖ * (‖ξ‖ * R) := by gcongr
  have h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ C := by
    filter_upwards [hae_norm] with x hx z hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        calc
          ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      linarith
    have hinner : |⟪ξ, x⟫| ≤ ‖ξ‖ * R :=
      (abs_real_inner_le_norm ξ x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg ξ))
    have hre : (-Complex.I * z * (⟪ξ, x⟫ : ℂ)).re ≤ (‖z₀‖ + 1) * (‖ξ‖ * R) := by
      calc
        (-Complex.I * z * (⟪ξ, x⟫ : ℂ)).re
            ≤ ‖-Complex.I * z * (⟪ξ, x⟫ : ℂ)‖ := by
              rw [Complex.norm_eq_abs]; exact Complex.re_le_abs _
        _ = ‖z‖ * |⟪ξ, x⟫| := by
              rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs]
        _ ≤ (‖z₀‖ + 1) * (‖ξ‖ * R) :=
            mul_le_mul hz_norm hinner (abs_nonneg _) (by positivity)
    simp only [F', norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, C]
    have hexp_bound : ‖Complex.exp (-Complex.I * z * (⟪ξ, x⟫ : ℂ))‖ ≤
        Real.exp ((‖z₀‖ + 1) * (‖ξ‖ * R)) := by
      rw [Complex.norm_eq_abs, Complex.abs_exp]
      exact Real.exp_le_exp.mpr hre
    exact mul_le_mul hinner hexp_bound (norm_nonneg _) (by positivity)
  have h_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w x) (F' z x) z := by
    refine Eventually.of_forall fun x z _ => ?_
    have hlin : HasDerivAt (fun w : ℂ => -Complex.I * w * (⟪ξ, x⟫ : ℂ))
        (-Complex.I * (⟪ξ, x⟫ : ℂ)) z := by
      have h1 := ((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (⟪ξ, x⟫ : ℂ)
      simpa using h1
    have hexp := hlin.cexp
    simpa [F, F', mul_comm] using hexp
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := (1 : ℝ)) zero_lt_one
    (Eventually.of_forall fun z => (hcontF z).aestronglyMeasurable) hF_int
    hcontF'.aestronglyMeasurable h_bound (integrable_const C) h_diff
  exact hres.2.differentiableAt

/-- `fourierCharRay Ω ξ` satisfies `IsEntireComplex`. -/
theorem isEntireComplex_fourierCharRay {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    IsEntireComplex (fourierCharRay Ω ξ) :=
  differentiable_fourierCharRay hbdd ξ

/--
**Dense Non-Vanishing of the Characteristic Fourier Transform (`fourierChar_nonzero_dense`)**:
For every open, nonempty, bounded set `Ω ⊂ ℝ^d`, the non-vanishing locus
`{ξ : Euc d | fourierChar Ω ξ ≠ 0}` is dense in `Euc d`.
-/
theorem fourierChar_nonzero_dense {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    Dense {ξ : Euc d | fourierChar Ω ξ ≠ 0} := by
  rw [Metric.dense_iff]
  intro ξ₀ ε hε
  by_contra hno
  push_neg at hno
  have hzero_ball : ∀ ξ ∈ Metric.ball ξ₀ ε, fourierChar Ω ξ = 0 := by
    intro ξ hξ
    by_contra hne0
    have hmem : ξ ∈ Metric.ball ξ₀ ε ∩ {ξ : Euc d | fourierChar Ω ξ ≠ 0} := ⟨hξ, hne0⟩
    rw [hno] at hmem
    exact hmem
  by_cases hξ₀ : ξ₀ = 0
  · subst hξ₀
    exact fourierChar_zero_ne_zero hopen hne hbdd
      (hzero_ball 0 (Metric.mem_ball_self hε))
  · have hnorm_pos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀
    set δ : ℝ := ε / ‖ξ₀‖
    have hδ_pos : 0 < δ := div_pos hε hnorm_pos
    have hray_analytic : AnalyticOnNhd ℂ (fourierCharRay Ω ξ₀) Set.univ :=
      fun z _ => (differentiable_fourierCharRay hbdd ξ₀).analyticAt z
    have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), fourierCharRay Ω ξ₀ z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [Metric.mem_nhdsWithin_iff] at hU
      rcases hU with ⟨r, hr, hUsub⟩
      set s : ℝ := min (r / 2) (δ / 2)
      have hs_pos : 0 < s := lt_min (half_pos hr) (half_pos hδ_pos)
      have hs_lt_r : s < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
      refine ⟨((1 + s : ℝ) : ℂ), hUsub ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : ((1 + s : ℝ) : ℂ) - (1 : ℂ) = (s : ℂ) := by push_cast; ring
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
        exact hs_lt_r
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have hr_eq : (1 + s : ℝ) = 1 := by exact_mod_cast heq
        linarith
      · rw [fourierCharRay_ofReal]
        apply hzero_ball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsmul : (1 + s) • ξ₀ - ξ₀ = s • ξ₀ := by
          rw [add_smul, one_smul, add_sub_cancel_left]
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
        calc
          s * ‖ξ₀‖ < δ * ‖ξ₀‖ := mul_lt_mul_of_pos_right hs_lt_δ hnorm_pos
          _ = ε := div_mul_cancel₀ ε hnorm_pos.ne'
    have hident : Set.EqOn (fourierCharRay Ω ξ₀) 0 Set.univ :=
      hray_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ (1 : ℂ)) hfreq
    have h0 : fourierChar Ω 0 = 0 := by
      rw [← fourierCharRay_zero Ω ξ₀]
      exact hident (Set.mem_univ (0 : ℂ))
    exact fourierChar_zero_ne_zero hopen hne hbdd h0

/-! ## 3. Euclidean Fourier Transform, Continuity & `L¹` Uniqueness -/

/-- Standard Euclidean complex Fourier transform `f̂(ξ) = ∫ x, exp(-i ⟪ξ, x⟫) * f x`. -/
noncomputable def eucFourier {d : ℕ} (f : Euc d → ℂ) (ξ : Euc d) : ℂ :=
  ∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * f x

/-- Exact scaling bridge from Mathlib's `Real.fourierIntegral` (`𝓕 f`) to `eucFourier`. -/
theorem real_fourierIntegral_eq_eucFourier {d : ℕ} (f : Euc d → ℂ) (w : Euc d) :
    Real.fourierIntegral f w = eucFourier f ((2 * Real.pi) • w) := by
  rw [Real.fourierIntegral_eq']
  unfold eucFourier
  congr 1
  ext x
  rw [smul_eq_mul, real_inner_smul_left, real_inner_comm w x]
  congr 2
  push_cast
  ring

/-- Exact inverse scaling bridge from `eucFourier` to Mathlib's `Real.fourierIntegral` (`𝓕 f`). -/
theorem eucFourier_eq_real_fourierIntegral {d : ℕ} (f : Euc d → ℂ) (ξ : Euc d) :
    eucFourier f ξ = Real.fourierIntegral f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [real_fourierIntegral_eq_eucFourier, smul_smul,
    mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- Continuity of `eucFourier f` for every `f ∈ L¹(Euc d, ℂ)` via dominated convergence. -/
theorem continuous_eucFourier {d : ℕ} {f : Euc d → ℂ} (hf : Integrable f volume) :
    Continuous (eucFourier f) := by
  refine continuous_of_dominated
    (F := fun ξ x => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * f x)
    (bound := fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · intro ξ
    have hcont : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro ξ
    refine Eventually.of_forall fun x => ?_
    have heq : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine Eventually.of_forall fun x => ?_
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))).mul continuous_const

/-- Normalized real Gaussian approximation-to-the-identity kernel on `Euc d`. -/
private noncomputable def gaussKernel {d : ℕ} (c : ℝ) (u : Euc d) : ℝ :=
  (Real.pi * c) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 * c) * ‖u‖ ^ 2)

private lemma gaussKernel_nonneg {d : ℕ} {c : ℝ} (hc : 0 < c) (u : Euc d) :
    0 ≤ gaussKernel c u := by
  unfold gaussKernel
  positivity

private lemma gaussKernel_le {d : ℕ} {c : ℝ} (hc : 0 < c) (u : Euc d) :
    gaussKernel c u ≤ (Real.pi * c) ^ ((d : ℝ) / 2) := by
  unfold gaussKernel
  have hexp : Real.exp (-(Real.pi ^ 2 * c) * ‖u‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpos : 0 ≤ Real.pi ^ 2 * c * ‖u‖ ^ 2 := by positivity
    linarith
  calc
    (Real.pi * c) ^ ((d : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 * c) * ‖u‖ ^ 2)
        ≤ (Real.pi * c) ^ ((d : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.pi * c) ^ ((d : ℝ) / 2) := mul_one _

private lemma integrable_gaussKernel {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (gaussKernel (d := d) c) (volume : Measure (Euc d)) := by
  unfold gaussKernel
  have hb_re : 0 < (((Real.pi ^ 2 * c : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    positivity
  have hint_c := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc d) hb_re 0 0
  have hre_eq : (fun u : Euc d =>
      (Complex.exp (-((Real.pi ^ 2 * c : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 + 0 * (⟪(0 : Euc d), u⟫ : ℂ))).re) =
      fun u : Euc d => Real.exp (-(Real.pi ^ 2 * c) * ‖u‖ ^ 2) := by
    ext u
    simp only [zero_mul, add_zero]
    have hcast : -((Real.pi ^ 2 * c : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 =
        ((-(Real.pi ^ 2 * c) * ‖u‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hre : Integrable (fun u : Euc d => Real.exp (-(Real.pi ^ 2 * c) * ‖u‖ ^ 2)) volume := by
    rw [← hre_eq]
    exact hint_c.re
  exact hre.const_mul _

private lemma gaussKernel_integral_eq_one {d : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫ u : Euc d, gaussKernel c u = 1 := by
  unfold gaussKernel
  rw [integral_mul_left]
  have hb : 0 < Real.pi ^ 2 * c := mul_pos (sq_pos_of_pos Real.pi_pos) hc
  have hint := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euc d) hb
  have hdim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  rw [hdim] at hint
  rw [hint]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hratio : Real.pi / (Real.pi ^ 2 * c) = (Real.pi * c)⁻¹ := by
    field_simp [hpi.ne', hc.ne']
    ring
  rw [hratio, Real.inv_rpow (by positivity), mul_inv_cancel₀ (by positivity)]

private lemma gaussKernel_ofReal_eq_fourier {d : ℕ} {c : ℝ} (hc : 0 < c) (v w : Euc d) :
    (gaussKernel c (v - w) : ℂ) =
      Real.fourierIntegral
        (fun u : Euc d => Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)))
        w := by
  have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact inv_pos.mpr hc
  have h := fourierIntegral_gaussian_innerProductSpace' (V := Euc d) hb v w
  have hdim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  rw [hdim] at h
  have hrew : (fun u : Euc d =>
      Complex.exp (-((c⁻¹ : ℝ) : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) =
      fun u : Euc d =>
        Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) := by
    ext u; simp
  rw [← hrew, h]
  unfold gaussKernel
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (by positivity)]
  congr 1
  · have hdiv : (Real.pi : ℂ) / ((c⁻¹ : ℝ) : ℂ) = ((Real.pi * c : ℝ) : ℂ) := by
      simp [div_eq_mul_inv]
    rw [hdiv]
    push_cast
    rfl
  · congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    field_simp [hc.ne']
    ring

private lemma gaussKernel_ofReal_eq_invers_form {d : ℕ} {c : ℝ} (hc : 0 < c) (v w : Euc d) :
    ((Real.pi * c : ℂ) ^ ((Module.finrank ℝ (Euc d) : ℂ) / 2) *
      Complex.exp (-Real.pi ^ 2 * (c : ℂ) * (‖v - w‖ : ℂ) ^ 2)) =
    (gaussKernel c (v - w) : ℂ) := by
  have hdim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  rw [hdim]
  unfold gaussKernel
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow (by positivity)]
  congr 1
  · push_cast; rfl
  · congr 1
    push_cast
    ring

private lemma integrable_gaussKernel_mul {d : ℕ} {c : ℝ} (hc : 0 < c) (v : Euc d)
    {f : Euc d → ℂ} (hf : Integrable f volume) :
    Integrable (fun w : Euc d => (gaussKernel c (v - w) : ℂ) * f w) volume := by
  have hcont : Continuous (fun w : Euc d => (gaussKernel c (v - w) : ℂ)) := by
    unfold gaussKernel
    refine Complex.continuous_ofReal.comp ?_
    exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)))
  refine (hf.norm.const_mul ((Real.pi * c) ^ ((d : ℝ) / 2))).mono'
    (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hc _)]
  exact mul_le_mul_of_nonneg_right (gaussKernel_le hc _) (norm_nonneg _)

/--
**`L¹` Fourier Uniqueness (`l1_fourier_eq_zero_imp_ae_eq_zero`)**:
If `f : Euc d → ℂ` is integrable (`Integrable f volume`) and its Mathlib Fourier transform
`Real.fourierIntegral f` vanishes identically, then `f =ᵐ[volume] 0`.
-/
theorem l1_fourier_eq_zero_imp_ae_eq_zero {d : ℕ} {f : Euc d → ℂ}
    (hf : Integrable f volume)
    (hhat : ∀ w : Euc d, Real.fourierIntegral f w = 0) :
    f =ᵐ[volume] 0 := by
  -- Step 1: Gaussian convolution of `f` vanishes identically for every `c > 0` and every `v`.
  have hconv_f_zero : ∀ (c : ℝ), 0 < c → ∀ v : Euc d,
      ∫ w : Euc d, (gaussKernel c (v - w) : ℂ) * f w = 0 := by
    intro c hc v
    have hEq : (fun w : Euc d => (gaussKernel c (v - w) : ℂ) * f w) =
        fun w : Euc d =>
          Real.fourierIntegral
            (fun u : Euc d =>
              Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)))
            w • f w := by
      ext w
      rw [smul_eq_mul, gaussKernel_ofReal_eq_fourier hc v w]
    rw [hEq]
    have hJ : Integrable (fun u : Euc d =>
        Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) volume := by
      have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact inv_pos.mpr hc
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc d) hb
        (2 * Real.pi * Complex.I) v
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Euc d))
      Real.continuous_fourierChar continuous_inner hJ hf
    have hflip_inner : (innerₗ (Euc d)).flip = innerₗ (Euc d) := by
      ext x y
      simp only [LinearMap.flip_apply, innerₗ_apply]
      exact real_inner_comm x y
    have hres : ∫ w : Euc d, Real.fourierIntegral
        (fun u : Euc d =>
          Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))) w • f w =
        ∫ u : Euc d,
          Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) •
            Real.fourierIntegral f u := by
      simpa [Real.fourierIntegral, hflip_inner] using hflip
    rw [hres]
    simp [hhat]
  -- Step 2: Show `∫⁻ v, ‖f v‖ₑ ≤ 2 * ε` for every `ε > 0` using compactly supported approximation,
  -- Tonelli's theorem, `Real.tendsto_integral_gaussian_smul'`, and Fatou's lemma.
  have hlint_le : ∀ ε : ℝ, 0 < ε → ∫⁻ v : Euc d, ‖f v‖ₑ ≤ ENNReal.ofReal (2 * ε) := by
    intro ε hε
    rcases hf.exists_hasCompactSupport_integral_sub_le hε with ⟨g, _, hfg_le, hg_cont, hg_int⟩
    let M : ℕ → Euc d → ℂ := fun n v =>
      ∫ w : Euc d, (gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * g w
    have hM_eq_sub : ∀ n : ℕ, ∀ v : Euc d,
        M n v = ∫ w : Euc d, (gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * (g w - f w) := by
      intro n v
      have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := integrable_gaussKernel_mul hc v hg_int
      have h2 := integrable_gaussKernel_mul hc v hf
      have hsub : (fun w : Euc d => (gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * (g w - f w)) =
          fun w => (gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * g w -
            (gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * f w := by
        ext w; ring
      rw [hsub, integral_sub h1 h2, hconv_f_zero ((n : ℝ) + 1) hc v, sub_zero]
    have hM_cont : ∀ n : ℕ, Continuous (M n) := by
      intro n
      have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine continuous_of_dominated
        (F := fun v w => (gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * g w)
        (bound := fun w => (Real.pi * ((n : ℝ) + 1)) ^ ((d : ℝ) / 2) * ‖g w‖) ?_ ?_
        (hg_int.norm.const_mul _) ?_
      · intro v
        exact (integrable_gaussKernel_mul hc v hg_int).aestronglyMeasurable
      · intro v
        refine Eventually.of_forall fun w => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (gaussKernel_nonneg hc _)]
        exact mul_le_mul_of_nonneg_right (gaussKernel_le hc _) (norm_nonneg _)
      · refine Eventually.of_forall fun w => ?_
        unfold gaussKernel
        exact (Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))))).mul
          continuous_const
    have hM_lint_le : ∀ n : ℕ, ∫⁻ v : Euc d, ‖M n v‖ₑ ≤ ENNReal.ofReal ε := by
      intro n
      have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpt : ∀ v : Euc d, ‖M n v‖ₑ ≤
          ∫⁻ w : Euc d, ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (v - w)) * ‖f w - g w‖ₑ := by
        intro v
        rw [hM_eq_sub n v]
        calc
          ‖∫ w : Euc d, (gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * (g w - f w)‖ₑ
              ≤ ∫⁻ w : Euc d, ‖(gaussKernel ((n : ℝ) + 1) (v - w) : ℂ) * (g w - f w)‖ₑ :=
                enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ w : Euc d, ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (v - w)) * ‖f w - g w‖ₑ := by
                refine lintegral_congr fun w => ?_
                rw [enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (gaussKernel_nonneg hc _)]
                congr 1
                rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_sub_rev]
      have hK_meas : Measurable (fun p : Euc d × Euc d =>
          ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (p.1 - p.2))) := by
        unfold gaussKernel
        exact ENNReal.measurable_ofReal.comp
          (measurable_const.mul (Real.measurable_exp.comp
            (measurable_const.mul ((measurable_fst.sub measurable_snd).norm.pow_const 2))))
      have hfg_aem : AEMeasurable (fun w : Euc d => ‖f w - g w‖ₑ) volume :=
        (hf.sub hg_int).aestronglyMeasurable.enorm
      have hprod_aem : AEMeasurable
          (fun p : Euc d × Euc d =>
            ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (p.1 - p.2)) * ‖f p.2 - g p.2‖ₑ)
          (volume.prod volume) :=
        hK_meas.aemeasurable.mul hfg_aem.snd
      have hfg_norm_int : Integrable (fun w : Euc d => ‖f w - g w‖) volume :=
        (hf.sub hg_int).norm
      calc
        ∫⁻ v : Euc d, ‖M n v‖ₑ
            ≤ ∫⁻ v : Euc d, ∫⁻ w : Euc d,
                ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (v - w)) * ‖f w - g w‖ₑ :=
              lintegral_mono hpt
        _ = ∫⁻ w : Euc d, ∫⁻ v : Euc d,
                ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (v - w)) * ‖f w - g w‖ₑ :=
              lintegral_lintegral_swap hprod_aem
        _ = ∫⁻ w : Euc d,
                (∫⁻ v : Euc d, ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (v - w))) *
                  ‖f w - g w‖ₑ := by
              refine lintegral_congr fun w => ?_
              rw [lintegral_mul_const _ (by
                unfold gaussKernel
                exact ENNReal.measurable_ofReal.comp
                  (measurable_const.mul (Real.measurable_exp.comp
                    (measurable_const.mul ((measurable_id.sub measurable_const).norm.pow_const 2)))))]
        _ = ∫⁻ w : Euc d, ‖f w - g w‖ₑ := by
              refine lintegral_congr fun w => ?_
              have hshift : (∫⁻ v : Euc d, ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) (v - w))) =
                  ∫⁻ u : Euc d, ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) u) :=
                lintegral_sub_right_eq_self
                  (fun u => ENNReal.ofReal (gaussKernel ((n : ℝ) + 1) u)) w
              have hK_int : Integrable (gaussKernel (d := d) ((n : ℝ) + 1)) (volume : Measure (Euc d)) :=
                integrable_gaussKernel hc
              rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hK_int
                  (Eventually.of_forall fun u => gaussKernel_nonneg hc u),
                gaussKernel_integral_eq_one hc, ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal (∫ w : Euc d, ‖f w - g w‖) := by
              rw [ofReal_integral_eq_lintegral_ofReal hfg_norm_int
                (Eventually.of_forall fun w => norm_nonneg _)]
              refine lintegral_congr fun w => ?_
              exact (ofReal_norm_eq_enorm _).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hfg_le
    -- Pointwise convergence `M n v → g v` for every `v : Euc d` via Mathlib's `tendsto_integral_gaussian_smul'`.
    have hM_tendsto : ∀ v : Euc d, Tendsto (fun n : ℕ => ‖M n v‖ₑ) atTop (𝓝 ‖g v‖ₑ) := by
      intro v
      have ht := Real.tendsto_integral_gaussian_smul' hg_int (hg_cont.continuousAt (x := v))
      have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
      have hcomp : Tendsto (fun n : ℕ => M n v) atTop (𝓝 (g v)) := by
        refine (ht.comp hnat).congr fun n => ?_
        have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        dsimp only [Function.comp_def, M]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [smul_eq_mul, gaussKernel_ofReal_eq_invers_form hc v w]
      exact hcomp.enorm
    -- Fatou's lemma gives `∫⁻ v, ‖g v‖ₑ ≤ ENNReal.ofReal ε`.
    have hg_lint_le : ∫⁻ v : Euc d, ‖g v‖ₑ ≤ ENNReal.ofReal ε := by
      have hliminf_eq : (fun v : Euc d => ‖g v‖ₑ) =
          fun v : Euc d => liminf (fun n : ℕ => ‖M n v‖ₑ) atTop := by
        ext v
        exact (hM_tendsto v).liminf_eq.symm
      rw [hliminf_eq]
      calc
        ∫⁻ v : Euc d, liminf (fun n : ℕ => ‖M n v‖ₑ) atTop
            ≤ liminf (fun n : ℕ => ∫⁻ v : Euc d, ‖M n v‖ₑ) atTop :=
              lintegral_liminf_le' fun n => (hM_cont n).aestronglyMeasurable.enorm
        _ ≤ ENNReal.ofReal ε :=
              liminf_le_of_frequently_le' (Frequently.of_forall hM_lint_le)
    -- Triangle inequality: `∫⁻ v, ‖f v‖ₑ ≤ ∫⁻ v, ‖f v - g v‖ₑ + ∫⁻ v, ‖g v‖ₑ ≤ 2ε`.
    have htri : ∀ v : Euc d, ‖f v‖ₑ ≤ ‖f v - g v‖ₑ + ‖g v‖ₑ := by
      intro v
      simpa [sub_add_cancel] using enorm_add_le (f v - g v) (g v)
    have hfg_lint_le : ∫⁻ v : Euc d, ‖f v - g v‖ₑ ≤ ENNReal.ofReal ε := by
      have hfg_norm : Integrable (fun w : Euc d => ‖f w - g w‖) volume :=
        (hf.sub hg_int).norm
      have h1 : ∫⁻ v : Euc d, ‖f v - g v‖ₑ = ENNReal.ofReal (∫ v : Euc d, ‖f v - g v‖) := by
        rw [ofReal_integral_eq_lintegral_ofReal hfg_norm
          (Eventually.of_forall fun w => norm_nonneg _)]
        refine lintegral_congr fun w => ?_
        exact (ofReal_norm_eq_enorm _).symm
      rw [h1]
      exact ENNReal.ofReal_le_ofReal hfg_le
    calc
      ∫⁻ v : Euc d, ‖f v‖ₑ
          ≤ ∫⁻ v : Euc d, (‖f v - g v‖ₑ + ‖g v‖ₑ) := lintegral_mono htri
      _ = (∫⁻ v : Euc d, ‖f v - g v‖ₑ) + ∫⁻ v : Euc d, ‖g v‖ₑ :=
            lintegral_add_left' (hf.sub hg_int).aestronglyMeasurable.enorm _
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add hfg_lint_le hg_lint_le
      _ = ENNReal.ofReal (2 * ε) := by
            rw [← ENNReal.ofReal_add hε.le hε.le, two_mul]
  -- Step 3: Conclude `∫⁻ v, ‖f v‖ₑ = 0`, hence `f =ᵐ[volume] 0`.
  have hlint_zero : ∫⁻ v : Euc d, ‖f v‖ₑ = 0 := by
    by_contra hne0
    have hpos : 0 < ∫⁻ v : Euc d, ‖f v‖ₑ := pos_iff_ne_zero.mpr hne0
    have hfin : ∫⁻ v : Euc d, ‖f v‖ₑ ≠ ⊤ := hf.2.ne
    set a : ℝ := (∫⁻ v : Euc d, ‖f v‖ₑ).toReal
    have ha_pos : 0 < a := ENNReal.toReal_pos hne0 hfin
    have hle := hlint_le (a / 4) (by linarith)
    have htoReal : a ≤ 2 * (a / 4) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by linarith)] at h1
    linarith
  have hae_enorm : (fun v : Euc d => ‖f v‖ₑ) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff' hf.aestronglyMeasurable.enorm).mp hlint_zero
  filter_upwards [hae_enorm] with v hv
  exact enorm_eq_zero.mp hv

/-- `L¹` uniqueness for `eucFourier`. -/
theorem l1_eucFourier_eq_zero_imp_ae_eq_zero {d : ℕ} {f : Euc d → ℂ}
    (hf : Integrable f volume)
    (hhat : ∀ ξ : Euc d, eucFourier f ξ = 0) :
    f =ᵐ[volume] 0 := by
  refine l1_fourier_eq_zero_imp_ae_eq_zero hf fun w => ?_
  rw [real_fourierIntegral_eq_eucFourier]
  exact hhat ((2 * Real.pi) • w)

/-- Pointwise vanishing for continuous `L¹` functions with zero `eucFourier` (directly via
    Mathlib's `Continuous.fourier_inversion`). -/
theorem l1_continuous_eucFourier_eq_zero_imp_eq_zero {d : ℕ} {f : Euc d → ℂ}
    (hf : Integrable f volume) (hcont : Continuous f)
    (hhat : ∀ ξ : Euc d, eucFourier f ξ = 0) :
    ∀ x : Euc d, f x = 0 := by
  have hF0 : Real.fourierIntegral f = 0 := by
    ext w
    rw [real_fourierIntegral_eq_eucFourier]
    exact hhat ((2 * Real.pi) • w)
  have hinv : Real.fourierIntegralInv (Real.fourierIntegral f) = f :=
    hcont.fourier_inversion hf (by rw [hF0]; exact integrable_zero _ _ _)
  intro x
  have hx := congrFun hinv.symm x
  rw [hF0] at hx
  simpa [Real.fourierIntegralInv_eq] using hx

/-! ## 4. Signed `L¹(ℝ^d)` Universal Pompeiu Theorem (Full Theorem B2a.1) -/

/--
**Fourier–Convolution Factorization for `L¹` Pompeiu Functions (`l1_pompeiu_fourier_product_zero`)**:
For any bounded set `Ω ⊂ ℝ^d` and any `f ∈ L¹(Euc d, ℝ)` whose Pompeiu integrals over all
translates `b + Ω` vanish, `eucFourier (fun x => (f x : ℂ)) ξ * fourierChar Ω (-ξ) = 0` for
every frequency `ξ : Euc d`.
-/
theorem l1_pompeiu_fourier_product_zero {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω)
    {f : Euc d → ℝ} (hf : Integrable f volume)
    (hvanish : ∀ b : Euc d, pompeiuIntegral Ω f (RigidMotion.translation b) = 0)
    (ξ : Euc d) :
    eucFourier (fun x => (f x : ℂ)) ξ * fourierChar Ω (-ξ) = 0 := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using volume_lt_top_of_bounded hbdd⟩
  let fC : Euc d → ℂ := fun x => (f x : ℂ)
  have hfC : Integrable fC volume := hf.ofReal
  -- Step 1: Double integral vanishes because inner `x`-integral is the vanishing Pompeiu integral.
  have hzero_lhs :
      (∫ b : Euc d, Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ)) *
        (∫ x in Ω, fC (x + b))) = 0 := by
    have hinner0 : ∀ b : Euc d, ∫ x in Ω, fC (x + b) = 0 := by
      intro b
      have hpb : ∫ x in Ω, f (x + b) = 0 := by
        simpa [RigidMotion.apply_translation] using
          (pompeiuIntegral_eq_pullback Ω f (RigidMotion.translation b)).symm.trans (hvanish b)
      have hof : ∫ x in Ω, (f (x + b) : ℂ) = ((∫ x in Ω, f (x + b) : ℝ) : ℂ) :=
        integral_ofReal
      rw [show (fun x => fC (x + b)) = fun x => (f (x + b) : ℂ) from rfl, hof, hpb,
        Complex.ofReal_zero]
    simp [hinner0]
  -- Step 2: Check product integrability on `volume.prod (volume.restrict Ω)` for Fubini swap.
  let g : Euc d → Euc d → ℂ := fun b x => Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ)) * fC (x + b)
  have hqmp : Measure.QuasiMeasurePreserving (fun p : Euc d × Euc d => p.2 + p.1)
      (volume.prod (volume.restrict Ω)) volume := by
    refine MeasureTheory.QuasiMeasurePreserving.prod_of_left (measurable_snd.add measurable_fst)
      (Eventually.of_forall fun x => ?_)
    exact (measurePreserving_add_left volume x).quasiMeasurePreserving
  have hmeas_g : AEStronglyMeasurable (Function.uncurry g) (volume.prod (volume.restrict Ω)) := by
    have hexp_cont : Continuous (fun p : Euc d × Euc d => Complex.exp (-Complex.I * (⟪ξ, p.1⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_fst)))
    have hf_comp : AEStronglyMeasurable (fun p : Euc d × Euc d => fC (p.2 + p.1))
        (volume.prod (volume.restrict Ω)) :=
      hfC.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    exact hexp_cont.aestronglyMeasurable.mul hf_comp
  have hnorm_g : ∀ b x : Euc d, ‖g b x‖ = ‖fC (x + b)‖ := by
    intro b x
    have heq : -Complex.I * (⟪ξ, b⟫ : ℂ) = ((-⟪ξ, b⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [g, norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint_prod : Integrable (Function.uncurry g) (volume.prod (volume.restrict Ω)) := by
    rw [integrable_prod_iff' hmeas_g]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · have hexp_cont : Continuous (fun b : Euc d => Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)))
      refine (hfC.comp_add_left x).norm.mono'
        (hexp_cont.aestronglyMeasurable.mul (hfC.comp_add_left x).aestronglyMeasurable)
        (Eventually.of_forall fun b => ?_)
      simp [hnorm_g b x]
    · have hconst : (fun x : Euc d => ∫ b : Euc d, ‖Function.uncurry g (b, x)‖) =
          fun _ => ∫ y : Euc d, ‖fC y‖ := by
        ext x
        dsimp only [Function.uncurry]
        simp_rw [hnorm_g]
        exact integral_add_left_eq_self (fun y => ‖fC y‖) x
      rw [hconst]
      exact integrable_const _
  -- Step 3: Swap integrals and change variable `b = y - x`.
  have hpush : (∫ b : Euc d, Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ)) * (∫ x in Ω, fC (x + b))) =
      ∫ b : Euc d, ∫ x in Ω, g b x := by
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only
    rw [← integral_mul_left]
  have hswap : (∫ b : Euc d, ∫ x in Ω, g b x) = ∫ x in Ω, ∫ b : Euc d, g b x :=
    integral_integral_swap hint_prod
  have hinner_eval : ∀ x : Euc d,
      (∫ b : Euc d, g b x) =
        Complex.exp (-Complex.I * (⟪-ξ, x⟫ : ℂ)) * eucFourier fC ξ := by
    intro x
    have hshift := integral_sub_right_eq_self (μ := volume) (fun b => g b x) x
    rw [← hshift]
    have hrew : (fun y : Euc d => g (y - x) x) =
        fun y : Euc d => Complex.exp (-Complex.I * (⟪-ξ, x⟫ : ℂ)) *
          (Complex.exp (-Complex.I * (⟪ξ, y⟫ : ℂ)) * fC y) := by
      ext y
      simp only [g, add_sub_cancel]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [inner_sub_right, inner_neg_left]
      push_cast
      ring
    rw [hrew, integral_mul_left]
    rfl
  have hfact : (∫ x in Ω, ∫ b : Euc d, g b x) = fourierChar Ω (-ξ) * eucFourier fC ξ := by
    simp_rw [hinner_eval]
    rw [integral_mul_right]
    rfl
  have hprod : fourierChar Ω (-ξ) * eucFourier fC ξ = 0 := by
    rw [← hfact, ← hswap, ← hpush, hzero_lhs]
  rwa [mul_comm] at hprod

/--
**Vanishing of the Fourier Transform of Any Signed `L¹` Pompeiu Function**:
For every dimension `d`, every open, nonempty, bounded set `Ω ⊂ ℝ^d`, and every integrable
function `f : Euc d → ℝ` whose Pompeiu integrals over all orientation-preserving rigid motions
vanish, both `eucFourier (fun x => (f x : ℂ))` and Mathlib's `Real.fourierIntegral` vanish
identically everywhere on `Euc d`.
-/
theorem signed_l1_fourier_identically_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {f : Euc d → ℝ} (hf : Integrable f volume)
    (hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) :
    (∀ ξ : Euc d, eucFourier (fun x => (f x : ℂ)) ξ = 0) ∧
    (∀ w : Euc d, Real.fourierIntegral (fun x => (f x : ℂ)) w = 0) := by
  have htrans : ∀ b : Euc d, pompeiuIntegral Ω f (RigidMotion.translation b) = 0 :=
    fun b => hvanish (RigidMotion.translation b) (RigidMotion.translation_isOrientationPreserving b)
  have hcont : Continuous (eucFourier (fun x => (f x : ℂ))) :=
    continuous_eucFourier hf.ofReal
  have hdense : Dense {ξ : Euc d | fourierChar Ω (-ξ) ≠ 0} := by
    rw [Metric.dense_iff]
    intro ξ₀ ε hε
    rcases Metric.dense_iff.mp (fourierChar_nonzero_dense hopen hne hbdd) (-ξ₀) ε hε with
      ⟨η, hη_ball, hη_ne⟩
    refine ⟨-η, ?_, by simpa using hη_ne⟩
    rw [Metric.mem_ball, dist_eq_norm] at hη_ball ⊢
    have hsub : -η - ξ₀ = -(η - -ξ₀) := by abel
    rwa [hsub, norm_neg]
  have hzero_on : Set.EqOn (eucFourier (fun x => (f x : ℂ))) (fun _ => (0 : ℂ))
      {ξ : Euc d | fourierChar Ω (-ξ) ≠ 0} := by
    intro ξ hξ
    exact (mul_eq_zero.mp (l1_pompeiu_fourier_product_zero hbdd hf htrans ξ)).resolve_right hξ
  have heuc : ∀ ξ : Euc d, eucFourier (fun x => (f x : ℂ)) ξ = 0 := by
    have heq := hcont.ext_on hdense continuous_const hzero_on
    intro ξ
    exact congrFun heq ξ
  refine ⟨heuc, fun w => ?_⟩
  rw [real_fourierIntegral_eq_eucFourier]
  exact heuc ((2 * Real.pi) • w)

/--
**Signed `L¹(ℝ^d)` Universal Pompeiu Theorem (a.e. form — Monograph Theorem B2a.1)**:
For every dimension `d`, every open, nonempty, bounded set `Ω ⊂ ℝ^d` (including Euclidean balls!),
and every signed integrable function `f ∈ L¹(Euc d, ℝ)`, if `pompeiuIntegral Ω f σ = 0` for all
orientation-preserving rigid motions `σ`, then `f =ᵐ[volume] 0`.
-/
theorem signed_l1_universal_pompeiu_ae {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {f : Euc d → ℝ} (hf : Integrable f volume)
    (hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) :
    f =ᵐ[volume] 0 := by
  have hhat := (signed_l1_fourier_identically_zero hopen hne hbdd hf hvanish).2
  have haeC : (fun x : Euc d => (f x : ℂ)) =ᵐ[volume] 0 :=
    l1_fourier_eq_zero_imp_ae_eq_zero hf.ofReal hhat
  filter_upwards [haeC] with x hx
  exact Complex.ofReal_eq_zero.mp hx

/--
**Signed Continuous `L¹(ℝ^d)` Universal Pompeiu Theorem (pointwise form)**:
If in addition `f : Euc d → ℝ` is continuous (`Continuous f`) and integrable (`Integrable f volume`),
vanishing of `pompeiuIntegral Ω f σ` over all orientation-preserving rigid motions `σ` forces
`∀ x : Euc d, f x = 0`.
-/
theorem signed_l1_continuous_universal_pompeiu {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {f : Euc d → ℝ} (hf : Integrable f volume) (hcont : Continuous f)
    (hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) :
    ∀ x : Euc d, f x = 0 := by
  have hhat := (signed_l1_fourier_identically_zero hopen hne hbdd hf hvanish).1
  have h0 := l1_continuous_eucFourier_eq_zero_imp_eq_zero hf.ofReal
    (Complex.continuous_ofReal.comp hcont) hhat
  intro x
  exact Complex.ofReal_eq_zero.mp (h0 x)

/-! ## 5. Finite Borel Measure Fourier & Uniqueness Theorem (Signed Measure Theorem B2a.1) -/

/-- Fourier–Stieltjes transform `ν̂(ξ) = ∫ x, exp(-i ⟪ξ, x⟫) ∂ν` of a Borel measure `ν`. -/
noncomputable def measureFourier {d : ℕ} (ν : Measure (Euc d)) (ξ : Euc d) : ℂ :=
  ∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) ∂ν

/-- Continuity of `measureFourier ν` for every finite Borel measure `ν`. -/
theorem continuous_measureFourier {d : ℕ} (ν : Measure (Euc d)) [IsFiniteMeasure ν] :
    Continuous (measureFourier ν) := by
  refine continuous_of_dominated
    (F := fun ξ x => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)))
    (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const (1 : ℝ)) ?_
  · intro ξ
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable
  · intro ξ
    refine Eventually.of_forall fun x => ?_
    dsimp only
    have heq : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  · refine Eventually.of_forall fun x => ?_
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const)))

private lemma measurePreserving_sub_left_vol {d : ℕ} (y : Euc d) :
    MeasurePreserving (fun b : Euc d => y - b) volume volume := by
  have hneg : MeasurePreserving (fun b : Euc d => -b) volume volume :=
    Measure.measurePreserving_neg volume
  have hadd : MeasurePreserving (fun b : Euc d => y + b) volume volume :=
    measurePreserving_add_left volume y
  have heq : (fun b : Euc d => y - b) = (fun b : Euc d => y + b) ∘ (fun b : Euc d => -b) := by
    ext b; simp [sub_eq_add_neg]
  rw [heq]
  exact hadd.comp hneg

/--
**Fourier Factorization for Measure Translates (`measure_pompeiu_fourier_factor`)**:
For any measurable bounded set `Ω ⊂ ℝ^d`, any finite Borel measure `ν` on `Euc d`, and any
frequency `ξ : Euc d`,
`∫ b, exp(-i ⟪ξ, b⟫) * (ν (b + Ω)).toReal = measureFourier ν ξ * fourierChar Ω (-ξ)`.
-/
theorem measure_pompeiu_fourier_factor {d : ℕ} {Ω : Set (Euc d)}
    (hmeas : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    (ν : Measure (Euc d)) [IsFiniteMeasure ν] (ξ : Euc d) :
    (∫ b : Euc d, Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ)) *
      ((ν ((RigidMotion.translation b).image Ω)).toReal : ℂ)) =
    measureFourier ν ξ * fourierChar Ω (-ξ) := by
  have hvol_lt : volume Ω < ⊤ := volume_lt_top_of_bounded hbdd
  -- Express `(ν (b + Ω)).toReal` as `∫ y, Ω.indicator 1 (y - b) ∂ν`.
  have hmem_trans : ∀ b y : Euc d, y ∈ (RigidMotion.translation b).image Ω ↔ y - b ∈ Ω := by
    intro b y
    simp only [RigidMotion.image_translation, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨y - b, hy, sub_add_cancel y b⟩
  have hmass_eq : ∀ b : Euc d,
      ((ν ((RigidMotion.translation b).image Ω)).toReal : ℂ) =
        ∫ y : Euc d, Set.indicator Ω (fun _ => (1 : ℂ)) (y - b) ∂ν := by
    intro b
    have hind : (fun y : Euc d => Set.indicator Ω (fun _ => (1 : ℂ)) (y - b)) =
        Set.indicator ((RigidMotion.translation b).image Ω) (fun _ => (1 : ℂ)) := by
      ext y
      by_cases hy : y - b ∈ Ω
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmem_trans b y).mpr hy)]
      · rw [Set.indicator_of_not_mem hy,
          Set.indicator_of_not_mem (fun h => hy ((hmem_trans b y).mp h))]
    have htrans_meas : MeasurableSet ((RigidMotion.translation b).image Ω) := by
      have heq : (RigidMotion.translation b).image Ω = (fun y : Euc d => y - b) ⁻¹' Ω := by
        ext y; exact hmem_trans b y
      rw [heq]
      exact hmeas.preimage (measurable_id.sub measurable_const)
    rw [hind, integral_indicator_const (1 : ℂ) htrans_meas]
    simp
  -- Product integrability on `volume.prod ν` for Fubini swap.
  let G : Euc d → Euc d → ℂ := fun b y =>
    Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) (y - b)
  have hG_meas : AEStronglyMeasurable (Function.uncurry G) (volume.prod ν) := by
    have hexp_cont : Continuous (fun p : Euc d × Euc d => Complex.exp (-Complex.I * (⟪ξ, p.1⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_fst)))
    have hind_meas : Measurable (fun p : Euc d × Euc d =>
        Set.indicator Ω (fun _ => (1 : ℂ)) (p.2 - p.1)) :=
      (measurable_const.indicator hmeas).comp (measurable_snd.sub measurable_fst)
    exact hexp_cont.aestronglyMeasurable.mul hind_meas.aestronglyMeasurable
  have hnorm_G : ∀ b y : Euc d, ‖G b y‖ = Set.indicator Ω (fun _ => (1 : ℝ)) (y - b) := by
    intro b y
    have heq : -Complex.I * (⟪ξ, b⟫ : ℂ) = ((-⟪ξ, b⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [G, norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
    by_cases hy : y - b ∈ Ω
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_not_mem hy]
  have hint_G : Integrable (Function.uncurry G) (volume.prod ν) := by
    rw [integrable_prod_iff' hG_meas]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have hmeas_y : AEStronglyMeasurable (fun b : Euc d => G b y) volume := by
        have hexp_cont : Continuous (fun b : Euc d => Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ))) :=
          Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id)))
        have hind_m : Measurable (fun b : Euc d => Set.indicator Ω (fun _ => (1 : ℂ)) (y - b)) :=
          (measurable_const.indicator hmeas).comp (measurable_const.sub measurable_id)
        exact hexp_cont.aestronglyMeasurable.mul hind_m.aestronglyMeasurable
      have hind_int : Integrable (fun b : Euc d => Set.indicator Ω (fun _ => (1 : ℝ)) (y - b)) volume := by
        have h1 : Integrable (Set.indicator Ω (fun _ => (1 : ℝ))) volume :=
          (integrableOn_const.mpr (Or.inr hvol_lt)).integrable_indicator hmeas
        exact (measurePreserving_sub_left_vol y).integrable_comp_emb
          ((Homeomorph.subLeft y).measurableEmbedding) |>.mpr h1
      refine hind_int.mono' hmeas_y (Eventually.of_forall fun b => ?_)
      dsimp only [Function.uncurry]
      rw [hnorm_G b y]
    · have hconst : (fun y : Euc d => ∫ x : Euc d, ‖Function.uncurry G (x, y)‖) =
          fun _ => (volume Ω).toReal := by
        ext y
        dsimp only [Function.uncurry]
        simp_rw [hnorm_G]
        have hcomp := (measurePreserving_sub_left_vol y).integral_comp
          ((Homeomorph.subLeft y).measurableEmbedding) (Set.indicator Ω (fun _ => (1 : ℝ)))
        rw [hcomp, integral_indicator_const (1 : ℝ) hmeas]
        simp
      rw [hconst]
      exact integrable_const _
  -- Push the exponential inside, swap integrals, and change variable `x = y - b`.
  have hpush : (∫ b : Euc d, Complex.exp (-Complex.I * (⟪ξ, b⟫ : ℂ)) *
      ((ν ((RigidMotion.translation b).image Ω)).toReal : ℂ)) =
      ∫ b : Euc d, ∫ y : Euc d, G b y ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only
    rw [hmass_eq b, ← integral_mul_left]
  rw [hpush, integral_integral_swap hint_G]
  have hinner_y : ∀ y : Euc d,
      (∫ b : Euc d, G b y) = Complex.exp (-Complex.I * (⟪ξ, y⟫ : ℂ)) * fourierChar Ω (-ξ) := by
    intro y
    have hcomp := (measurePreserving_sub_left_vol y).integral_comp
      ((Homeomorph.subLeft y).measurableEmbedding) (fun x : Euc d => G (y - x) y)
    have hinv : (fun b : Euc d => G (y - (y - b)) y) = fun b : Euc d => G b y := by
      ext b; simp
    rw [hinv] at hcomp
    rw [hcomp]
    have hrew : (fun x : Euc d => G (y - x) y) =
        fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, y⟫ : ℂ)) *
          Set.indicator Ω (fun u => Complex.exp (-Complex.I * (⟪-ξ, u⟫ : ℂ))) x := by
      ext x
      simp only [G, sub_sub_cancel]
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one, ← Complex.exp_add]
        congr 1
        rw [inner_sub_right, inner_neg_left]
        push_cast
        ring
      · rw [Set.indicator_of_not_mem hx, Set.indicator_of_not_mem hx, mul_zero, mul_zero]
    rw [hrew, integral_mul_left, integral_indicator hmeas]
    rfl
  simp_rw [hinner_y]
  rw [integral_mul_right]
  rfl

/--
**Fourier Equality for Finite Borel Measures with Matching Pompeiu Translates
(`signed_measure_fourier_eq_of_pompeiu_eq`)**:
For any two finite positive Borel measures `ν₁, ν₂` on `Euc d` and any bounded, open, nonempty
set `Ω ⊂ ℝ^d`, if `ν₁ (b + Ω) = ν₂ (b + Ω)` for every translation vector `b : Euc d`, then
`∫ x, exp(-i ⟪ξ, x⟫) ∂ν₁ = ∫ x, exp(-i ⟪ξ, x⟫) ∂ν₂` for every frequency `ξ : Euc d`.
-/
theorem signed_measure_fourier_eq_of_pompeiu_eq {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (ν₁ ν₂ : Measure (Euc d)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (heq : ∀ b : Euc d,
      ν₁ ((RigidMotion.translation b).image Ω) = ν₂ ((RigidMotion.translation b).image Ω)) :
    ∀ ξ : Euc d,
      (∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) ∂ν₁) =
        ∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) ∂ν₂ := by
  have hprod_eq : ∀ ξ : Euc d,
      measureFourier ν₁ ξ * fourierChar Ω (-ξ) = measureFourier ν₂ ξ * fourierChar Ω (-ξ) := by
    intro ξ
    rw [← measure_pompeiu_fourier_factor hopen.measurableSet hbdd ν₁ ξ,
      ← measure_pompeiu_fourier_factor hopen.measurableSet hbdd ν₂ ξ]
    simp_rw [heq]
  have hdense : Dense {ξ : Euc d | fourierChar Ω (-ξ) ≠ 0} := by
    rw [Metric.dense_iff]
    intro ξ₀ ε hε
    rcases Metric.dense_iff.mp (fourierChar_nonzero_dense hopen hne hbdd) (-ξ₀) ε hε with
      ⟨η, hη_ball, hη_ne⟩
    refine ⟨-η, ?_, by simpa using hη_ne⟩
    rw [Metric.mem_ball, dist_eq_norm] at hη_ball ⊢
    have hsub : -η - ξ₀ = -(η - -ξ₀) := by abel
    rwa [hsub, norm_neg]
  have heq_on : Set.EqOn (measureFourier ν₁) (measureFourier ν₂)
      {ξ : Euc d | fourierChar Ω (-ξ) ≠ 0} := by
    intro ξ hξ
    exact mul_right_cancel₀ hξ (hprod_eq ξ)
  have hfun_eq := (continuous_measureFourier ν₁).ext_on hdense (continuous_measureFourier ν₂) heq_on
  intro ξ
  exact congrFun hfun_eq ξ

/--
**Lévy / Fourier Uniqueness for Finite Borel Measures on `Euc d` (`finite_measure_eq_of_fourier_eq`)**:
Two finite Borel measures `ν₁, ν₂` on `Euc d` with identical Fourier–Stieltjes transforms
`∀ ξ, ∫ x, exp(-i ⟪ξ, x⟫) ∂ν₁ = ∫ x, exp(-i ⟪ξ, x⟫) ∂ν₂` are equal (`ν₁ = ν₂`).
-/
theorem finite_measure_eq_of_fourier_eq {d : ℕ}
    (ν₁ ν₂ : Measure (Euc d)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hhat : ∀ ξ : Euc d,
      (∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) ∂ν₁) =
        ∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) ∂ν₂) :
    ν₁ = ν₂ := by
  -- Step 1: Equal Gaussian convolutions `∫ x, K_c(v - x) ∂ν₁ = ∫ x, K_c(v - x) ∂ν₂` for all `c > 0`, `v`.
  have hgauss_eq : ∀ (c : ℝ), 0 < c → ∀ v : Euc d,
      (∫ x : Euc d, gaussKernel c (v - x) ∂ν₁) = ∫ x : Euc d, gaussKernel c (v - x) ∂ν₂ := by
    intro c hc v
    have hstep : ∀ (ν : Measure (Euc d)), [IsFiniteMeasure ν] →
        ((∫ x : Euc d, gaussKernel c (v - x) ∂ν : ℝ) : ℂ) =
          ∫ u : Euc d,
            Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)) *
              measureFourier ν ((2 * Real.pi) • u) := by
      intro ν _
      have hof : (∫ x : Euc d, (gaussKernel c (v - x) : ℂ) ∂ν) =
          ((∫ x : Euc d, gaussKernel c (v - x) ∂ν : ℝ) : ℂ) := integral_ofReal
      rw [← hof]
      have hG_int : Integrable (fun u : Euc d =>
          Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ)))
          volume := by
        have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact inv_pos.mpr hc
        simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Euc d) hb
          (2 * Real.pi * Complex.I) v
      let H : Euc d → Euc d → ℂ := fun x u =>
        Complex.exp (-Complex.I * (⟪(2 * Real.pi) • u, x⟫ : ℂ)) *
          Complex.exp (-(c⁻¹ : ℂ) * (‖u‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, u⟫ : ℂ))
      have hrew_x : ∀ x : Euc d, (gaussKernel c (v - x) : ℂ) = ∫ u : Euc d, H x u := by
        intro x
        rw [gaussKernel_ofReal_eq_fourier hc v x, Real.fourierIntegral_eq']
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [H, smul_eq_mul, real_inner_smul_left, real_inner_comm u x]
        congr 2
        push_cast
        ring
      simp_rw [hrew_x]
      have hH_cont : Continuous (Function.uncurry H) := by
        refine (Complex.continuous_exp.comp ?_).mul (Complex.continuous_exp.comp ?_)
        · exact continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.smul continuous_snd).inner continuous_fst))
        · exact ((continuous_const.mul ((Complex.continuous_ofReal.comp continuous_snd.norm).pow 2)).add
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_snd))))
      have hH_int : Integrable (Function.uncurry H) (ν.prod volume) := by
        have hnorm_H : ∀ p : Euc d × Euc d, ‖Function.uncurry H p‖ =
            ‖Complex.exp (-(c⁻¹ : ℂ) * (‖p.2‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, p.2⟫ : ℂ))‖ := by
          intro p
          have heq : -Complex.I * (⟪(2 * Real.pi) • p.2, p.1⟫ : ℂ) =
              ((-⟪(2 * Real.pi) • p.2, p.1⟫ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          simp only [Function.uncurry, H, norm_mul, heq, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hdom : Integrable (fun p : Euc d × Euc d =>
            (1 : ℝ) * ‖Complex.exp (-(c⁻¹ : ℂ) * (‖p.2‖ : ℂ) ^ 2 + 2 * Real.pi * Complex.I * (⟪v, p.2⟫ : ℂ))‖)
            (ν.prod volume) :=
          (integrable_const (1 : ℝ)).prod_mul hG_int.norm
        refine hdom.mono' hH_cont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        rw [one_mul, hnorm_H p]
      rw [integral_integral_swap hH_int]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [H, integral_mul_right, mul_comm, measureFourier]
    have hC : ((∫ x : Euc d, gaussKernel c (v - x) ∂ν₁ : ℝ) : ℂ) =
        ((∫ x : Euc d, gaussKernel c (v - x) ∂ν₂ : ℝ) : ℂ) := by
      rw [hstep ν₁, hstep ν₂]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [show measureFourier ν₁ ((2 * Real.pi) • u) = measureFourier ν₂ ((2 * Real.pi) • u) from
        hhat ((2 * Real.pi) • u)]
    exact Complex.ofReal_injective hC
  -- Step 2: Equal integrals against every bounded continuous `L¹` function `φ : Euc d → ℝ`.
  have hint_phi_eq : ∀ (φ : Euc d → ℝ) (M : ℝ), Continuous φ → Integrable φ volume →
      (∀ v : Euc d, ‖φ v‖ ≤ M) →
      (∫ x : Euc d, φ x ∂ν₁) = ∫ x : Euc d, φ x ∂ν₂ := by
    intro φ M hφ_cont hφ_int hφ_bdd
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg (φ 0)) (hφ_bdd 0)
    have hconv_nu : ∀ (ν : Measure (Euc d)), [IsFiniteMeasure ν] → ∀ (c : ℝ), 0 < c →
        (∫ v : Euc d, φ v * (∫ x : Euc d, gaussKernel c (v - x) ∂ν)) =
          ∫ x : Euc d, (∫ v : Euc d, gaussKernel c (x - v) * φ v) ∂ν := by
      intro ν _ c hc
      let P : Euc d → Euc d → ℝ := fun v x => φ v * gaussKernel c (v - x)
      have hP_cont : Continuous (Function.uncurry P) := by
        unfold P gaussKernel
        exact (hφ_cont.comp continuous_fst).mul
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))))
      have hP_int : Integrable (Function.uncurry P) (volume.prod ν) := by
        have hdom : Integrable (fun p : Euc d × Euc d =>
            ((Real.pi * c) ^ ((d : ℝ) / 2) * ‖φ p.1‖) * (1 : ℝ)) (volume.prod ν) :=
          (hφ_int.norm.const_mul _).prod_mul (integrable_const (1 : ℝ))
        refine hdom.mono' hP_cont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        simp only [Function.uncurry, P, norm_mul, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (gaussKernel_nonneg hc _)]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (gaussKernel_le hc _) (abs_nonneg _)
      have hpush : (∫ v : Euc d, φ v * (∫ x : Euc d, gaussKernel c (v - x) ∂ν)) =
          ∫ v : Euc d, ∫ x : Euc d, P v x ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        dsimp only
        rw [← integral_mul_left]
      rw [hpush, integral_integral_swap hP_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [P]
      rw [mul_comm]
      congr 1
      unfold gaussKernel
      rw [norm_sub_rev]
    have hsm_eq : ∀ (c : ℝ), 0 < c →
        (∫ x : Euc d, (∫ v : Euc d, gaussKernel c (x - v) * φ v) ∂ν₁) =
          ∫ x : Euc d, (∫ v : Euc d, gaussKernel c (x - v) * φ v) ∂ν₂ := by
      intro c hc
      rw [← hconv_nu ν₁ c hc, ← hconv_nu ν₂ c hc]
      simp_rw [hgauss_eq c hc]
    have htend : ∀ (ν : Measure (Euc d)), [IsFiniteMeasure ν] →
        Tendsto (fun c : ℝ => ∫ x : Euc d, (∫ v : Euc d, gaussKernel c (x - v) * φ v) ∂ν)
          atTop (𝓝 (∫ x : Euc d, φ x ∂ν)) := by
      intro ν _
      refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M) ?_ ?_
        (integrable_const M) ?_
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
        have hcont_c : Continuous (fun x : Euc d => ∫ v : Euc d, gaussKernel c (x - v) * φ v) := by
          refine continuous_of_dominated
            (F := fun x v => gaussKernel c (x - v) * φ v)
            (bound := fun v => (Real.pi * c) ^ ((d : ℝ) / 2) * ‖φ v‖) ?_ ?_
            (hφ_int.norm.const_mul _) ?_
          · intro x
            have hKc : Continuous (fun v : Euc d => gaussKernel c (x - v)) := by
              unfold gaussKernel
              exact continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)))
            exact (hKc.mul hφ_cont).aestronglyMeasurable
          · intro x
            refine Eventually.of_forall fun v => ?_
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hc _)]
            exact mul_le_mul_of_nonneg_right (gaussKernel_le hc _) (norm_nonneg _)
          · refine Eventually.of_forall fun v => ?_
            unfold gaussKernel
            exact (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))).mul
              continuous_const
        exact hcont_c.aestronglyMeasurable
      · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
        refine Eventually.of_forall fun x => ?_
        have hK_int : Integrable (fun v : Euc d => gaussKernel c (x - v)) volume :=
          (measurePreserving_sub_left_vol x).integrable_comp_emb
            ((Homeomorph.subLeft x).measurableEmbedding) |>.mpr (integrable_gaussKernel hc)
        calc
          ‖∫ v : Euc d, gaussKernel c (x - v) * φ v‖
              ≤ ∫ v : Euc d, ‖gaussKernel c (x - v) * φ v‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ v : Euc d, gaussKernel c (x - v) * M := by
                refine integral_mono ?_ (hK_int.mul_const M) fun v => ?_
                · refine (hK_int.mul_const M).mono' ?_ (Eventually.of_forall fun v => ?_)
                  · have hKc : Continuous (fun v : Euc d => gaussKernel c (x - v)) := by
                      unfold gaussKernel
                      exact continuous_const.mul (Real.continuous_exp.comp
                        (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)))
                    exact (hKc.mul hφ_cont).norm.aestronglyMeasurable
                  · rw [norm_norm, norm_mul, Real.norm_eq_abs,
                      abs_of_nonneg (gaussKernel_nonneg hc _)]
                    exact mul_le_mul_of_nonneg_left (hφ_bdd v) (gaussKernel_nonneg hc _)
                · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussKernel_nonneg hc _)]
                  exact mul_le_mul_of_nonneg_left (hφ_bdd v) (gaussKernel_nonneg hc _)
          _ = (∫ v : Euc d, gaussKernel c (x - v)) * M := integral_mul_right M _
          _ = 1 * M := by
                have hcomp := (measurePreserving_sub_left_vol x).integral_comp
                  ((Homeomorph.subLeft x).measurableEmbedding) (gaussKernel c)
                rw [hcomp, gaussKernel_integral_eq_one hc]
          _ = M := one_mul M
      · refine Eventually.of_forall fun x => ?_
        have htC := Real.tendsto_integral_gaussian_smul' hφ_int.ofReal
          ((Complex.continuous_ofReal.comp hφ_cont).continuousAt (x := x))
        have htR : Tendsto (fun c : ℝ =>
            (∫ v : Euc d,
              ((Real.pi * c : ℂ) ^ ((Module.finrank ℝ (Euc d) : ℂ) / 2) *
                Complex.exp (-Real.pi ^ 2 * (c : ℂ) * (‖x - v‖ : ℂ) ^ 2)) • (φ v : ℂ)).re)
            atTop (𝓝 (φ x)) := by
          simpa using (Complex.continuous_re.continuousAt.tendsto.comp htC)
        refine htR.congr' ?_
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
        have hEq : (fun v : Euc d =>
            ((Real.pi * c : ℂ) ^ ((Module.finrank ℝ (Euc d) : ℂ) / 2) *
              Complex.exp (-Real.pi ^ 2 * (c : ℂ) * (‖x - v‖ : ℂ) ^ 2)) • (φ v : ℂ)) =
            fun v : Euc d => ((gaussKernel c (x - v) * φ v : ℝ) : ℂ) := by
          ext v
          rw [smul_eq_mul, gaussKernel_ofReal_eq_invers_form hc x v, Complex.ofReal_mul]
        have hof : (∫ v : Euc d, ((gaussKernel c (x - v) * φ v : ℝ) : ℂ)) =
            ((∫ v : Euc d, gaussKernel c (x - v) * φ v : ℝ) : ℂ) := integral_ofReal
        rw [hEq, hof, Complex.ofReal_re]
    have ht1 := htend ν₁
    have ht2 := (htend ν₂).congr' (by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
      exact (hsm_eq c hc).symm)
    exact tendsto_nhds_unique ht1 ht2
  -- Step 3: `ν₁ K = ν₂ K` for every compact `K ⊂ Euc d` via distance cutoffs `max 0 (1 - (n+1) dist(x, K))`.
  have hcompact_eq : ∀ K : Set (Euc d), IsCompact K → ν₁ K = ν₂ K := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · rcases hK.isBounded.subset_closedBall (0 : Euc d) with ⟨R₀, hR₀⟩
      set R : ℝ := max R₀ 0
      have hK_sub : K ⊆ Metric.closedBall (0 : Euc d) R :=
        hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
      let φ : ℕ → Euc d → ℝ := fun n x => max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x K)
      have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n =>
        continuous_const.max
          (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K)))
      have hφ_nonneg : ∀ n : ℕ, ∀ x : Euc d, 0 ≤ φ n x := fun n x => le_max_left _ _
      have hφ_le_one : ∀ n : ℕ, ∀ x : Euc d, φ n x ≤ 1 := by
        intro n x
        refine max_le zero_le_one ?_
        have : 0 ≤ ((n : ℝ) + 1) * Metric.infDist x K :=
          mul_nonneg (by positivity) Metric.infDist_nonneg
        linarith
      have hφ_zero_outside : ∀ n : ℕ, ∀ x : Euc d, x ∉ Metric.closedBall (0 : Euc d) (R + 1) →
          φ n x = 0 := by
        intro n x hx
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        have hinf : 1 ≤ Metric.infDist x K := by
          rcases hK.exists_infDist_eq_dist hKne x with ⟨y, hy, hdist⟩
          rw [hdist]
          have hy_norm : ‖y‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hy
          have htri : ‖x‖ ≤ dist x y + ‖y‖ := by
            have := dist_triangle x y 0
            simpa [dist_zero_right] using this
          linarith
        have hle0 : 1 - ((n : ℝ) + 1) * Metric.infDist x K ≤ 0 := by
          have : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x K := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            nlinarith
          linarith
        exact max_eq_left hle0
      have hφ_int_vol : ∀ n : ℕ, Integrable (φ n) volume := by
        intro n
        have hball_fin : volume (Metric.closedBall (0 : Euc d) (R + 1)) < ⊤ :=
          Metric.isBounded_closedBall.measure_lt_top
        have hdom : Integrable (Set.indicator (Metric.closedBall (0 : Euc d) (R + 1)) (fun _ => (1 : ℝ))) volume :=
          (integrableOn_const.mpr (Or.inr hball_fin)).integrable_indicator
            (isCompact_closedBall (0 : Euc d) (R + 1)).measurableSet
        refine hdom.mono' (hφ_cont n).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg n x)]
        by_cases hx : x ∈ Metric.closedBall (0 : Euc d) (R + 1)
        · rw [Set.indicator_of_mem hx]; exact hφ_le_one n x
        · rw [Set.indicator_of_not_mem hx, hφ_zero_outside n x hx]
      have hφ_eq : ∀ n : ℕ, (∫ x : Euc d, φ n x ∂ν₁) = ∫ x : Euc d, φ n x ∂ν₂ := by
        intro n
        refine hint_phi_eq (φ n) 1 (hφ_cont n) (hφ_int_vol n) fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg n x)]
        exact hφ_le_one n x
      have hφ_tendsto : ∀ x : Euc d,
          Tendsto (fun n : ℕ => φ n x) atTop (𝓝 (Set.indicator K (fun _ => (1 : ℝ)) x)) := by
        intro x
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx]
          have hconst : (fun n : ℕ => φ n x) = fun _ => 1 := by
            ext n
            simp [φ, Metric.infDist_zero_of_mem hx]
          rw [hconst]
          exact tendsto_const_nhds
        · rw [Set.indicator_of_not_mem hx]
          have hpos : 0 < Metric.infDist x K := by
            have hne0 : Metric.infDist x K ≠ 0 := by
              intro h0
              exact hx ((hK.isClosed.mem_iff_infDist_zero hKne).mpr h0)
            exact lt_of_le_of_ne Metric.infDist_nonneg hne0.symm
          refine tendsto_const_nhds.congr' ?_
          rcases exists_nat_gt (1 / Metric.infDist x K) with ⟨N, hN⟩
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have hmul : 1 ≤ ((n : ℝ) + 1) * Metric.infDist x K := by
            have h1 : 1 / Metric.infDist x K < (n : ℝ) + 1 := by linarith
            have := (div_lt_iff₀ hpos).mp h1
            linarith
          exact (max_eq_left (by linarith)).symm
      have htend_K : ∀ (ν : Measure (Euc d)), [IsFiniteMeasure ν] →
          Tendsto (fun n : ℕ => ∫ x : Euc d, φ n x ∂ν) atTop (𝓝 (ν K).toReal) := by
        intro ν _
        have h1 : (ν K).toReal = ∫ x : Euc d, Set.indicator K (fun _ => (1 : ℝ)) x ∂ν := by
          rw [integral_indicator_const (1 : ℝ) hK.measurableSet]
          simp
        rw [h1]
        refine tendsto_integral_of_dominated_convergence (bound := fun _ => (1 : ℝ))
          (fun n => (hφ_cont n).aestronglyMeasurable) (integrable_const (1 : ℝ)) ?_
          (Eventually.of_forall hφ_tendsto)
        intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg n x)]
        exact hφ_le_one n x
      have htoReal_eq : (ν₁ K).toReal = (ν₂ K).toReal :=
        tendsto_nhds_unique (htend_K ν₁) ((htend_K ν₂).congr (fun n => (hφ_eq n).symm))
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν₁ K) (measure_ne_top ν₂ K)).mp htoReal_eq
  -- Step 4: Extend equality from compact sets → closed sets → open sets → all Borel sets.
  have hclosed_eq : ∀ F : Set (Euc d), IsClosed F → ν₁ F = ν₂ F := by
    intro F hF
    let B : ℕ → Set (Euc d) := fun n => F ∩ Metric.closedBall (0 : Euc d) (n : ℝ)
    have hB_mono : Monotone B := fun m n hmn =>
      Set.inter_subset_inter_right F (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn))
    have hB_union : ⋃ n : ℕ, B n = F := by
      ext x
      simp only [B, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨_, hxF, _⟩; exact hxF
      · intro hxF
        rcases exists_nat_ge ‖x‖ with ⟨n, hn⟩
        exact ⟨n, hxF, hn⟩
    rw [← hB_union, hB_mono.measure_iUnion, hB_mono.measure_iUnion]
    congr 1
    ext n
    exact hcompact_eq (B n) ((isCompact_closedBall (0 : Euc d) (n : ℝ)).inter_left hF)
  haveI : ν₁.WeaklyRegular :=
    Measure.InnerRegularWRT.weaklyRegular_of_finite ν₁
      (Measure.InnerRegularWRT.of_pseudoMetrizableSpace ν₁)
  haveI : ν₂.WeaklyRegular :=
    Measure.InnerRegularWRT.weaklyRegular_of_finite ν₂
      (Measure.InnerRegularWRT.of_pseudoMetrizableSpace ν₂)
  have hopen_eq : ∀ U : Set (Euc d), IsOpen U → ν₁ U = ν₂ U := by
    intro U hU
    rw [hU.measure_eq_iSup_isClosed ν₁, hU.measure_eq_iSup_isClosed ν₂]
    congr 1; ext F
    congr 1; ext _
    congr 1; ext hF
    exact hclosed_eq F hF
  refine Measure.ext fun s _ => ?_
  rw [Set.measure_eq_iInf_isOpen s ν₁, Set.measure_eq_iInf_isOpen s ν₂]
  congr 1; ext U
  congr 1; ext _
  congr 1; ext hU
  exact hopen_eq U hU

/--
**Signed Finite Borel Measure Universal Pompeiu Theorem (Full Theorem B2a.1)**:
For every dimension `d`, every bounded, open, nonempty set `Ω ⊂ ℝ^d`, and any two finite positive
Borel measures `ν₁, ν₂` on `Euc d`, if `ν₁ (b + Ω) = ν₂ (b + Ω)` for every translation vector
`b : Euc d`, then `ν₁ = ν₂`. Equivalently, any signed finite Borel measure `μ = ν₁ - ν₂` whose
translates over `Ω` vanish identically must be zero.
-/
theorem finite_measure_eq_of_pompeiu_eq {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (ν₁ ν₂ : Measure (Euc d)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (heq : ∀ b : Euc d,
      ν₁ ((RigidMotion.translation b).image Ω) = ν₂ ((RigidMotion.translation b).image Ω)) :
    ν₁ = ν₂ :=
  finite_measure_eq_of_fourier_eq ν₁ ν₂
    (signed_measure_fourier_eq_of_pompeiu_eq hopen hne hbdd ν₁ ν₂ heq)

end PompeiuMathlib
