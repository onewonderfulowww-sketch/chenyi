import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.KrawczykAndCurvatureBridge
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S4Target6MeasurePompeiu
import PompeiuMathlib.S4Target5FourierAndSmoothEquiv
import PompeiuMathlib.S4Target5ComplexLaplaceAndWilliams
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Wave 11C Module: Fourier Inversion & Rigid-Motion Equivariance (Target 5),
# Full Banach-Space Lyapunov–Schmidt Reduction (S2 Bifurcation), and
# All-Order Bessel ODE, Recurrences & Zero Interlacing (S2 Spectral)

This module advances three core analytic pillars of the Pompeiu–Schiffer Mathlib 4 formalization,
proved completely from standard Mathlib axioms (`[propext, Classical.choice, Quot.sound]`) with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`s, and ZERO `structure`
definitions:

## Pillar 1 — Target 5 Reverse Reduction via Genuine Mathlib Fourier Transform & Rigid-Motion Equivariance
- **`fourierChar_rigidMotion`**: Exact rigid-motion equivariance of `fourierChar` in every
  dimension `d : ℕ`:
  `fourierChar (σ.image Ω) ξ = Complex.exp (-Complex.I * (⟪ξ, σ.shift⟫ : ℂ)) * fourierChar Ω (σ.linear.symm ξ)`.
- **`fourierChar_sphere_zero_iff_rigidMotion_invariant`**: Sphere vanishing
  `∀ ξ, ‖ξ‖ ^ 2 = μ → fourierChar Ω ξ = 0` is invariant under every `σ : RigidMotion d`.
- **`eucFourierInv`**, **`eucFourierInv_eq_real_fourierIntegralInv`**,
  **`eucFourierInv_fourierChar_eq_one_on_open`**: Scaled Euclidean inverse Fourier transform
  bridging directly to Mathlib's `Real.fourierIntegralInv` (`𝓕⁻`) and `MeasureTheory.Integrable.fourier_inversion`,
  proving `eucFourierInv (fourierChar Ω) x = 1` for every `x ∈ Ω` whenever `Integrable (fourierChar Ω) volume`.
- **`fourierInv_smooth_and_laplacian_of_decay`**: Differentiating twice under the Bochner integral
  via `hasFDerivAt_integral_of_dominated_of_fderiv_le`, if `g`, `‖ξ‖ * ‖g ξ‖`, and `‖ξ‖² * ‖g ξ‖` are
  integrable on `Euc d`, then `(eucFourierInv g ·).re` and `(eucFourierInv g ·).im` are globally
  `ContDiff ℝ 2`, and
  `(laplacian (fun y => (eucFourierInv g y).re) x : ℂ) + Complex.I * (laplacian (fun y => (eucFourierInv g y).im) x : ℂ) = -eucFourierInv (fun ξ => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) x`.
- **`target5_reverse_of_fourier_quotient_compactSupport`** &
  **`target5_reverse_of_fourier_quotient_c2Domain`** &
  **`target5_full_equivalence_of_fourier_quotient_decay`**: Constructs the classical `C²` complex
  Helmholtz solution `v = eucFourierInv g` directly from the algebraic quotient
  `(μ - ‖ξ‖²) * g ξ = -fourierChar Ω ξ`, derives Fourier inversion on `Ω` unconditionally from
  Mathlib's `MeasureTheory.Integrable.fourier_inversion`, and invokes Williams (1976)
  (`williams_complex_helmholtz_gives_real_schiffer`) to conclude `μ.im = 0 ∧ 0 < μ.re ∧ IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (eucFourierInv g x).re) μ.re`.

## Pillar 2 — Full Banach-Space Lyapunov–Schmidt Reduction (S2 Bifurcation Core)
- **`banach_implicit_function_contraction`**: Parametric Banach contraction / implicit function
  existence, uniqueness, and explicit Lipschitz continuity for `L y + N (x, y) = 0` on arbitrary
  metric parameter spaces `X` and real Banach spaces `Y`, `Z` with `L : Y ≃L[ℝ] Z`.
- **`banach_lyapunov_schmidt_reduction`**: Full infinite-dimensional Lyapunov–Schmidt reduction on
  arbitrary real Banach spaces `E`, `G` split by idempotent continuous linear projections `P`, `Q`,
  proving exact equivalence (`↔`) between solving the Banach PDE `F (k + w, λ) = 0` in a ball around
  `(0, λ₀)` and solving the reduced bifurcation equation `(id - Q) (F (k + w*(k, λ), λ)) = 0`.
- **`banach_lyapunov_schmidt_1d_bifurcation_bridge`**: Connects `banach_lyapunov_schmidt_reduction`
  in the simple-eigenvalue (1D kernel / 1D cokernel) setting directly to
  `crandall_rabinowitz_1d_branch_sign_change`.

## Pillar 3 — All-Order Bessel ODE, Recurrence Identities & Exact Zero Interlacing
- **`hasDerivAt_besselJ`**, **`hasDerivAt_besselJ_zero`**: Term-by-term differentiation of `besselJ n`
  via `hasDerivAt_tsum_of_isPreconnected`, proving `HasDerivAt (besselJ 0) (-besselJ 1 x) x`.
- **`besselJ_deriv_add_recurrence`**, **`besselJ_deriv_sub_recurrence`**,
  **`besselJ_three_term_recurrence`**: Classical all-order differential and algebraic recurrences.
- **`hasDerivAt_pow_mul_besselJ`** & **`hasDerivAt_inv_pow_mul_besselJ`**: Exact derivative rules
  `(t^(n+1) J_{n+1}(t))' = t^(n+1) J_n(t)` and `(t^(-n) J_n(t))' = -t^(-n) J_{n+1}(t)`.
- **`besselJ_ode`**: Exact second-order Bessel differential equation
  `x ^ 2 * deriv (deriv (besselJ n)) x + x * deriv (besselJ n) x + (x ^ 2 - (n : ℝ) ^ 2) * besselJ n x = 0`
  for all `n : ℕ` and `x : ℝ`.
- **`besselJ_zeros_interlace_succ`** & **`besselJ_zeros_interlace_pred`**: Exact interlacing of
  positive zeros of `J_n` and `J_{n+1}` via Rolle's theorem (`exists_hasDerivAt_eq_zero`).

## References
- L. Brown, B. M. Schreiber, B. A. Taylor (1973), *Spectral synthesis and the Pompeiu problem*,
  *Ann. Inst. Fourier* 23(3), 125–154.
- S. A. Williams (1976), *A partial solution of the Pompeiu problem*,
  *Indiana Univ. Math. J.* 25(2), 183–190.
- M. G. Crandall & P. H. Rabinowitz (1971), *Bifurcation from simple eigenvalues*,
  *J. Funct. Anal.* 8, 321–340.
- G. N. Watson (1944), *A Treatise on the Theory of Bessel Functions* (2nd ed., Cambridge),
  Ch. II–III & Ch. XV (§15.22).
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace FourierTransform

/-! ## Pillar 1: Rigid-Motion Equivariance, Inverse Fourier Regularity & Target 5 Reverse Reduction -/

section Pillar1FourierInversion

/--
**Rigid-Motion Equivariance of the Characteristic Fourier Transform (`fourierChar_rigidMotion`)**:
For every dimension `d : ℕ`, every set `Ω : Set (Euc d)`, every Euclidean rigid motion
`σ : RigidMotion d`, and every frequency `ξ : Euc d`:
`fourierChar (σ.image Ω) ξ = Complex.exp (-Complex.I * (⟪ξ, σ.shift⟫ : ℂ)) * fourierChar Ω (σ.linear.symm ξ)`.
-/
theorem fourierChar_rigidMotion {d : ℕ} (Ω : Set (Euc d)) (σ : RigidMotion d) (ξ : Euc d) :
    fourierChar (σ.image Ω) ξ =
      Complex.exp (-Complex.I * (⟪ξ, σ.shift⟫ : ℂ)) * fourierChar Ω (σ.linear.symm ξ) := by
  have hmp : MeasurePreserving σ.apply volume volume := by
    have hlin : MeasurePreserving σ.linear volume volume := σ.linear.measurePreserving
    have hshift : MeasurePreserving (fun y : Euc d => y + σ.shift) volume volume :=
      measurePreserving_add_right volume σ.shift
    simpa [RigidMotion.apply, Function.comp] using hshift.comp hlin
  have hemb : MeasurableEmbedding σ.apply := by
    let hhomeo : Euc d ≃ₜ Euc d :=
      σ.linear.toHomeomorph.trans (Homeomorph.addRight σ.shift)
    have heq : σ.apply = hhomeo := by ext x; rfl
    rw [heq]
    exact hhomeo.measurableEmbedding
  unfold fourierChar RigidMotion.image
  rw [hmp.setIntegral_image_emb hemb _ Ω, ← integral_mul_left]
  congr 1
  ext x
  unfold RigidMotion.apply
  have hinner : ⟪ξ, σ.linear x⟫ = ⟪σ.linear.symm ξ, x⟫ := by
    have h := σ.linear.inner_map_map (σ.linear.symm ξ) x
    simpa using h
  rw [inner_add_right, hinner, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]

/--
**Rigid-Motion Invariance of Fourier-Sphere Vanishing
(`fourierChar_sphere_zero_iff_rigidMotion_invariant`)**:
For every dimension `d : ℕ`, every set `Ω : Set (Euc d)`, every rigid motion `σ : RigidMotion d`,
and every spectral level `μ : ℝ`, vanishing of `fourierChar` on the sphere `{ξ | ‖ξ‖² = μ}` is
invariant under `Ω ↦ σ.image Ω`.
-/
theorem fourierChar_sphere_zero_iff_rigidMotion_invariant {d : ℕ} (Ω : Set (Euc d))
    (σ : RigidMotion d) (μ : ℝ) :
    (∀ ξ : Euc d, ‖ξ‖ ^ 2 = μ → fourierChar (σ.image Ω) ξ = 0) ↔
      (∀ ξ : Euc d, ‖ξ‖ ^ 2 = μ → fourierChar Ω ξ = 0) := by
  constructor
  · intro h η hη
    have hξ_norm : ‖σ.linear η‖ ^ 2 = μ := by
      rw [σ.linear.norm_map, hη]
    have h0 := h (σ.linear η) hξ_norm
    rw [fourierChar_rigidMotion, LinearIsometryEquiv.symm_apply_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  · intro h ξ hξ
    rw [fourierChar_rigidMotion]
    have hnorm : ‖σ.linear.symm ξ‖ ^ 2 = μ := by
      rw [σ.linear.symm.norm_map, hξ]
    rw [h (σ.linear.symm ξ) hnorm, mul_zero]

/--
Scaled Euclidean inverse Fourier transform matching `eucFourier` and `fourierChar`:
`eucFourierInv g x = (2π)^(-d) • ∫ ξ : Euc d, exp(i ⟪ξ, x⟫) * g ξ`.
-/
noncomputable def eucFourierInv {d : ℕ} (g : Euc d → ℂ) (x : Euc d) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
    ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ

/--
Exact scaling bridge between `eucFourierInv` and Mathlib's `Real.fourierIntegralInv` (`𝓕⁻`):
`eucFourierInv g x = Real.fourierIntegralInv (fun w => g ((2 * Real.pi) • w)) x`.
-/
theorem eucFourierInv_eq_real_fourierIntegralInv {d : ℕ} (g : Euc d → ℂ) (x : Euc d) :
    eucFourierInv g x = Real.fourierIntegralInv (fun w : Euc d => g ((2 * Real.pi) • w)) x := by
  rw [Real.fourierIntegralInv_eq]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let F : Euc d → ℂ := fun ξ => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ
  have hfun : (fun w : Euc d => 𝐞 ⟪w, x⟫ • g ((2 * Real.pi) • w)) =
      fun w : Euc d => F ((2 * Real.pi) • w) := by
    ext w
    dsimp only [F]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_smul_left]
    congr 2
    push_cast
    ring
  rw [hfun, Measure.integral_comp_smul_of_nonneg (μ := volume) F (2 * Real.pi) (hR := h2pi_pos.le)]
  unfold eucFourierInv
  have hdim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  rw [hdim, Real.rpow_neg h2pi_pos.le, Real.rpow_natCast]

/--
Exact identity `Real.fourierIntegral (Set.indicator Ω 1) w = fourierChar Ω ((2 * Real.pi) • w)`
for every measurable set `Ω : Set (Euc d)`.
-/
theorem real_fourierIntegral_indicator_eq_fourierChar {d : ℕ} {Ω : Set (Euc d)}
    (hmeas : MeasurableSet Ω) (w : Euc d) :
    Real.fourierIntegral (Set.indicator Ω (fun _ : Euc d => (1 : ℂ))) w =
      fourierChar Ω ((2 * Real.pi) • w) := by
  rw [real_fourierIntegral_eq_eucFourier]
  unfold eucFourier fourierChar
  have hrew : (fun x : Euc d =>
        Complex.exp (-Complex.I * (⟪(2 * Real.pi) • w, x⟫ : ℂ)) *
          Set.indicator Ω (fun _ : Euc d => (1 : ℂ)) x) =
      Set.indicator Ω (fun x : Euc d => Complex.exp (-Complex.I * (⟪(2 * Real.pi) • w, x⟫ : ℂ))) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hrew, integral_indicator hmeas]

/--
**Pointwise Fourier Inversion for `fourierChar Ω` on Open Bounded Sets
(`eucFourierInv_fourierChar_eq_one_on_open`)**:
If `Ω ⊆ Euc d` is open and bounded and `fourierChar Ω` is integrable on `Euc d`, then by
Mathlib's `MeasureTheory.Integrable.fourier_inversion`, `eucFourierInv (fourierChar Ω) x = 1`
for every `x ∈ Ω`.
-/
theorem eucFourierInv_fourierChar_eq_one_on_open {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hint : Integrable (fourierChar Ω) volume) :
    ∀ x ∈ Ω, eucFourierInv (fourierChar Ω) x = 1 := by
  intro x hx
  let f : Euc d → ℂ := Set.indicator Ω (fun _ : Euc d => (1 : ℂ))
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff hopen.measurableSet]
    exact integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hhat_eq : Real.fourierIntegral f = fun w : Euc d => fourierChar Ω ((2 * Real.pi) • w) :=
    funext fun w => real_fourierIntegral_indicator_eq_fourierChar hopen.measurableSet w
  have hhat_int : Integrable (Real.fourierIntegral f) volume := by
    rw [hhat_eq]
    exact hint.comp_smul h2pi_ne
  have hcontAt : ContinuousAt f x := by
    have hev : f =ᶠ[𝓝 x] (fun _ : Euc d => (1 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [f, hy]
    exact (continuousAt_const : ContinuousAt (fun _ : Euc d => (1 : ℂ)) x).congr hev.symm
  have hinv := hf_int.fourier_inversion hhat_int hcontAt
  rw [eucFourierInv_eq_real_fourierIntegralInv, ← hhat_eq, hinv]
  simp [f, hx]

private lemma norm_cexp_I_inner {d : ℕ} (ξ x : Euc d) :
    ‖Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
  have heq : Complex.I * (⟪ξ, x⟫ : ℂ) = ((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private noncomputable def innerComplexCLM {d : ℕ} (ξ : Euc d) : Euc d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ ξ)

private lemma innerComplexCLM_apply {d : ℕ} (ξ h : Euc d) :
    innerComplexCLM ξ h = (⟪ξ, h⟫ : ℂ) := rfl

private noncomputable def fourierInvKernel {d : ℕ} (g : Euc d → ℂ) (x ξ : Euc d) : ℂ :=
  Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ

private lemma aestronglyMeasurable_fourierInvKernel {d : ℕ} {g : Euc d → ℂ}
    (hg : Integrable g volume) (x : Euc d) :
    AEStronglyMeasurable (fun ξ : Euc d => fourierInvKernel g x ξ) volume := by
  have hcont : Continuous (fun ξ : Euc d => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  exact hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable

private lemma hasFDerivAt_fourierInvKernel_realPart {d : ℕ} (φ : ℂ →L[ℝ] ℝ)
    (g : Euc d → ℂ) (x ξ : Euc d) :
    HasFDerivAt (fun y : Euc d => φ (fourierInvKernel g y ξ))
      ((φ (Complex.I * fourierInvKernel g x ξ)) • (innerSL ℝ ξ)) x := by
  have hlin : HasFDerivAt (fun y : Euc d => Complex.I * (⟪ξ, y⟫ : ℂ))
      (Complex.I • innerComplexCLM ξ) x := by
    have h1 : HasFDerivAt (fun y : Euc d => innerComplexCLM ξ y) (innerComplexCLM ξ) x :=
      (innerComplexCLM ξ).hasFDerivAt
    simpa [innerComplexCLM_apply, smul_eq_mul] using h1.const_smul Complex.I
  have hexp : HasFDerivAt (fun y : Euc d => Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)))
      (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) • (Complex.I • innerComplexCLM ξ)) x := by
    have hcexp : HasFDerivAt Complex.exp
        (((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)))).restrictScalars ℝ)
        (Complex.I * (⟪ξ, x⟫ : ℂ)) :=
      (Complex.hasDerivAt_exp (Complex.I * (⟪ξ, x⟫ : ℂ))).hasFDerivAt.restrictScalars ℝ
    have hcomp := hcexp.comp x hlin
    convert hcomp using 1
    ext h
    simp [smul_eq_mul, mul_comm]
  have hmul := hexp.mul_const (g ξ)
  have hcomp := φ.hasFDerivAt.comp x hmul
  convert hcomp using 1
  ext h
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply, innerComplexCLM_apply,
    smul_eq_mul, fourierInvKernel]
  have hreal : g ξ * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (Complex.I * (⟪ξ, h⟫ : ℂ))) =
      ⟪ξ, h⟫ • (Complex.I * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ)) := by
    rw [Complex.real_smul]
    ring
  rw [hreal, φ.map_smul, smul_eq_mul, mul_comm]

private lemma realFourierPart_contDiff1 {d : ℕ} (φ : ℂ →L[ℝ] ℝ) {g : Euc d → ℂ}
    (hg0 : Integrable g volume)
    (hg1 : Integrable (fun ξ : Euc d => ‖ξ‖ * ‖g ξ‖) volume) :
    (∀ x : Euc d,
      HasFDerivAt (fun y : Euc d => ∫ ξ : Euc d, φ (fourierInvKernel g y ξ))
        (∫ ξ : Euc d, (φ (Complex.I * fourierInvKernel g x ξ)) • (innerSL ℝ ξ)) x) ∧
    (∀ x : Euc d,
      Integrable (fun ξ : Euc d => (φ (Complex.I * fourierInvKernel g x ξ)) • (innerSL ℝ ξ))
        volume) ∧
    ContDiff ℝ 1 (fun x : Euc d => ∫ ξ : Euc d, φ (fourierInvKernel g x ξ)) := by
  let K0 : Euc d → Euc d → ℝ := fun x ξ => φ (fourierInvKernel g x ξ)
  let K1 : Euc d → Euc d → (Euc d →L[ℝ] ℝ) :=
    fun x ξ => (φ (Complex.I * fourierInvKernel g x ξ)) • (innerSL ℝ ξ)
  let I0 : Euc d → ℝ := fun x => ∫ ξ : Euc d, K0 x ξ
  let I1 : Euc d → (Euc d →L[ℝ] ℝ) := fun x => ∫ ξ : Euc d, K1 x ξ
  have hK0_meas : ∀ x : Euc d, AEStronglyMeasurable (K0 x) volume := fun x =>
    φ.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_fourierInvKernel hg0 x)
  have hK1_meas : ∀ x : Euc d, AEStronglyMeasurable (K1 x) volume := fun x =>
    (φ.continuous.comp_aestronglyMeasurable
      ((aestronglyMeasurable_fourierInvKernel hg0 x).const_mul Complex.I)).smul
      (innerSL ℝ).continuous.aestronglyMeasurable
  have hK1_bound : ∀ (x ξ : Euc d), ‖K1 x ξ‖ ≤ ‖φ‖ * (‖ξ‖ * ‖g ξ‖) := by
    intro x ξ
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    simp only [K1, ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul]
    have h1 : |φ (Complex.I * fourierInvKernel g x ξ)| ≤ ‖φ‖ * ‖g ξ‖ := by
      rw [← Real.norm_eq_abs]
      calc
        ‖φ (Complex.I * fourierInvKernel g x ξ)‖
            ≤ ‖φ‖ * ‖Complex.I * fourierInvKernel g x ξ‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖g ξ‖ := by
              unfold fourierInvKernel
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_cexp_I_inner, one_mul]
    have h2 : |⟪ξ, h⟫| ≤ ‖ξ‖ * ‖h‖ := abs_real_inner_le_norm ξ h
    calc
      |φ (Complex.I * fourierInvKernel g x ξ)| * |⟪ξ, h⟫|
          ≤ (‖φ‖ * ‖g ξ‖) * (‖ξ‖ * ‖h‖) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = ‖φ‖ * (‖ξ‖ * ‖g ξ‖) * ‖h‖ := by ring
  have hK0_int : ∀ x : Euc d, Integrable (K0 x) volume := by
    intro x
    refine (hg0.norm.const_mul ‖φ‖).mono' (hK0_meas x) (Eventually.of_forall fun ξ => ?_)
    calc
      ‖K0 x ξ‖ ≤ ‖φ‖ * ‖fourierInvKernel g x ξ‖ := φ.le_opNorm _
      _ = ‖φ‖ * ‖g ξ‖ := by unfold fourierInvKernel; rw [norm_mul, norm_cexp_I_inner, one_mul]
  have hK1_int : ∀ x : Euc d, Integrable (K1 x) volume := fun x =>
    (hg1.const_mul ‖φ‖).mono' (hK1_meas x) (Eventually.of_forall fun ξ => hK1_bound x ξ)
  have hI0_fderiv : ∀ x : Euc d, HasFDerivAt I0 (I1 x) x := fun x =>
    hasFDerivAt_integral_of_dominated_of_fderiv_le (ε := (1 : ℝ)) zero_lt_one
      (Eventually.of_forall hK0_meas) (hK0_int x) (hK1_meas x)
      (Eventually.of_forall fun ξ y _ => hK1_bound y ξ) (hg1.const_mul ‖φ‖)
      (Eventually.of_forall fun ξ y _ => hasFDerivAt_fourierInvKernel_realPart φ g y ξ)
  have hI1_cont : Continuous I1 := by
    refine continuous_of_dominated
      (F := K1) (bound := fun ξ => ‖φ‖ * (‖ξ‖ * ‖g ξ‖))
      hK1_meas (fun x => Eventually.of_forall fun ξ => hK1_bound x ξ) (hg1.const_mul ‖φ‖)
      (Eventually.of_forall fun ξ => ?_)
    have hcont_k0 : Continuous (fun x : Euc d => fourierInvKernel g x ξ) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).mul continuous_const
    exact (φ.continuous.comp (continuous_const.mul hcont_k0)).smul continuous_const
  have hfderiv_I0 : fderiv ℝ I0 = I1 := funext fun x => (hI0_fderiv x).fderiv
  have hI0_cd1 : ContDiff ℝ 1 I0 := by
    rw [contDiff_one_iff_fderiv]
    exact ⟨fun x => (hI0_fderiv x).differentiableAt, hfderiv_I0.symm ▸ hI1_cont⟩
  exact ⟨hI0_fderiv, hK1_int, hI0_cd1⟩

private lemma realFourierPart_contDiff_and_laplacian {d : ℕ} (φ : ℂ →L[ℝ] ℝ) {g : Euc d → ℂ}
    (hg0 : Integrable g volume)
    (hg1 : Integrable (fun ξ : Euc d => ‖ξ‖ * ‖g ξ‖) volume)
    (hg2 : Integrable (fun ξ : Euc d => ‖ξ‖ ^ 2 * ‖g ξ‖) volume) :
    ContDiff ℝ 2 (fun x : Euc d => ∫ ξ : Euc d, φ (fourierInvKernel g x ξ)) ∧
    ∀ x : Euc d,
      laplacian (fun y : Euc d => ∫ ξ : Euc d, φ (fourierInvKernel g y ξ)) x =
        -φ (∫ ξ : Euc d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)) := by
  let I0 : Euc d → ℝ := fun x => ∫ ξ : Euc d, φ (fourierInvKernel g x ξ)
  let I1 : Euc d → (Euc d →L[ℝ] ℝ) :=
    fun x => ∫ ξ : Euc d, (φ (Complex.I * fourierInvKernel g x ξ)) • (innerSL ℝ ξ)
  rcases realFourierPart_contDiff1 φ hg0 hg1 with ⟨hI0_fderiv, hK1_int, _⟩
  have hfderiv_I0 : fderiv ℝ I0 = I1 := funext fun x => (hI0_fderiv x).fderiv
  -- For each coordinate `i : Fin d`, the partial derivative `x ↦ I1 x e_i` is the same
  -- scalar Fourier integral applied to `g_i ξ := Complex.I * (ξ i : ℂ) * g ξ`.
  have hgi_int : ∀ i : Fin d,
      Integrable (fun ξ : Euc d => Complex.I * ((ξ i : ℝ) : ℂ) * g ξ) volume ∧
      Integrable (fun ξ : Euc d => ‖ξ‖ * ‖Complex.I * ((ξ i : ℝ) : ℂ) * g ξ‖) volume := by
    intro i
    have hcont_i : Continuous (fun ξ : Euc d => Complex.I * ((ξ i : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous)
    have habs_le : ∀ ξ : Euc d, |ξ i| ≤ ‖ξ‖ := by
      intro ξ
      have hsq : (ξ i) ^ 2 ≤ ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
        have h1 := Finset.single_le_sum (f := fun j : Fin d => ‖ξ j‖ ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg ξ)] at hsqrt
    have hnorm_gi : ∀ ξ : Euc d, ‖Complex.I * ((ξ i : ℝ) : ℂ) * g ξ‖ = |ξ i| * ‖g ξ‖ := by
      intro ξ
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h0 : Integrable (fun ξ : Euc d => Complex.I * ((ξ i : ℝ) : ℂ) * g ξ) volume := by
      refine hg1.mono' (hcont_i.aestronglyMeasurable.mul hg0.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [hnorm_gi ξ]
      exact mul_le_mul_of_nonneg_right (habs_le ξ) (norm_nonneg _)
    have h1 : Integrable (fun ξ : Euc d => ‖ξ‖ * ‖Complex.I * ((ξ i : ℝ) : ℂ) * g ξ‖) volume := by
      refine hg2.mono'
        (continuous_norm.aestronglyMeasurable.mul h0.norm.aestronglyMeasurable)
        (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm_gi ξ]
      calc
        ‖ξ‖ * (|ξ i| * ‖g ξ‖) ≤ ‖ξ‖ * (‖ξ‖ * ‖g ξ‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (habs_le ξ) (norm_nonneg _))
            (norm_nonneg ξ)
        _ = ‖ξ‖ ^ 2 * ‖g ξ‖ := by ring
    exact ⟨h0, h1⟩
  have hI1_coord : ∀ (i : Fin d) (x : Euc d),
      I1 x (EuclideanSpace.single i (1 : ℝ)) =
        ∫ ξ : Euc d, φ (fourierInvKernel (fun η => Complex.I * ((η i : ℝ) : ℂ) * g η) x ξ) := by
    intro i x
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    let ev : (Euc d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ei
    change ev (I1 x) = _
    rw [(ev.integral_comp_comm (hK1_int x)).symm]
    congr 1
    ext ξ
    change φ (Complex.I * fourierInvKernel g x ξ) * ⟪ξ, ei⟫ = _
    have hinner_ei : ⟪ξ, ei⟫ = ξ i := by
      dsimp only [ei]
      rw [PiLp.inner_apply]
      simp [EuclideanSpace.single_apply]
    rw [hinner_ei, mul_comm, ← smul_eq_mul, ← φ.map_smul, Complex.real_smul]
    congr 1
    unfold fourierInvKernel
    ring
  -- Reconstruct `I1 x = ∑ i, (I1 x e_i) • proj i` so `ContDiff ℝ 1 I1` follows directly from the
  -- scalar `ContDiff ℝ 1` partial derivatives without integrating in 2nd-order CLM spaces.
  have hI1_decomp : I1 = fun x : Euc d =>
      ∑ i : Fin d, (I1 x (EuclideanSpace.single i (1 : ℝ))) • (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) := by
    ext x h
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
      Pi.smul_apply, smul_eq_mul]
    have hh : h = ∑ i : Fin d, (h i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      change h j = (∑ i : Fin d, (h i) • EuclideanSpace.single i (1 : ℝ)) j
      rw [Finset.sum_apply]
      simp [EuclideanSpace.single_apply]
    conv_lhs => rw [hh]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, smul_eq_mul, mul_comm]
    rfl
  have hI1_cd1 : ContDiff ℝ 1 I1 := by
    rw [hI1_decomp]
    refine ContDiff.sum fun i _ => ?_
    have hpi_cd : ContDiff ℝ 1 (fun x : Euc d => I1 x (EuclideanSpace.single i (1 : ℝ))) := by
      have hfun : (fun x : Euc d => I1 x (EuclideanSpace.single i (1 : ℝ))) =
          fun x => ∫ ξ : Euc d, φ (fourierInvKernel (fun η => Complex.I * ((η i : ℝ) : ℂ) * g η) x ξ) :=
        funext fun x => hI1_coord i x
      rw [hfun]
      exact (realFourierPart_contDiff1 φ (hgi_int i).1 (hgi_int i).2).2.2
    exact hpi_cd.smul contDiff_const
  have hI0_cd2 : ContDiff ℝ 2 I0 := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_fderiv]
    exact ⟨fun x => (hI0_fderiv x).differentiableAt, by simp, hfderiv_I0.symm ▸ hI1_cd1⟩
  refine ⟨hI0_cd2, ?_⟩
  intro x
  have hpart_i : ∀ i : Fin d,
      fderiv ℝ (fun y : Euc d => fderiv ℝ I0 y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      ∫ ξ : Euc d, φ (-fourierInvKernel g x ξ) * (ξ i) ^ 2 := by
    intro i
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    let gi : Euc d → ℂ := fun η => Complex.I * ((η i : ℝ) : ℂ) * g η
    have hfun : (fun y : Euc d => fderiv ℝ I0 y ei) =
        fun y => ∫ ξ : Euc d, φ (fourierInvKernel gi y ξ) := by
      ext y
      rw [hfderiv_I0]
      exact hI1_coord i y
    rw [hfun]
    rcases realFourierPart_contDiff1 φ (hgi_int i).1 (hgi_int i).2 with ⟨hfd_gi, hint_gi, _⟩
    rw [(hfd_gi x).fderiv]
    let ev : (Euc d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ei
    change ev (∫ ξ : Euc d, (φ (Complex.I * fourierInvKernel gi x ξ)) • (innerSL ℝ ξ)) = _
    rw [(ev.integral_comp_comm (hint_gi x)).symm]
    congr 1
    ext ξ
    change φ (Complex.I * fourierInvKernel gi x ξ) * ⟪ξ, ei⟫ = _
    have hinner_ei : ⟪ξ, ei⟫ = ξ i := by
      dsimp only [ei]
      rw [PiLp.inner_apply]
      simp [EuclideanSpace.single_apply]
    have hval : Complex.I * fourierInvKernel gi x ξ =
        (ξ i) • (-fourierInvKernel g x ξ) := by
      dsimp only [gi]
      unfold fourierInvKernel
      rw [Complex.real_smul]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.I * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (Complex.I * ((ξ i : ℝ) : ℂ) * g ξ))
            = (Complex.I * Complex.I) * ((ξ i : ℝ) : ℂ) *
                (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ) := by ring
        _ = ((ξ i : ℝ) : ℂ) * -(Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ) := by
              rw [hI2]; ring
    rw [hinner_ei, hval, φ.map_smul, smul_eq_mul]
    ring
  have hterm_int : ∀ i : Fin d,
      Integrable (fun ξ : Euc d => φ (-fourierInvKernel g x ξ) * (ξ i) ^ 2) volume := by
    intro i
    have hcont : Continuous (fun ξ : Euc d => (ξ i) ^ 2) :=
      ((EuclideanSpace.proj i).continuous).pow 2
    refine (hg2.const_mul ‖φ‖).mono'
      ((φ.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_fourierInvKernel hg0 x).neg).mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Real.norm_eq_abs ((ξ i) ^ 2), abs_of_nonneg (sq_nonneg (ξ i))]
    have h0 : ‖φ (-fourierInvKernel g x ξ)‖ ≤ ‖φ‖ * ‖g ξ‖ := by
      calc
        ‖φ (-fourierInvKernel g x ξ)‖ ≤ ‖φ‖ * ‖-fourierInvKernel g x ξ‖ := φ.le_opNorm _
        _ = ‖φ‖ * ‖g ξ‖ := by unfold fourierInvKernel; rw [norm_neg, norm_mul, norm_cexp_I_inner, one_mul]
    have hle : (ξ i) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      have h1 := Finset.single_le_sum (f := fun j : Fin d => ‖ξ j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      simpa [Real.norm_eq_abs, sq_abs] using h1
    calc
      ‖φ (-fourierInvKernel g x ξ)‖ * (ξ i) ^ 2
          ≤ (‖φ‖ * ‖g ξ‖) * ‖ξ‖ ^ 2 := mul_le_mul h0 hle (sq_nonneg _) (by positivity)
      _ = ‖φ‖ * (‖ξ‖ ^ 2 * ‖g ξ‖) := by ring
  have hsq_int : Integrable
      (fun ξ : Euc d => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ))
      volume := by
    have hcont : Continuous (fun ξ : Euc d => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_norm.pow 2)
    have hrew : (fun ξ : Euc d =>
          Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)) =
        fun ξ => fourierInvKernel g x ξ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ; unfold fourierInvKernel; ring
    rw [hrew]
    refine hg2.mono' ((aestronglyMeasurable_fourierInvKernel hg0 x).mul hcont.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    unfold fourierInvKernel
    rw [norm_mul, norm_mul, norm_cexp_I_inner, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), mul_comm]
  unfold laplacian
  calc
    ∑ i : Fin d,
        fderiv ℝ (fun y : Euc d => fderiv ℝ I0 y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ))
        = ∑ i : Fin d, ∫ ξ : Euc d, φ (-fourierInvKernel g x ξ) * (ξ i) ^ 2 :=
          Finset.sum_congr rfl fun i _ => hpart_i i
    _ = ∫ ξ : Euc d, ∑ i : Fin d, φ (-fourierInvKernel g x ξ) * (ξ i) ^ 2 :=
          (integral_finset_sum Finset.univ fun i _ => hterm_int i).symm
    _ = ∫ ξ : Euc d, -φ (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)) := by
          congr 1
          ext ξ
          have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
          rw [← Finset.mul_sum, ← hnorm_sq, map_neg, neg_mul, mul_comm, ← smul_eq_mul,
            ← φ.map_smul, Complex.real_smul]
          congr 2
          unfold fourierInvKernel
          ring
    _ = -(∫ ξ : Euc d, φ (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ))) :=
          integral_neg _
    _ = -φ (∫ ξ : Euc d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)) := by
          rw [φ.integral_comp_comm hsq_int]

/--
**`C²` Regularity and Exact Fourier-Multiplier Laplacian of `eucFourierInv`
(`fourierInv_smooth_and_laplacian_of_decay`)**:
Let `d : ℕ` and `g : Euc d → ℂ` satisfy the quadratic moment decay conditions:
`Integrable g volume`, `Integrable (fun ξ => ‖ξ‖ * ‖g ξ‖) volume`, and
`Integrable (fun ξ => ‖ξ‖ ^ 2 * ‖g ξ‖) volume`.
Then by differentiation twice under the Bochner integral via
`hasFDerivAt_integral_of_dominated_of_fderiv_le`:
1. Both real and imaginary parts `(eucFourierInv g ·).re` and `(eucFourierInv g ·).im` are
   globally `ContDiff ℝ 2` on `Euc d`, and
2. Pointwise at every `x : Euc d`:
   `(laplacian (fun y => (eucFourierInv g y).re) x : ℂ) + Complex.I * (laplacian (fun y => (eucFourierInv g y).im) x : ℂ) = -eucFourierInv (fun ξ => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) x`.
-/
theorem fourierInv_smooth_and_laplacian_of_decay {d : ℕ} {g : Euc d → ℂ}
    (hg0 : Integrable g volume)
    (hg1 : Integrable (fun ξ : Euc d => ‖ξ‖ * ‖g ξ‖) volume)
    (hg2 : Integrable (fun ξ : Euc d => ‖ξ‖ ^ 2 * ‖g ξ‖) volume) :
    ContDiff ℝ 2 (fun x : Euc d => (eucFourierInv g x).re) ∧
    ContDiff ℝ 2 (fun x : Euc d => (eucFourierInv g x).im) ∧
    ∀ x : Euc d,
      (laplacian (fun y : Euc d => (eucFourierInv g y).re) x : ℂ) +
        Complex.I * (laplacian (fun y : Euc d => (eucFourierInv g y).im) x : ℂ) =
      -eucFourierInv (fun ξ : Euc d => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) x := by
  set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ))
  have hK0_int : ∀ x : Euc d, Integrable (fun ξ : Euc d => fourierInvKernel g x ξ) volume := by
    intro x
    refine hg0.norm.mono' (aestronglyMeasurable_fourierInvKernel hg0 x)
      (Eventually.of_forall fun ξ => ?_)
    unfold fourierInvKernel
    rw [norm_mul, norm_cexp_I_inner, one_mul]
  have hre_eq : (fun x : Euc d => (eucFourierInv g x).re) =
      fun x => c * ∫ ξ : Euc d, Complex.reCLM (fourierInvKernel g x ξ) := by
    ext x
    unfold eucFourierInv
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change c * Complex.reCLM (∫ ξ : Euc d, fourierInvKernel g x ξ) = _
    rw [← Complex.reCLM.integral_comp_comm (hK0_int x)]
  have him_eq : (fun x : Euc d => (eucFourierInv g x).im) =
      fun x => c * ∫ ξ : Euc d, Complex.imCLM (fourierInvKernel g x ξ) := by
    ext x
    unfold eucFourierInv
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    change c * Complex.imCLM (∫ ξ : Euc d, fourierInvKernel g x ξ) = _
    rw [← Complex.imCLM.integral_comp_comm (hK0_int x)]
  rcases realFourierPart_contDiff_and_laplacian Complex.reCLM hg0 hg1 hg2 with ⟨hre_cd, hre_lap⟩
  rcases realFourierPart_contDiff_and_laplacian Complex.imCLM hg0 hg1 hg2 with ⟨him_cd, him_lap⟩
  have hv_re_cd2 : ContDiff ℝ 2 (fun x : Euc d => (eucFourierInv g x).re) := by
    rw [hre_eq]
    exact contDiff_const.mul hre_cd
  have hv_im_cd2 : ContDiff ℝ 2 (fun x : Euc d => (eucFourierInv g x).im) := by
    rw [him_eq]
    exact contDiff_const.mul him_cd
  have hlap_const_mul : ∀ {f : Euc d → ℝ}, ContDiff ℝ 2 f → ∀ x : Euc d,
      laplacian (fun y => c * f y) x = c * laplacian f x := by
    intro f hf x
    unfold laplacian
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    have h1 : (fun y : Euc d => fderiv ℝ (fun z => c * f z) y ei) =
        fun y => c * (fderiv ℝ f y ei) := by
      ext y
      have hfd := ((hf.differentiable (by norm_num) y).hasFDerivAt.const_mul c).fderiv
      rw [hfd]
      rfl
    rw [h1]
    have hf1 : ContDiff ℝ 1 (fun y : Euc d => fderiv ℝ f y ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hf.fderiv_right (m := 1) (by norm_num))
    have hfd2 := ((hf1.differentiable (by norm_num) x).hasFDerivAt.const_mul c).fderiv
    rw [hfd2]
    rfl
  refine ⟨hv_re_cd2, hv_im_cd2, ?_⟩
  intro x
  rw [hre_eq, him_eq, hlap_const_mul hre_cd x, hlap_const_mul him_cd x, hre_lap x, him_lap x]
  set Z : ℂ := ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)
  change ((c * -Z.re : ℝ) : ℂ) + Complex.I * ((c * -Z.im : ℝ) : ℂ) = -(c • Z)
  rw [Complex.real_smul]
  have hZ : (Z.re : ℂ) + Complex.I * (Z.im : ℂ) = Z := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  calc
    ((c * -Z.re : ℝ) : ℂ) + Complex.I * ((c * -Z.im : ℝ) : ℂ)
        = -(c : ℂ) * ((Z.re : ℂ) + Complex.I * (Z.im : ℂ)) := by push_cast; ring
    _ = -(c : ℂ) * Z := by rw [hZ]
    _ = -((c : ℂ) * Z) := by ring

/--
**Target 5 Reverse Reduction from an Algebraic Fourier Quotient (`target5_reverse_of_fourier_quotient_compactSupport`)**:
Let `d ≥ 1`, let `Ω ⊆ Euc d` be open, nonempty, bounded, and regular (`frontier Ω ⊆ closure (closure Ω)ᶜ`,
automatic for every `IsC2Domain Ω`). Suppose there exist an arbitrary complex spectral parameter
`μ : ℂ` and `g : Euc d → ℂ` with quadratic moment decay (`g`, `‖ξ‖ * ‖g ξ‖`, `‖ξ‖² * ‖g ξ‖` in `L¹`)
solving the algebraic division identity
`∀ ξ : Euc d, (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ = -fourierChar Ω ξ`,
such that `v := eucFourierInv g` vanishes outside `closure Ω`.

Then WITHOUT assuming `μ` is real or positive and WITHOUT assuming Fourier inversion separately
(which is proved automatically from `hg0, hg2, hquot` via Mathlib's `MeasureTheory.Integrable.fourier_inversion`),
differentiation under the integral sign plus Williams (1976) (`williams_complex_helmholtz_gives_real_schiffer`)
deduce unconditionally:
`μ.im = 0 ∧ 0 < μ.re ∧ IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (eucFourierInv g x).re) μ.re`.
-/
theorem target5_reverse_of_fourier_quotient_compactSupport {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hreg : frontier Ω ⊆ closure (closure Ω)ᶜ)
    {μ : ℂ} {g : Euc d → ℂ}
    (hg0 : Integrable g volume)
    (hg1 : Integrable (fun ξ : Euc d => ‖ξ‖ * ‖g ξ‖) volume)
    (hg2 : Integrable (fun ξ : Euc d => ‖ξ‖ ^ 2 * ‖g ξ‖) volume)
    (hquot : ∀ ξ : Euc d, (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ = -fourierChar Ω ξ)
    (hsupp : ∀ x ∉ closure Ω, eucFourierInv g x = 0) :
    μ.im = 0 ∧
    0 < μ.re ∧
    IsSchifferOverdetermined Ω (fun x : Euc d => 1 + μ.re * (eucFourierInv g x).re) μ.re := by
  let v : Euc d → ℂ := eucFourierInv g
  let v_re : Euc d → ℝ := fun x => (v x).re
  let v_im : Euc d → ℝ := fun x => (v x).im
  -- Step 1: Differentiate twice under the inverse Fourier integral.
  rcases fourierInv_smooth_and_laplacian_of_decay hg0 hg1 hg2 with ⟨hre_cd2, him_cd2, hlap⟩
  -- Step 2: Deduce `Integrable (fourierChar Ω) volume` from `hg0`, `hg2`, and `hquot`,
  -- then apply Mathlib's `MeasureTheory.Integrable.fourier_inversion` on open `Ω`.
  have hsq_g_int : Integrable (fun ξ : Euc d => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) volume := by
    have hcont : Continuous (fun ξ : Euc d => ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_norm.pow 2)
    refine hg2.mono' (hcont.aestronglyMeasurable.mul hg0.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hfc_eq : fourierChar Ω = fun ξ : Euc d => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ - μ * g ξ := by
    ext ξ
    have hq := hquot ξ
    calc
      fourierChar Ω ξ = -(-fourierChar Ω ξ) := (neg_neg _).symm
      _ = -((μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ) := by rw [hq]
      _ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ - μ * g ξ := by ring
  have hfc_int : Integrable (fourierChar Ω) volume := by
    rw [hfc_eq]
    exact hsq_g_int.sub (hg0.const_mul μ)
  have hinv_one : ∀ x ∈ Ω, eucFourierInv (fourierChar Ω) x = 1 :=
    eucFourierInv_fourierChar_eq_one_on_open hopen hbdd hfc_int
  -- Step 3: Verify the pointwise complex inhomogeneous Helmholtz equation `Δv + μ v = -1` on `Ω`.
  have hpde : ∀ x ∈ Ω,
      (laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ) + μ * v x = -1 := by
    intro x hx
    rw [hlap x]
    have hI_g : Integrable (fun ξ : Euc d => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ) volume := by
      refine hg0.norm.mono' (aestronglyMeasurable_fourierInvKernel hg0 x)
        (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_cexp_I_inner, one_mul]
    have hI_sq : Integrable
        (fun ξ : Euc d => Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ))
        volume := by
      refine hg2.mono' ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
        hsq_g_int.aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
      rw [norm_mul, norm_cexp_I_inner, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
    have hcomb :
        -eucFourierInv (fun ξ : Euc d => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) x + μ * eucFourierInv g x =
          -eucFourierInv (fourierChar Ω) x := by
      unfold eucFourierInv
      set c : ℝ := (2 * Real.pi) ^ (-(d : ℝ))
      have hmul_c : μ * (c • ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ) =
          c • ∫ ξ : Euc d, μ * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ) := by
        rw [integral_mul_left, Complex.real_smul, Complex.real_smul]
        ring
      have hI_sq_neg : Integrable
          (fun ξ : Euc d => -(Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)))
          volume := hI_sq.neg
      rw [hmul_c, ← smul_neg, ← smul_add, ← smul_neg]
      congr 1
      rw [← integral_neg, ← integral_add hI_sq_neg (hI_g.const_mul μ), ← integral_neg]
      congr 1
      ext ξ
      have hq := hquot ξ
      calc
        -(Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ)) +
            μ * (Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ)
            = Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * ((μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ) := by
              ring
        _ = Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * (-fourierChar Ω ξ) := by rw [hq]
        _ = -(Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * fourierChar Ω ξ) := by ring
    change -eucFourierInv (fun ξ : Euc d => ((‖ξ‖ ^ 2 : ℝ) : ℂ) * g ξ) x +
      μ * eucFourierInv g x = -1
    rw [hcomb, hinv_one x hx]
  -- Step 4: Boundary value and closure Fréchet gradient vanish on `frontier Ω` via `hreg`.
  have hv_cont : Continuous v := by
    have hfun : v = fun x => (v_re x : ℂ) + Complex.I * (v_im x : ℂ) := by
      ext x; rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hfun]
    exact (Complex.continuous_ofReal.comp hre_cd2.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp him_cd2.continuous))
  have hv_val : ∀ x ∈ frontier Ω, v x = 0 := by
    intro x hx
    exact closure_minimal (fun y hy => hsupp y hy) (isClosed_eq hv_cont continuous_const) (hreg hx)
  have hgrad_zero : ∀ {f : Euc d → ℝ}, ContDiff ℝ 2 f → (∀ x ∉ closure Ω, f x = 0) →
      ∀ x ∈ frontier Ω, HasFDerivWithinAt f (0 : Euc d →L[ℝ] ℝ) (closure Ω) x := by
    intro f hf hf_supp x hx
    have hsub : (closure Ω)ᶜ ⊆ {y : Euc d | fderiv ℝ f y = 0} := by
      intro y hy
      have hev : f =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
        exact hf_supp z hz
      change fderiv ℝ f y = 0
      rw [hev.fderiv_eq]
      simp [fderiv_const]
    have hfd0 : fderiv ℝ f x = 0 :=
      closure_minimal hsub (isClosed_eq (hf.continuous_fderiv (by norm_num)) continuous_const)
        (hreg hx)
    have hhat : HasFDerivAt f 0 x := hfd0 ▸ (hf.differentiable (by norm_num) x).hasFDerivAt
    exact hhat.hasFDerivWithinAt
  have hv_re_supp : ∀ x ∉ closure Ω, v_re x = 0 := fun x hx => by simp [v_re, v, hsupp x hx]
  have hv_im_supp : ∀ x ∉ closure Ω, v_im x = 0 := fun x hx => by simp [v_im, v, hsupp x hx]
  have hcomplex : IsComplexInhomogeneousHelmholtz Ω v μ :=
    ⟨hre_cd2.contDiffOn, him_cd2.contDiffOn, hpde, hv_val,
      fun x hx => ⟨hgrad_zero hre_cd2 hv_re_supp x hx, hgrad_zero him_cd2 hv_im_supp x hx⟩⟩
  -- Step 5: Williams (1976) spectral reality & positivity theorem yields real Schiffer solution.
  exact williams_complex_helmholtz_gives_real_schiffer hd hopen hne hbdd hcomplex

/--
Specialization of `target5_reverse_of_fourier_quotient_compactSupport` to any `C²` bounded
domain `IsC2Domain Ω` (discharging openness, nonemptiness, boundedness, and
`frontier Ω ⊆ closure (closure Ω)ᶜ` automatically).
-/
theorem target5_reverse_of_fourier_quotient_c2Domain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} (hdom : IsC2Domain Ω)
    {μ : ℂ} {g : Euc d → ℂ}
    (hg0 : Integrable g volume)
    (hg1 : Integrable (fun ξ : Euc d => ‖ξ‖ * ‖g ξ‖) volume)
    (hg2 : Integrable (fun ξ : Euc d => ‖ξ‖ ^ 2 * ‖g ξ‖) volume)
    (hquot : ∀ ξ : Euc d, (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ = -fourierChar Ω ξ)
    (hsupp : ∀ x ∉ closure Ω, eucFourierInv g x = 0) :
    μ.im = 0 ∧
    0 < μ.re ∧
    IsSchifferOverdetermined Ω (fun x : Euc d => 1 + μ.re * (eucFourierInv g x).re) μ.re :=
  target5_reverse_of_fourier_quotient_compactSupport hd
    hdom.1.1 hdom.1.2.1 hdom.1.2.2.1
    (isC2Boundary_frontier_subset_closure_compl_closure hdom.2)
    hg0 hg1 hg2 hquot hsupp

/--
Direct bridge from algebraic Fourier-quotient existence with `L¹` quadratic moment decay to
the complete Part I Target 5 equivalence `ChallengeSpecs.Target_SchifferPompeiuEquivalence d hd`.
-/
theorem target5_full_equivalence_of_fourier_quotient_decay (d : ℕ) (hd : 2 ≤ d)
    (hquot_ex : ∀ Ω : Set (Euc d), IsC2Domain Ω → ¬ HasPompeiuProperty Ω →
      ∃ (μ : ℂ) (g : Euc d → ℂ),
        Integrable g volume ∧
        Integrable (fun ξ : Euc d => ‖ξ‖ * ‖g ξ‖) volume ∧
        Integrable (fun ξ : Euc d => ‖ξ‖ ^ 2 * ‖g ξ‖) volume ∧
        (∀ ξ : Euc d, (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ = -fourierChar Ω ξ) ∧
        (∀ x ∉ closure Ω, eucFourierInv g x = 0)) :
    ChallengeSpecs.Target_SchifferPompeiuEquivalence d hd := by
  intro Ω hdom
  constructor
  · intro hnotpomp
    rcases hquot_ex Ω hdom hnotpomp with ⟨μ, g, hg0, hg1, hg2, hquot, hsupp⟩
    rcases target5_reverse_of_fourier_quotient_c2Domain (by omega) hdom hg0 hg1 hg2 hquot hsupp with
      ⟨_, _, hsch⟩
    exact ⟨fun x => 1 + μ.re * (eucFourierInv g x).re, μ.re, hsch⟩
  · exact target5_forward_isC2Domain d hd Ω hdom

end Pillar1FourierInversion

/-! ## Pillar 2: Full Banach-Space Implicit Function & Lyapunov–Schmidt Reduction -/

section Pillar2BanachLyapunovSchmidt

/--
**Parametric Banach Contraction / Implicit Function Theorem (`banach_implicit_function_contraction`)**:
Let `X` be any metric space and `Y`, `Z` be real Banach spaces. Let `L : Y ≃L[ℝ] Z` be a
bounded linear isomorphism and `N : X × Y → Z` satisfy on `closedBall x₀ δ × closedBall y₀ r`:
1. `Y`-Lipschitz bound `‖N (x, y₁) - N (x, y₂)‖ ≤ κ * ‖y₁ - y₂‖` with contraction constant
   `q := ‖L.symm‖ * κ < 1`,
2. `X`-Lipschitz bound `‖N (x₁, y) - N (x₂, y)‖ ≤ M * dist x₁ x₂`, and
3. ball self-mapping bound `‖L.symm‖ * (‖L y₀ + N (x₀, y₀)‖ + M * δ) ≤ (1 - q) * r`.

Then there exists a function `yStar : X → Y` such that:
- for every `x ∈ closedBall x₀ δ`, `yStar x` is the **UNIQUE** solution in `closedBall y₀ r` of
  `L y + N (x, y) = 0`, and
- `yStar` is explicitly Lipschitz continuous on `closedBall x₀ δ` with constant
  `‖L.symm‖ * M / (1 - ‖L.symm‖ * κ)`.
-/
theorem banach_implicit_function_contraction
    {X Y Z : Type*}
    [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : Y ≃L[ℝ] Z) (N : X × Y → Z)
    (x₀ : X) (y₀ : Y) (δ r κ M : ℝ)
    (hr : 0 ≤ r) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hContr : ‖L.symm.toContinuousLinearMap‖ * κ < 1)
    (hLipY : ∀ x ∈ Metric.closedBall x₀ δ, ∀ y₁ ∈ Metric.closedBall y₀ r,
      ∀ y₂ ∈ Metric.closedBall y₀ r, ‖N (x, y₁) - N (x, y₂)‖ ≤ κ * ‖y₁ - y₂‖)
    (hLipX : ∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
      ∀ y ∈ Metric.closedBall y₀ r, ‖N (x₁, y) - N (x₂, y)‖ ≤ M * dist x₁ x₂)
    (hSelfMap : ‖L.symm.toContinuousLinearMap‖ * (‖L y₀ + N (x₀, y₀)‖ + M * δ) ≤
      (1 - ‖L.symm.toContinuousLinearMap‖ * κ) * r) :
    ∃ yStar : X → Y,
      (∀ x ∈ Metric.closedBall x₀ δ,
        yStar x ∈ Metric.closedBall y₀ r ∧ L (yStar x) + N (x, yStar x) = 0) ∧
      (∀ x ∈ Metric.closedBall x₀ δ, ∀ y ∈ Metric.closedBall y₀ r,
        L y + N (x, y) = 0 → y = yStar x) ∧
      (∀ x₁ ∈ Metric.closedBall x₀ δ, ∀ x₂ ∈ Metric.closedBall x₀ δ,
        ‖yStar x₁ - yStar x₂‖ ≤
          (‖L.symm.toContinuousLinearMap‖ * M / (1 - ‖L.symm.toContinuousLinearMap‖ * κ)) *
            dist x₁ x₂) := by
  set Linv : Z →L[ℝ] Y := L.symm.toContinuousLinearMap
  set q : ℝ := ‖Linv‖ * κ
  have hq_nn : 0 ≤ q := mul_nonneg (norm_nonneg Linv) hκ
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hContr
  have hδ_nonneg_of_mem : ∀ x ∈ Metric.closedBall x₀ δ, dist x x₀ ≤ δ := fun x hx => hx
  have hfp_iff : ∀ (x : X) (y : Y), -Linv (N (x, y)) = y ↔ L y + N (x, y) = 0 := by
    intro x y
    constructor
    · intro h
      have h1 := congrArg L h
      rw [map_neg] at h1
      have h2 : L (Linv (N (x, y))) = N (x, y) := L.apply_symm_apply (N (x, y))
      rw [h2] at h1
      calc
        L y + N (x, y) = -N (x, y) + N (x, y) := by rw [← h1]
        _ = 0 := neg_add_cancel _
    · intro h
      have h1 : N (x, y) = -L y := eq_neg_of_add_eq_zero_right h
      rw [h1, map_neg, neg_neg]
      exact L.symm_apply_apply y
  have hexists : ∀ x ∈ Metric.closedBall x₀ δ,
      ∃! y : Y, y ∈ Metric.closedBall y₀ r ∧ L y + N (x, y) = 0 := by
    intro x hx
    let Tx : Y → Y := fun y => -Linv (N (x, y))
    have hTx_lip : ∀ y₁ ∈ Metric.closedBall y₀ r, ∀ y₂ ∈ Metric.closedBall y₀ r,
        dist (Tx y₁) (Tx y₂) ≤ q * dist y₁ y₂ := by
      intro y₁ hy₁ y₂ hy₂
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : Tx y₁ - Tx y₂ = -Linv (N (x, y₁) - N (x, y₂)) := by
        dsimp only [Tx]
        rw [map_sub]
        abel
      rw [hsub, norm_neg]
      calc
        ‖Linv (N (x, y₁) - N (x, y₂))‖
            ≤ ‖Linv‖ * ‖N (x, y₁) - N (x, y₂)‖ := Linv.le_opNorm _
        _ ≤ ‖Linv‖ * (κ * ‖y₁ - y₂‖) :=
              mul_le_mul_of_nonneg_left (hLipY x hx y₁ hy₁ y₂ hy₂) (norm_nonneg Linv)
        _ = q * ‖y₁ - y₂‖ := by ring
    have hY0 : dist (Tx y₀) y₀ ≤ (1 - q) * r := by
      rw [dist_eq_norm]
      have hsub : Tx y₀ - y₀ = -Linv ((L y₀ + N (x₀, y₀)) + (N (x, y₀) - N (x₀, y₀))) := by
        dsimp only [Tx]
        have hy0_eq : Linv (L y₀) = y₀ := L.symm_apply_apply y₀
        rw [map_add, map_add, map_sub, hy0_eq]
        abel
      have hx₀_mem : x₀ ∈ Metric.closedBall x₀ δ := by
        rw [Metric.mem_closedBall, dist_self]
        exact le_trans dist_nonneg (hδ_nonneg_of_mem x hx)
      have hy₀_mem : y₀ ∈ Metric.closedBall y₀ r := Metric.mem_closedBall_self hr
      rw [hsub, norm_neg]
      calc
        ‖Linv ((L y₀ + N (x₀, y₀)) + (N (x, y₀) - N (x₀, y₀)))‖
            ≤ ‖Linv‖ * ‖(L y₀ + N (x₀, y₀)) + (N (x, y₀) - N (x₀, y₀))‖ := Linv.le_opNorm _
        _ ≤ ‖Linv‖ * (‖L y₀ + N (x₀, y₀)‖ + ‖N (x, y₀) - N (x₀, y₀)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg Linv)
        _ ≤ ‖Linv‖ * (‖L y₀ + N (x₀, y₀)‖ + M * dist x x₀) :=
              mul_le_mul_of_nonneg_left
                (add_le_add_left (hLipX x hx x₀ hx₀_mem y₀ hy₀_mem) _) (norm_nonneg Linv)
        _ ≤ ‖Linv‖ * (‖L y₀ + N (x₀, y₀)‖ + M * δ) :=
              mul_le_mul_of_nonneg_left
                (add_le_add_left (mul_le_mul_of_nonneg_left (hδ_nonneg_of_mem x hx) hM) _)
                (norm_nonneg Linv)
        _ ≤ (1 - q) * r := hSelfMap
    have hRadii : (1 - q) * r + q * r ≤ r := by linarith
    rcases banach_ball_radii_polynomial_existence Tx y₀ r ((1 - q) * r) q hr hq_nn hContr
        hY0 hTx_lip hRadii with ⟨y, ⟨hy_mem, hy_fp⟩, hy_uniq⟩
    refine ⟨y, ⟨hy_mem, (hfp_iff x y).mp hy_fp⟩, ?_⟩
    rintro y' ⟨hy'_mem, hy'_eq⟩
    exact hy_uniq y' ⟨hy'_mem, (hfp_iff x y').mpr hy'_eq⟩
  classical
  let yStar : X → Y := fun x =>
    if hx : x ∈ Metric.closedBall x₀ δ then (hexists x hx).choose else y₀
  have hyStar_spec : ∀ x ∈ Metric.closedBall x₀ δ,
      yStar x ∈ Metric.closedBall y₀ r ∧ L (yStar x) + N (x, yStar x) = 0 := by
    intro x hx
    simp only [yStar, dif_pos hx]
    exact (hexists x hx).choose_spec.1
  have hyStar_uniq : ∀ x ∈ Metric.closedBall x₀ δ, ∀ y ∈ Metric.closedBall y₀ r,
      L y + N (x, y) = 0 → y = yStar x := by
    intro x hx y hy hEq
    simp only [yStar, dif_pos hx]
    exact (hexists x hx).choose_spec.2 y ⟨hy, hEq⟩
  refine ⟨yStar, hyStar_spec, hyStar_uniq, ?_⟩
  intro x₁ hx₁ x₂ hx₂
  have h1 := hyStar_spec x₁ hx₁
  have h2 := hyStar_spec x₂ hx₂
  have hfp1 : yStar x₁ = -Linv (N (x₁, yStar x₁)) := ((hfp_iff x₁ (yStar x₁)).mpr h1.2).symm
  have hfp2 : yStar x₂ = -Linv (N (x₂, yStar x₂)) := ((hfp_iff x₂ (yStar x₂)).mpr h2.2).symm
  have hdiff : yStar x₁ - yStar x₂ =
      -Linv ((N (x₁, yStar x₁) - N (x₁, yStar x₂)) + (N (x₁, yStar x₂) - N (x₂, yStar x₂))) := by
    calc
      yStar x₁ - yStar x₂
          = -Linv (N (x₁, yStar x₁)) - (-Linv (N (x₂, yStar x₂))) := by
            conv_lhs => rw [hfp1, hfp2]
      _ = -Linv ((N (x₁, yStar x₁) - N (x₁, yStar x₂)) +
            (N (x₁, yStar x₂) - N (x₂, yStar x₂))) := by
            rw [map_add, map_sub, map_sub]
            abel
  have hbound : ‖yStar x₁ - yStar x₂‖ ≤
      q * ‖yStar x₁ - yStar x₂‖ + (‖Linv‖ * M) * dist x₁ x₂ := by
    calc
      ‖yStar x₁ - yStar x₂‖
          = ‖Linv ((N (x₁, yStar x₁) - N (x₁, yStar x₂)) +
              (N (x₁, yStar x₂) - N (x₂, yStar x₂)))‖ := by rw [hdiff, norm_neg]
      _ ≤ ‖Linv‖ * ‖(N (x₁, yStar x₁) - N (x₁, yStar x₂)) +
            (N (x₁, yStar x₂) - N (x₂, yStar x₂))‖ := Linv.le_opNorm _
      _ ≤ ‖Linv‖ * (‖N (x₁, yStar x₁) - N (x₁, yStar x₂)‖ +
            ‖N (x₁, yStar x₂) - N (x₂, yStar x₂)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg Linv)
      _ ≤ ‖Linv‖ * (κ * ‖yStar x₁ - yStar x₂‖ + M * dist x₁ x₂) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (hLipY x₁ hx₁ (yStar x₁) h1.1 (yStar x₂) h2.1)
                (hLipX x₁ hx₁ x₂ hx₂ (yStar x₂) h2.1))
              (norm_nonneg Linv)
      _ = q * ‖yStar x₁ - yStar x₂‖ + (‖Linv‖ * M) * dist x₁ x₂ := by ring
  have hstep : (1 - q) * ‖yStar x₁ - yStar x₂‖ ≤ (‖Linv‖ * M) * dist x₁ x₂ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1q_pos]
  linarith

private lemma isClosed_range_idempotent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : P.comp P = P) :
    IsClosed (LinearMap.range P.toLinearMap : Set E) := by
  have heq : (LinearMap.range P.toLinearMap : Set E) =
      (ContinuousLinearMap.id ℝ E - P) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_preimage, Set.mem_singleton_iff, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, sub_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      have h := ContinuousLinearMap.ext_iff.mp hP y
      simpa [ContinuousLinearMap.comp_apply] using h.symm
    · intro hx
      exact ⟨x, hx.symm⟩
  rw [heq]
  exact isClosed_singleton.preimage (ContinuousLinearMap.id ℝ E - P).continuous

private lemma isClosed_ker_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) :
    IsClosed (LinearMap.ker P.toLinearMap : Set E) := by
  have heq : (LinearMap.ker P.toLinearMap : Set E) = P ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact isClosed_singleton.preimage P.continuous

/--
**Full Infinite-Dimensional Banach-Space Lyapunov–Schmidt Reduction
(`banach_lyapunov_schmidt_reduction`)**:
Let `E`, `G` be real Banach spaces split by continuous linear projections
`P : E →L[ℝ] E` (`P ∘ P = P`) into kernel `K = LinearMap.range P.toLinearMap` and complement
`W = LinearMap.ker P.toLinearMap`, and `Q : G →L[ℝ] G` (`Q ∘ Q = Q`) into range
`R = LinearMap.range Q.toLinearMap` and cokernel `C = LinearMap.ker Q.toLinearMap`.
Let `F : E × ℝ → G` satisfy `F (0, λ₀) = 0`, and let `L : E →L[ℝ] G` vanish on `K` and restrict
to a bounded linear isomorphism `L_W : W ≃L[ℝ] R`.

Suppose on the neighborhood `closedBall (0 : E) (δ + r) × closedBall λ₀ δ` the nonlinear remainder
`N(u, λ) = F(u, λ) - L u` satisfies Lipschitz bounds `κ_u` in `u` and `κ_λ` in `λ` with
`‖L_W.symm‖ * (‖Q‖ * κ_u) < 1` and
`‖L_W.symm‖ * (‖Q‖ * (κ_u + κ_λ)) * δ ≤ (1 - ‖L_W.symm‖ * (‖Q‖ * κ_u)) * r`.

Then there exists a Lipschitz map `wStar : K × ℝ → W` with `wStar (0, λ₀) = 0` such that for
every `(k, λ) ∈ closedBall (0, λ₀) δ`:
1. `wStar (k, λ) ∈ closedBall 0 r` is the unique solution in `closedBall 0 r` of the range
   equation `Q (F (k + w, λ)) = 0`,
2. **Exact pointwise equivalence**: for every `w ∈ closedBall 0 r`,
   `F (k + w, λ) = 0 ↔ w = wStar (k, λ) ∧ (id - Q) (F (k + wStar (k, λ), λ)) = 0`,
3. **Exact reduced bifurcation equivalence**:
   `(∃ w ∈ closedBall 0 r, F (k + w, λ) = 0) ↔ (id - Q) (F (k + wStar (k, λ), λ)) = 0`, and
4. `wStar` is explicitly Lipschitz continuous on `closedBall (0, λ₀) δ`.
-/
theorem banach_lyapunov_schmidt_reduction
    {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (P : E →L[ℝ] E) (hP : P.comp P = P)
    (Q : G →L[ℝ] G) (hQ : Q.comp Q = Q)
    (F : E × ℝ → G) (L : E →L[ℝ] G)
    (L_W : LinearMap.ker P.toLinearMap ≃L[ℝ] LinearMap.range Q.toLinearMap)
    (hL_ker : ∀ k : LinearMap.range P.toLinearMap, L k.1 = 0)
    (hL_W : ∀ w : LinearMap.ker P.toLinearMap, (L_W w : G) = L w.1)
    (lam₀ δ r κ_u κ_lam : ℝ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hκ_u : 0 ≤ κ_u) (hκ_lam : 0 ≤ κ_lam)
    (hF0 : F (0, lam₀) = 0)
    (hLipU : ∀ u₁ ∈ Metric.closedBall (0 : E) (δ + r), ∀ u₂ ∈ Metric.closedBall (0 : E) (δ + r),
      ∀ lam ∈ Metric.closedBall lam₀ δ,
        ‖(F (u₁, lam) - L u₁) - (F (u₂, lam) - L u₂)‖ ≤ κ_u * ‖u₁ - u₂‖)
    (hLipLam : ∀ u ∈ Metric.closedBall (0 : E) (δ + r),
      ∀ lam₁ ∈ Metric.closedBall lam₀ δ, ∀ lam₂ ∈ Metric.closedBall lam₀ δ,
        ‖F (u, lam₁) - F (u, lam₂)‖ ≤ κ_lam * |lam₁ - lam₂|)
    (hContr : ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * κ_u) < 1)
    (hSelfMap : ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * (κ_u + κ_lam)) * δ ≤
      (1 - ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * κ_u)) * r) :
    let K := LinearMap.range P.toLinearMap
    let W := LinearMap.ker P.toLinearMap
    (∀ u : E, u = P u + (u - P u) ∧ P u ∈ K ∧ u - P u ∈ W) ∧
    ∃ wStar : K × ℝ → W,
      wStar (0, lam₀) = 0 ∧
      (∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ,
        wStar kl ∈ Metric.closedBall (0 : W) r ∧
        Q (F (kl.1.1 + (wStar kl).1, kl.2)) = 0) ∧
      (∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ, ∀ w ∈ Metric.closedBall (0 : W) r,
        F (kl.1.1 + w.1, kl.2) = 0 ↔
          w = wStar kl ∧
            (ContinuousLinearMap.id ℝ G - Q) (F (kl.1.1 + (wStar kl).1, kl.2)) = 0) ∧
      (∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ,
        (∃ w ∈ Metric.closedBall (0 : W) r, F (kl.1.1 + w.1, kl.2) = 0) ↔
          (ContinuousLinearMap.id ℝ G - Q) (F (kl.1.1 + (wStar kl).1, kl.2)) = 0) ∧
      (∀ kl₁ ∈ Metric.closedBall ((0 : K), lam₀) δ, ∀ kl₂ ∈ Metric.closedBall ((0 : K), lam₀) δ,
        ‖wStar kl₁ - wStar kl₂‖ ≤
          (‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * (κ_u + κ_lam)) /
            (1 - ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * κ_u))) * dist kl₁ kl₂) := by
  intro K W
  have hsplit_E : ∀ u : E, u = P u + (u - P u) ∧ P u ∈ K ∧ u - P u ∈ W := by
    intro u
    refine ⟨by abel, ⟨u, rfl⟩, ?_⟩
    change P (u - P u) = 0
    have hPP : P (P u) = P u := by
      have h := ContinuousLinearMap.ext_iff.mp hP u
      simpa [ContinuousLinearMap.comp_apply] using h
    rw [map_sub, hPP, sub_self]
  refine ⟨hsplit_E, ?_⟩
  let R := LinearMap.range Q.toLinearMap
  haveI : CompleteSpace W := (isClosed_ker_clm P).completeSpace_coe
  haveI : CompleteSpace R := (isClosed_range_idempotent Q hQ).completeSpace_coe
  let Q_toR : G → R := fun g => ⟨Q g, ⟨g, rfl⟩⟩
  let N_Q : (K × ℝ) × W → R := fun p =>
    Q_toR (F (p.1.1.1 + p.2.1, p.1.2) - L (p.1.1.1 + p.2.1))
  have hQ_on_R : ∀ z : R, Q z.1 = z.1 := by
    rintro ⟨g, ⟨y, rfl⟩⟩
    have h := ContinuousLinearMap.ext_iff.mp hQ y
    simpa [ContinuousLinearMap.comp_apply] using h
  have hsum_ball : ∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ,
      ∀ w ∈ Metric.closedBall (0 : W) r,
        kl.1.1 + w.1 ∈ Metric.closedBall (0 : E) (δ + r) ∧ kl.2 ∈ Metric.closedBall lam₀ δ := by
    rintro ⟨k, lam⟩ hkl w hw
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hkl
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    have hk_norm : ‖k.1‖ ≤ δ := by
      have h1 := hkl.1
      rw [dist_zero_right] at h1
      exact h1
    have hw_norm : ‖w.1‖ ≤ r := hw
    refine ⟨?_, ?_⟩
    · exact le_trans (norm_add_le k.1 w.1) (add_le_add hk_norm hw_norm)
    · rw [Metric.mem_closedBall]
      exact hkl.2
  have hN_Q_eq : ∀ (kl : K × ℝ) (w : W),
      (L_W w + N_Q (kl, w) : R).1 = Q (F (kl.1.1 + w.1, kl.2)) := by
    intro kl w
    change (L_W w).1 + Q (F (kl.1.1 + w.1, kl.2) - L (kl.1.1 + w.1)) = Q (F (kl.1.1 + w.1, kl.2))
    rw [map_add L, hL_ker kl.1, zero_add, map_sub Q, ← hL_W w, hQ_on_R (L_W w)]
    abel
  have hN_Q_zero : L_W 0 + N_Q ((0, lam₀), 0) = 0 := by
    apply Subtype.ext
    rw [hN_Q_eq]
    simp [hF0]
  have hLipY : ∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ,
      ∀ w₁ ∈ Metric.closedBall (0 : W) r, ∀ w₂ ∈ Metric.closedBall (0 : W) r,
        ‖N_Q (kl, w₁) - N_Q (kl, w₂)‖ ≤ (‖Q‖ * κ_u) * ‖w₁ - w₂‖ := by
    intro kl hkl w₁ hw₁ w₂ hw₂
    rcases hsum_ball kl hkl w₁ hw₁ with ⟨hu₁, hlam⟩
    rcases hsum_ball kl hkl w₂ hw₂ with ⟨hu₂, _⟩
    change ‖Q (F (kl.1.1 + w₁.1, kl.2) - L (kl.1.1 + w₁.1)) -
        Q (F (kl.1.1 + w₂.1, kl.2) - L (kl.1.1 + w₂.1))‖ ≤ (‖Q‖ * κ_u) * ‖w₁ - w₂‖
    rw [← map_sub Q]
    have hdiff : (kl.1.1 + w₁.1) - (kl.1.1 + w₂.1) = (w₁ - w₂).1 := by
      change (kl.1.1 + w₁.1) - (kl.1.1 + w₂.1) = w₁.1 - w₂.1
      abel
    calc
      ‖Q ((F (kl.1.1 + w₁.1, kl.2) - L (kl.1.1 + w₁.1)) -
            (F (kl.1.1 + w₂.1, kl.2) - L (kl.1.1 + w₂.1)))‖
          ≤ ‖Q‖ * ‖(F (kl.1.1 + w₁.1, kl.2) - L (kl.1.1 + w₁.1)) -
              (F (kl.1.1 + w₂.1, kl.2) - L (kl.1.1 + w₂.1))‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (κ_u * ‖(kl.1.1 + w₁.1) - (kl.1.1 + w₂.1)‖) :=
            mul_le_mul_of_nonneg_left (hLipU _ hu₁ _ hu₂ kl.2 hlam) (norm_nonneg Q)
      _ = (‖Q‖ * κ_u) * ‖w₁ - w₂‖ := by
            rw [hdiff]
            change ‖Q‖ * (κ_u * ‖w₁ - w₂‖) = _
            ring
  have hLipX : ∀ kl₁ ∈ Metric.closedBall ((0 : K), lam₀) δ,
      ∀ kl₂ ∈ Metric.closedBall ((0 : K), lam₀) δ,
      ∀ w ∈ Metric.closedBall (0 : W) r,
        ‖N_Q (kl₁, w) - N_Q (kl₂, w)‖ ≤ (‖Q‖ * (κ_u + κ_lam)) * dist kl₁ kl₂ := by
    rintro ⟨k₁, lam₁⟩ hkl₁ ⟨k₂, lam₂⟩ hkl₂ w hw
    rcases hsum_ball (k₁, lam₁) hkl₁ w hw with ⟨hu₁, hlam₁⟩
    rcases hsum_ball (k₂, lam₂) hkl₂ w hw with ⟨hu₂, hlam₂⟩
    change ‖Q (F (k₁.1 + w.1, lam₁) - L (k₁.1 + w.1)) -
        Q (F (k₂.1 + w.1, lam₂) - L (k₂.1 + w.1))‖ ≤
      (‖Q‖ * (κ_u + κ_lam)) * dist (k₁, lam₁) (k₂, lam₂)
    rw [← map_sub Q]
    have hsplit : (F (k₁.1 + w.1, lam₁) - L (k₁.1 + w.1)) -
          (F (k₂.1 + w.1, lam₂) - L (k₂.1 + w.1)) =
        ((F (k₁.1 + w.1, lam₁) - L (k₁.1 + w.1)) - (F (k₂.1 + w.1, lam₁) - L (k₂.1 + w.1))) +
          (F (k₂.1 + w.1, lam₁) - F (k₂.1 + w.1, lam₂)) := by abel
    have hdiff_u : (k₁.1 + w.1) - (k₂.1 + w.1) = k₁.1 - k₂.1 := by abel
    have hk_dist : ‖k₁.1 - k₂.1‖ ≤ dist (k₁, lam₁) (k₂, lam₂) := by
      rw [Prod.dist_eq]
      exact le_trans (by rw [← dist_eq_norm]; rfl) (le_max_left _ _)
    have hlam_dist : |lam₁ - lam₂| ≤ dist (k₁, lam₁) (k₂, lam₂) := by
      rw [Prod.dist_eq]
      exact le_trans (by rw [← Real.dist_eq]) (le_max_right _ _)
    calc
      ‖Q ((F (k₁.1 + w.1, lam₁) - L (k₁.1 + w.1)) - (F (k₂.1 + w.1, lam₂) - L (k₂.1 + w.1)))‖
          ≤ ‖Q‖ * ‖(F (k₁.1 + w.1, lam₁) - L (k₁.1 + w.1)) -
              (F (k₂.1 + w.1, lam₂) - L (k₂.1 + w.1))‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖(F (k₁.1 + w.1, lam₁) - L (k₁.1 + w.1)) -
              (F (k₂.1 + w.1, lam₁) - L (k₂.1 + w.1))‖ +
            ‖F (k₂.1 + w.1, lam₁) - F (k₂.1 + w.1, lam₂)‖) := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg Q)
      _ ≤ ‖Q‖ * (κ_u * ‖(k₁.1 + w.1) - (k₂.1 + w.1)‖ + κ_lam * |lam₁ - lam₂|) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (hLipU _ hu₁ _ hu₂ lam₁ hlam₁) (hLipLam _ hu₂ lam₁ hlam₁ lam₂ hlam₂))
              (norm_nonneg Q)
      _ ≤ ‖Q‖ * (κ_u * dist (k₁, lam₁) (k₂, lam₂) + κ_lam * dist (k₁, lam₁) (k₂, lam₂)) := by
            rw [hdiff_u]
            exact mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hk_dist hκ_u)
                (mul_le_mul_of_nonneg_left hlam_dist hκ_lam))
              (norm_nonneg Q)
      _ = (‖Q‖ * (κ_u + κ_lam)) * dist (k₁, lam₁) (k₂, lam₂) := by ring
  have hSelfMap' :
      ‖L_W.symm.toContinuousLinearMap‖ *
        (‖L_W 0 + N_Q ((0, lam₀), 0)‖ + (‖Q‖ * (κ_u + κ_lam)) * δ) ≤
      (1 - ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * κ_u)) * r := by
    rw [hN_Q_zero, norm_zero, zero_add]
    linarith [hSelfMap]
  rcases banach_implicit_function_contraction L_W N_Q ((0 : K), lam₀) (0 : W) δ r
      (‖Q‖ * κ_u) (‖Q‖ * (κ_u + κ_lam)) hr
      (mul_nonneg (norm_nonneg Q) hκ_u)
      (mul_nonneg (norm_nonneg Q) (add_nonneg hκ_u hκ_lam))
      hContr hLipY hLipX hSelfMap' with ⟨wStar, hw_spec, hw_uniq, hw_lip⟩
  have h0_mem : ((0 : K), lam₀) ∈ Metric.closedBall ((0 : K), lam₀) δ :=
    Metric.mem_closedBall_self hδ
  have hw0 : wStar (0, lam₀) = 0 :=
    (hw_uniq (0, lam₀) h0_mem 0 (Metric.mem_closedBall_self hr) hN_Q_zero).symm
  have hQ_zero : ∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ,
      wStar kl ∈ Metric.closedBall (0 : W) r ∧ Q (F (kl.1.1 + (wStar kl).1, kl.2)) = 0 := by
    intro kl hkl
    rcases hw_spec kl hkl with ⟨hmem, heq⟩
    refine ⟨hmem, ?_⟩
    rw [← hN_Q_eq kl (wStar kl), heq]
    rfl
  have hpt_iff : ∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ, ∀ w ∈ Metric.closedBall (0 : W) r,
      F (kl.1.1 + w.1, kl.2) = 0 ↔
        w = wStar kl ∧
          (ContinuousLinearMap.id ℝ G - Q) (F (kl.1.1 + (wStar kl).1, kl.2)) = 0 := by
    intro kl hkl w hw
    constructor
    · intro hF
      have hNQ : L_W w + N_Q (kl, w) = 0 := by
        apply Subtype.ext
        rw [hN_Q_eq, hF, map_zero]
        rfl
      have hweq : w = wStar kl := hw_uniq kl hkl w hw hNQ
      refine ⟨hweq, ?_⟩
      rw [← hweq, hF, map_zero]
    · rintro ⟨rfl, hC⟩
      have hQg : Q (F (kl.1.1 + (wStar kl).1, kl.2)) = 0 := (hQ_zero kl hkl).2
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, hQg, sub_zero] at hC
      exact hC
  refine ⟨wStar, hw0, hQ_zero, hpt_iff, ?_, hw_lip⟩
  intro kl hkl
  constructor
  · rintro ⟨w, hw, hF⟩
    exact ((hpt_iff kl hkl w hw).mp hF).2
  · intro hC
    exact ⟨wStar kl, (hQ_zero kl hkl).1, (hpt_iff kl hkl (wStar kl) (hQ_zero kl hkl).1).mpr ⟨rfl, hC⟩⟩

/--
**1D Simple-Eigenvalue Lyapunov–Schmidt to Crandall–Rabinowitz Branch Bridge
(`banach_lyapunov_schmidt_1d_bifurcation_bridge`)**:
Given a reduced Lyapunov–Schmidt branch map `wStar : K × ℝ → W`, a nonzero kernel generator
`φ₀ : K`, and a cokernel projection functional `ψ : G →L[ℝ] ℝ` vanishing on `range Q` and
injective on `ker Q` (i.e. `∀ g, Q g = 0 → ψ g = 0 → g = 0`), if the scalar reduced bifurcation
function `ε ↦ ψ (F (ε • φ₀ + wStar (ε • φ₀, λ), λ))` factors as `ε * h ε λ` satisfying the
Crandall–Rabinowitz transversality conditions at `(0, λ₀)` (`h 0 λ₀ = 0`, `∂_λ h(0, λ₀) ≠ 0`),
then for all sufficiently small `0 < |ε| < ε₀` there exists a nontrivial Banach-space PDE solution
`(ε • φ₀ + wStar (ε • φ₀, λ), λ)` solving `F (u, λ) = 0` with `λ ∈ (λ₀ - δ, λ₀ + δ)`.
-/
theorem banach_lyapunov_schmidt_1d_bifurcation_bridge
    {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : G →L[ℝ] G) (F : E × ℝ → G) (φ₀ : E) (wStar : ℝ → ℝ → E)
    (ψ : G →L[ℝ] ℝ)
    (hψ_inj : ∀ g : G, Q g = 0 → ψ g = 0 → g = 0)
    {h : ℝ → ℝ → ℝ} {lam₀ d δ_max : ℝ}
    (hδ_max : 0 < δ_max)
    (hQ_solve : ∀ ε lam, |ε| < δ_max → |lam - lam₀| < δ_max →
      Q (F (ε • φ₀ + wStar ε lam, lam)) = 0)
    (hfactor : ∀ ε lam, ψ (F (ε • φ₀ + wStar ε lam, lam)) = ε * h ε lam)
    (h0 : h 0 lam₀ = 0)
    (hderiv : HasDerivAt (fun lam => h 0 lam) d lam₀)
    (hd_ne : d ≠ 0)
    (hcont_eps : ∀ lam, ContinuousAt (fun ε => h ε lam) 0)
    (hcont_lam : ∀ ε, Continuous (fun lam => h ε lam)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) δ_max, ∃ ε₀ > 0,
      ∀ ε, 0 < |ε| → |ε| < min ε₀ δ_max →
        ∃ lam ∈ Set.Ioo (lam₀ - δ) (lam₀ + δ),
          F (ε • φ₀ + wStar ε lam, lam) = 0 := by
  rcases crandall_rabinowitz_1d_branch_sign_change hδ_max h0 hderiv hd_ne hcont_eps hcont_lam with
    ⟨δ, hδ, ε₀, hε₀, _, hbranch⟩
  refine ⟨δ, hδ, ε₀, hε₀, ?_⟩
  intro ε hε_pos hε_lt
  have hε_lt_ε₀ : |ε| < ε₀ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_δmax : |ε| < δ_max := lt_of_lt_of_le hε_lt (min_le_right _ _)
  rcases hbranch ε hε_pos hε_lt_ε₀ with ⟨lam, hlam_mem, _, hprod0⟩
  have hlam_dist : |lam - lam₀| < δ_max := by
    rw [abs_lt]
    constructor <;> linarith [hlam_mem.1, hlam_mem.2, hδ.2]
  refine ⟨lam, hlam_mem, ?_⟩
  apply hψ_inj _ (hQ_solve ε lam hε_lt_δmax hlam_dist)
  rw [hfactor ε lam, hprod0]

end Pillar2BanachLyapunovSchmidt

/-! ## Pillar 3: All-Order Bessel ODE, Recurrences & Exact Zero Interlacing -/

section Pillar3BesselODEAndInterlacing

/-- Term-by-term derivative of `besselTerm n m x` with respect to `x`. -/
noncomputable def besselTermDeriv (n m : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) *
    ((((n + 2 * m : ℕ) : ℝ) / 2) * (x / 2) ^ (n + 2 * m - 1))

private lemma hasDerivAt_besselTerm (n m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => besselTerm n m t) (besselTermDeriv n m x) x := by
  unfold besselTerm besselTermDeriv
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) x :=
    (hasDerivAt_id x).div_const 2
  have hpow := (hasDerivAt_pow (n + 2 * m) (x / 2)).comp x hdiv
  have hmul := hpow.const_mul ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ)))
  convert hmul using 1
  ring

private lemma norm_besselTermDeriv_le (n m : ℕ) {R y : ℝ} (hR2 : 1 ≤ R / 2) (hy : ‖y‖ ≤ R) :
    ‖besselTermDeriv n m y‖ ≤ (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
  have hy2 : |y / 2| ≤ R / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.norm_eq_abs] at hy
    linarith
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnm_pos : (0 : ℝ) < ((n + m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + m))
  have hfac_bound : ((n + 2 * m : ℕ) : ℝ) ≤ 2 * ((n + m).factorial : ℝ) := by
    have h1 : n + 2 * m ≤ 2 * (n + m) := by omega
    have h2 : n + m ≤ (n + m).factorial := Nat.self_le_factorial (n + m)
    exact_mod_cast le_trans h1 (Nat.mul_le_mul_left 2 h2)
  have hpow_le : |y / 2| ^ (n + 2 * m - 1) ≤ (R / 2) ^ n * ((R / 2) ^ 2) ^ m := by
    calc
      |y / 2| ^ (n + 2 * m - 1)
          ≤ (R / 2) ^ (n + 2 * m - 1) := pow_le_pow_left₀ (abs_nonneg _) hy2 _
      _ ≤ (R / 2) ^ (n + 2 * m) := pow_le_pow_right₀ hR2 (Nat.sub_le _ _)
      _ = (R / 2) ^ n * ((R / 2) ^ 2) ^ m := by rw [pow_add, pow_mul]
  unfold besselTermDeriv
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hm_pos hnm_pos), abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  have hcoeff_le :
      (1 / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) * (((n + 2 * m : ℕ) : ℝ) / 2) ≤
        1 / (m.factorial : ℝ) := by
    have hrew :
        (1 / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) * (((n + 2 * m : ℕ) : ℝ) / 2) =
          ((n + 2 * m : ℕ) : ℝ) / (2 * ((n + m).factorial : ℝ)) * (1 / (m.factorial : ℝ)) := by
      field_simp [hm_pos.ne', hnm_pos.ne']
      left
      ring
    rw [hrew]
    have hratio : ((n + 2 * m : ℕ) : ℝ) / (2 * ((n + m).factorial : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hfac_bound
    calc
      ((n + 2 * m : ℕ) : ℝ) / (2 * ((n + m).factorial : ℝ)) * (1 / (m.factorial : ℝ))
          ≤ 1 * (1 / (m.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = 1 / (m.factorial : ℝ) := one_mul _
  calc
    1 / ((m.factorial : ℝ) * ((n + m).factorial : ℝ)) *
        (((n + 2 * m : ℕ) : ℝ) / 2 * |y / 2| ^ (n + 2 * m - 1))
        = (1 / ((m.factorial : ℝ) * ((n + m).factorial : ℝ)) * (((n + 2 * m : ℕ) : ℝ) / 2)) *
            |y / 2| ^ (n + 2 * m - 1) := by ring
    _ ≤ (1 / (m.factorial : ℝ)) * ((R / 2) ^ n * ((R / 2) ^ 2) ^ m) :=
          mul_le_mul hcoeff_le hpow_le (pow_nonneg (abs_nonneg _) _) (by positivity)
    _ = (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by ring

private lemma summable_besselTermDeriv (n : ℕ) (x : ℝ) :
    Summable (fun m : ℕ => besselTermDeriv n m x) := by
  set R : ℝ := |x| + 2
  have hR2 : 1 ≤ R / 2 := by dsimp only [R]; linarith [abs_nonneg x]
  have hxR : ‖x‖ ≤ R := by rw [Real.norm_eq_abs]; dsimp only [R]; linarith
  have hdom : Summable (fun m : ℕ => (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left ((R / 2) ^ n)
  exact Summable.of_norm_bounded _ hdom fun m => norm_besselTermDeriv_le n m hR2 hxR

/--
**Term-by-Term Differentiation of `besselJ n` (`hasDerivAt_besselJ`)**:
For every integer order `n : ℕ` and every `x : ℝ`, `besselJ n` is differentiable at `x` with
derivative given by the term-by-term differentiated power series.
-/
theorem hasDerivAt_besselJ (n : ℕ) (x : ℝ) :
    HasDerivAt (besselJ n) (∑' m : ℕ, besselTermDeriv n m x) x := by
  set R : ℝ := |x| + 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [abs_nonneg x]
  have hR2 : 1 ≤ R / 2 := by dsimp only [R]; linarith [abs_nonneg x]
  have hu : Summable (fun m : ℕ => (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left ((R / 2) ^ n)
  have hx_mem : x ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    dsimp only [R]; linarith
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) R := Metric.mem_ball_self hR_pos
  have hres := hasDerivAt_tsum_of_isPreconnected
    (g := fun m t => besselTerm n m t) (g' := fun m t => besselTermDeriv n m t)
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    (fun m y _ => hasDerivAt_besselTerm n m y)
    (fun m y hy => by
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact norm_besselTermDeriv_le n m hR2 hy.le)
    h0_mem (summable_besselTerm n 0) hx_mem
  exact hres

/--
**Exact Derivative of `J_0` (`hasDerivAt_besselJ_zero`)**:
For every `x : ℝ`, `HasDerivAt (besselJ 0) (-besselJ 1 x) x`.
-/
theorem hasDerivAt_besselJ_zero (x : ℝ) :
    HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  have h := hasDerivAt_besselJ 0 x
  convert h using 1
  have hsplit := tsum_eq_zero_add (summable_besselTermDeriv 0 x)
  rw [hsplit]
  have h0 : besselTermDeriv 0 0 x = 0 := by simp [besselTermDeriv]
  rw [h0, zero_add]
  have hterm : (fun k : ℕ => besselTermDeriv 0 (k + 1) x) =
      fun k : ℕ => -besselTerm 1 k x := by
    ext k
    unfold besselTermDeriv besselTerm
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h1k : 1 + k = k + 1 := Nat.add_comm 1 k
    have hexp : 0 + 2 * (k + 1) - 1 = 1 + 2 * k := by omega
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [hexp, h1k, zero_add, pow_succ]
    push_cast
    rw [hfac]
    field_simp [hk1_pos.ne', hkf_pos.ne']
    ring
  rw [hterm, tsum_neg]
  rfl

/--
**First Differential Recurrence for `J_{n+1}` (`besselJ_deriv_add_recurrence`)**:
For every `n : ℕ` and every `x : ℝ`:
`x * deriv (besselJ (n + 1)) x + ((n + 1 : ℝ)) * besselJ (n + 1) x = x * besselJ n x`.
-/
theorem besselJ_deriv_add_recurrence (n : ℕ) (x : ℝ) :
    x * deriv (besselJ (n + 1)) x + ((n + 1 : ℝ)) * besselJ (n + 1) x = x * besselJ n x := by
  rw [(hasDerivAt_besselJ (n + 1) x).deriv]
  unfold besselJ
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_add ((summable_besselTermDeriv (n + 1) x).mul_left x)
      ((summable_besselTerm (n + 1) x).mul_left ((n + 1 : ℝ)))]
  congr 1
  ext m
  unfold besselTermDeriv besselTerm
  have hfac : (((n + 1 + m).factorial : ℕ) : ℝ) =
      (((n + m : ℕ) : ℝ) + 1) * ((n + m).factorial : ℝ) := by
    have heq : n + 1 + m = (n + m) + 1 := by omega
    rw [heq, Nat.factorial_succ]
    push_cast
    ring
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnm_pos : (0 : ℝ) < ((n + m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + m))
  have hnm1_pos : (0 : ℝ) < ((n + m : ℕ) : ℝ) + 1 := by positivity
  have hexp1 : n + 1 + 2 * m - 1 = n + 2 * m := by omega
  have hexp2 : n + 1 + 2 * m = (n + 2 * m) + 1 := by omega
  rw [hexp1, hexp2, pow_succ, hfac]
  push_cast
  field_simp [hm_pos.ne', hnm_pos.ne', hnm1_pos.ne']
  ring

/--
**Second Differential Recurrence for `J_n` (`besselJ_deriv_sub_recurrence`)**:
For every `n : ℕ` and every `x : ℝ`:
`x * deriv (besselJ n) x - (n : ℝ) * besselJ n x = -x * besselJ (n + 1) x`.
-/
theorem besselJ_deriv_sub_recurrence (n : ℕ) (x : ℝ) :
    x * deriv (besselJ n) x - (n : ℝ) * besselJ n x = -x * besselJ (n + 1) x := by
  rw [(hasDerivAt_besselJ n x).deriv]
  unfold besselJ
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_sub ((summable_besselTermDeriv n x).mul_left x)
      ((summable_besselTerm n x).mul_left (n : ℝ))]
  have hsum_diff : Summable (fun m : ℕ => x * besselTermDeriv n m x - (n : ℝ) * besselTerm n m x) :=
    ((summable_besselTermDeriv n x).mul_left x).sub ((summable_besselTerm n x).mul_left (n : ℝ))
  rw [tsum_eq_zero_add hsum_diff]
  have h0 : x * besselTermDeriv n 0 x - (n : ℝ) * besselTerm n 0 x = 0 := by
    cases n with
    | zero => simp [besselTermDeriv, besselTerm]
    | succ k =>
      unfold besselTermDeriv besselTerm
      have hexp1 : k + 1 + 2 * 0 - 1 = k := by omega
      have hexp2 : k + 1 + 2 * 0 = k + 1 := by omega
      rw [hexp1, hexp2, pow_succ]
      push_cast
      ring
  rw [h0, zero_add]
  congr 1
  ext k
  unfold besselTermDeriv besselTerm
  have hfac_k : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hnk : n + (k + 1) = n + 1 + k := by omega
  have hexp1 : n + 2 * (k + 1) - 1 = n + 1 + 2 * k := by omega
  have hexp2 : n + 2 * (k + 1) = (n + 1 + 2 * k) + 1 := by omega
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnkf_pos : (0 : ℝ) < ((n + 1 + k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n + 1 + k))
  rw [hexp1, hexp2, pow_succ, hnk, hfac_k, pow_succ]
  push_cast
  field_simp [hk1_pos.ne', hkf_pos.ne', hnkf_pos.ne']
  ring

/--
**Classical Three-Term Bessel Recurrence (`besselJ_three_term_recurrence`)**:
For every `n : ℕ` and every `x : ℝ`:
`2 * ((n + 1 : ℝ)) * besselJ (n + 1) x = x * (besselJ n x + besselJ (n + 2) x)`.
-/
theorem besselJ_three_term_recurrence (n : ℕ) (x : ℝ) :
    2 * ((n + 1 : ℝ)) * besselJ (n + 1) x = x * (besselJ n x + besselJ (n + 2) x) := by
  have hA := besselJ_deriv_add_recurrence n x
  have hB := besselJ_deriv_sub_recurrence (n + 1) x
  push_cast at hB
  linarith

/--
**Weighted Rising Power Derivative Rule (`hasDerivAt_pow_mul_besselJ`)**:
For every `n : ℕ` and every `x : ℝ`:
`HasDerivAt (fun t => t ^ (n + 1) * besselJ (n + 1) t) (x ^ (n + 1) * besselJ n x) x`.
-/
theorem hasDerivAt_pow_mul_besselJ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (n + 1) * besselJ (n + 1) t)
      (x ^ (n + 1) * besselJ n x) x := by
  have hJ : HasDerivAt (besselJ (n + 1)) (deriv (besselJ (n + 1)) x) x :=
    (hasDerivAt_besselJ (n + 1) x).differentiableAt.hasDerivAt
  have hmul := (hasDerivAt_pow (n + 1) x).mul hJ
  convert hmul using 1
  have hA := besselJ_deriv_add_recurrence n x
  have hpow : x ^ (n + 1) = x ^ n * x := pow_succ x n
  calc
    x ^ (n + 1) * besselJ n x
        = x ^ n * (x * besselJ n x) := by rw [hpow]; ring
    _ = x ^ n * (x * deriv (besselJ (n + 1)) x + ((n + 1 : ℝ)) * besselJ (n + 1) x) := by
          rw [← hA]
    _ = ((n + 1 : ℕ) : ℝ) * x ^ n * besselJ (n + 1) x +
          x ^ (n + 1) * deriv (besselJ (n + 1)) x := by
          rw [hpow]; push_cast; ring

/--
**Weighted Falling Power Derivative Rule (`hasDerivAt_inv_pow_mul_besselJ`)**:
For every `n : ℕ` and every `x ≠ 0`:
`HasDerivAt (fun t => t ^ (-(n : ℤ)) * besselJ n t) (-(x ^ (-(n : ℤ)) * besselJ (n + 1) x)) x`.
-/
theorem hasDerivAt_inv_pow_mul_besselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ (-(n : ℤ)) * besselJ n t)
      (-(x ^ (-(n : ℤ)) * besselJ (n + 1) x)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ (-(n : ℤ)))
      (((-(n : ℤ) : ℤ) : ℝ) * x ^ (-(n : ℤ) - 1)) x :=
    hasDerivAt_zpow (-(n : ℤ)) x (Or.inl hx)
  have hJ : HasDerivAt (besselJ n) (deriv (besselJ n) x) x :=
    (hasDerivAt_besselJ n x).differentiableAt.hasDerivAt
  have hmul := hpow.mul hJ
  convert hmul using 1
  have hB := besselJ_deriv_sub_recurrence n x
  have hzpow : x ^ (-(n : ℤ) - 1) * x = x ^ (-(n : ℤ)) := by
    rw [zpow_sub_one₀ hx, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  calc
    -(x ^ (-(n : ℤ)) * besselJ (n + 1) x)
        = x ^ (-(n : ℤ) - 1) * (-x * besselJ (n + 1) x) := by
          rw [← hzpow]; ring
    _ = x ^ (-(n : ℤ) - 1) * (x * deriv (besselJ n) x - (n : ℝ) * besselJ n x) := by
          rw [← hB]
    _ = ((-(n : ℤ) : ℤ) : ℝ) * x ^ (-(n : ℤ) - 1) * besselJ n x +
          x ^ (-(n : ℤ)) * deriv (besselJ n) x := by
          rw [← hzpow]; push_cast; ring

/--
**Classical Second-Order Bessel Differential Equation (`besselJ_ode`)**:
For every integer order `n : ℕ` and every `x : ℝ`:
`x ^ 2 * deriv (deriv (besselJ n)) x + x * deriv (besselJ n) x + (x ^ 2 - (n : ℝ) ^ 2) * besselJ n x = 0`.
-/
theorem besselJ_ode (n : ℕ) (x : ℝ) :
    x ^ 2 * deriv (deriv (besselJ n)) x +
      x * deriv (besselJ n) x +
      (x ^ 2 - (n : ℝ) ^ 2) * besselJ n x = 0 := by
  by_cases hx : x = 0
  · subst hx
    cases n with
    | zero => simp
    | succ k => simp [besselJ_succ_zero]
  · -- For `x ≠ 0`, `deriv (besselJ n) t = (n * J_n t - t * J_{n+1} t) / t` near `x`,
    -- so `deriv (besselJ n)` is differentiable at `x`, and differentiating Recurrence B gives the ODE.
    have hfun_eq : ∀ t : ℝ, t * deriv (besselJ n) t =
        (n : ℝ) * besselJ n t - t * besselJ (n + 1) t := fun t => by
      linarith [besselJ_deriv_sub_recurrence n t]
    have hderiv_ev : deriv (besselJ n) =ᶠ[𝓝 x]
        fun t : ℝ => ((n : ℝ) * besselJ n t - t * besselJ (n + 1) t) / t := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      have h := hfun_eq t
      field_simp [ht]
      linarith
    have hJ_n : HasDerivAt (besselJ n) (deriv (besselJ n) x) x :=
      (hasDerivAt_besselJ n x).differentiableAt.hasDerivAt
    have hJ_succ : HasDerivAt (besselJ (n + 1)) (deriv (besselJ (n + 1)) x) x :=
      (hasDerivAt_besselJ (n + 1) x).differentiableAt.hasDerivAt
    have hnum_diff : DifferentiableAt ℝ
        (fun t : ℝ => (n : ℝ) * besselJ n t - t * besselJ (n + 1) t) x :=
      (hJ_n.const_mul (n : ℝ)).sub ((hasDerivAt_id x).mul hJ_succ) |>.differentiableAt
    have hderiv_diff : DifferentiableAt ℝ (deriv (besselJ n)) x :=
      (hnum_diff.div differentiableAt_id hx).congr_of_eventuallyEq hderiv_ev
    have hlhs : HasDerivAt (fun t : ℝ => t * deriv (besselJ n) t)
        (1 * deriv (besselJ n) x + x * deriv (deriv (besselJ n)) x) x :=
      (hasDerivAt_id x).mul hderiv_diff.hasDerivAt
    have hrhs : HasDerivAt (fun t : ℝ => (n : ℝ) * besselJ n t - t * besselJ (n + 1) t)
        ((n : ℝ) * deriv (besselJ n) x - (1 * besselJ (n + 1) x + x * deriv (besselJ (n + 1)) x)) x :=
      (hJ_n.const_mul (n : ℝ)).sub ((hasDerivAt_id x).mul hJ_succ)
    have hfun : (fun t : ℝ => t * deriv (besselJ n) t) =
        fun t : ℝ => (n : ℝ) * besselJ n t - t * besselJ (n + 1) t :=
      funext hfun_eq
    rw [hfun] at hlhs
    have heq : 1 * deriv (besselJ n) x + x * deriv (deriv (besselJ n)) x =
        (n : ℝ) * deriv (besselJ n) x - (1 * besselJ (n + 1) x + x * deriv (besselJ (n + 1)) x) :=
      hlhs.unique hrhs
    have hA' : x * (x * deriv (besselJ (n + 1)) x + ((n + 1 : ℝ)) * besselJ (n + 1) x) =
        x * (x * besselJ n x) := congrArg (fun r : ℝ => x * r) (besselJ_deriv_add_recurrence n x)
    have hB' : (n : ℝ) * (x * deriv (besselJ n) x - (n : ℝ) * besselJ n x) =
        (n : ℝ) * (-x * besselJ (n + 1) x) :=
      congrArg (fun r : ℝ => (n : ℝ) * r) (besselJ_deriv_sub_recurrence n x)
    have hmul_x := congrArg (fun r : ℝ => x * r) heq
    dsimp only at hmul_x
    linarith

/--
**Classical Bessel Zero Interlacing (`J_n → J_{n+1}`, `besselJ_zeros_interlace_succ`)**:
For every integer order `n : ℕ` and every `0 < a < b`, if `besselJ n a = 0` and `besselJ n b = 0`,
then `besselJ (n + 1)` vanishes at some strictly interior point `c ∈ Set.Ioo a b`.
-/
theorem besselJ_zeros_interlace_succ (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hja : besselJ n a = 0) (hjb : besselJ n b = 0) :
    ∃ c ∈ Set.Ioo a b, besselJ (n + 1) c = 0 := by
  let f : ℝ → ℝ := fun t => t ^ (-(n : ℤ)) * besselJ n t
  have hf_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt f (-(t ^ (-(n : ℤ)) * besselJ (n + 1) t)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    exact hasDerivAt_inv_pow_mul_besselJ n ht_ne
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_eq : f a = f b := by simp [f, hja, hjb]
  rcases exists_hasDerivAt_eq_zero hab hf_cont hf_eq
      (fun t ht => hf_deriv t (Set.Ioo_subset_Icc_self ht)) with ⟨c, hc, hzc⟩
  have hc_ne : c ≠ 0 := (lt_trans ha hc.1).ne'
  have hmul0 : c ^ (-(n : ℤ)) * besselJ (n + 1) c = 0 := neg_eq_zero.mp hzc
  exact ⟨c, hc, (mul_eq_zero.mp hmul0).resolve_left (zpow_ne_zero _ hc_ne)⟩

/--
**Classical Bessel Zero Interlacing (`J_{n+1} → J_n`, `besselJ_zeros_interlace_pred`)**:
For every integer order `n : ℕ` and every `0 < a < b`, if `besselJ (n + 1) a = 0` and
`besselJ (n + 1) b = 0`, then `besselJ n` vanishes at some strictly interior point `c ∈ Set.Ioo a b`.
-/
theorem besselJ_zeros_interlace_pred (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hja : besselJ (n + 1) a = 0) (hjb : besselJ (n + 1) b = 0) :
    ∃ c ∈ Set.Ioo a b, besselJ n c = 0 := by
  let g : ℝ → ℝ := fun t => t ^ (n + 1) * besselJ (n + 1) t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ (n + 1) * besselJ n t) t :=
    fun t => hasDerivAt_pow_mul_besselJ n t
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
  have hg_eq : g a = g b := by simp [g, hja, hjb]
  rcases exists_hasDerivAt_eq_zero hab hg_cont hg_eq (fun t _ => hg_deriv t) with ⟨c, hc, hzc⟩
  have hc_ne : c ≠ 0 := (lt_trans ha hc.1).ne'
  exact ⟨c, hc, (mul_eq_zero.mp hzc).resolve_left (pow_ne_zero _ hc_ne)⟩

end Pillar3BesselODEAndInterlacing

end PompeiuMathlib
