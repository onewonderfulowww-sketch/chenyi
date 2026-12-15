import PompeiuMathlib.CoreDefinitions
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Order.IntermediateValue

/-!
# S2 Module 3: Noshiro–Warschawski Univalence, Crandall–Rabinowitz Transversality & Fourier–Sphere Pompeiu Equivalence

This module builds genuine Mathlib 4 complex-analytic, bifurcation-theoretic, and harmonic-analysis
theorems supporting the Pompeiu–Schiffer formalization program:

1. **Noshiro–Warschawski Global Univalence Theorem (`noshiro_warschawski_injOn`,
   `power_series_domination_injOn_closedBall`)**:
   Proves that any complex-differentiable map `Φ : ℂ → ℂ` on a convex set `S ⊆ ℂ` satisfying
   `∀ z ∈ S, 0 < (α * deriv Φ z).re` for some `α : ℂ` is globally injective (`Set.InjOn Φ S`),
   via strict monotonicity along line segments (`strictMonoOn_of_deriv_pos`). Deduces the
   practical closed-unit-disk corollary: `∀ z ∈ Metric.closedBall 0 1, ‖deriv Φ z - 1‖ < 1`
   implies `Set.InjOn Φ (Metric.closedBall 0 1)` (directly applicable to polynomial conformal
   parametrizations such as the CAP-5 `D_{182}` domain).
2. **Complex Polynomial Analyticity & Explicit Derivative Formulas
   (`analyticOnNhd_polynomial_closedBall`, `deriv_polynomial`, `deriv_deriv_polynomial`)**:
   Proves that every finite complex polynomial `Φ(z) = ∑ k ∈ s, c k * z ^ k` is
   `AnalyticOnNhd ℂ Φ (Metric.closedBall 0 1)` with exact closed-form first and second derivatives.
3. **1D Crandall–Rabinowitz Transversality / Simple Bifurcation Criterion
   (`crandall_rabinowitz_1d_branch_sign_change`)**:
   For a reduced Lyapunov–Schmidt bifurcation equation `g(ε, λ) = ε * h(ε, λ)` with `h(0, λ₀) = 0`
   and transverse derivative `∂_λ h(0, λ₀) ≠ 0`, proves sign change across `(λ₀ - δ, λ₀ + δ)` for
   small `ε` and existence of a nontrivial bifurcating branch `λ(ε) ∈ (λ₀ - δ, λ₀ + δ)` with
   `h ε (λ(ε)) = 0` and `g(ε, λ(ε)) = 0` for all `0 < |ε| < ε₀`.
4. **Fourier Transform on Spheres & Brown–Schreiber–Taylor Plane-Wave Equivalence
   (`fourierChar`, `fourierChar_eq_zero_iff_cos_sin`, `pompeiu_plane_wave_iff_fourier_sphere_zero`,
   `fourier_sphere_zero_implies_pompeiuIntegral_zero`, `fourier_sphere_zero_implies_not_pompeiu`)**:
   Defines the characteristic Fourier transform `fourierChar Ω ξ = ∫ x in Ω, exp(-i ⟪ξ, x⟫)` on
   `Euc d`, proves its equivalence to simultaneous vanishing of cosine/sine plane-wave integrals
   across the sphere `‖ξ‖ = k`, and proves unconditionally in every dimension `d ≥ 1` that if
   `Ω` is bounded and `fourierChar Ω` vanishes on a sphere of positive radius `k > 0`, then
   `¬ HasPompeiuProperty Ω` (one direction of the Brown–Schreiber–Taylor 1973 characterization).

## References
- K. Noshiro, *On the theory of schlicht functions*, J. Fac. Sci. Hokkaido Imp. Univ. Ser. I 2
  (1934), 129–155.
- S. E. Warschawski, *On the higher derivatives at the boundary in conformal mapping*,
  Trans. AMS 38 (1935), 310–340.
- M. G. Crandall & P. H. Rabinowitz, *Bifurcation from simple eigenvalues*,
  J. Funct. Anal. 8 (1971), 321–340 (Theorem 1.7).
- L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  Ann. Inst. Fourier 23(3) (1973), 125–154.
- L. Zalcman, *A bibliographic survey of the Pompeiu problem*, in *Approximation by Solutions
  of Partial Differential Equations* (Kluwer, 1992), 185–194.

## Honest Scope Note (Open S2 Analysis / PDE Work)
This module proves the finite-dimensional/1D Lyapunov–Schmidt transversality branch criterion and
the forward Brown–Schreiber–Taylor direction (`fourierChar Ω = 0` on a sphere `⇒ ¬ HasPompeiuProperty Ω`).
The infinite-dimensional Banach-space Lyapunov–Schmidt reduction (Crandall–Rabinowitz Theorem 1.7
in full Banach spaces), the converse Brown–Schreiber–Taylor theorem via Schwartz–Paley–Wiener
spectral synthesis of mean-periodic distributions, and the Carathéodory boundary correspondence
linking `Set.InjOn Φ (closedBall 0 1)` to `frontier (Φ '' ball 0 1) = Φ '' sphere 0 1` remain open
S2 formalization work.

All theorems in this file are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Noshiro–Warschawski Global Univalence Theorem -/

/--
**Noshiro–Warschawski Global Univalence Theorem (`noshiro_warschawski_injOn`)**:
Let `S ⊆ ℂ` be convex (`Convex ℝ S`) and `Φ : ℂ → ℂ` be complex-differentiable at every `z ∈ S`.
If there exists `α : ℂ` such that `∀ z ∈ S, 0 < (α * deriv Φ z).re`, then `Φ` is injective on `S`.
-/
theorem noshiro_warschawski_injOn
    {S : Set ℂ} (hS : Convex ℝ S)
    {Φ : ℂ → ℂ} (hdiff : ∀ z ∈ S, DifferentiableAt ℂ Φ z)
    {α : ℂ} (hre : ∀ z ∈ S, 0 < (α * deriv Φ z).re) :
    Set.InjOn Φ S := by
  intro z₁ hz₁ z₂ hz₂ hΦeq
  by_contra hne
  set w : ℂ := z₂ - z₁
  have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let γ : ℝ → ℂ := fun t => z₁ + (t : ℂ) * w
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := by
    intro t ht
    have hcomb : γ t = (1 - t) • z₁ + t • z₂ := by
      simp only [γ, w, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [hcomb]
    exact hS hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let h : ℝ → ℝ := fun t => (α * Φ (γ t) * w⁻¹).re
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h ((α * deriv Φ (γ t)).re) t := by
    intro t ht
    have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
      have h1 := Complex.ofRealCLM.hasFDerivAt (x := t)
      simpa [hasDerivAt_iff_hasFDerivAt] using h1.hasDerivAt
    have hγ_deriv : HasDerivAt γ w t := by
      simpa [γ, one_mul] using (hofReal.mul_const w).const_add z₁
    have hΦ_deriv : HasDerivAt Φ (deriv Φ (γ t)) (γ t) :=
      (hdiff (γ t) (hγ_mem t ht)).hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => Φ (γ s)) (w * deriv Φ (γ t)) t := by
      have hfd : HasFDerivAt Φ
          (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv Φ (γ t))).restrictScalars ℝ) (γ t) :=
        hΦ_deriv.hasFDerivAt.restrictScalars ℝ
      have h1 := hfd.comp_hasDerivAt t hγ_deriv
      convert h1 using 1
    have hmul : HasDerivAt (fun s : ℝ => α * Φ (γ s) * w⁻¹) (α * deriv Φ (γ t)) t := by
      have h1 := (hcomp.const_mul α).mul_const w⁻¹
      have halg : α * (w * deriv Φ (γ t)) * w⁻¹ = α * deriv Φ (γ t) := by
        field_simp [hw]
        ring
      rw [halg] at h1
      exact h1
    have hre_deriv := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmul
    exact hre_deriv
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh_mono : StrictMonoOn h (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hh_cont ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hh_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
    exact hre (γ t) (hγ_mem t (Set.Ioo_subset_Icc_self ht))
  have hlt : h 0 < h 1 :=
    hh_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have heq01 : h 0 = h 1 := by
    have hγ0 : γ 0 = z₁ := by simp [γ]
    have hγ1 : γ 1 = z₂ := by simp [γ, w]
    simp only [h, hγ0, hγ1, hΦeq]
  exact lt_irrefl (h 0) (heq01 ▸ hlt)

/--
**Closed-Unit-Disk Univalence by Derivative Domination (`power_series_domination_injOn_closedBall`)**:
If `Φ : ℂ → ℂ` is complex-differentiable on `Metric.closedBall (0 : ℂ) 1` and satisfies
`‖deriv Φ z - 1‖ < 1` on `Metric.closedBall (0 : ℂ) 1`, then `0 < (deriv Φ z).re` everywhere on
the closed unit disk and hence `Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1)`.
-/
theorem power_series_domination_injOn_closedBall
    {Φ : ℂ → ℂ}
    (hdiff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ Φ z)
    (hdom : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ z - 1‖ < 1) :
    Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1) := by
  refine noshiro_warschawski_injOn (convex_closedBall (0 : ℂ) 1) hdiff (α := 1) ?_
  intro z hz
  have h1 : ‖1 - deriv Φ z‖ < 1 := by
    rw [norm_sub_rev]
    exact hdom z hz
  have h2 : 1 - (deriv Φ z).re ≤ ‖1 - deriv Φ z‖ := by
    have hre : (1 - deriv Φ z).re = 1 - (deriv Φ z).re := by simp
    rw [← hre, Complex.norm_eq_abs]
    exact le_trans (le_abs_self _) (Complex.abs_re_le_abs _)
  have hpos : 0 < (deriv Φ z).re := by linarith
  simpa using hpos

/-! ## 2. Complex Polynomial Analyticity & Explicit Derivative Formulas -/

/-- Any finite complex polynomial `z ↦ ∑ k ∈ s, c k * z ^ k` is `AnalyticOnNhd ℂ` on the
    closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem analyticOnNhd_polynomial_closedBall (s : Finset ℕ) (c : ℕ → ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑ k ∈ s, c k * z ^ k) (Metric.closedBall (0 : ℂ) 1) := by
  refine Finset.analyticOnNhd_sum s fun k _ => ?_
  exact analyticOnNhd_const.mul (analyticOnNhd_id.pow k)

/-- Explicit `HasDerivAt` formula for a finite complex polynomial `z ↦ ∑ k ∈ s, c k * z ^ k`. -/
theorem hasDerivAt_polynomial (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => ∑ k ∈ s, c k * w ^ k)
      (∑ k ∈ s, c k * ((k : ℂ) * z ^ (k - 1))) z := by
  have h := HasDerivAt.sum (u := s) (A := fun k w => c k * w ^ k)
    (A' := fun k => c k * ((k : ℂ) * z ^ (k - 1))) (x := z) fun k _ =>
      (hasDerivAt_pow k z).const_mul (c k)
  simpa using h

/-- Explicit closed-form first derivative `deriv Φ z` for a finite complex polynomial. -/
theorem deriv_polynomial (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    deriv (fun w : ℂ => ∑ k ∈ s, c k * w ^ k) z =
      ∑ k ∈ s, c k * ((k : ℂ) * z ^ (k - 1)) :=
  (hasDerivAt_polynomial s c z).deriv

/-- Explicit `HasDerivAt` formula for the second derivative of a finite complex polynomial. -/
theorem hasDerivAt_deriv_polynomial (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    HasDerivAt (deriv (fun w : ℂ => ∑ k ∈ s, c k * w ^ k))
      (∑ k ∈ s, c k * ((k : ℂ) * (((k - 1 : ℕ) : ℂ) * z ^ (k - 2)))) z := by
  have hfun : deriv (fun w : ℂ => ∑ k ∈ s, c k * w ^ k) =
      fun w : ℂ => ∑ k ∈ s, (c k * (k : ℂ)) * w ^ (k - 1) := by
    ext w
    rw [deriv_polynomial]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfun]
  have h := HasDerivAt.sum (u := s) (A := fun k w => (c k * (k : ℂ)) * w ^ (k - 1))
    (A' := fun k => (c k * (k : ℂ)) * (((k - 1 : ℕ) : ℂ) * z ^ (k - 1 - 1))) (x := z)
    fun k _ => (hasDerivAt_pow (k - 1) z).const_mul (c k * (k : ℂ))
  convert h using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  have hexp : k - 1 - 1 = k - 2 := by omega
  rw [hexp]
  ring

/-- Explicit closed-form second derivative `deriv (deriv Φ) z` for a finite complex polynomial. -/
theorem deriv_deriv_polynomial (s : Finset ℕ) (c : ℕ → ℂ) (z : ℂ) :
    deriv (deriv (fun w : ℂ => ∑ k ∈ s, c k * w ^ k)) z =
      ∑ k ∈ s, c k * ((k : ℂ) * (((k - 1 : ℕ) : ℂ) * z ^ (k - 2))) :=
  (hasDerivAt_deriv_polynomial s c z).deriv

/-! ## 3. 1D Crandall–Rabinowitz Transversality / Simple Bifurcation Criterion -/

private lemma crandall_rabinowitz_pos_deriv
    {h : ℝ → ℝ → ℝ} {lam₀ d δ_max : ℝ}
    (hδ_max : 0 < δ_max)
    (h0 : h 0 lam₀ = 0)
    (hderiv : HasDerivAt (fun lam => h 0 lam) d lam₀)
    (hd_pos : 0 < d)
    (hcont_eps : ∀ lam, ContinuousAt (fun ε => h ε lam) 0)
    (hcont_lam : ∀ ε, Continuous (fun lam => h ε lam)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) δ_max, ∃ ε₀ > 0,
      (∀ ε, |ε| < ε₀ → h ε (lam₀ - δ) * h ε (lam₀ + δ) < 0) ∧
      (∀ ε, 0 < |ε| → |ε| < ε₀ →
        ∃ lam ∈ Set.Ioo (lam₀ - δ) (lam₀ + δ),
          h ε lam = 0 ∧ ε * h ε lam = 0) := by
  have htend : Tendsto (fun lam => (lam - lam₀)⁻¹ * h 0 lam) (𝓝[≠] lam₀) (𝓝 d) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hfun : slope (fun lam => h 0 lam) lam₀ = fun lam => (lam - lam₀)⁻¹ * h 0 lam := by
      ext lam
      simp [slope_def_field, h0, div_eq_inv_mul]
    rwa [hfun] at h1
  have hmem : {lam | 0 < (lam - lam₀)⁻¹ * h 0 lam} ∈ 𝓝[≠] lam₀ :=
    htend (Ioi_mem_nhds hd_pos)
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨r, hr_pos, hr_sub⟩
  set δ : ℝ := min (r / 2) (δ_max / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos hδ_max)
  have hδ_lt_max : δ < δ_max := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_max)
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hplus_pos : 0 < h 0 (lam₀ + δ) := by
    have hmem_p : lam₀ + δ ∈ Metric.ball lam₀ r ∩ ({lam₀}ᶜ : Set ℝ) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
        exact hδ_lt_r
      · simp [hδ_pos.ne']
    have hsl : 0 < ((lam₀ + δ) - lam₀)⁻¹ * h 0 (lam₀ + δ) := hr_sub hmem_p
    rw [add_sub_cancel_left] at hsl
    have hmul := mul_pos hδ_pos hsl
    rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul] at hmul
    exact hmul
  have hminus_neg : h 0 (lam₀ - δ) < 0 := by
    have hmem_m : lam₀ - δ ∈ Metric.ball lam₀ r ∩ ({lam₀}ᶜ : Set ℝ) := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
        exact hδ_lt_r
      · simp [sub_eq_self, hδ_pos.ne']
    have hsl : 0 < ((lam₀ - δ) - lam₀)⁻¹ * h 0 (lam₀ - δ) := hr_sub hmem_m
    rw [sub_sub_cancel_left] at hsl
    have hmul := mul_pos hδ_pos hsl
    have hsimp : δ * ((-δ)⁻¹ * h 0 (lam₀ - δ)) = -h 0 (lam₀ - δ) := by
      field_simp [hδ_pos.ne']
      ring
    rw [hsimp] at hmul
    linarith
  have hEv_minus : {ε | h ε (lam₀ - δ) < 0} ∈ 𝓝 (0 : ℝ) :=
    (hcont_eps (lam₀ - δ)) (Iio_mem_nhds hminus_neg)
  have hEv_plus : {ε | 0 < h ε (lam₀ + δ)} ∈ 𝓝 (0 : ℝ) :=
    (hcont_eps (lam₀ + δ)) (Ioi_mem_nhds hplus_pos)
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hEv_minus hEv_plus) with ⟨ε₀, hε₀_pos, hε₀_sub⟩
  refine ⟨δ, ⟨hδ_pos, hδ_lt_max⟩, ε₀, hε₀_pos, ?_, ?_⟩
  · intro ε hε
    have hball : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hε
    rcases hε₀_sub hball with ⟨hm, hp⟩
    exact mul_neg_of_neg_of_pos hm hp
  · intro ε _ hε
    have hball : ε ∈ Metric.ball (0 : ℝ) ε₀ := by
      simpa [Metric.mem_ball, Real.dist_eq] using hε
    rcases hε₀_sub hball with ⟨hm, hp⟩
    change h ε (lam₀ - δ) < 0 at hm
    change 0 < h ε (lam₀ + δ) at hp
    have hle : lam₀ - δ ≤ lam₀ + δ := by linarith
    rcases intermediate_value_Icc hle (hcont_lam ε).continuousOn ⟨hm.le, hp.le⟩ with
      ⟨lam, hlam_mem, hlam_zero⟩
    dsimp only at hlam_zero
    refine ⟨lam, ⟨?_, ?_⟩, hlam_zero, by rw [hlam_zero, mul_zero]⟩
    · refine lt_of_le_of_ne hlam_mem.1 ?_
      intro heq
      rw [heq, hlam_zero] at hm
      exact lt_irrefl 0 hm
    · refine lt_of_le_of_ne hlam_mem.2 ?_
      intro heq
      rw [← heq, hlam_zero] at hp
      exact lt_irrefl 0 hp

/--
**1D Crandall–Rabinowitz Transversality & Simple Bifurcation Criterion
(`crandall_rabinowitz_1d_branch_sign_change`)**:
Consider a reduced Lyapunov–Schmidt bifurcation equation `g(ε, lam) = ε * h(ε, lam)` with
`h(0, lam₀) = 0` and nonzero transverse derivative `∂_lam h(0, lam₀) = d ≠ 0`. For every tolerance
`δ_max > 0`, there exist `δ ∈ (0, δ_max)` and `ε₀ > 0` such that:
1. `h ε (lam₀ - δ)` and `h ε (lam₀ + δ)` have strictly opposite signs for all `|ε| < ε₀`, and
2. for every nontrivial amplitude `0 < |ε| < ε₀`, there exists a bifurcating eigenvalue
   `lam ∈ (lam₀ - δ, lam₀ + δ)` solving `h ε lam = 0` (and hence `ε * h ε lam = 0`).
-/
theorem crandall_rabinowitz_1d_branch_sign_change
    {h : ℝ → ℝ → ℝ} {lam₀ d δ_max : ℝ}
    (hδ_max : 0 < δ_max)
    (h0 : h 0 lam₀ = 0)
    (hderiv : HasDerivAt (fun lam => h 0 lam) d lam₀)
    (hd_ne : d ≠ 0)
    (hcont_eps : ∀ lam, ContinuousAt (fun ε => h ε lam) 0)
    (hcont_lam : ∀ ε, Continuous (fun lam => h ε lam)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) δ_max, ∃ ε₀ > 0,
      (∀ ε, |ε| < ε₀ → h ε (lam₀ - δ) * h ε (lam₀ + δ) < 0) ∧
      (∀ ε, 0 < |ε| → |ε| < ε₀ →
        ∃ lam ∈ Set.Ioo (lam₀ - δ) (lam₀ + δ),
          h ε lam = 0 ∧ ε * h ε lam = 0) := by
  rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
  · have hneg := crandall_rabinowitz_pos_deriv (h := fun ε lam => -h ε lam)
      (lam₀ := lam₀) (d := -d) (δ_max := δ_max) hδ_max (by simp [h0]) hderiv.neg
      (neg_pos.mpr hd_neg) (fun lam => (hcont_eps lam).neg) (fun ε => (hcont_lam ε).neg)
    rcases hneg with ⟨δ, hδ, ε₀, hε₀, hsign, hroot⟩
    refine ⟨δ, hδ, ε₀, hε₀, ?_, ?_⟩
    · intro ε hε
      have hs := hsign ε hε
      simpa [neg_mul_neg] using hs
    · intro ε hpos hε
      rcases hroot ε hpos hε with ⟨lam, hlam, hzero, _⟩
      have hz : h ε lam = 0 := neg_eq_zero.mp hzero
      exact ⟨lam, hlam, hz, by rw [hz, mul_zero]⟩
  · exact crandall_rabinowitz_pos_deriv hδ_max h0 hderiv hd_pos hcont_eps hcont_lam

/-! ## 4. Fourier Transform on Spheres & Brown–Schreiber–Taylor Plane-Wave Equivalence -/

/-- Characteristic Fourier transform `χ̂_Ω(ξ) = ∫ x in Ω, exp(-i ⟪ξ, x⟫)` on `Euc d`. -/
noncomputable def fourierChar {d : ℕ} (Ω : Set (Euc d)) (ξ : Euc d) : ℂ :=
  ∫ x in Ω, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))

private lemma volume_lt_top_of_isBounded {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) : volume Ω < ⊤ := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  exact lt_of_le_of_lt (measure_mono subset_closure) hcomp.measure_lt_top

private lemma integrableOn_fourierExp {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    IntegrableOn (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using volume_lt_top_of_isBounded hbdd⟩
  have hcont : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) := by
    have hinner : Continuous (fun x : Euc d => ⟪ξ, x⟫) :=
      continuous_const.inner continuous_id
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hinner))
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have heq : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma integrableOn_cos_inner {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    IntegrableOn (fun x : Euc d => Real.cos ⟪ξ, x⟫) Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using volume_lt_top_of_isBounded hbdd⟩
  have hcont : Continuous (fun x : Euc d => Real.cos ⟪ξ, x⟫) :=
    Real.continuous_cos.comp (continuous_const.inner continuous_id)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma integrableOn_sin_inner {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    IntegrableOn (fun x : Euc d => Real.sin ⟪ξ, x⟫) Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using volume_lt_top_of_isBounded hbdd⟩
  have hcont : Continuous (fun x : Euc d => Real.sin ⟪ξ, x⟫) :=
    Real.continuous_sin.comp (continuous_const.inner continuous_id)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

/-- Real part of `fourierChar Ω ξ` equals the cosine plane-wave integral `∫ x in Ω, cos ⟪ξ, x⟫`. -/
theorem fourierChar_re {d : ℕ} {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    (fourierChar Ω ξ).re = ∫ x in Ω, Real.cos ⟪ξ, x⟫ := by
  unfold fourierChar
  have hcomm := Complex.reCLM.integral_comp_comm (integrableOn_fourierExp hbdd ξ)
  rw [← Complex.reCLM_apply, ← hcomm]
  congr 1
  ext x
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ⟪ξ, x⟫ := ⟨⟪ξ, x⟫, rfl⟩
  rw [← ht]
  have heq : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.reCLM_apply, heq, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Real.cos_neg]

/-- Imaginary part of `fourierChar Ω ξ` equals `-∫ x in Ω, sin ⟪ξ, x⟫`. -/
theorem fourierChar_im {d : ℕ} {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    (fourierChar Ω ξ).im = -(∫ x in Ω, Real.sin ⟪ξ, x⟫) := by
  unfold fourierChar
  have hcomm := Complex.imCLM.integral_comp_comm (integrableOn_fourierExp hbdd ξ)
  rw [← Complex.imCLM_apply, ← hcomm, ← integral_neg]
  congr 1
  ext x
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ⟪ξ, x⟫ := ⟨⟪ξ, x⟫, rfl⟩
  rw [← ht]
  have heq : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.imCLM_apply, heq, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Real.sin_neg]

/-- Vanishing of `fourierChar Ω ξ` is equivalent to vanishing of both cosine and sine integrals. -/
theorem fourierChar_eq_zero_iff_cos_sin {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ξ : Euc d) :
    fourierChar Ω ξ = 0 ↔
      (∫ x in Ω, Real.cos ⟪ξ, x⟫ = 0) ∧ (∫ x in Ω, Real.sin ⟪ξ, x⟫ = 0) := by
  rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, fourierChar_re hbdd ξ,
    fourierChar_im hbdd ξ, neg_eq_zero]

/--
**Plane-Wave / Fourier-Sphere Equivalence (`pompeiu_plane_wave_iff_fourier_sphere_zero`)**:
On any bounded set `Ω ⊂ ℝ^d` and radius `k : ℝ`, all phase-shifted real plane waves
`x ↦ cos(⟪ξ, x⟫ + φ)` with frequency `‖ξ‖ = k` integrate to zero over `Ω` if and only if
the complex characteristic Fourier transform `fourierChar Ω ξ` vanishes identically on the
sphere `‖ξ‖ = k`.
-/
theorem pompeiu_plane_wave_iff_fourier_sphere_zero {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (k : ℝ) :
    (∀ ξ : Euc d, ‖ξ‖ = k → ∀ φ : ℝ, ∫ x in Ω, Real.cos (⟪ξ, x⟫ + φ) = 0) ↔
      (∀ ξ : Euc d, ‖ξ‖ = k → fourierChar Ω ξ = 0) := by
  constructor
  · intro hwave ξ hξ
    rw [fourierChar_eq_zero_iff_cos_sin hbdd ξ]
    constructor
    · simpa using hwave ξ hξ 0
    · have hpi := hwave ξ hξ (-(Real.pi / 2))
      have hconv : (fun x : Euc d => Real.cos (⟪ξ, x⟫ + -(Real.pi / 2))) =
          fun x : Euc d => Real.sin ⟪ξ, x⟫ := by
        ext x
        rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
      rwa [hconv] at hpi
  · intro hfour ξ hξ φ
    rcases (fourierChar_eq_zero_iff_cos_sin hbdd ξ).mp (hfour ξ hξ) with ⟨hcos, hsin⟩
    have hexp : (fun x : Euc d => Real.cos (⟪ξ, x⟫ + φ)) =
        fun x : Euc d => Real.cos φ * Real.cos ⟪ξ, x⟫ - Real.sin φ * Real.sin ⟪ξ, x⟫ := by
      ext x
      rw [Real.cos_add]
      ring
    rw [hexp, integral_sub ((integrableOn_cos_inner hbdd ξ).const_mul (Real.cos φ))
      ((integrableOn_sin_inner hbdd ξ).const_mul (Real.sin φ)),
      integral_mul_left, integral_mul_left, hcos, hsin]
    ring

private lemma rigidMotion_pompeiuIntegral_pullback {d : ℕ} (Ω : Set (Euc d)) (f : Euc d → ℝ)
    (σ : RigidMotion d) :
    pompeiuIntegral Ω f σ = ∫ x in Ω, f (σ.apply x) := by
  have hmp : MeasurePreserving σ.apply volume volume := by
    have hlin : MeasurePreserving σ.linear volume volume := σ.linear.measurePreserving
    have hshift : MeasurePreserving (fun y : Euc d => y + σ.shift) volume volume :=
      measurePreserving_add_right volume σ.shift
    simpa [RigidMotion.apply, Function.comp] using hshift.comp hlin
  have hemb : MeasurableEmbedding σ.apply := by
    let hhomeo : Euc d ≃ₜ Euc d :=
      σ.linear.toHomeomorph.trans (Homeomorph.addRight σ.shift)
    have heq : σ.apply = hhomeo := by
      ext x
      rfl
    rw [heq]
    exact hhomeo.measurableEmbedding
  unfold pompeiuIntegral RigidMotion.image
  exact hmp.setIntegral_image_emb hemb f Ω

/--
If `fourierChar Ω` vanishes on the sphere `‖ξ‖ = k`, then for every frequency `ξ₀` with `‖ξ₀‖ = k`
and every rigid motion `σ : RigidMotion d`, the Pompeiu integral of `x ↦ cos ⟪ξ₀, x⟫` over `σ(Ω)`
vanishes.
-/
theorem fourier_sphere_zero_implies_pompeiuIntegral_zero {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {k : ℝ}
    (hfour : ∀ ξ : Euc d, ‖ξ‖ = k → fourierChar Ω ξ = 0)
    {ξ₀ : Euc d} (hξ₀ : ‖ξ₀‖ = k) (σ : RigidMotion d) :
    pompeiuIntegral Ω (fun x => Real.cos ⟪ξ₀, x⟫) σ = 0 := by
  rw [rigidMotion_pompeiuIntegral_pullback]
  have hwave := (pompeiu_plane_wave_iff_fourier_sphere_zero hbdd k).mpr hfour
  have hrew : (fun x : Euc d => Real.cos ⟪ξ₀, σ.apply x⟫) =
      fun x : Euc d => Real.cos (⟪σ.linear.symm ξ₀, x⟫ + ⟪ξ₀, σ.shift⟫) := by
    ext x
    unfold RigidMotion.apply
    have hinner : ⟪ξ₀, σ.linear x⟫ = ⟪σ.linear.symm ξ₀, x⟫ := by
      have h := σ.linear.inner_map_map (σ.linear.symm ξ₀) x
      simpa using h
    rw [inner_add_right, hinner]
  rw [hrew]
  have hnorm : ‖σ.linear.symm ξ₀‖ = k := by
    rw [σ.linear.symm.norm_map, hξ₀]
  exact hwave (σ.linear.symm ξ₀) hnorm ⟪ξ₀, σ.shift⟫

/--
**Brown–Schreiber–Taylor Forward Sphere Theorem (`fourier_sphere_zero_implies_not_pompeiu`)**:
In every dimension `d ≥ 1`, if `Ω ⊂ ℝ^d` is bounded and its characteristic Fourier transform
`fourierChar Ω` vanishes on a sphere of positive radius `k > 0`, then `¬ HasPompeiuProperty Ω`
(explicitly witnessed by the nonzero continuous plane wave `x ↦ cos(k · x₀)`).
-/
theorem fourier_sphere_zero_implies_not_pompeiu {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    {k : ℝ} (hk : 0 < k)
    (hfour : ∀ ξ : Euc d, ‖ξ‖ = k → fourierChar Ω ξ = 0) :
    ¬ HasPompeiuProperty Ω := by
  intro hpomp
  let ξ₀ : Euc d := k • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hξ₀_norm : ‖ξ₀‖ = k := by
    simp only [ξ₀, norm_smul, Real.norm_eq_abs, abs_of_pos hk, EuclideanSpace.norm_single,
      norm_one, mul_one]
  let f : C(Euc d, ℝ) :=
    ⟨fun x => Real.cos ⟪ξ₀, x⟫, Real.continuous_cos.comp (continuous_const.inner continuous_id)⟩
  have hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0 :=
    fun σ _ => fourier_sphere_zero_implies_pompeiuIntegral_zero hbdd hfour hξ₀_norm σ
  have hf0 : f 0 = 0 := hpomp f hvanish 0
  have hf0_one : f 0 = 1 := by
    simp [f]
  linarith

end PompeiuMathlib
