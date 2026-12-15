import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S4Target6MeasurePompeiu
import PompeiuMathlib.S4ConvexGreenAndHighDimWitness
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# S4 Module: Advancing Part I Target 5 (`Target_SchifferPompeiuEquivalence`) —
# Smooth/Continuous Pompeiu Equivalence, Non-Convex Finite-Slice Green's Second Identity,
# and Exact Schiffer ↔ Inhomogeneous Helmholtz ↔ Fourier-Sphere Chain

This module advances Part I **Target 5** (`ChallengeSpecs.Target_SchifferPompeiuEquivalence`)
in Mathlib 4 across four self-contained analytic pillars (all proved with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`s, and ZERO compiler warnings):

1. **Continuous ↔ `C^∞` Pompeiu Equivalence (`HasSmoothPompeiuProperty`,
   `hasPompeiuProperty_iff_smooth`)**:
   - Defines `HasSmoothPompeiuProperty Ω` on `C^∞(ℝ^d)` (using Mathlib 4.16's smooth order
     `∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)` in `open scoped ContDiff`; note that bare
     `⊤ : WithTop ℕ∞` denotes `ω`, real-analyticity).
   - Proves `hasPompeiuProperty_iff_smooth`: for every dimension `d : ℕ` and every bounded set
     `Ω ⊆ Euc d` (in particular every bounded open nonempty domain),
     `HasPompeiuProperty Ω ↔ HasSmoothPompeiuProperty Ω`, using smooth compactly supported
     mollifiers (`ContDiffBump.normed`), `HasCompactSupport.contDiff_convolution_left`, Fubini's
     theorem on `(volume.restrict Ω).prod volume`, orientation-preserving rigid-motion
     invariance `translation (-y) ∘ σ ∈ M(d)`, and `ContDiffBump.convolution_tendsto_right_of_continuous`.

2. **Non-Convex Finite-Slice Green's Second Identity in Every Dimension `d ≥ 1`
   (`HasFiniteIntervalSlices`, `convex_hasFiniteIntervalSlices`,
   `annulus_hasFiniteIntervalSlices`, `annulus_not_convex`,
   `finiteSlice_satisfiesGreenSecondId`, `target5_forward_finiteSlice`)**:
   - Generalizes `S4ConvexGreenAndHighDimWitness.convex_satisfiesGreenSecondId` from convex
     domains to arbitrary non-convex open bounded sets `Ω ⊆ Euc d` whose 1D axis-aligned
     coordinate slices are finite unions of pairwise disjoint bounded open intervals
     (`HasFiniteIntervalSlices Ω`).
   - Removes the `UniqueDiffOn ℝ (closure Ω)` requirement completely by proving a universal
     compactness bound for `eucPartial2 i u` on open bounded `Ω` from `ContDiffOn ℝ 2 u (closure Ω)`
     and performing 1D Green's second identity on each slice interval `Set.Icc a b` (which
     always satisfies `UniqueDiffOn ℝ (Set.Icc a b)` for `a < b`).
   - Proves both `convex_hasFiniteIntervalSlices` and `annulus_hasFiniteIntervalSlices`
     (together with `annulus_not_convex` for `d ≥ 1`, `0 < R₁ < R₂`), demonstrating that
     genuinely non-convex multiply-connected domains inhabit `HasFiniteIntervalSlices` and
     satisfy `SatisfiesGreenSecondId` and the forward Target 5 implication.

3. **Exact Schiffer ↔ Compactly Supported Inhomogeneous Helmholtz Equivalence
   (`IsInhomogeneousHelmholtzZeroTrace`, `schiffer_iff_inhomogeneous_helmholtz`)**:
   - Proves unconditionally (for every `d : ℕ`, every `Ω : Set (Euc d)`, and every `μ : ℝ`)
     via the exact algebraic bijection `u = 1 + μ * v ↔ v = (u - 1) / μ` that
     `(∃ u, IsSchifferOverdetermined Ω u μ) ↔ (∃ v, IsInhomogeneousHelmholtzZeroTrace Ω v μ)`.

4. **Exact Schiffer ⇒ Fourier-Sphere Vanishing & Reverse Paley–Wiener–Helmholtz Quotient Bridge
   (`schiffer_implies_fourierChar_sphere_zero`, `eucFourier_laplacian_of_compactSupport`,
   `isC2Boundary_frontier_subset_closure_compl_closure`,
   `fourier_division_gives_schiffer_of_regular_quotient`,
   `fourier_division_gives_schiffer_of_c2Domain`)**:
   - Proves `schiffer_implies_fourierChar_sphere_zero`: for any bounded `Ω` satisfying
     `SatisfiesGreenSecondId Ω`, any Schiffer solution `(u, μ)` forces `fourierChar Ω ξ = 0`
     on the entire frequency sphere `‖ξ‖ ^ 2 = μ`.
   - Proves `eucFourier_laplacian_of_compactSupport`: for any compactly supported `C²` function
     `v : Euc d → ℝ`, `eucFourier (fun x => (laplacian v x : ℂ)) ξ = -‖ξ‖² * eucFourier v ξ`
     in every dimension `d`, via Fubini and 1D integration by parts (`green_second_1d`).
   - Proves `isC2Boundary_frontier_subset_closure_compl_closure`: every open set with `C²`
     boundary satisfies `frontier Ω ⊆ closure (closure Ω)ᶜ` (equivalently `interior (closure Ω) = Ω`).
   - Proves `fourier_division_gives_schiffer_of_regular_quotient` (and its `IsC2Domain`
     specialization `fourier_division_gives_schiffer_of_c2Domain`): given `μ > 0` and any
     `C²` function `v` supported in `closure Ω` solving the Paley–Wiener–Helmholtz division
     identity `(μ - ‖ξ‖²) * eucFourier v ξ = -fourierChar Ω ξ`, `L¹` Fourier uniqueness
     (`l1_eucFourier_eq_zero_imp_ae_eq_zero`) plus continuity on open `Ω` and boundary closure
     regularity prove `IsInhomogeneousHelmholtzZeroTrace Ω v μ` and
     `IsSchifferOverdetermined Ω (fun x => 1 + μ * v x) μ`.

## References
- L. Brown, B. M. Schreiber, B. A. Taylor (1973), *Spectral synthesis and the Pompeiu problem*,
  *Ann. Inst. Fourier* 23(3), 125–154.
- S. A. Williams (1976), *A partial solution of the Pompeiu problem*,
  *Indiana Univ. Math. J.* 25, 183–190.
- C. A. Berenstein (1980), *An inverse spectral theorem and its relation to the Pompeiu problem*,
  *J. Analyse Math.* 37, 128–144.
- L. Zalcman (1992), *A bibliographic survey of the Pompeiu problem*, in
  *Approximation by Solutions of PDE*, 185–194.
- L. C. Evans (2010), *Partial Differential Equations* (2nd ed., AMS),
  Appendix C.5 (mollifiers) & §2.2.

## Honest Scope Note (What Remains Open for Full `Target_SchifferPompeiuEquivalence`)
Resolving the full unweakened equivalence `ChallengeSpecs.Target_SchifferPompeiuEquivalence`
for arbitrary `IsC2Domain Ω ⊂ ℝ^d` (`d ≥ 2`) still requires formalizing:
1. the general multi-dimensional Stokes / Divergence Theorem on arbitrary `C²` submanifolds
   with boundary (extending `SatisfiesGreenSecondId Ω` beyond `HasFiniteIntervalSlices`),
2. the full distributional Paley–Wiener–Schwartz spectral synthesis and entire-function
   division theorem extracting a compactly supported distribution `v` solving
   `(μ - ‖ξ‖²) * v̂(ξ) = -χ̂_Ω(ξ)` from `¬ HasPompeiuProperty Ω`, and
3. Calderón–Zygmund `W^{2,p}` and Schauder elliptic regularity upgrading the resulting
   distributional solution of `Δv + μv = -χ_Ω` to classical `C²(closure Ω)` regularity.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace Convolution ContDiff

/-! ## Section 1: Continuous ↔ `C^∞` Pompeiu Equivalence -/

section SmoothPompeiuEquiv

/-- Orientation-preserving rigid motions `M(d) = ℝ^d ⋊ SO(d)` are closed under composition. -/
theorem RigidMotion.IsOrientationPreserving.comp {d : ℕ} {σ τ : RigidMotion d}
    (hσ : σ.IsOrientationPreserving) (hτ : τ.IsOrientationPreserving) :
    (σ.comp τ).IsOrientationPreserving := by
  change LinearMap.det (σ.comp τ).linear.toLinearMap = 1
  have hlin : (σ.comp τ).linear.toLinearMap =
      σ.linear.toLinearMap.comp τ.linear.toLinearMap := by
    ext x
    rfl
  rw [hlin, LinearMap.det_comp, hσ, hτ, mul_one]

/--
Smooth (`C^∞(ℝ^d)`) Pompeiu property under orientation-preserving rigid motions `M(d)`:
every infinitely differentiable function `f : Euc d → ℝ` (`ContDiff ℝ ∞ f`, where
`∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)` in Mathlib 4.16) whose integral over every `σ(Ω)` (`σ ∈ M(d)`)
vanishes must vanish identically.
-/
def HasSmoothPompeiuProperty {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∀ f : Euc d → ℝ, ContDiff ℝ ∞ f →
    (∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) →
    ∀ x : Euc d, f x = 0

/-- Forward implication: the continuous Pompeiu property implies the smooth Pompeiu property. -/
theorem hasSmoothPompeiuProperty_of_hasPompeiuProperty {d : ℕ} {Ω : Set (Euc d)}
    (h : HasPompeiuProperty Ω) : HasSmoothPompeiuProperty Ω := by
  intro f hf hvanish x
  exact h ⟨f, hf.continuous⟩ hvanish x

private noncomputable def mollifierBump {d : ℕ} (n : ℕ) : ContDiffBump (0 : Euc d) where
  rIn := (1 : ℝ) / (2 * ((n : ℝ) + 1))
  rOut := (1 : ℝ) / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hn]
    linarith

private lemma ae_mem_closure_restrict {d : ℕ} (Ω : Set (Euc d)) :
    ∀ᵐ x ∂(volume.restrict Ω), x ∈ closure Ω := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : Euc d | x ∉ closure Ω} :=
    isClosed_closure.measurableSet.compl
  rw [Measure.restrict_apply hmeas]
  have hempty : {x : Euc d | x ∉ closure Ω} ∩ Ω = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hx
    exact hnot (subset_closure hx)
  rw [hempty, measure_empty]

private lemma integrable_mollifier_prod {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (f : C(Euc d, ℝ)) (σ : RigidMotion d)
    (φ : ContDiffBump (0 : Euc d)) :
    Integrable
      (Function.uncurry fun x y : Euc d => φ.normed volume y * f (σ.apply x - y))
      ((volume.restrict Ω).prod volume) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  let ψ : Euc d → ℝ := φ.normed volume
  have hψ_cont : Continuous ψ := φ.continuous_normed
  have hψ_int : Integrable ψ volume := φ.integrable_normed
  have hψ_nonneg : ∀ y : Euc d, 0 ≤ ψ y := φ.nonneg_normed
  have hσ_cont : Continuous σ.apply :=
    σ.linear.continuous.add continuous_const
  have hF_cont : Continuous (fun p : Euc d × Euc d => f (σ.apply p.1 - p.2)) :=
    f.continuous.comp ((hσ_cont.comp continuous_fst).sub continuous_snd)
  have hK1 : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hK2 : IsCompact (Metric.closedBall (0 : Euc d) φ.rOut) :=
    isCompact_closedBall 0 φ.rOut
  have hK : IsCompact (closure Ω ×ˢ Metric.closedBall (0 : Euc d) φ.rOut) := hK1.prod hK2
  have hbdd_img : Bornology.IsBounded
      ((fun p : Euc d × Euc d => f (σ.apply p.1 - p.2)) ''
        (closure Ω ×ˢ Metric.closedBall (0 : Euc d) φ.rOut)) :=
    (hK.image hF_cont).isBounded
  rcases hbdd_img.subset_closedBall (0 : ℝ) with ⟨M₀, hM₀⟩
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hbound_K : ∀ x ∈ closure Ω, ∀ y ∈ Metric.closedBall (0 : Euc d) φ.rOut,
      ‖f (σ.apply x - y)‖ ≤ M := by
    intro x hx y hy
    have hmem := hM₀ ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact le_trans hmem (le_max_left M₀ 0)
  have hdom_meas : AEStronglyMeasurable (fun p : Euc d × Euc d => M * ψ p.2)
      ((volume.restrict Ω).prod volume) :=
    (continuous_const.mul (hψ_cont.comp continuous_snd)).aestronglyMeasurable
  have hdom_int : Integrable (fun p : Euc d × Euc d => M * ψ p.2)
      ((volume.restrict Ω).prod volume) := by
    rw [integrable_prod_iff hdom_meas]
    refine ⟨Eventually.of_forall fun _ => hψ_int.const_mul M, ?_⟩
    exact integrable_const (μ := volume.restrict Ω) (∫ y : Euc d, ‖M * ψ y‖)
  have hae_fst : ∀ᵐ p : Euc d × Euc d ∂((volume.restrict Ω).prod volume), p.1 ∈ closure Ω :=
    Measure.quasiMeasurePreserving_fst.ae (ae_mem_closure_restrict Ω)
  have hg_cont : Continuous
      (Function.uncurry fun x y : Euc d => ψ y * f (σ.apply x - y)) :=
    (hψ_cont.comp continuous_snd).mul hF_cont
  refine hdom_int.mono' hg_cont.aestronglyMeasurable ?_
  filter_upwards [hae_fst] with p hp
  dsimp only [Function.uncurry]
  by_cases hy : p.2 ∈ Metric.closedBall (0 : Euc d) φ.rOut
  · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ_nonneg p.2), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbound_K p.1 hp p.2 hy) (hψ_nonneg p.2)
  · have hψ0 : ψ p.2 = 0 := by
      by_contra hne
      have hsupp : p.2 ∈ Function.support ψ := hne
      rw [φ.support_normed_eq (μ := volume)] at hsupp
      exact hy (Metric.ball_subset_closedBall hsupp)
    change ‖ψ p.2 * f (σ.apply p.1 - p.2)‖ ≤ M * ψ p.2
    rw [hψ0, zero_mul, norm_zero, mul_zero]

/--
Reverse implication: on any bounded set `Ω ⊂ ℝ^d`, the smooth (`C^∞`) Pompeiu property implies
the full continuous-function Pompeiu property (`HasPompeiuProperty Ω`).
-/
theorem hasPompeiuProperty_of_hasSmoothPompeiuProperty {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (hsmooth : HasSmoothPompeiuProperty Ω) :
    HasPompeiuProperty Ω := by
  intro f hvanish x₀
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  let fn : ℕ → Euc d → ℝ := fun n =>
    ((mollifierBump (d := d) n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (f : Euc d → ℝ)
  have hfn_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (fn n) := by
    intro n
    have hcs : HasCompactSupport ((mollifierBump (d := d) n).normed volume) :=
      (mollifierBump (d := d) n).hasCompactSupport_normed
    have hcd : ContDiff ℝ (⊤ : ℕ∞) ((mollifierBump (d := d) n).normed volume) :=
      (mollifierBump (d := d) n).contDiff_normed
    exact hcs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hcd
      f.continuous.locallyIntegrable
  have hfn_pomp : ∀ n : ℕ, ∀ σ : RigidMotion d, σ.IsOrientationPreserving →
      pompeiuIntegral Ω (fn n) σ = 0 := by
    intro n σ hσ
    rw [pompeiuIntegral_eq_pullback]
    have hrew : (∫ x in Ω, fn n (σ.apply x)) =
        ∫ x in Ω, ∫ y : Euc d,
          (mollifierBump (d := d) n).normed volume y * f (σ.apply x - y) := by
      rfl
    rw [hrew, integral_integral_swap (integrable_mollifier_prod hbdd f σ (mollifierBump n))]
    have hinner0 : ∀ y : Euc d,
        ∫ x in Ω, (mollifierBump (d := d) n).normed volume y * f (σ.apply x - y) = 0 := by
      intro y
      rw [integral_mul_left]
      let τ : RigidMotion d := (RigidMotion.translation (-y)).comp σ
      have hτ_op : τ.IsOrientationPreserving :=
        (RigidMotion.translation_isOrientationPreserving (-y)).comp hσ
      have hτ_apply : ∀ x : Euc d, τ.apply x = σ.apply x - y := by
        intro x
        simp [τ, RigidMotion.apply_comp, RigidMotion.apply_translation, sub_eq_add_neg]
      have hint0 : ∫ x in Ω, f (σ.apply x - y) = 0 := by
        have h1 := hvanish τ hτ_op
        rw [pompeiuIntegral_eq_pullback] at h1
        simpa [hτ_apply] using h1
      rw [hint0, mul_zero]
    simp [hinner0]
  have hfn_zero : ∀ n : ℕ, fn n x₀ = 0 := fun n =>
    hsmooth (fn n) (hfn_smooth n) (hfn_pomp n) x₀
  have hrOut_tend : Tendsto (fun n : ℕ => (mollifierBump (d := d) n).rOut) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [mollifierBump, one_div] using tendsto_inv_atTop_zero.comp h1
  have htend : Tendsto (fun n : ℕ => fn n x₀) atTop (𝓝 (f x₀)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous hrOut_tend f.continuous x₀
  have htend0 : Tendsto (fun n : ℕ => fn n x₀) atTop (𝓝 (0 : ℝ)) := by
    simp [hfn_zero]
  exact tendsto_nhds_unique htend htend0

/--
**Continuous ↔ `C^∞` Pompeiu Equivalence (`hasPompeiuProperty_iff_smooth`)**:
For every dimension `d : ℕ` and every bounded set `Ω ⊆ Euc d` (in particular every bounded open
nonempty domain), the Pompeiu property on `C(Euc d, ℝ)` is equivalent to the Pompeiu property
on `C^∞(Euc d, ℝ)`.
-/
theorem hasPompeiuProperty_iff_smooth {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) :
    HasPompeiuProperty Ω ↔ HasSmoothPompeiuProperty Ω :=
  ⟨hasSmoothPompeiuProperty_of_hasPompeiuProperty,
    hasPompeiuProperty_of_hasSmoothPompeiuProperty hbdd⟩

end SmoothPompeiuEquiv

/-! ## Section 2: Non-Convex Finite-Slice Green's Second Identity in Every Dimension `d ≥ 1` -/

section NonConvexFiniteSliceGreen

/--
**Finite-Interval Slice Predicate (`HasFiniteIntervalSlices Ω`)**:
Every 1D axis-aligned coordinate slice `sliceSet Ω i x'` is a finite union of pairwise disjoint
nonempty bounded open intervals `(p.1, p.2)` (`p ∈ s`, `p.1 < p.2`) whose endpoints lie in
`frontier (sliceSet Ω i x')` and whose closed intervals `[p.1, p.2]` lie in
`closure (sliceSet Ω i x')`.

This strictly generalizes convexity (`convex_hasFiniteIntervalSlices`) and includes non-convex
multiply-connected domains such as Euclidean annuli (`annulus_hasFiniteIntervalSlices`,
`annulus_not_convex`).
-/
def HasFiniteIntervalSlices {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∀ (i : Fin d) (x' : Fin d → ℝ),
    ∃ s : Finset (ℝ × ℝ),
      (∀ p ∈ s, p.1 < p.2) ∧
      (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Set.Ioo p.1 p.2) ∧
      sliceSet Ω i x' = ⋃ p ∈ s, Set.Ioo p.1 p.2 ∧
      (∀ p ∈ s, p.1 ∈ frontier (sliceSet Ω i x') ∧ p.2 ∈ frontier (sliceSet Ω i x')) ∧
      (∀ p ∈ s, Set.Icc p.1 p.2 ⊆ closure (sliceSet Ω i x'))

/--
Helper lemma: for any finite collection `s : Finset (ℝ × ℝ)` of pairwise disjoint nonempty open
intervals `Ioo p.1 p.2` (`p.1 < p.2`) whose union is `S`, every closed interval `Icc p.1 p.2` lies
in `closure S` and both endpoints `p.1, p.2` lie in `frontier S`.
-/
theorem pairwiseDisjoint_Ioo_endpoints_mem_frontier {S : Set ℝ} {s : Finset (ℝ × ℝ)}
    (hlt : ∀ p ∈ s, p.1 < p.2)
    (hdisj : (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Set.Ioo p.1 p.2))
    (heq : S = ⋃ p ∈ s, Set.Ioo p.1 p.2) :
    (∀ p ∈ s, p.1 ∈ frontier S ∧ p.2 ∈ frontier S) ∧
    (∀ p ∈ s, Set.Icc p.1 p.2 ⊆ closure S) := by
  have hS_open : IsOpen S := by
    rw [heq]
    exact isOpen_biUnion fun p _ => isOpen_Ioo
  have hcl_sub : ∀ p ∈ s, Set.Icc p.1 p.2 ⊆ closure S := by
    intro p hp
    have hsub : Set.Ioo p.1 p.2 ⊆ S := by
      rw [heq]
      intro t ht
      exact Set.mem_biUnion hp ht
    rw [← closure_Ioo (ne_of_lt (hlt p hp))]
    exact closure_mono hsub
  refine ⟨fun p hp => ?_, hcl_sub⟩
  have h1_not : p.1 ∉ S := by
    rw [heq]
    simp only [Set.mem_iUnion, Set.mem_Ioo, not_exists]
    intro q hq hmem
    rcases eq_or_ne p q with rfl | hne
    · linarith [hmem.1]
    · let t : ℝ := (p.1 + min p.2 q.2) / 2
      have hmin : p.1 < min p.2 q.2 := lt_min (hlt p hp) hmem.2
      have ht_p : t ∈ Set.Ioo p.1 p.2 :=
        ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith [min_le_left p.2 q.2]⟩
      have ht_q : t ∈ Set.Ioo q.1 q.2 :=
        ⟨by dsimp only [t]; linarith [hmem.1], by dsimp only [t]; linarith [min_le_right p.2 q.2]⟩
      exact Set.disjoint_left.mp (hdisj hp hq hne) ht_p ht_q
  have h2_not : p.2 ∉ S := by
    rw [heq]
    simp only [Set.mem_iUnion, Set.mem_Ioo, not_exists]
    intro q hq hmem
    rcases eq_or_ne p q with rfl | hne
    · linarith [hmem.2]
    · let t : ℝ := (max p.1 q.1 + p.2) / 2
      have hmax : max p.1 q.1 < p.2 := max_lt (hlt p hp) hmem.1
      have ht_p : t ∈ Set.Ioo p.1 p.2 :=
        ⟨by dsimp only [t]; linarith [le_max_left p.1 q.1], by dsimp only [t]; linarith⟩
      have ht_q : t ∈ Set.Ioo q.1 q.2 :=
        ⟨by dsimp only [t]; linarith [le_max_right p.1 q.1], by dsimp only [t]; linarith [hmem.2]⟩
      exact Set.disjoint_left.mp (hdisj hp hq hne) ht_p ht_q
  rw [frontier, hS_open.interior_eq]
  exact ⟨⟨hcl_sub p hp (Set.left_mem_Icc.mpr (hlt p hp).le), h1_not⟩,
    ⟨hcl_sub p hp (Set.right_mem_Icc.mpr (hlt p hp).le), h2_not⟩⟩

/-- Every open, bounded, convex set `Ω ⊆ Euc d` satisfies `HasFiniteIntervalSlices Ω`. -/
theorem convex_hasFiniteIntervalSlices {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) :
    HasFiniteIntervalSlices Ω := by
  intro i x'
  rcases open_bounded_convex_real_empty_or_Ioo
      (sliceSet_isOpen hopen i x') (sliceSet_isBounded hbdd i x') (sliceSet_convex hconv i x')
    with hempty | ⟨hab, hioo, ha_fr, hb_fr, hIcc⟩
  · refine ⟨∅, by simp, by simp, ?_, by simp, by simp⟩
    simp [hempty]
  · refine ⟨{(sInf (sliceSet Ω i x'), sSup (sliceSet Ω i x'))}, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact hab
    · simp [Set.pairwiseDisjoint_singleton]
    · simpa using hioo
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact ⟨ha_fr, hb_fr⟩
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact hIcc

private lemma norm_sq_coordLine {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) (t : ℝ) :
    ‖coordLine i x' t‖ ^ 2 = (∑ j ∈ Finset.univ.erase i, (x' j) ^ 2) + t ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have hsum : (∑ j : Fin d, ‖(coordLine i x' t) j‖ ^ 2) =
      ‖(coordLine i x' t) i‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖(coordLine i x' t) j‖ ^ 2 :=
    (Finset.add_sum_erase Finset.univ (fun j => ‖(coordLine i x' t) j‖ ^ 2)
      (Finset.mem_univ i)).symm
  rw [hsum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    change ‖Function.update x' i t j‖ ^ 2 = (x' j) ^ 2
    rw [Function.update_of_ne hji, Real.norm_eq_abs, sq_abs]
  · change ‖Function.update x' i t i‖ ^ 2 = t ^ 2
    rw [Function.update_self, Real.norm_eq_abs, sq_abs]

/--
**Non-Convex Annulus Finite-Interval Slicing (`annulus_hasFiniteIntervalSlices`)**:
In every dimension `d : ℕ` and for all radii `R₁, R₂ : ℝ`, the open Euclidean annulus
`Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁` satisfies
`HasFiniteIntervalSlices`.
-/
theorem annulus_hasFiniteIntervalSlices {d : ℕ} (R₁ R₂ : ℝ) :
    HasFiniteIntervalSlices (Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁) := by
  by_cases hR₂ : R₂ ≤ 0
  · have hempty : Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁ = ∅ := by
      rw [Metric.ball_eq_empty.mpr hR₂, Set.empty_diff]
    rw [hempty]
    exact convex_hasFiniteIntervalSlices isOpen_empty Bornology.isBounded_empty convex_empty
  · push_neg at hR₂
    by_cases hR₁ : R₁ < 0
    · have hcb : Metric.closedBall (0 : Euc d) R₁ = ∅ :=
        Metric.closedBall_eq_empty.mpr hR₁
      rw [hcb, Set.diff_empty]
      exact convex_hasFiniteIntervalSlices Metric.isOpen_ball Metric.isBounded_ball
        (convex_ball (0 : Euc d) R₂)
    · push_neg at hR₁
      by_cases hord : R₂ ≤ R₁
      · have hempty : Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁ = ∅ := by
          ext x
          simp only [Set.mem_diff, Metric.mem_ball, Metric.mem_closedBall, Set.mem_empty_iff_false,
            iff_false, not_and, not_not]
          intro hx
          linarith
        rw [hempty]
        exact convex_hasFiniteIntervalSlices isOpen_empty Bornology.isBounded_empty convex_empty
      · push_neg at hord
        intro i x'
        set Ω : Set (Euc d) := Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁
        set c : ℝ := ∑ j ∈ Finset.univ.erase i, (x' j) ^ 2
        have hmem_iff : ∀ t : ℝ,
            t ∈ sliceSet Ω i x' ↔ R₁ ^ 2 - c < t ^ 2 ∧ t ^ 2 < R₂ ^ 2 - c := by
          intro t
          change coordLine i x' t ∈ Metric.ball 0 R₂ \ Metric.closedBall 0 R₁ ↔ _
          simp only [Set.mem_diff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
          have hsq := norm_sq_coordLine i x' t
          have hnorm_nn : 0 ≤ ‖coordLine i x' t‖ := norm_nonneg _
          constructor
          · rintro ⟨hlt2, hgt1⟩
            have h1 : R₁ ^ 2 < ‖coordLine i x' t‖ ^ 2 :=
              pow_lt_pow_left₀ hgt1 hR₁ (by norm_num)
            have h2 : ‖coordLine i x' t‖ ^ 2 < R₂ ^ 2 :=
              pow_lt_pow_left₀ hlt2 hnorm_nn (by norm_num)
            rw [hsq] at h1 h2
            constructor <;> linarith
          · rintro ⟨h1, h2⟩
            have hlt_sq : ‖coordLine i x' t‖ ^ 2 < R₂ ^ 2 := by rw [hsq]; linarith
            have hgt_sq : R₁ ^ 2 < ‖coordLine i x' t‖ ^ 2 := by rw [hsq]; linarith
            have hlt : ‖coordLine i x' t‖ < R₂ := by
              nlinarith
            have hgt : R₁ < ‖coordLine i x' t‖ := by
              nlinarith
            exact ⟨hlt, hgt⟩
        by_cases hc2 : R₂ ^ 2 ≤ c
        · refine ⟨∅, by simp, by simp, ?_, by simp, by simp⟩
          ext t
          simp only [hmem_iff, Finset.not_mem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
            Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          intro _
          have hsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
          linarith
        · push_neg at hc2
          by_cases hc1 : R₁ ^ 2 < c
          · set b : ℝ := Real.sqrt (R₂ ^ 2 - c)
            have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
            have hb_sq : b ^ 2 = R₂ ^ 2 - c := Real.sq_sqrt (by linarith)
            have hlt_s : ∀ p ∈ ({(-b, b)} : Finset (ℝ × ℝ)), p.1 < p.2 := by
              intro p hp
              simp only [Finset.mem_singleton] at hp
              subst hp
              dsimp only
              linarith
            have hdisj_s : (({(-b, b)} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)).PairwiseDisjoint
                (fun p => Set.Ioo p.1 p.2) := by
              simp [Set.pairwiseDisjoint_singleton]
            have heq_s : sliceSet Ω i x' =
                ⋃ p ∈ ({(-b, b)} : Finset (ℝ × ℝ)), Set.Ioo p.1 p.2 := by
              ext t
              simp only [hmem_iff, Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_Ioo]
              constructor
              · rintro ⟨_, h2⟩
                rw [← hb_sq] at h2
                have habs : |t| < b := by
                  have h := Real.sqrt_lt_sqrt (sq_nonneg t) h2
                  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hb_pos.le] at h
                exact abs_lt.mp habs
              · rintro ⟨h1, h2⟩
                refine ⟨by nlinarith [sq_nonneg t], ?_⟩
                rw [← hb_sq]
                have habs : |t| < b := abs_lt.mpr ⟨h1, h2⟩
                have hpow : |t| ^ 2 < b ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg t) (by norm_num)
                simpa [sq_abs] using hpow
            have hend := pairwiseDisjoint_Ioo_endpoints_mem_frontier hlt_s hdisj_s heq_s
            exact ⟨{(-b, b)}, hlt_s, hdisj_s, heq_s, hend.1, hend.2⟩
          · push_neg at hc1
            set a : ℝ := Real.sqrt (R₁ ^ 2 - c)
            set b : ℝ := Real.sqrt (R₂ ^ 2 - c)
            have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
            have ha_sq : a ^ 2 = R₁ ^ 2 - c := Real.sq_sqrt (by linarith)
            have hb_sq : b ^ 2 = R₂ ^ 2 - c := Real.sq_sqrt (by linarith)
            have hab : a < b := by
              have hlt : R₁ ^ 2 - c < R₂ ^ 2 - c := by
                have hsq12 : R₁ ^ 2 < R₂ ^ 2 := pow_lt_pow_left₀ hord hR₁ (by norm_num)
                linarith
              exact Real.sqrt_lt_sqrt (by linarith) hlt
            let s : Finset (ℝ × ℝ) := {(-b, -a), (a, b)}
            have hlt_s : ∀ p ∈ s, p.1 < p.2 := by
              intro p hp
              simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> (dsimp only; linarith)
            have hdisj_s : (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Set.Ioo p.1 p.2) := by
              intro p hp q hq hne
              simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hp hq
              rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
              · exact absurd rfl hne
              · change Disjoint (Set.Ioo (-b) (-a)) (Set.Ioo a b)
                rw [Set.disjoint_left]
                intro t ht1 ht2
                simp only [Set.mem_Ioo] at ht1 ht2
                linarith
              · change Disjoint (Set.Ioo a b) (Set.Ioo (-b) (-a))
                rw [Set.disjoint_left]
                intro t ht1 ht2
                simp only [Set.mem_Ioo] at ht1 ht2
                linarith
              · exact absurd rfl hne
            have heq_s : sliceSet Ω i x' = ⋃ p ∈ s, Set.Ioo p.1 p.2 := by
              ext t
              simp only [hmem_iff, s, Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion,
                Set.mem_Ioo, exists_prop]
              constructor
              · rintro ⟨h1, h2⟩
                rw [← ha_sq] at h1
                rw [← hb_sq] at h2
                have ha_lt : a < |t| := by
                  have h := Real.sqrt_lt_sqrt (sq_nonneg a) h1
                  rwa [Real.sqrt_sq ha_nn, Real.sqrt_sq_eq_abs] at h
                have hlt_b : |t| < b := by
                  have h := Real.sqrt_lt_sqrt (sq_nonneg t) h2
                  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (lt_of_le_of_lt ha_nn hab).le] at h
                rcases lt_or_ge t 0 with ht_neg | ht_nn
                · rw [abs_of_neg ht_neg] at ha_lt hlt_b
                  exact ⟨(-b, -a), Or.inl rfl, by dsimp only; linarith, by dsimp only; linarith⟩
                · rw [abs_of_nonneg ht_nn] at ha_lt hlt_b
                  exact ⟨(a, b), Or.inr rfl, ha_lt, hlt_b⟩
              · rintro ⟨p, hp, ht1, ht2⟩
                rw [← ha_sq, ← hb_sq]
                rcases hp with rfl | rfl
                · dsimp only at ht1 ht2
                  have ht_neg : t < 0 := by linarith
                  have habs_lo : a < |t| := by
                    rw [abs_of_neg ht_neg]; linarith
                  have habs_hi : |t| < b := by
                    rw [abs_of_neg ht_neg]; linarith
                  have h1 : a ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ habs_lo ha_nn (by norm_num)
                  have h2 : |t| ^ 2 < b ^ 2 := pow_lt_pow_left₀ habs_hi (abs_nonneg t) (by norm_num)
                  simpa [sq_abs] using And.intro h1 h2
                · dsimp only at ht1 ht2
                  have ht_nn : 0 ≤ t := by linarith
                  have habs_lo : a < |t| := by
                    rw [abs_of_nonneg ht_nn]; exact ht1
                  have habs_hi : |t| < b := by
                    rw [abs_of_nonneg ht_nn]; exact ht2
                  have h1 : a ^ 2 < |t| ^ 2 := pow_lt_pow_left₀ habs_lo ha_nn (by norm_num)
                  have h2 : |t| ^ 2 < b ^ 2 := pow_lt_pow_left₀ habs_hi (abs_nonneg t) (by norm_num)
                  simpa [sq_abs] using And.intro h1 h2
            have hend := pairwiseDisjoint_Ioo_endpoints_mem_frontier hlt_s hdisj_s heq_s
            exact ⟨s, hlt_s, hdisj_s, heq_s, hend.1, hend.2⟩

/--
For every dimension `d ≥ 1` and radii `0 < R₁ < R₂`, the Euclidean annulus
`Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁` is NOT convex, confirming
that `HasFiniteIntervalSlices` strictly generalizes `Convex ℝ`.
-/
theorem annulus_not_convex {d : ℕ} (hd : 1 ≤ d) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hord : R₁ < R₂) :
    ¬ Convex ℝ (Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁) := by
  intro hconv
  let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_single]
    norm_num
  let r : ℝ := (R₁ + R₂) / 2
  have hr_gt : R₁ < r := by dsimp only [r]; linarith
  have hr_lt : r < R₂ := by dsimp only [r]; linarith
  have hr_pos : 0 < r := by linarith
  let x : Euc d := r • e0
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, he0, mul_one]
  have hx_mem : x ∈ Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁ := by
    simp only [Set.mem_diff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
      hx_norm]
    exact ⟨hr_lt, hr_gt⟩
  have hnegx_mem : (-x) ∈ Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁ := by
    simp only [Set.mem_diff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
      norm_neg, hx_norm]
    exact ⟨hr_lt, hr_gt⟩
  have hmid := hconv hx_mem hnegx_mem (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hmid_zero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by
    rw [smul_neg, add_neg_cancel]
  rw [hmid_zero] at hmid
  simp only [Set.mem_diff, Metric.mem_closedBall, dist_self, not_le] at hmid
  linarith [hmid.2]

private lemma contDiff_eucPartial1' {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    ContDiff ℝ 1 (eucPartial1 i f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd

private lemma continuous_eucPartial2' {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (eucPartial2 i f) := by
  have h1 : ContDiff ℝ 1 (eucPartial1 i f) := contDiff_eucPartial1' hf i
  have hfd : Continuous (fderiv ℝ (eucPartial1 i f)) := h1.continuous_fderiv (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp hfd

private lemma continuous_laplacian_euc' {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) := by
  have heq : laplacian f = fun x => ∑ i : Fin d, eucPartial2 i f x := by
    ext x; rfl
  rw [heq]
  exact continuous_finset_sum Finset.univ fun i _ => continuous_eucPartial2' hf i

private lemma eucPartial2_eq_iteratedFDeriv_two {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    eucPartial2 i u x =
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] := by
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (eucPartial1 i u)
      ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp x hfd_diff.hasFDerivAt
  rw [eucPartial2, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
  rfl

/--
On any open bounded set `Ω ⊆ Euc d` (without convexity or `UniqueDiffOn ℝ (closure Ω)`),
`ContDiffOn ℝ 2 u (closure Ω)` implies that each second partial derivative `eucPartial2 i u`
is continuous and uniformly bounded on `Ω`.
-/
theorem continuousOn_and_bounded_eucPartial2_of_contDiffOn_closure {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {u : Euc d → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) :
    ContinuousOn (eucPartial2 i u) Ω ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, ‖eucPartial2 i u x‖ ≤ M := by
  have hu_at : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x := fun x hx =>
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have hcont : ContinuousOn (eucPartial2 i u) Ω := by
    intro x hx
    have h1 : ContDiffAt ℝ 1 (eucPartial1 i u) x :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp x
        ((hu_at x hx).fderiv_right (m := 1) (by norm_num))
    have hfd_cont : ContinuousAt (fderiv ℝ (eucPartial1 i u)) x :=
      (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt.comp
      hfd_cont).continuousWithinAt
  -- Local bound around each `z ∈ closure Ω` via the local Taylor series from `ContDiffOn`.
  have hloc : ∀ z : closure Ω, ∃ (r : ℝ) (C : ℝ), 0 < r ∧ 0 ≤ C ∧
      ∀ x ∈ Ω ∩ Metric.ball z.1 r, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C := by
    rintro ⟨z, hz⟩
    have hz_cd : ContDiffWithinAt ℝ (2 : ℕ∞) u (closure Ω) z := hu z hz
    rcases hz_cd 2 le_rfl with ⟨U, hU_mem, p, hp⟩
    rw [Set.insert_eq_of_mem hz, Metric.mem_nhdsWithin_iff] at hU_mem
    rcases hU_mem with ⟨r₁, hr₁_pos, hr₁_sub⟩
    have hzU : z ∈ U := hr₁_sub ⟨Metric.mem_ball_self hr₁_pos, hz⟩
    have hp2_cont : ContinuousOn (fun y => p y 2) U := hp.cont 2 le_rfl
    rcases Metric.continuousOn_iff.mp hp2_cont z hzU 1 zero_lt_one with ⟨r₂, hr₂_pos, hr₂_bound⟩
    set r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    refine ⟨r, ‖p z 2‖ + 1, hr_pos, by positivity, ?_⟩
    intro x ⟨hxΩ, hxb⟩
    let V : Set (Euc d) := Ω ∩ Metric.ball z r
    have hV_open : IsOpen V := hopen.inter Metric.isOpen_ball
    have hxV : x ∈ V := ⟨hxΩ, hxb⟩
    have hV_sub_U : V ⊆ U := by
      intro y ⟨hyΩ, hyb⟩
      exact hr₁_sub ⟨Metric.ball_subset_ball (min_le_left r₁ r₂) hyb, subset_closure hyΩ⟩
    have hpV : HasFTaylorSeriesUpToOn 2 u p V := hp.mono hV_sub_U
    have heq_ifd : p x 2 = iteratedFDeriv ℝ 2 u x := by
      have h1 := hpV.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 2) le_rfl hV_open.uniqueDiffOn hxV
      have h2 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := u) 2 hV_open hxV
      exact h1.trans h2
    have hdist : dist (p x 2) (p z 2) < 1 :=
      hr₂_bound x (hV_sub_U hxV) (lt_of_lt_of_le (Metric.mem_ball.mp hxb) (min_le_right r₁ r₂))
    rw [← heq_ifd]
    have htri : ‖p x 2‖ ≤ ‖p x 2 - p z 2‖ + ‖p z 2‖ := by
      simpa [sub_add_cancel] using norm_add_le (p x 2 - p z 2) (p z 2)
    rw [dist_eq_norm] at hdist
    linarith
  choose r C hr_pos hC_nn hC_bound using hloc
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hcov : closure Ω ⊆ ⋃ z : closure Ω, Metric.ball z.1 (r z) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  rcases hcomp.elim_finite_subcover (fun z : closure Ω => Metric.ball z.1 (r z))
      (fun _ => Metric.isOpen_ball) hcov with ⟨t, ht⟩
  refine ⟨hcont, ∑ z ∈ t, C z, Finset.sum_nonneg fun z _ => hC_nn z, ?_⟩
  intro x hxΩ
  have hx_mem : x ∈ ⋃ z ∈ t, Metric.ball z.1 (r z) := ht (subset_closure hxΩ)
  rcases Set.mem_iUnion₂.mp hx_mem with ⟨z, hz_t, hx_ball⟩
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hei_norm : ‖ei‖ = 1 := by
    rw [EuclideanSpace.norm_single]
    norm_num
  have hle_ifd : ‖eucPartial2 i u x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
    rw [eucPartial2_eq_iteratedFDeriv_two (hu_at x hxΩ) i]
    have h1 := (iteratedFDeriv ℝ 2 u x).le_opNorm ![ei, ei]
    have hprod : (∏ k : Fin 2, ‖(![ei, ei] : Fin 2 → Euc d) k‖) = 1 := by
      simp [Fin.prod_univ_two, hei_norm]
    simpa [hprod] using h1
  have hle_C : ‖iteratedFDeriv ℝ 2 u x‖ ≤ C z := hC_bound z x ⟨hxΩ, hx_ball⟩
  have hle_sum : C z ≤ ∑ z' ∈ t, C z' :=
    Finset.single_le_sum (fun z' _ => hC_nn z') hz_t
  exact le_trans hle_ifd (le_trans hle_C hle_sum)

private lemma integrableOn_of_continuousOn_bounded {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {F : Euc d → ℝ}
    (hcont : ContinuousOn F Ω) {M : ℝ} (hbound : ∀ x ∈ Ω, ‖F x‖ ≤ M) :
    IntegrableOn F Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  refine (integrable_const M).mono' (hcont.aestronglyMeasurable hopen.measurableSet) ?_
  rw [ae_restrict_iff' hopen.measurableSet]
  exact Eventually.of_forall hbound

private noncomputable def eucSplitEquiv' {n : ℕ} (i : Fin (n + 1)) :
    Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin (n + 1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

private lemma measurePreserving_eucSplitEquiv' {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (eucSplitEquiv' i) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin (n + 1))) volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (n + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  exact h2.comp h1

private lemma eucSplitEquiv'_symm_eq_coordLine {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    (eucSplitEquiv' i).symm (t, y) =
      coordLine i (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) t := by
  ext j
  change (i.insertNth (α := fun _ => ℝ) t y) j =
    Function.update (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) i t j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp
  · intro k
    simp [Function.update_of_ne (i.succAbove_ne k)]

private lemma setIntegral_eq_prod_indicator_split' {n : ℕ} (i : Fin (n + 1))
    {Ω : Set (Euc (n + 1))} (hopen : IsOpen Ω) (F : Euc (n + 1) → ℝ) :
    ∫ x in Ω, F x =
      ∫ p : ℝ × (Fin n → ℝ),
        ((eucSplitEquiv' i).symm ⁻¹' Ω).indicator (fun q => F ((eucSplitEquiv' i).symm q)) p
        ∂(volume.prod volume) := by
  let e := eucSplitEquiv' i
  have hmp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_eucSplitEquiv' i
  have hpre_meas : MeasurableSet (e.symm ⁻¹' Ω) := e.symm.measurable hopen.measurableSet
  have himg_eq : e '' Ω = e.symm ⁻¹' Ω := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [e.symm_apply_apply] using hx
    · intro hp
      exact ⟨e.symm p, hp, e.apply_symm_apply p⟩
  have hpull :
      ∫ p in e.symm ⁻¹' Ω, F (e.symm p) ∂(volume.prod volume) = ∫ x in Ω, F x := by
    rw [← himg_eq]
    have h := hmp.setIntegral_image_emb e.measurableEmbedding (fun p => F (e.symm p)) Ω
    simpa [e.symm_apply_apply] using h
  rw [← hpull, integral_indicator hpre_meas]

private lemma integrable_prod_indicator_of_integrableOn {n : ℕ} (i : Fin (n + 1))
    {Ω : Set (Euc (n + 1))} (hopen : IsOpen Ω)
    {F : Euc (n + 1) → ℝ} (hF : IntegrableOn F Ω volume) :
    Integrable
      (((eucSplitEquiv' i).symm ⁻¹' Ω).indicator (fun q => F ((eucSplitEquiv' i).symm q)))
      (volume.prod volume) := by
  let e := eucSplitEquiv' i
  have hmp_inv : MeasurePreserving e.symm (volume.prod volume) volume :=
    (measurePreserving_eucSplitEquiv' i).symm e
  have hpre_meas : MeasurableSet (e.symm ⁻¹' Ω) := e.symm.measurable hopen.measurableSet
  rw [integrable_indicator_iff hpre_meas]
  exact (hmp_inv.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF

private lemma contDiff_coordLine {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) :
    ContDiff ℝ 2 (coordLine i x') := by
  have hfun : coordLine i x' =
      fun t : ℝ => coordLine i x' 0 + t • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    exact coordLine_eq_add_smul i x' t
  rw [hfun]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma integrableOn_coord_green_integrand {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u w : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (hw : ContDiff ℝ 2 w) (i : Fin d) :
    IntegrableOn (fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) Ω volume := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  rcases continuousOn_and_bounded_eucPartial2_of_contDiffOn_closure hopen hbdd hu i with
    ⟨hp2_cont, M2, _, hM2⟩
  have hu_bdd : Bornology.IsBounded ((fun x => u x - 1) '' closure Ω) :=
    (hcomp.image_of_continuousOn (hu.continuousOn.sub continuousOn_const)).isBounded
  rcases hu_bdd.subset_closedBall (0 : ℝ) with ⟨Mu, hMu⟩
  have hw_bdd : Bornology.IsBounded (w '' closure Ω) :=
    (hcomp.image hw.continuous).isBounded
  rcases hw_bdd.subset_closedBall (0 : ℝ) with ⟨Mw, hMw⟩
  have hw2_bdd : Bornology.IsBounded (eucPartial2 i w '' closure Ω) :=
    (hcomp.image (continuous_eucPartial2' hw i)).isBounded
  rcases hw2_bdd.subset_closedBall (0 : ℝ) with ⟨Mw2, hMw2⟩
  set C : ℝ := max Mu 0 * max Mw2 0 + max Mw 0 * M2
  have hcont : ContinuousOn (fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) Ω :=
    (((hu.continuousOn.mono subset_closure).sub continuousOn_const).mul
      (continuous_eucPartial2' hw i).continuousOn).sub
      (hw.continuous.continuousOn.mul hp2_cont)
  refine integrableOn_of_continuousOn_bounded hopen hbdd hcont (M := C) fun x hx => ?_
  have h1 : ‖u x - 1‖ ≤ max Mu 0 := by
    have hm := hMu ⟨x, subset_closure hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact le_trans hm (le_max_left Mu 0)
  have h2 : ‖eucPartial2 i w x‖ ≤ max Mw2 0 := by
    have hm := hMw2 ⟨x, subset_closure hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact le_trans hm (le_max_left Mw2 0)
  have h3 : ‖w x‖ ≤ max Mw 0 := by
    have hm := hMw ⟨x, subset_closure hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact le_trans hm (le_max_left Mw 0)
  have h4 : ‖eucPartial2 i u x‖ ≤ M2 := hM2 x hx
  calc
    ‖(u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x‖
        ≤ ‖(u x - 1) * eucPartial2 i w x‖ + ‖w x * eucPartial2 i u x‖ := norm_sub_le _ _
    _ = ‖u x - 1‖ * ‖eucPartial2 i w x‖ + ‖w x‖ * ‖eucPartial2 i u x‖ := by
          rw [norm_mul, norm_mul]
    _ ≤ max Mu 0 * max Mw2 0 + max Mw 0 * M2 :=
          add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right Mu 0))
            (mul_le_mul h3 h4 (norm_nonneg _) (le_max_right Mw 0))

/--
**Coordinate-Wise Finite-Slice Green's Second Identity (`finiteSlice_coord_green_second_zero`)**:
For any open bounded set `Ω ⊆ Euc d` satisfying `HasFiniteIntervalSlices Ω`, any
`u ∈ C²(closure Ω)` with `u = 1` and `HasFDerivWithinAt u 0 (closure Ω) x` on `frontier Ω`,
any globally `C²` test function `w : Euc d → ℝ`, and every coordinate `i : Fin d`:
`∫ x in Ω, ((u x - 1) * ∂_i² w x - w x * ∂_i² u x) = 0`.
-/
theorem finiteSlice_coord_green_second_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hslices : HasFiniteIntervalSlices Ω)
    (u w : Euc d → ℝ)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_val : ∀ x ∈ frontier Ω, u x = 1)
    (hu_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (hw : ContDiff ℝ 2 w)
    (i : Fin d) :
    ∫ x in Ω, ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let F : Euc (n + 1) → ℝ := fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x
    have hF_int : IntegrableOn F Ω volume :=
      integrableOn_coord_green_integrand hopen hbdd hu hw i
    rw [setIntegral_eq_prod_indicator_split' i hopen F]
    rw [MeasureTheory.integral_prod_symm _ (integrable_prod_indicator_of_integrableOn i hopen hF_int)]
    have hslice : ∀ y : Fin n → ℝ,
        ∫ t : ℝ,
          ((eucSplitEquiv' i).symm ⁻¹' Ω).indicator
            (fun q => F ((eucSplitEquiv' i).symm q)) (t, y) = 0 := by
      intro y
      set x' : Fin (n + 1) → ℝ := i.insertNth (α := fun _ => ℝ) (0 : ℝ) y with hx'_def
      set sl : Set ℝ := sliceSet Ω i x' with hsl_def
      let G : ℝ → ℝ := fun t => F (coordLine i x' t)
      have hind_eq :
          (fun t : ℝ =>
            ((eucSplitEquiv' i).symm ⁻¹' Ω).indicator
              (fun q => F ((eucSplitEquiv' i).symm q)) (t, y)) =
          sl.indicator G := by
        ext t
        have hmem_iff : (t, y) ∈ (eucSplitEquiv' i).symm ⁻¹' Ω ↔ t ∈ sl := by
          simp only [Set.mem_preimage, hsl_def, sliceSet, Set.mem_setOf_eq,
            eucSplitEquiv'_symm_eq_coordLine, ← hx'_def]
        by_cases ht : t ∈ sl
        · have ht' : (t, y) ∈ (eucSplitEquiv' i).symm ⁻¹' Ω := hmem_iff.mpr ht
          simp only [Set.indicator, ht, ht', ↓reduceIte, G, eucSplitEquiv'_symm_eq_coordLine,
            ← hx'_def]
        · have ht' : (t, y) ∉ (eucSplitEquiv' i).symm ⁻¹' Ω := mt hmem_iff.mp ht
          simp only [Set.indicator, ht, ht', ↓reduceIte]
      rw [hind_eq, integral_indicator (sliceSet_isOpen hopen i x').measurableSet]
      rcases hslices i x' with ⟨s, hlt_s, hdisj_s, hEq_s, hfr_s, hcl_s⟩
      rw [hEq_s]
      have hinterval : ∀ p ∈ s,
          IntegrableOn G (Set.Ioo p.1 p.2) volume ∧ ∫ t in Set.Ioo p.1 p.2, G t = 0 := by
        intro p hp
        set a : ℝ := p.1
        set b : ℝ := p.2
        have hab : a < b := hlt_s p hp
        have hmaps : Set.MapsTo (coordLine i x') (Set.Icc a b) (closure Ω) := fun t ht =>
          coordLine_mem_closure_of_mem_closure_sliceSet i x' (hcl_s p hp ht)
        have hIcc_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
        let us : ℝ → ℝ := fun t => u (coordLine i x' t) - 1
        let us' : ℝ → ℝ := derivWithin us (Set.Icc a b)
        let us'' : ℝ → ℝ := derivWithin us' (Set.Icc a b)
        let ws : ℝ → ℝ := fun t => w (coordLine i x' t)
        let ws' : ℝ → ℝ := fun t => eucPartial1 i w (coordLine i x' t)
        let ws'' : ℝ → ℝ := fun t => eucPartial2 i w (coordLine i x' t)
        have hus_c2 : ContDiffOn ℝ 2 us (Set.Icc a b) :=
          (hu.comp (contDiff_coordLine i x').contDiffOn hmaps).sub contDiffOn_const
        have hus'_c1 : ContDiffOn ℝ 1 us' (Set.Icc a b) :=
          hus_c2.derivWithin hIcc_uniq (m := 1) (by norm_num)
        have hus''_cont : ContinuousOn us'' (Set.Icc a b) :=
          hus'_c1.continuousOn_derivWithin hIcc_uniq (by norm_num)
        have hline_cont : Continuous (coordLine i x') := continuous_coordLine i x'
        have hws_cont : ContinuousOn ws (Set.Icc a b) :=
          (hw.continuous.comp hline_cont).continuousOn
        have hws'_cont : ContinuousOn ws' (Set.Icc a b) :=
          ((contDiff_eucPartial1' hw i).continuous.comp hline_cont).continuousOn
        have hws''_cont : ContinuousOn ws'' (Set.Icc a b) :=
          ((continuous_eucPartial2' hw i).comp hline_cont).continuousOn
        have hmem_Ω : ∀ t ∈ Set.Ioo a b, coordLine i x' t ∈ Ω := by
          intro t ht
          have htsl : t ∈ sliceSet Ω i x' := by
            rw [hEq_s]
            exact Set.mem_biUnion hp ht
          exact htsl
        have hus_d_open : ∀ t ∈ Set.Ioo a b, HasDerivAt us (eucPartial1 i u (coordLine i x' t)) t := by
          intro t ht
          have hu_at : ContDiffAt ℝ 2 u (coordLine i x' t) :=
            (hu.mono subset_closure).contDiffAt (hopen.mem_nhds (hmem_Ω t ht))
          have h1 := ((hu_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_coordLine i x' t)).sub_const 1
          simpa [us, eucPartial1] using h1
        have hus'_eq_open : ∀ t ∈ Set.Ioo a b, us' t = eucPartial1 i u (coordLine i x' t) := by
          intro t ht
          have hnhds : Set.Icc a b ∈ 𝓝 t :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
          rw [show us' t = derivWithin us (Set.Icc a b) t from rfl,
            derivWithin_of_mem_nhds hnhds, (hus_d_open t ht).deriv]
        have hus'_d_open : ∀ t ∈ Set.Ioo a b, HasDerivAt us' (eucPartial2 i u (coordLine i x' t)) t := by
          intro t ht
          have hu_at : ContDiffAt ℝ 2 u (coordLine i x' t) :=
            (hu.mono subset_closure).contDiffAt (hopen.mem_nhds (hmem_Ω t ht))
          have hp1_at : ContDiffAt ℝ 1 (eucPartial1 i u) (coordLine i x' t) :=
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp
              (coordLine i x' t) (hu_at.fderiv_right (m := 1) (by norm_num))
          have hcomp : HasDerivAt (fun s => eucPartial1 i u (coordLine i x' s))
              (eucPartial2 i u (coordLine i x' t)) t := by
            have h1 := (hp1_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_coordLine i x' t)
            simpa [eucPartial2] using h1
          have hev : us' =ᶠ[𝓝 t] fun s => eucPartial1 i u (coordLine i x' s) := by
            filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
            exact hus'_eq_open s hs
          exact hcomp.congr_of_eventuallyEq hev
        have hus''_eq_open : ∀ t ∈ Set.Ioo a b, us'' t = eucPartial2 i u (coordLine i x' t) := by
          intro t ht
          have hnhds : Set.Icc a b ∈ 𝓝 t :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
          rw [show us'' t = derivWithin us' (Set.Icc a b) t from rfl,
            derivWithin_of_mem_nhds hnhds, (hus'_d_open t ht).deriv]
        have hG_eq : ∀ t ∈ Set.Ioo a b, G t = us t * ws'' t - ws t * us'' t := by
          intro t ht
          dsimp only [G, F, us, ws, ws'']
          rw [hus''_eq_open t ht]
        have hcont_integrand : ContinuousOn (fun t => us t * ws'' t - ws t * us'' t) (Set.Icc a b) :=
          (hus_c2.continuousOn.mul hws''_cont).sub (hws_cont.mul hus''_cont)
        have hint_ioo : IntegrableOn G (Set.Ioo a b) volume := by
          have h1 : IntegrableOn (fun t => us t * ws'' t - ws t * us'' t) (Set.Icc a b) volume :=
            hcont_integrand.integrableOn_Icc
          exact (h1.mono_set Set.Ioo_subset_Icc_self).congr_fun
            (fun t ht => (hG_eq t ht).symm) measurableSet_Ioo
        refine ⟨hint_ioo, ?_⟩
        rw [setIntegral_congr_fun measurableSet_Ioo hG_eq, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hab.le]
        have hus_d : ∀ t ∈ Set.Ioo a b, HasDerivAt us (us' t) t := fun t ht => by
          rw [hus'_eq_open t ht]
          exact hus_d_open t ht
        have hus'_d : ∀ t ∈ Set.Ioo a b, HasDerivAt us' (us'' t) t := fun t ht => by
          rw [hus''_eq_open t ht]
          exact hus'_d_open t ht
        have hws_d : ∀ t ∈ Set.Ioo a b, HasDerivAt ws (ws' t) t := fun t _ =>
          (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_coordLine i x' t)
        have hws'_d : ∀ t ∈ Set.Ioo a b, HasDerivAt ws' (ws'' t) t := fun t _ =>
          ((contDiff_eucPartial1' hw i).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_coordLine i x' t)
        have hint_1d : IntervalIntegrable (fun t => us t * ws'' t - ws t * us'' t) volume a b := by
          refine ContinuousOn.intervalIntegrable ?_
          rwa [Set.uIcc_of_le hab.le]
        have hgreen1d := green_second_1d_Ioo hab.le hus_c2.continuousOn hus'_c1.continuousOn
          hws_cont hws'_cont hus_d hus'_d hws_d hws'_d hint_1d
        have hpa_fr : coordLine i x' a ∈ frontier Ω :=
          coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i x' (hfr_s p hp).1
        have hpb_fr : coordLine i x' b ∈ frontier Ω :=
          coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i x' (hfr_s p hp).2
        have hus_a : us a = 0 := by simp [us, hu_val _ hpa_fr]
        have hus_b : us b = 0 := by simp [us, hu_val _ hpb_fr]
        have hus'_a : us' a = 0 := by
          have hd_comp : HasDerivWithinAt (fun t => u (coordLine i x' t)) 0 (Set.Icc a b) a := by
            have h1 := (hu_grad _ hpa_fr).comp_hasDerivWithinAt a
              (hasDerivAt_coordLine i x' a).hasDerivWithinAt hmaps
            simpa using h1
          have hd_us : HasDerivWithinAt us 0 (Set.Icc a b) a := hd_comp.sub_const 1
          exact hd_us.derivWithin (hIcc_uniq a (Set.left_mem_Icc.mpr hab.le))
        have hus'_b : us' b = 0 := by
          have hd_comp : HasDerivWithinAt (fun t => u (coordLine i x' t)) 0 (Set.Icc a b) b := by
            have h1 := (hu_grad _ hpb_fr).comp_hasDerivWithinAt b
              (hasDerivAt_coordLine i x' b).hasDerivWithinAt hmaps
            simpa using h1
          have hd_us : HasDerivWithinAt us 0 (Set.Icc a b) b := hd_comp.sub_const 1
          exact hd_us.derivWithin (hIcc_uniq b (Set.right_mem_Icc.mpr hab.le))
        rw [hgreen1d, hus_a, hus_b, hus'_a, hus'_b]
        ring
      rw [MeasureTheory.integral_finset_biUnion s (fun _ _ => measurableSet_Ioo) hdisj_s
        (fun p hp => (hinterval p hp).1)]
      exact Finset.sum_eq_zero fun p hp => (hinterval p hp).2
    simp [hslice]

/--
**All-Dimensional Non-Convex Finite-Slice Green's Second Identity
(`finiteSlice_satisfiesGreenSecondId`)**:
Every open bounded set `Ω ⊆ Euc d` satisfying `HasFiniteIntervalSlices Ω` satisfies
`SatisfiesGreenSecondId Ω` in every dimension `d : ℕ`, with no convexity or boundary
unique-differentiability assumptions.
-/
theorem finiteSlice_satisfiesGreenSecondId {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hslices : HasFiniteIntervalSlices Ω) :
    SatisfiesGreenSecondId Ω := by
  intro u w hu hu_val hu_grad hw
  have hcoord_int : ∀ i : Fin d,
      IntegrableOn (fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) Ω volume :=
    fun i => integrableOn_coord_green_integrand hopen hbdd hu hw i
  have hsum_zero :
      ∫ x in Ω, (∑ i : Fin d,
        ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x)) = 0 := by
    rw [integral_finset_sum Finset.univ fun i _ => hcoord_int i]
    exact Finset.sum_eq_zero fun i _ =>
      finiteSlice_coord_green_second_zero hopen hbdd hslices u w hu hu_val hu_grad hw i
  have hcongr :
      ∫ x in Ω, (∑ i : Fin d,
        ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x)) =
      ∫ x in Ω, ((u x * laplacian w x - w x * laplacian u x) - laplacian w x) := by
    refine setIntegral_congr_fun hopen.measurableSet fun x _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (u x - 1) * laplacian w x - w x * laplacian u x = _
    ring
  rw [hcongr] at hsum_zero
  have hint_rhs : IntegrableOn (fun x => laplacian w x) Ω volume := by
    have hcomp : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    exact ((continuous_laplacian_euc' hw).continuousOn.integrableOn_compact hcomp).mono_set
      subset_closure
  have hint_diff : IntegrableOn
      (fun x => (u x * laplacian w x - w x * laplacian u x) - laplacian w x) Ω volume := by
    have hsum_int : IntegrableOn
        (fun x => ∑ i : Fin d, ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x))
        Ω volume :=
      integrable_finset_sum Finset.univ fun i _ => hcoord_int i
    refine hsum_int.congr_fun (fun x _ => ?_) hopen.measurableSet
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (u x - 1) * laplacian w x - w x * laplacian u x = _
    ring
  have hint_lhs : IntegrableOn (fun x => u x * laplacian w x - w x * laplacian u x) Ω volume := by
    have hEq : (fun x => u x * laplacian w x - w x * laplacian u x) =
        (fun x => (u x * laplacian w x - w x * laplacian u x) - laplacian w x) +
          (fun x => laplacian w x) := by
      ext x; simp
    rw [hEq]
    exact hint_diff.add hint_rhs
  rw [integral_sub hint_lhs hint_rhs] at hsum_zero
  linarith

/-- Immediate corollary: every Euclidean annulus satisfies `SatisfiesGreenSecondId` in every `d`. -/
theorem annulus_satisfiesGreenSecondId {d : ℕ} (R₁ R₂ : ℝ) :
    SatisfiesGreenSecondId (Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁) :=
  finiteSlice_satisfiesGreenSecondId
    (Metric.isOpen_ball.sdiff Metric.isClosed_ball)
    (Metric.isBounded_ball.subset Set.diff_subset)
    (annulus_hasFiniteIntervalSlices R₁ R₂)

/--
**Target 5 Forward Direction on Arbitrary Non-Convex Finite-Slice Domains (`target5_forward_finiteSlice`)**:
For every dimension `d ≥ 1` and every open bounded set `Ω ⊆ Euc d` satisfying
`HasFiniteIntervalSlices Ω`, existence of a Schiffer overdetermined Neumann solution `(u, μ)`
unconditionally implies `¬ HasPompeiuProperty Ω`.
-/
theorem target5_forward_finiteSlice {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hslices : HasFiniteIntervalSlices Ω) :
    (∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ) →
      ¬ HasPompeiuProperty Ω := by
  rintro ⟨u, μ, hsch⟩
  exact schiffer_implies_not_pompeiu_of_green hd hsch
    (finiteSlice_satisfiesGreenSecondId hopen hbdd hslices)

end NonConvexFiniteSliceGreen

/-! ## Section 3: Exact Schiffer ↔ Inhomogeneous Helmholtz Zero-Trace Equivalence -/

section SchifferHelmholtzEquiv

/--
Compactly supported inhomogeneous Helmholtz zero-trace problem on `Ω`:
`0 < μ`, `v ∈ C²(closure Ω)`, `Δv + μ v = -1` in `Ω`, and `v = 0` with vanishing intrinsic
closure Fréchet derivative `HasFDerivWithinAt v 0 (closure Ω) x` on `frontier Ω`.
-/
def IsInhomogeneousHelmholtzZeroTrace {d : ℕ} (Ω : Set (Euc d)) (v : Euc d → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧
  ContDiffOn ℝ 2 v (closure Ω) ∧
  (∀ x ∈ Ω, laplacian v x + μ * v x = -1) ∧
  (∀ x ∈ frontier Ω, v x = 0) ∧
  (∀ x ∈ frontier Ω, HasFDerivWithinAt v (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)

private lemma fderiv_const_add_uncond {d : ℕ} (c : ℝ) (f : Euc d → ℝ) (x : Euc d) :
    fderiv ℝ (fun y => c + f y) x = fderiv ℝ f x := by
  by_cases h : DifferentiableAt ℝ f x
  · exact (h.hasFDerivAt.const_add c).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun y => c + f y) x := by
      intro hadd
      have hsub := hadd.sub (differentiableAt_const c)
      have heq : (fun y => c + f y - c) = f := by ext y; ring
      rw [heq] at hsub
      exact h hsub
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hnot]

private lemma fderiv_const_mul_uncond {d : ℕ} {a : ℝ} (ha : a ≠ 0) (f : Euc d → ℝ) (x : Euc d) :
    fderiv ℝ (fun y => a * f y) x = a • fderiv ℝ f x := by
  by_cases h : DifferentiableAt ℝ f x
  · exact (h.hasFDerivAt.const_mul a).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun y => a * f y) x := by
      intro hmul
      have hinv := hmul.const_mul a⁻¹
      have heq : (fun y => a⁻¹ * (a * f y)) = f := by
        ext y
        rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      rw [heq] at hinv
      exact h hinv
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hnot, smul_zero]

/-- Unconditional affine scaling law for the Fréchet Laplacian whenever `a ≠ 0`. -/
theorem laplacian_const_add_const_mul {d : ℕ} (c : ℝ) {a : ℝ} (ha : a ≠ 0)
    (v : Euc d → ℝ) (x : Euc d) :
    laplacian (fun y => c + a * v y) x = a * laplacian v x := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have h1 : (fun y => fderiv ℝ (fun z => c + a * v z) y ei) =
      fun y => a * fderiv ℝ v y ei := by
    ext y
    rw [fderiv_const_add_uncond, fderiv_const_mul_uncond ha]
    simp
  rw [h1, fderiv_const_mul_uncond ha]
  simp

/-- Forward bijection: `IsSchifferOverdetermined Ω u μ` yields
    `IsInhomogeneousHelmholtzZeroTrace Ω (fun x => (u x - 1) / μ) μ`. -/
theorem isInhomogeneousHelmholtzZeroTrace_of_schiffer {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {μ : ℝ} (hsch : IsSchifferOverdetermined Ω u μ) :
    IsInhomogeneousHelmholtzZeroTrace Ω (fun x => (u x - 1) / μ) μ := by
  rcases hsch with ⟨hμ, hu_c2, hu_pde, hu_val, hu_grad⟩
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ
  have hv_eq : (fun x => (u x - 1) / μ) = fun x => (-μ⁻¹) + μ⁻¹ * u x := by
    ext x
    rw [div_eq_inv_mul]
    ring
  refine ⟨hμ, (hu_c2.sub contDiffOn_const).div_const μ, ?_, ?_, ?_⟩
  · intro x hx
    rw [hv_eq, laplacian_const_add_const_mul (-μ⁻¹) (inv_ne_zero hμ_ne) u x]
    have hpde := hu_pde x hx
    have hcalc : μ⁻¹ * laplacian u x + μ * (-μ⁻¹ + μ⁻¹ * u x) =
        μ⁻¹ * (laplacian u x + μ * u x) - 1 := by
      field_simp [hμ_ne]
      ring
    rw [hcalc, hpde, mul_zero, zero_sub]
  · intro x hx
    dsimp only
    rw [hu_val x hx, sub_self, zero_div]
  · intro x hx
    have h1 := ((hu_grad x hx).sub_const 1).const_mul μ⁻¹
    have hfun : (fun y => μ⁻¹ * (u y - 1)) = fun y => (u y - 1) / μ := by
      ext y; rw [div_eq_inv_mul]
    rw [hfun, smul_zero] at h1
    exact h1

/-- Reverse bijection: `IsInhomogeneousHelmholtzZeroTrace Ω v μ` yields
    `IsSchifferOverdetermined Ω (fun x => 1 + μ * v x) μ`. -/
theorem isSchifferOverdetermined_of_inhomogeneousHelmholtz {d : ℕ} {Ω : Set (Euc d)}
    {v : Euc d → ℝ} {μ : ℝ} (hvh : IsInhomogeneousHelmholtzZeroTrace Ω v μ) :
    IsSchifferOverdetermined Ω (fun x => 1 + μ * v x) μ := by
  rcases hvh with ⟨hμ, hv_c2, hv_pde, hv_val, hv_grad⟩
  refine ⟨hμ, contDiffOn_const.add (contDiffOn_const.mul hv_c2), ?_, ?_, ?_⟩
  · intro x hx
    rw [laplacian_const_add_const_mul 1 (ne_of_gt hμ) v x]
    have hpde := hv_pde x hx
    have hcalc : μ * laplacian v x + μ * (1 + μ * v x) =
        μ * (laplacian v x + μ * v x + 1) := by ring
    rw [hcalc, hpde]
    ring
  · intro x hx
    dsimp only
    rw [hv_val x hx, mul_zero, add_zero]
  · intro x hx
    have h1 := ((hv_grad x hx).const_mul μ).const_add 1
    simpa using h1

/--
**Exact Schiffer ↔ Inhomogeneous Helmholtz Equivalence (`schiffer_iff_inhomogeneous_helmholtz`)**:
For every dimension `d : ℕ`, every set `Ω : Set (Euc d)`, and every `μ : ℝ`, existence of a
Schiffer overdetermined solution `(Ω, u, μ)` is unconditionally equivalent to existence of a
zero-trace inhomogeneous Helmholtz solution `(Ω, v, μ)` via `u = 1 + μ * v ↔ v = (u - 1) / μ`.
-/
theorem schiffer_iff_inhomogeneous_helmholtz {d : ℕ} (Ω : Set (Euc d)) (μ : ℝ) :
    (∃ u : Euc d → ℝ, IsSchifferOverdetermined Ω u μ) ↔
      (∃ v : Euc d → ℝ, IsInhomogeneousHelmholtzZeroTrace Ω v μ) :=
  ⟨fun ⟨u, hu⟩ => ⟨fun x => (u x - 1) / μ, isInhomogeneousHelmholtzZeroTrace_of_schiffer hu⟩,
   fun ⟨v, hv⟩ => ⟨fun x => 1 + μ * v x, isSchifferOverdetermined_of_inhomogeneousHelmholtz hv⟩⟩

end SchifferHelmholtzEquiv

/-! ## Section 4: Schiffer ⇒ Fourier-Sphere Vanishing & Reverse Paley–Wiener–Helmholtz Bridge -/

section FourierSphereAndReverseQuotient

/--
**Schiffer ⇒ Fourier-Sphere Vanishing (`schiffer_implies_fourierChar_sphere_zero`)**:
For every dimension `d : ℕ` and every bounded set `Ω ⊆ Euc d` satisfying
`SatisfiesGreenSecondId Ω`, if `(Ω, u, μ)` solves the Schiffer overdetermined Neumann problem
(`IsSchifferOverdetermined Ω u μ`), then the characteristic Fourier transform `fourierChar Ω ξ`
vanishes at every frequency `ξ : Euc d` on the sphere `‖ξ‖ ^ 2 = μ`.
-/
theorem schiffer_implies_fourierChar_sphere_zero {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (hgreen : SatisfiesGreenSecondId Ω)
    {u : Euc d → ℝ} {μ : ℝ} (hsch : IsSchifferOverdetermined Ω u μ) :
    ∀ ξ : Euc d, ‖ξ‖ ^ 2 = μ → fourierChar Ω ξ = 0 := by
  intro ξ hξ_sq
  have hμ_pos : 0 < μ := hsch.1
  have hnorm_eq : ‖ξ‖ = Real.sqrt μ := by
    rw [← hξ_sq, Real.sqrt_sq (norm_nonneg ξ)]
  have hnorm_pos : 0 < ‖ξ‖ := hnorm_eq.symm ▸ Real.sqrt_pos.mpr hμ_pos
  let ξhat : Euc d := ‖ξ‖⁻¹ • ξ
  have hξhat_norm : ‖ξhat‖ = 1 := by
    simp only [ξhat, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hwave_int_zero : ∀ φ : ℝ, ∫ x in Ω, planeWave μ ξhat φ x = 0 := by
    intro φ
    let w : Euc d → ℝ := planeWave μ ξhat φ
    have hw_c2 : ContDiff ℝ 2 w := contDiff_planeWave μ ξhat φ
    have hw_helm : ∀ x : Euc d, laplacian w x = (-μ) * w x := by
      intro x
      have h := cos_wave_helmholtz hμ_pos.le hξhat_norm φ x
      linarith
    have hzero_int : ∀ x ∈ Ω, u x * laplacian w x - w x * laplacian u x = 0 := by
      intro x hx
      have hu_helm : laplacian u x = (-μ) * u x := by
        have h := hsch.2.2.1 x hx
        linarith
      rw [hw_helm x, hu_helm]
      ring
    have hg := hgreen u w hsch.2.1 hsch.2.2.2.1 hsch.2.2.2.2 hw_c2
    have hlhs : ∫ x in Ω, (u x * laplacian w x - w x * laplacian u x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hzero_int
    have hrhs : ∫ x in Ω, laplacian w x = 0 := hlhs ▸ hg.symm
    have hmul : (-μ) * ∫ x in Ω, w x = 0 := by
      calc
        (-μ) * ∫ x in Ω, w x = ∫ x in Ω, (-μ) * w x := (integral_mul_left (-μ) w).symm
        _ = ∫ x in Ω, laplacian w x := by
            congr 1; ext x; exact (hw_helm x).symm
        _ = 0 := hrhs
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hμ_pos.ne')
  have hinner_eq : ∀ x : Euc d, Real.sqrt μ * ⟪ξhat, x⟫ = ⟪ξ, x⟫ := by
    intro x
    simp only [ξhat, real_inner_smul_left, ← hnorm_eq, ← mul_assoc,
      mul_inv_cancel₀ hnorm_pos.ne', one_mul]
  rw [fourierChar_eq_zero_iff_cos_sin hbdd ξ]
  refine ⟨?_, ?_⟩
  · have h0 := hwave_int_zero 0
    have hfun : planeWave μ ξhat 0 = fun x : Euc d => Real.cos ⟪ξ, x⟫ := by
      ext x
      simp only [planeWave, add_zero, hinner_eq x]
    rwa [hfun] at h0
  · have hpi := hwave_int_zero (-(Real.pi / 2))
    have hfun : planeWave μ ξhat (-(Real.pi / 2)) = fun x : Euc d => Real.sin ⟪ξ, x⟫ := by
      ext x
      simp only [planeWave, hinner_eq x, ← sub_eq_add_neg, Real.cos_sub_pi_div_two]
    rwa [hfun] at hpi

/-- Direct specialization of `schiffer_implies_fourierChar_sphere_zero` to finite-slice domains. -/
theorem schiffer_implies_fourierChar_sphere_zero_of_finiteSlice {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hslices : HasFiniteIntervalSlices Ω)
    {u : Euc d → ℝ} {μ : ℝ} (hsch : IsSchifferOverdetermined Ω u μ) :
    ∀ ξ : Euc d, ‖ξ‖ ^ 2 = μ → fourierChar Ω ξ = 0 :=
  schiffer_implies_fourierChar_sphere_zero hbdd
    (finiteSlice_satisfiesGreenSecondId hopen hbdd hslices) hsch

private lemma abs_coord_le_norm' {d : ℕ} (x : Euc d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    have h1 := Finset.single_le_sum (f := fun j : Fin d => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] at hsqrt

private lemma inner_single_one' {d : ℕ} (ξ : Euc d) (i : Fin d) :
    ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ = ξ i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j _ hji; simp [EuclideanSpace.single_apply, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma hasCompactSupport_eucPartial1 {d : ℕ} {v : Euc d → ℝ}
    (hcs : HasCompactSupport v) (i : Fin d) :
    HasCompactSupport (eucPartial1 i v) := by
  refine hcs.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  by_contra hnot
  have hev : v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  have hfd : fderiv ℝ v x = 0 := by
    rw [hev.fderiv_eq]
    simp [fderiv_const]
  have hv0 : eucPartial1 i v x = 0 := by simp [eucPartial1, hfd]
  exact hx hv0

private lemma hasCompactSupport_eucPartial2 {d : ℕ} {v : Euc d → ℝ}
    (hcs : HasCompactSupport v) (i : Fin d) :
    HasCompactSupport (eucPartial2 i v) := by
  have hcs1 : HasCompactSupport (eucPartial1 i v) := hasCompactSupport_eucPartial1 hcs i
  refine hcs1.of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ (isClosed_tsupport (eucPartial1 i v))
  intro x hx
  by_contra hnot
  have hev : eucPartial1 i v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport (eucPartial1 i v)).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  have hfd : fderiv ℝ (eucPartial1 i v) x = 0 := by
    rw [hev.fderiv_eq]
    simp [fderiv_const]
  have hv0 : eucPartial2 i v x = 0 := by simp [eucPartial2, hfd]
  exact hx hv0

private lemma hasCompactSupport_laplacian {d : ℕ} {v : Euc d → ℝ}
    (hcs : HasCompactSupport v) :
    HasCompactSupport (laplacian v) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs ?_
  intro x hx
  by_contra hnot
  have hev : v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  have hlap0 : laplacian v x = 0 := by
    unfold laplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev1 : (fun y => fderiv ℝ v y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]
      simp [fderiv_const]
    rw [hev1.fderiv_eq]
    simp [fderiv_const]
  exact hx hlap0

private lemma integral_1d_ibp_trig {a c L : ℝ} (hL : 0 < L)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t)
    (hg''_cont : Continuous g'')
    (hvan : ∀ t : ℝ, L ≤ |t| → g t = 0 ∧ g' t = 0 ∧ g'' t = 0) :
    (∫ t : ℝ, Real.cos (a * t + c) * g'' t = -(a ^ 2) * ∫ t : ℝ, Real.cos (a * t + c) * g t) ∧
    (∫ t : ℝ, Real.sin (a * t + c) * g'' t = -(a ^ 2) * ∫ t : ℝ, Real.sin (a * t + c) * g t) := by
  have hcompl_zero : ∀ w : ℝ → ℝ, ∀ h : ℝ → ℝ,
      (∀ t : ℝ, L ≤ |t| → h t = 0) →
      ∫ t : ℝ, w t * h t = ∫ t in (-L)..L, w t * h t := by
    intro w h hh
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have habs : L ≤ |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hh t habs, mul_zero]
  have hvan_negL : g (-L) = 0 ∧ g' (-L) = 0 := by
    have h := hvan (-L) (by rw [abs_neg, abs_of_pos hL])
    exact ⟨h.1, h.2.1⟩
  have hvan_L : g L = 0 ∧ g' L = 0 := by
    have h := hvan L (by rw [abs_of_pos hL])
    exact ⟨h.1, h.2.1⟩
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hstep : ∀ (w w' : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt w (w' t) t) →
      (∀ t : ℝ, HasDerivAt w' (-(a ^ 2) * w t) t) →
      Continuous w →
      ∫ t : ℝ, w t * g'' t = -(a ^ 2) * ∫ t : ℝ, w t * g t := by
    intro w w' hw hw' hw_cont
    rw [hcompl_zero w g'' (fun t ht => (hvan t ht).2.2),
      hcompl_zero w g (fun t ht => (hvan t ht).1)]
    have hint1 : IntervalIntegrable (fun t => g t * (-(a ^ 2) * w t)) volume (-L) L :=
      (hg_cont.mul (continuous_const.mul hw_cont)).intervalIntegrable (-L) L
    have hint2 : IntervalIntegrable (fun t => w t * g'' t) volume (-L) L :=
      (hw_cont.mul hg''_cont).intervalIntegrable (-L) L
    have hgreen := green_second_1d (a := -L) (b := L)
      (u := g) (u' := g') (u'' := g'')
      (v := w) (v' := w') (v'' := fun t => -(a ^ 2) * w t)
      (fun t _ => hg t) (fun t _ => hg' t) (fun t _ => hw t) (fun t _ => hw' t)
      (hint1.sub hint2)
    rw [hvan_L.1, hvan_L.2, hvan_negL.1, hvan_negL.2] at hgreen
    simp only [zero_mul, mul_zero, sub_self] at hgreen
    rw [intervalIntegral.integral_sub hint1 hint2] at hgreen
    have hmul : ∫ t in (-L)..L, g t * (-(a ^ 2) * w t) =
        -(a ^ 2) * ∫ t in (-L)..L, w t * g t := by
      have hrew : (fun t => g t * (-(a ^ 2) * w t)) = fun t => -(a ^ 2) * (w t * g t) := by
        ext t; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    linarith
  refine ⟨?_, ?_⟩
  · refine hstep (fun t => Real.cos (a * t + c)) (fun t => -a * Real.sin (a * t + c))
      (fun t => ?_) (fun t => ?_)
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))
    · have hlin : HasDerivAt (fun s => a * s + c) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).add_const c
      have h1 := (Real.hasDerivAt_cos (a * t + c)).comp t hlin
      convert h1 using 1; ring
    · have hlin : HasDerivAt (fun s => a * s + c) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).add_const c
      have h1 := ((Real.hasDerivAt_sin (a * t + c)).comp t hlin).const_mul (-a)
      convert h1 using 1; ring
  · refine hstep (fun t => Real.sin (a * t + c)) (fun t => a * Real.cos (a * t + c))
      (fun t => ?_) (fun t => ?_)
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const))
    · have hlin : HasDerivAt (fun s => a * s + c) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).add_const c
      have h1 := (Real.hasDerivAt_sin (a * t + c)).comp t hlin
      convert h1 using 1; ring
    · have hlin : HasDerivAt (fun s => a * s + c) a t := by
        simpa using ((hasDerivAt_id t).const_mul a).add_const c
      have h1 := ((Real.hasDerivAt_cos (a * t + c)).comp t hlin).const_mul a
      convert h1 using 1; ring

private lemma eucFourier_eucPartial2_of_compactSupport {d : ℕ} {v : Euc d → ℝ}
    (hv : ContDiff ℝ 2 v) (hcs : HasCompactSupport v) (i : Fin d) (ξ : Euc d) :
    eucFourier (fun x => (eucPartial2 i v x : ℂ)) ξ =
      -(((ξ i) ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    rcases hcs.isBounded.subset_closedBall (0 : Euc (n + 1)) with ⟨R₀, hR₀⟩
    let L : ℝ := max R₀ 0 + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    have htsupp_sub : tsupport v ⊆ Metric.closedBall (0 : Euc (n + 1)) (max R₀ 0) :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
    have hexp_cont : Continuous (fun x : Euc (n + 1) =>
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))
    have hf2_int : Integrable (fun x : Euc (n + 1) =>
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (eucPartial2 i v x : ℂ)) volume := by
      refine (hexp_cont.mul (Complex.continuous_ofReal.comp
        (continuous_eucPartial2' hv i))).integrable_of_hasCompactSupport ?_
      exact (hasCompactSupport_eucPartial2 hcs i).comp_left Complex.ofReal_zero |>.mul_left
    have hf0_int : Integrable (fun x : Euc (n + 1) =>
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (v x : ℂ)) volume := by
      refine (hexp_cont.mul (Complex.continuous_ofReal.comp hv.continuous)).integrable_of_hasCompactSupport ?_
      exact (hcs.comp_left Complex.ofReal_zero).mul_left
    let e := eucSplitEquiv' i
    have hmp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_eucSplitEquiv' i
    have hmp_inv : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm e
    have hsplit : ∀ (F : Euc (n + 1) → ℂ), Integrable F volume →
        ∫ x : Euc (n + 1), F x =
          ∫ y : Fin n → ℝ, ∫ t : ℝ,
            F (coordLine i (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) t) := by
      intro F hF
      have hpull : ∫ p : ℝ × (Fin n → ℝ), F (e.symm p) ∂(volume.prod volume) =
          ∫ x : Euc (n + 1), F x :=
        hmp_inv.integral_comp e.symm.measurableEmbedding F
      have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => F (e.symm p))
          (volume.prod volume) :=
        (hmp_inv.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
      rw [← hpull, MeasureTheory.integral_prod_symm _ hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change F ((eucSplitEquiv' i).symm (t, y)) = _
      rw [eucSplitEquiv'_symm_eq_coordLine]
    unfold eucFourier
    rw [hsplit _ hf2_int, hsplit _ hf0_int, ← integral_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    set x' : Fin (n + 1) → ℝ := i.insertNth (α := fun _ => ℝ) (0 : ℝ) y
    set c : ℝ := ⟪ξ, coordLine i x' 0⟫
    set a : ℝ := ξ i
    let g : ℝ → ℝ := fun t => v (coordLine i x' t)
    let g' : ℝ → ℝ := fun t => eucPartial1 i v (coordLine i x' t)
    let g'' : ℝ → ℝ := fun t => eucPartial2 i v (coordLine i x' t)
    have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
      (hv.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_coordLine i x' t)
    have hg' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t =>
      ((contDiff_eucPartial1' hv i).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_coordLine i x' t)
    have hg''_cont : Continuous g'' :=
      (continuous_eucPartial2' hv i).comp (continuous_coordLine i x')
    have hvan : ∀ t : ℝ, L ≤ |t| → g t = 0 ∧ g' t = 0 ∧ g'' t = 0 := by
      intro t ht
      have hnorm : max R₀ 0 < ‖coordLine i x' t‖ := by
        have hcoord : |(coordLine i x' t) i| ≤ ‖coordLine i x' t‖ :=
          abs_coord_le_norm' (coordLine i x' t) i
        have hval : (coordLine i x' t) i = t := by
          change Function.update x' i t i = t; simp
        rw [hval] at hcoord
        dsimp only [L] at ht
        linarith
      have hnot_tsupp : coordLine i x' t ∉ tsupport v := by
        intro hmem
        have hcb := htsupp_sub hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hcb
        linarith
      have hev : v =ᶠ[𝓝 (coordLine i x' t)] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot_tsupp] with z hz
        exact image_eq_zero_of_nmem_tsupport hz
      have h0 : g t = 0 := by
        dsimp only [g]
        exact image_eq_zero_of_nmem_tsupport hnot_tsupp
      have h1 : g' t = 0 := by
        dsimp only [g', eucPartial1]
        rw [hev.fderiv_eq]
        simp [fderiv_const]
      have h2 : g'' t = 0 := by
        have hev1 : eucPartial1 i v =ᶠ[𝓝 (coordLine i x' t)] (fun _ => (0 : ℝ)) := by
          filter_upwards [hev.eventuallyEq_nhds] with z hz
          dsimp only [eucPartial1]
          rw [hz.fderiv_eq]
          simp [fderiv_const]
        dsimp only [g'', eucPartial2]
        rw [hev1.fderiv_eq]
        simp [fderiv_const]
      exact ⟨h0, h1, h2⟩
    have hibp := integral_1d_ibp_trig (a := a) (c := c) hL_pos hg hg' hg''_cont hvan
    have hinner_line : ∀ t : ℝ, ⟪ξ, coordLine i x' t⟫ = a * t + c := by
      intro t
      rw [coordLine_eq_add_smul, inner_add_right, real_inner_smul_right, inner_single_one']
      ring
    have hexp_split : ∀ t : ℝ, Complex.exp (-Complex.I * (⟪ξ, coordLine i x' t⟫ : ℂ)) =
        (Real.cos (a * t + c) : ℂ) + (-Complex.I) * (Real.sin (a * t + c) : ℂ) := by
      intro t
      rw [hinner_line t]
      have h1 : -Complex.I * ((a * t + c : ℝ) : ℂ) = ((-(a * t + c) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have hsplit_1d : ∀ h : ℝ → ℝ, Continuous h → (∀ t, L ≤ |t| → h t = 0) →
        ∫ t : ℝ, Complex.exp (-Complex.I * (⟪ξ, coordLine i x' t⟫ : ℂ)) * (h t : ℂ) =
          ((∫ t : ℝ, Real.cos (a * t + c) * h t : ℝ) : ℂ) +
            (-Complex.I) * ((∫ t : ℝ, Real.sin (a * t + c) * h t : ℝ) : ℂ) := by
      intro h hh_cont hh_van
      have hcs_h : HasCompactSupport h := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
        intro t ht
        by_contra hnot
        have habs : L ≤ |t| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact ht (hh_van t habs)
      have hcos_int : Integrable (fun t : ℝ => ((Real.cos (a * t + c) * h t : ℝ) : ℂ)) volume :=
        ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
          hh_cont).integrable_of_hasCompactSupport hcs_h.mul_left |>.ofReal
      have hsin_int : Integrable (fun t : ℝ =>
          (-Complex.I) * ((Real.sin (a * t + c) * h t : ℝ) : ℂ)) volume :=
        (((Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
          hh_cont).integrable_of_hasCompactSupport hcs_h.mul_left |>.ofReal).const_mul (-Complex.I)
      have hfun : (fun t : ℝ =>
            Complex.exp (-Complex.I * (⟪ξ, coordLine i x' t⟫ : ℂ)) * (h t : ℂ)) =
          fun t => ((Real.cos (a * t + c) * h t : ℝ) : ℂ) +
            (-Complex.I) * ((Real.sin (a * t + c) * h t : ℝ) : ℂ) := by
        ext t
        rw [hexp_split t]
        push_cast
        ring
      rw [hfun, integral_add hcos_int hsin_int, integral_mul_left]
      have h1 : ∫ t : ℝ, ((Real.cos (a * t + c) * h t : ℝ) : ℂ) =
          ((∫ t : ℝ, Real.cos (a * t + c) * h t : ℝ) : ℂ) := integral_ofReal
      have h2 : ∫ t : ℝ, ((Real.sin (a * t + c) * h t : ℝ) : ℂ) =
          ((∫ t : ℝ, Real.sin (a * t + c) * h t : ℝ) : ℂ) := integral_ofReal
      rw [h1, h2]
    have hg_cont : Continuous g := hv.continuous.comp (continuous_coordLine i x')
    change ∫ t : ℝ, Complex.exp (-Complex.I * (⟪ξ, coordLine i x' t⟫ : ℂ)) * (g'' t : ℂ) =
      -((a ^ 2 : ℝ) : ℂ) *
        ∫ t : ℝ, Complex.exp (-Complex.I * (⟪ξ, coordLine i x' t⟫ : ℂ)) * (g t : ℂ)
    rw [hsplit_1d g'' hg''_cont (fun t ht => (hvan t ht).2.2),
      hsplit_1d g hg_cont (fun t ht => (hvan t ht).1),
      hibp.1, hibp.2]
    push_cast
    ring

/--
**Euclidean Fourier Transform of the Laplacian (`eucFourier_laplacian_of_compactSupport`)**:
For every dimension `d : ℕ`, every compactly supported `C²` function `v : Euc d → ℝ`, and every
frequency `ξ : Euc d`:
`eucFourier (fun x => (laplacian v x : ℂ)) ξ = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ`.
-/
theorem eucFourier_laplacian_of_compactSupport {d : ℕ} {v : Euc d → ℝ}
    (hv : ContDiff ℝ 2 v) (hcs : HasCompactSupport v) (ξ : Euc d) :
    eucFourier (fun x => (laplacian v x : ℂ)) ξ =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ := by
  have hexp_cont : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))
  have hint_i : ∀ i : Fin d, Integrable (fun x : Euc d =>
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (eucPartial2 i v x : ℂ)) volume := fun i =>
    (hexp_cont.mul (Complex.continuous_ofReal.comp
      (continuous_eucPartial2' hv i))).integrable_of_hasCompactSupport
      ((hasCompactSupport_eucPartial2 hcs i).comp_left Complex.ofReal_zero |>.mul_left)
  have hsum_eq : eucFourier (fun x => (laplacian v x : ℂ)) ξ =
      ∑ i : Fin d, eucFourier (fun x => (eucPartial2 i v x : ℂ)) ξ := by
    unfold eucFourier
    have hfun : (fun x : Euc d =>
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v x : ℂ)) =
        fun x => ∑ i : Fin d,
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (eucPartial2 i v x : ℂ) := by
      ext x
      change Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) *
        ((∑ i : Fin d, eucPartial2 i v x : ℝ) : ℂ) = _
      rw [Complex.ofReal_sum, Finset.mul_sum]
    rw [hfun, integral_finset_sum Finset.univ fun i _ => hint_i i]
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  calc
    ∑ i : Fin d, eucFourier (fun x => (eucPartial2 i v x : ℂ)) ξ
        = ∑ i : Fin d, -(((ξ i) ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ :=
          Finset.sum_congr rfl fun i _ => eucFourier_eucPartial2_of_compactSupport hv hcs i ξ
    _ = (∑ i : Fin d, -(((ξ i) ^ 2 : ℝ) : ℂ)) * eucFourier (fun x => (v x : ℂ)) ξ :=
          (Finset.sum_mul _ _ _).symm
    _ = -((∑ i : Fin d, (ξ i) ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ := by
          rw [Finset.sum_neg_distrib, Complex.ofReal_sum]
    _ = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ := by
          rw [hnorm_sq]

/--
Every open set `Ω ⊆ Euc d` with `C²` boundary (`IsC2Boundary Ω`) has its boundary contained in
the closure of the exterior: `frontier Ω ⊆ closure (closure Ω)ᶜ`.
-/
theorem isC2Boundary_frontier_subset_closure_compl_closure {d : ℕ} {Ω : Set (Euc d)}
    (hc2 : IsC2Boundary Ω) :
    frontier Ω ⊆ closure (closure Ω)ᶜ := by
  intro p hp
  rcases hc2 p hp with ⟨U, g, hU_open, hpU, hg_c2, hfd_ne, hΩU, hfrU⟩
  have hgp : g p = 0 := by
    have hmem : p ∈ {x ∈ U | g x = 0} := hfrU ▸ ⟨hp, hpU⟩
    exact hmem.2
  have hex_w : ∃ w : Euc d, 0 < fderiv ℝ g p w := by
    have hne : ∃ v : Euc d, fderiv ℝ g p v ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hfd_ne (ContinuousLinearMap.ext hall)
    rcases hne with ⟨v, hv⟩
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨-v, by rw [map_neg]; linarith⟩
    · exact ⟨v, hgt⟩
  rcases hex_w with ⟨w, hw_pos⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw_pos
    exact lt_irrefl 0 hw_pos
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let φ : ℝ → ℝ := fun t => g (p + t • w)
  have hφ_deriv : HasDerivAt φ (fderiv ℝ g p w) 0 := by
    have hg_at : DifferentiableAt ℝ g p :=
      (hg_c2.differentiableOn (by norm_num) p hpU).differentiableAt (hU_open.mem_nhds hpU)
    have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hg_fd : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • w) := by
      simpa using hg_at.hasFDerivAt
    exact hg_fd.comp_hasDerivAt 0 hline
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * φ t) (𝓝[≠] 0) (𝓝 (fderiv ℝ g p w)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
    have hfun : slope φ 0 = fun t : ℝ => t⁻¹ * φ t := by
      ext t
      simp [slope_def_field, φ, hgp, div_eq_inv_mul]
    rwa [hfun] at h1
  have hmem_slope : {t : ℝ | 0 < t⁻¹ * φ t} ∈ 𝓝[≠] (0 : ℝ) :=
    hslope (Ioi_mem_nhds hw_pos)
  rw [Metric.mem_nhdsWithin_iff] at hmem_slope
  rcases hmem_slope with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  rcases Metric.isOpen_iff.mp hU_open p hpU with ⟨r, hr_pos, hr_sub⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set t : ℝ := min (δ₁ / 2) (min (r / (2 * ‖w‖)) (ε / (2 * ‖w‖)))
  have ht_pos : 0 < t :=
    lt_min (half_pos hδ₁_pos)
      (lt_min (div_pos hr_pos (by positivity)) (div_pos hε (by positivity)))
  have ht_lt_δ₁ : t < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
  have ht_norm_r : t * ‖w‖ < r := by
    have h1 : t ≤ r / (2 * ‖w‖) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : t * ‖w‖ ≤ r / 2 := by
      calc
        t * ‖w‖ ≤ (r / (2 * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right h1 hw_norm_pos.le
        _ = r / 2 := by field_simp [hw_norm_pos.ne']; ring
    linarith
  have ht_norm_ε : t * ‖w‖ < ε := by
    have h1 : t ≤ ε / (2 * ‖w‖) := le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : t * ‖w‖ ≤ ε / 2 := by
      calc
        t * ‖w‖ ≤ (ε / (2 * ‖w‖)) * ‖w‖ := mul_le_mul_of_nonneg_right h1 hw_norm_pos.le
        _ = ε / 2 := by field_simp [hw_norm_pos.ne']; ring
    linarith
  let y : Euc d := p + t • w
  have hdist_py : dist p y = t * ‖w‖ := by
    rw [dist_eq_norm]
    have hsub : p - y = -(t • w) := by simp [y]
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hyU : y ∈ U := by
    refine hr_sub ?_
    rw [Metric.mem_ball, dist_comm, hdist_py]
    exact ht_norm_r
  have hgy_pos : 0 < g y := by
    have ht_mem : t ∈ Metric.ball (0 : ℝ) δ₁ ∩ ({0}ᶜ : Set ℝ) := by
      refine ⟨?_, by simp [ht_pos.ne']⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt_δ₁
    have hpos : 0 < t⁻¹ * φ t := hδ₁_sub ht_mem
    have hmul := mul_pos ht_pos hpos
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
    exact hmul
  have hy_not_cl : y ∉ closure Ω := by
    rw [mem_closure_iff_nhds]
    push_neg
    have hg_contAt : ContinuousAt g y :=
      hg_c2.continuousOn.continuousAt (hU_open.mem_nhds hyU)
    have hnhds : U ∩ {z : Euc d | 0 < g z} ∈ 𝓝 y :=
      Filter.inter_mem (hU_open.mem_nhds hyU) (hg_contAt (Ioi_mem_nhds hgy_pos))
    refine ⟨U ∩ {z : Euc d | 0 < g z}, hnhds, ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hzU, hgz_pos⟩ hzΩ
    have hz_lt : g z < 0 := by
      have hmem : z ∈ {x ∈ U | g x < 0} := hΩU ▸ ⟨hzΩ, hzU⟩
      exact hmem.2
    linarith
  exact ⟨y, hy_not_cl, by rw [hdist_py]; exact ht_norm_ε⟩

/-- Equivalent formulation: every open set with `C²` boundary is regular open (`interior (closure Ω) = Ω`). -/
theorem isC2Boundary_interior_closure_eq {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hc2 : IsC2Boundary Ω) :
    interior (closure Ω) = Ω := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure hopen)
  intro x hx
  by_contra hx_not
  have hx_fr : x ∈ frontier Ω := by
    rw [frontier, hopen.interior_eq]
    exact ⟨interior_subset hx, hx_not⟩
  have hx_cl_compl : x ∈ closure (closure Ω)ᶜ :=
    isC2Boundary_frontier_subset_closure_compl_closure hc2 hx_fr
  rw [mem_closure_iff_nhds] at hx_cl_compl
  rcases hx_cl_compl (interior (closure Ω)) (isOpen_interior.mem_nhds hx) with ⟨y, hy_int, hy_compl⟩
  exact hy_compl (interior_subset hy_int)

/--
**Reverse Paley–Wiener–Helmholtz Quotient Bridge (`fourier_division_gives_schiffer_of_regular_quotient`)**:
Let `Ω ⊆ Euc d` be a bounded open regular set (`frontier Ω ⊆ closure (closure Ω)ᶜ`, automatic for
every `IsC2Domain Ω` via `isC2Boundary_frontier_subset_closure_compl_closure`), and let `μ > 0`.
If `v : Euc d → ℝ` is globally `C²` (`ContDiff ℝ 2 v`), supported in `closure Ω`
(`∀ x ∉ closure Ω, v x = 0`), and solves the Paley–Wiener–Helmholtz Fourier division equation
`((μ - ‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ = -fourierChar Ω ξ` for all
`ξ : Euc d`, then:
1. `v` solves `IsInhomogeneousHelmholtzZeroTrace Ω v μ` (in particular `Δv + μ v = -1` pointwise
   on `Ω` via `eucFourier_laplacian_of_compactSupport` and `l1_eucFourier_eq_zero_imp_ae_eq_zero`),
   and
2. `u := fun x => 1 + μ * v x` solves `IsSchifferOverdetermined Ω u μ`.
-/
theorem fourier_division_gives_schiffer_of_regular_quotient {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hreg : frontier Ω ⊆ closure (closure Ω)ᶜ)
    {v : Euc d → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hv_c2 : ContDiff ℝ 2 v)
    (hv_supp : ∀ x ∉ closure Ω, v x = 0)
    (hquot : ∀ ξ : Euc d,
      ((μ - ‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ = -fourierChar Ω ξ) :
    IsInhomogeneousHelmholtzZeroTrace Ω v μ ∧
      IsSchifferOverdetermined Ω (fun x => 1 + μ * v x) μ := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hv_cs : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
      by_contra hnot
      exact hx (hv_supp x hnot)
  have hlap_cs : HasCompactSupport (laplacian v) := hasCompactSupport_laplacian hv_cs
  have hv_int : Integrable v volume := hv_c2.continuous.integrable_of_hasCompactSupport hv_cs
  have hlap_int : Integrable (laplacian v) volume :=
    (continuous_laplacian_euc' hv_c2).integrable_of_hasCompactSupport hlap_cs
  have hind_int : Integrable (Set.indicator Ω (fun _ : Euc d => (1 : ℂ))) volume := by
    rw [integrable_indicator_iff hopen.measurableSet]
    exact integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  let h : Euc d → ℂ := fun x =>
    ((laplacian v x + μ * v x : ℝ) : ℂ) + Set.indicator Ω (fun _ => (1 : ℂ)) x
  have hh_int : Integrable h volume :=
    ((hlap_int.add (hv_int.const_mul μ)).ofReal).add hind_int
  have hh_hat : ∀ ξ : Euc d, eucFourier h ξ = 0 := by
    intro ξ
    have hexp_cont : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))
    have hnorm_exp : ∀ x : Euc d, ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := fun x => by
      have heq : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hmul_int : ∀ {F : Euc d → ℂ}, Integrable F volume →
        Integrable (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * F x) volume :=
      fun {F} hF =>
        hF.norm.mono' (hexp_cont.aestronglyMeasurable.mul hF.aestronglyMeasurable)
          (Eventually.of_forall fun x => by rw [norm_mul, hnorm_exp x, one_mul])
    have h1_int : Integrable
        (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v x : ℂ)) volume :=
      hmul_int hlap_int.ofReal
    have h2_int : Integrable
        (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * ((μ * v x : ℝ) : ℂ)) volume :=
      hmul_int (hv_int.const_mul μ).ofReal
    have h3_int : Integrable
        (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x)
        volume :=
      hmul_int hind_int
    have hfun : (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * h x) =
        fun x =>
          (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v x : ℂ) +
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * ((μ * v x : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x := by
      ext x
      simp only [h, Complex.ofReal_add]
      ring
    have hind_fourier :
        ∫ x : Euc d,
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x =
          fourierChar Ω ξ := by
      have hrew : (fun x : Euc d =>
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x) =
          Set.indicator Ω (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_not_mem hx]
      rw [hrew, integral_indicator hopen.measurableSet]
      rfl
    have hmu_fourier :
        ∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * ((μ * v x : ℝ) : ℂ) =
          (μ : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ := by
      unfold eucFourier
      rw [← integral_mul_left]
      congr 1; ext x; push_cast; ring
    have h12_int : Integrable (fun x : Euc d =>
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v x : ℂ) +
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * ((μ * v x : ℝ) : ℂ)) volume :=
      h1_int.add h2_int
    unfold eucFourier
    rw [hfun, integral_add h12_int h3_int, integral_add h1_int h2_int,
      hind_fourier, hmu_fourier]
    have hlap_f := eucFourier_laplacian_of_compactSupport hv_c2 hv_cs ξ
    change eucFourier (fun x => (laplacian v x : ℂ)) ξ +
      (μ : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ + fourierChar Ω ξ = 0
    rw [hlap_f]
    have hcomb :
        -((‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ +
          (μ : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ =
        ((μ - ‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ := by
      push_cast; ring
    rw [hcomb, hquot ξ, neg_add_cancel]
  -- `L¹` Fourier uniqueness gives `h = 0` a.e., hence `Δv + μ v + 1 = 0` everywhere on open `Ω`.
  have hh_ae : h =ᵐ[volume] 0 := l1_eucFourier_eq_zero_imp_ae_eq_zero hh_int hh_hat
  let g : Euc d → ℝ := fun x => laplacian v x + μ * v x + 1
  have hg_cont : Continuous g :=
    ((continuous_laplacian_euc' hv_c2).add (continuous_const.mul hv_c2.continuous)).add
      continuous_const
  have hpde : ∀ x ∈ Ω, laplacian v x + μ * v x = -1 := by
    intro x hx
    have hgx0 : g x = 0 := by
      by_contra hne
      have hopen_nz : IsOpen (Ω ∩ {y : Euc d | g y ≠ 0}) :=
        hopen.inter (isOpen_ne.preimage hg_cont)
      have hpos : 0 < volume (Ω ∩ {y : Euc d | g y ≠ 0}) :=
        hopen_nz.measure_pos volume ⟨x, hx, hne⟩
      have hsub : Ω ∩ {y : Euc d | g y ≠ 0} ⊆ {y : Euc d | h y ≠ 0} := by
        intro y ⟨hyΩ, hgy⟩
        simp only [Set.mem_setOf_eq, h, Set.indicator_of_mem hyΩ]
        intro h0
        have hcast : ((g y : ℝ) : ℂ) = 0 := by
          simpa [g, Complex.ofReal_add, Complex.ofReal_one] using h0
        exact hgy (Complex.ofReal_eq_zero.mp hcast)
      have hnull : volume {y : Euc d | h y ≠ 0} = 0 := ae_iff.mp hh_ae
      have hle : volume (Ω ∩ {y : Euc d | g y ≠ 0}) ≤ 0 :=
        hnull ▸ measure_mono hsub
      exact not_lt_of_ge hle hpos
    dsimp only [g] at hgx0
    linarith
  -- Boundary values and intrinsic gradient vanish on `frontier Ω` via `frontier Ω ⊆ closure (closure Ω)ᶜ`.
  have hv_val : ∀ x ∈ frontier Ω, v x = 0 := by
    intro x hx
    have hcl : x ∈ closure (closure Ω)ᶜ := hreg hx
    have hsub : (closure Ω)ᶜ ⊆ {y : Euc d | v y = 0} := fun y hy => hv_supp y hy
    have hclosed : IsClosed {y : Euc d | v y = 0} := isClosed_eq hv_c2.continuous continuous_const
    exact closure_minimal hsub hclosed hcl
  have hv_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt v (0 : Euc d →L[ℝ] ℝ) (closure Ω) x := by
    intro x hx
    have hcl : x ∈ closure (closure Ω)ᶜ := hreg hx
    have hsub : (closure Ω)ᶜ ⊆ {y : Euc d | fderiv ℝ v y = 0} := by
      intro y hy
      have hev : v =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
        exact hv_supp z hz
      change fderiv ℝ v y = 0
      rw [hev.fderiv_eq]
      simp [fderiv_const]
    have hfd_cont : Continuous (fderiv ℝ v) := hv_c2.continuous_fderiv (by norm_num)
    have hclosed : IsClosed {y : Euc d | fderiv ℝ v y = 0} :=
      isClosed_eq hfd_cont continuous_const
    have hfd0 : fderiv ℝ v x = 0 := closure_minimal hsub hclosed hcl
    have hhat : HasFDerivAt v 0 x := hfd0 ▸ (hv_c2.differentiable (by norm_num) x).hasFDerivAt
    exact hhat.hasFDerivWithinAt
  have hvh : IsInhomogeneousHelmholtzZeroTrace Ω v μ :=
    ⟨hμ, hv_c2.contDiffOn, hpde, hv_val, hv_grad⟩
  exact ⟨hvh, isSchifferOverdetermined_of_inhomogeneousHelmholtz hvh⟩

/--
Specialization of `fourier_division_gives_schiffer_of_regular_quotient` directly to any
`C²` bounded domain `IsC2Domain Ω` (discharging openness, boundedness, and
`frontier Ω ⊆ closure (closure Ω)ᶜ` automatically).
-/
theorem fourier_division_gives_schiffer_of_c2Domain {d : ℕ} {Ω : Set (Euc d)}
    (hdom : IsC2Domain Ω) {v : Euc d → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hv_c2 : ContDiff ℝ 2 v)
    (hv_supp : ∀ x ∉ closure Ω, v x = 0)
    (hquot : ∀ ξ : Euc d,
      ((μ - ‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v x : ℂ)) ξ = -fourierChar Ω ξ) :
    IsInhomogeneousHelmholtzZeroTrace Ω v μ ∧
      IsSchifferOverdetermined Ω (fun x => 1 + μ * v x) μ :=
  fourier_division_gives_schiffer_of_regular_quotient
    hdom.1.1 hdom.1.2.2.1
    (isC2Boundary_frontier_subset_closure_compl_closure hdom.2)
    hμ hv_c2 hv_supp hquot

end FourierSphereAndReverseQuotient

end PompeiuMathlib
