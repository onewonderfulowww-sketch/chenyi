import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S4Target7FractalAndFatBoundary
import PompeiuMathlib.S4Target7FreeBoundaryAndBlowup
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# S4 Module: `C²` Boundary Asymptotic Flatness, Zero Boundary Volume, and
# Caffarelli–Karp–Shahgholian Half-Space Liouville Uniqueness

This module connects the smooth `C²` boundary geometry (`CoreDefinitions.IsC2Boundary`,
`CoreDefinitions.IsC2Domain`) to the Jones `β_∞` flatness–Hausdorff dimension framework
(`S4Target7FractalAndFatBoundary.lean`) and the Caffarelli–Karp–Shahgholian (CKS) free-boundary
blow-up theory (`S4Target7FreeBoundaryAndBlowup.lean`) across four unconditional pillars:

1. **Every `IsC2Boundary` Is Everywhere Asymptotically Flat
   (`isC2Boundary_exists_ball_defining`, `isC2Boundary_defining_eq_zero_on_frontier`,
   `isC2Boundary_everywhere_asymptotically_flat`)**:
   - Proves that any continuous local defining function `φ` on `Metric.ball p r_loc` with
     `∀ x ∈ Metric.ball p r_loc, x ∈ Ω ↔ φ x < 0` automatically vanishes on
     `frontier Ω ∩ Metric.ball p r_loc`.
   - Using the Riesz representation `InnerProductSpace.toDual ℝ (Euc d)` of the non-vanishing
     Fréchet derivative `fderiv ℝ φ p ≠ 0`, defines the unit normal `n := ‖g‖⁻¹ • g` and deduces
     from `HasFDerivAt` at `p` that every `IsC2Boundary` domain is everywhere asymptotically flat
     in the Jones `β_∞` sense (`IsFlatAt (frontier Ω) p r ε` for all sufficiently small `r > 0`).

2. **Unconditional Hausdorff Dimension & Lebesgue Measure Theorems for ALL `IsC2Boundary` Domains
   (`volume_absolutelyContinuous_hausdorffMeasure`, `volume_eq_zero_of_dimH_lt`,
   `isC2Boundary_dimH_le_pred`, `isC2Boundary_not_hasFractalBoundary`,
   `isC2Boundary_hausdorffMeasure_d_eq_zero`, `isC2Boundary_volume_frontier_eq_zero`,
   `isC2Domain_frontier_negligible`)**:
   - Combines `isC2Boundary_everywhere_asymptotically_flat` with
     `dimH_le_pred_of_everywhere_asymptotically_flat` (Monograph Theorem G7.3a) to prove
     unconditionally for all `d ≥ 2` and every `IsC2Boundary Ω`:
     - `dimH (frontier Ω) ≤ ((d - 1 : ℕ) : ENNReal)`,
     - `¬ HasFractalBoundary Ω`,
     - `μH[(d : ℝ)] (frontier Ω) = 0`, and
     - `volume (frontier Ω) = 0` (linking `volume` to `μH[d]` via Haar-measure absolute
       continuity `Measure.absolutelyContinuous_isAddHaarMeasure` and Mathlib's
       `isAddHaarMeasure_hausdorffMeasure`, showing no `IsC2Boundary` domain can have a fat
       boundary in the sense of Monograph Theorem G7.1).

3. **Orthogonal Invariance of the Laplacian, Harmonic Odd-Reflection Rigidity & CKS Half-Space
   Uniqueness (`laplacian_comp_linearIsometryEquiv`, `hyperplaneReflection`,
   `laplacian_sub_halfSpaceModel_eq_zero`, `oddReflection`, `harmonic_oddReflection_rigidity`,
   `halfSpace_normal_profile_unique`, `cks_halfSpace_uniqueness`,
   `hasFDerivAt_symmetric_quadraticForm`, `laplacian_symmetric_quadraticForm`,
   `cks_quadratic_form_halfSpace_unique`)**:
   - Proves full `O(d)` invariance of the Fréchet Laplacian (`laplacian (f ∘ U) x = laplacian f (U x)`
     for any `U : Euc d ≃ₗᵢ[ℝ] Euc d`), constructs the orthogonal hyperplane reflection
     `hyperplaneReflection n hn`, and establishes `C¹`/harmonic odd-reflection properties for
     `w - halfSpaceModel n` across `{x | ⟪n, x⟫ = 0}`.
   - Proves **1D normal-profile uniqueness** (`halfSpace_normal_profile_unique`) and
     **tangentially-invariant CKS half-space uniqueness** (`cks_halfSpace_uniqueness`): any `C¹`
     solution `w` vanishing on `{x | ⟪n, x⟫ ≤ 0}` with `Δw = -1` on `{x | 0 < ⟪n, x⟫}` that depends
     only on `⟪n, x⟫` (equivalently, is invariant under translations along `nᗮ`) equals
     `halfSpaceModel n` identically on `Euc d`.
   - Proves **general quadratic-form half-space uniqueness** (`cks_quadratic_form_halfSpace_unique`):
     any symmetric quadratic form `q(x) = ⟪x, A x⟫` whose gradient vanishes on `{x | ⟪n, x⟫ = 0}`
     and which solves `Δq = -1` on `{x | 0 < ⟪n, x⟫}` satisfies `q x = -(1 / 2) * ⟪n, x⟫²`
     everywhere and coincides with `halfSpaceModel n` on `{x | 0 < ⟪n, x⟫}`.

4. **Blow-Up Flatness Limit & Fractal Non-Flatness Contradiction
   (`cks_blowup_nonflat_contradiction_of_halfSpace_limit`,
   `cks_blowup_no_halfSpace_limit_along_nonflat_scales`,
   `hasFractalBoundary_exists_nonflat_scale_seq_no_halfSpace_limit`)**:
   - Proves that if rescaled boundaries `rescaleSet (frontier Ω) p₀ (r k)` converge inside
     `Metric.ball 0 1` to the flat hyperplane `{x | ⟪n, x⟫ = 0}`, then `IsFlatAt (frontier Ω) p₀ (r k) ε`
     eventually holds for every `ε > 0`; contrapositively, along any non-flat scale sequence
     (in particular the vanishing sequence guaranteed for every `HasFractalBoundary Ω` domain in
     dimension `d ≥ 2`), no subsequence of rescaled boundaries can converge in `Metric.ball 0 1`
     to any flat hyperplane.

## References
- P. W. Jones (1990), *Rectifiable sets and the traveling salesman problem*,
  *Invent. Math.* 102, 1–15.
- P. Mattila (1995), *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press.
- L. A. Caffarelli, L. Karp, H. Shahgholian (2000), *Regularity of a free boundary with
  application to the Pompeiu problem*, *Ann. of Math.* 151, 269–292.
- H. Shahgholian (2003), *C^{1,1} regularity in semilinear elliptic problems*,
  *Comm. Pure Appl. Math.* 56, 278–281.
- Monograph Theorems G7.1 & G7.3.

All theorems in this file are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace ENNReal NNReal

/-! ## Section 1: Every `IsC2Boundary` Is Everywhere Asymptotically Flat -/

section C2BoundaryAsymptoticFlatness

/--
Extracts an open Euclidean ball `Metric.ball p r_loc` and a local `C²` defining function `φ`
with non-vanishing derivative at `p` from `IsC2Boundary Ω` at any boundary point `p ∈ frontier Ω`.
-/
theorem isC2Boundary_exists_ball_defining {d : ℕ} {Ω : Set (Euc d)}
    (hc2 : IsC2Boundary Ω) {p : Euc d} (hp : p ∈ frontier Ω) :
    ∃ (r_loc : ℝ) (φ : Euc d → ℝ),
      0 < r_loc ∧
      ContDiffOn ℝ 2 φ (Metric.ball p r_loc) ∧
      fderiv ℝ φ p ≠ 0 ∧
      (∀ x ∈ Metric.ball p r_loc, x ∈ Ω ↔ φ x < 0) ∧
      (∀ x ∈ Metric.ball p r_loc, x ∈ frontier Ω ↔ φ x = 0) := by
  rcases hc2 p hp with ⟨U, φ, hU_open, hpU, hφ_c2, hfd_ne, hΩU, hfrU⟩
  rcases Metric.isOpen_iff.mp hU_open p hpU with ⟨r_loc, hr_loc, hball_sub⟩
  refine ⟨r_loc, φ, hr_loc, hφ_c2.mono hball_sub, hfd_ne, ?_, ?_⟩
  · intro x hx
    have hxU : x ∈ U := hball_sub hx
    constructor
    · intro hxΩ
      have hmem : x ∈ {y ∈ U | φ y < 0} := hΩU ▸ ⟨hxΩ, hxU⟩
      exact hmem.2
    · intro hlt
      have hmem : x ∈ Ω ∩ U := hΩU.symm ▸ ⟨hxU, hlt⟩
      exact hmem.1
  · intro x hx
    have hxU : x ∈ U := hball_sub hx
    constructor
    · intro hxfr
      have hmem : x ∈ {y ∈ U | φ y = 0} := hfrU ▸ ⟨hxfr, hxU⟩
      exact hmem.2
    · intro heq
      have hmem : x ∈ frontier Ω ∩ U := hfrU.symm ▸ ⟨hxU, heq⟩
      exact hmem.1

/--
**Local Defining Function Vanishing on the Frontier (`isC2Boundary_defining_eq_zero_on_frontier`)**:
If `φ : Euc d → ℝ` is continuous on `Metric.ball p r_loc` and locally defines `Ω` via
`∀ x ∈ Metric.ball p r_loc, x ∈ Ω ↔ φ x < 0`, then `φ x = 0` for every
`x ∈ frontier Ω ∩ Metric.ball p r_loc`.
(Uses `x ∈ closure Ω` for `φ x ≤ 0` and `x ∉ interior Ω` for `0 ≤ φ x`.)
-/
theorem isC2Boundary_defining_eq_zero_on_frontier {d : ℕ} {Ω : Set (Euc d)}
    {p : Euc d} {r_loc : ℝ} {φ : Euc d → ℝ}
    (hφ_cont : ContinuousOn φ (Metric.ball p r_loc))
    (hdef : ∀ x ∈ Metric.ball p r_loc, x ∈ Ω ↔ φ x < 0) :
    ∀ x ∈ frontier Ω ∩ Metric.ball p r_loc, φ x = 0 := by
  intro x ⟨hx_fr, hx_ball⟩
  have hball_nhds : Metric.ball p r_loc ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx_ball
  have hφ_contAt : ContinuousAt φ x := hφ_cont.continuousAt hball_nhds
  have hφ_le : φ x ≤ 0 := by
    by_contra hgt
    push_neg at hgt
    have hV_nhds : Metric.ball p r_loc ∩ {y : Euc d | 0 < φ y} ∈ 𝓝 x :=
      Filter.inter_mem hball_nhds (hφ_contAt (Ioi_mem_nhds hgt))
    rcases mem_closure_iff_nhds.mp hx_fr.1 _ hV_nhds with ⟨y, ⟨hy_ball, hφy_pos⟩, hyΩ⟩
    have hφy_pos' : 0 < φ y := hφy_pos
    have hφy_neg : φ y < 0 := (hdef y hy_ball).mp hyΩ
    linarith
  have hφ_ge : 0 ≤ φ x := by
    by_contra hlt
    push_neg at hlt
    have hW_nhds : Metric.ball p r_loc ∩ {y : Euc d | φ y < 0} ∈ 𝓝 x :=
      Filter.inter_mem hball_nhds (hφ_contAt (Iio_mem_nhds hlt))
    have hW_sub : Metric.ball p r_loc ∩ {y : Euc d | φ y < 0} ⊆ Ω := fun y ⟨hy_ball, hφy_neg⟩ =>
      (hdef y hy_ball).mpr hφy_neg
    have hΩ_nhds : Ω ∈ 𝓝 x := Filter.mem_of_superset hW_nhds hW_sub
    exact hx_fr.2 (mem_interior_iff_mem_nhds.mpr hΩ_nhds)
  exact le_antisymm hφ_le hφ_ge

/--
**Every `IsC2Boundary` Is Everywhere Asymptotically Flat (`isC2Boundary_everywhere_asymptotically_flat`)**:
For every dimension `d : ℕ` and every domain `Ω : Set (Euc d)` with `C²` boundary (`IsC2Boundary Ω`),
at every boundary point `p ∈ frontier Ω` and for every tolerance `ε > 0`, there exists `r₀ > 0`
such that `IsFlatAt (frontier Ω) p r ε` holds for all scales `r ∈ Set.Ioo (0 : ℝ) r₀`.
-/
theorem isC2Boundary_everywhere_asymptotically_flat {d : ℕ} {Ω : Set (Euc d)}
    (hc2 : IsC2Boundary Ω) :
    ∀ p ∈ frontier Ω, ∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
      IsFlatAt (frontier Ω) p r ε := by
  intro p hp ε hε
  rcases isC2Boundary_exists_ball_defining hc2 hp with
    ⟨r_loc, φ, hr_loc, hφ_c2, hfd_ne, hdef, _⟩
  have hφ_fr : ∀ x ∈ frontier Ω ∩ Metric.ball p r_loc, φ x = 0 :=
    isC2Boundary_defining_eq_zero_on_frontier hφ_c2.continuousOn hdef
  have hp_ball : p ∈ Metric.ball p r_loc := Metric.mem_ball_self hr_loc
  have hφp : φ p = 0 := hφ_fr p ⟨hp, hp_ball⟩
  set L : Euc d →L[ℝ] ℝ := fderiv ℝ φ p
  set g : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm L
  have hg_inner : ∀ v : Euc d, ⟪g, v⟫ = L v := fun v =>
    InnerProductSpace.toDual_symm_apply
  have hg_ne : g ≠ 0 := by
    intro hg0
    apply hfd_ne
    ext v
    have hv := hg_inner v
    rw [hg0, inner_zero_left] at hv
    exact hv.symm
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  set n : Euc d := ‖g‖⁻¹ • g
  have hn_norm : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne']
  have hφ_diff : DifferentiableAt ℝ φ p :=
    (hφ_c2.differentiableOn (by norm_num) p hp_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds hp_ball)
  have hφ_has : HasFDerivAt φ L p := hφ_diff.hasFDerivAt
  have hδ_pos : 0 < ε * ‖g‖ := mul_pos hε hg_pos
  have hlo := hφ_has.isLittleO.bound hδ_pos
  rw [Metric.eventually_nhds_iff] at hlo
  rcases hlo with ⟨r₁, hr₁, hr₁_prop⟩
  refine ⟨min r_loc r₁, lt_min hr_loc hr₁, ?_⟩
  intro r ⟨hr_pos, hr_lt⟩
  refine ⟨n, hn_norm, ?_⟩
  intro x ⟨hx_fr, hx_ball⟩
  have hdist_r : dist x p < r := Metric.mem_ball.mp hx_ball
  have hx_loc : x ∈ Metric.ball p r_loc :=
    Metric.mem_ball.mpr (lt_trans hdist_r (lt_of_lt_of_le hr_lt (min_le_left r_loc r₁)))
  have hdist_r₁ : dist x p < r₁ :=
    lt_trans hdist_r (lt_of_lt_of_le hr_lt (min_le_right r_loc r₁))
  have hφx : φ x = 0 := hφ_fr x ⟨hx_fr, hx_loc⟩
  have hbound := hr₁_prop hdist_r₁
  rw [hφx, hφp, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, ← hg_inner (x - p)] at hbound
  have hnorm_lt : ‖x - p‖ < r := by simpa [dist_eq_norm] using hdist_r
  have hg_est : |⟪g, x - p⟫| ≤ (ε * ‖g‖) * r :=
    hbound.trans (mul_le_mul_of_nonneg_left hnorm_lt.le hδ_pos.le)
  unfold hyperplaneDist
  have hinner_n : |⟪n, x - p⟫| = ‖g‖⁻¹ * |⟪g, x - p⟫| := by
    dsimp only [n]
    rw [real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hg_pos)]
  rw [hinner_n]
  calc
    ‖g‖⁻¹ * |⟪g, x - p⟫| ≤ ‖g‖⁻¹ * ((ε * ‖g‖) * r) :=
      mul_le_mul_of_nonneg_left hg_est (inv_pos.mpr hg_pos).le
    _ = ε * r := by
      field_simp [hg_pos.ne']
      ring

end C2BoundaryAsymptoticFlatness

/-! ## Section 2: Unconditional Hausdorff Dimension & Lebesgue Measure Theorems for `IsC2Boundary` -/

section C2BoundaryDimensionAndMeasure

/--
On `Euc d`, Lebesgue `volume` is absolutely continuous with respect to the `d`-dimensional
Hausdorff measure `μH[(d : ℝ)]` (since both are additive Haar measures on `Euc d`).
-/
theorem volume_absolutelyContinuous_hausdorffMeasure (d : ℕ) :
    (volume : Measure (Euc d)) ≪ (μH[(d : ℝ)] : Measure (Euc d)) := by
  haveI : Measure.IsAddHaarMeasure (μH[(d : ℝ)] : Measure (Euc d)) := by
    simpa [finrank_euclideanSpace_fin] using
      (MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := Euc d))
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume μH[(d : ℝ)]

/--
Any subset `S : Set (Euc d)` with Hausdorff dimension strictly less than `d` has Lebesgue
measure zero: `dimH S < (d : ENNReal) → volume S = 0`.
-/
theorem volume_eq_zero_of_dimH_lt {d : ℕ} {S : Set (Euc d)}
    (hdim : dimH S < (d : ENNReal)) :
    volume S = 0 := by
  have hdim_nn : dimH S < ((d : ℝ≥0) : ENNReal) := by simpa using hdim
  have hH0 : μH[(d : ℝ)] S = 0 := by
    simpa using hausdorffMeasure_of_dimH_lt hdim_nn
  exact (volume_absolutelyContinuous_hausdorffMeasure d) hH0

/--
**Unconditional Hausdorff Dimension Bound for Every `C²` Boundary (`isC2Boundary_dimH_le_pred`)**:
For every dimension `d ≥ 2` and every set `Ω : Set (Euc d)` with `IsC2Boundary Ω`,
`dimH (frontier Ω) ≤ ((d - 1 : ℕ) : ENNReal)`.
-/
theorem isC2Boundary_dimH_le_pred {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hc2 : IsC2Boundary Ω) :
    dimH (frontier Ω) ≤ ((d - 1 : ℕ) : ENNReal) :=
  dimH_le_pred_of_everywhere_asymptotically_flat hd
    (isC2Boundary_everywhere_asymptotically_flat hc2)

/--
**No `C²` Boundary Is Fractal (`isC2Boundary_not_hasFractalBoundary`)**:
For every dimension `d ≥ 2` and every set `Ω : Set (Euc d)` with `IsC2Boundary Ω`,
`¬ HasFractalBoundary Ω`.
-/
theorem isC2Boundary_not_hasFractalBoundary {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hc2 : IsC2Boundary Ω) :
    ¬ HasFractalBoundary Ω :=
  not_lt_of_ge (isC2Boundary_dimH_le_pred hd hc2)

/--
**Zero `d`-Dimensional Hausdorff Measure for Every `C²` Boundary
(`isC2Boundary_hausdorffMeasure_d_eq_zero`)**:
For every dimension `d ≥ 2` and every set `Ω : Set (Euc d)` with `IsC2Boundary Ω`,
`μH[(d : ℝ)] (frontier Ω) = 0`.
-/
theorem isC2Boundary_hausdorffMeasure_d_eq_zero {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hc2 : IsC2Boundary Ω) :
    μH[(d : ℝ)] (frontier Ω) = 0 := by
  have hdim_le : dimH (frontier Ω) ≤ ((d - 1 : ℕ) : ENNReal) :=
    isC2Boundary_dimH_le_pred hd hc2
  have hpred_lt : ((d - 1 : ℕ) : ENNReal) < ((d : ℝ≥0) : ENNReal) := by
    have hnat : d - 1 < d := Nat.sub_lt (lt_of_lt_of_le (by norm_num) hd) Nat.zero_lt_one
    have h1 : ((d - 1 : ℕ) : ENNReal) < (d : ENNReal) := Nat.cast_lt.mpr hnat
    simpa using h1
  have hdim_lt : dimH (frontier Ω) < ((d : ℝ≥0) : ENNReal) :=
    lt_of_le_of_lt hdim_le hpred_lt
  simpa using hausdorffMeasure_of_dimH_lt hdim_lt

/--
**Zero Lebesgue Volume for Every `C²` Boundary (`isC2Boundary_volume_frontier_eq_zero`)**:
For every dimension `d ≥ 2` and every set `Ω : Set (Euc d)` with `IsC2Boundary Ω`,
`volume (frontier Ω) = 0`.
(In particular, no `IsC2Boundary` domain has a fat boundary in the sense of Monograph Theorem G7.1.)
-/
theorem isC2Boundary_volume_frontier_eq_zero {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hc2 : IsC2Boundary Ω) :
    volume (frontier Ω) = 0 :=
  (volume_absolutelyContinuous_hausdorffMeasure d)
    (isC2Boundary_hausdorffMeasure_d_eq_zero hd hc2)

/--
**Combined Negligibility Package for Every `IsC2Domain` (`isC2Domain_frontier_negligible`)**:
For every dimension `d ≥ 2` and every `C²` bounded domain `Ω : Set (Euc d)` (`IsC2Domain Ω`),
the boundary satisfies `dimH (frontier Ω) ≤ d - 1`, `¬ HasFractalBoundary Ω`, and
`volume (frontier Ω) = 0`.
-/
theorem isC2Domain_frontier_negligible {d : ℕ} (hd : 2 ≤ d) {Ω : Set (Euc d)}
    (hdom : IsC2Domain Ω) :
    dimH (frontier Ω) ≤ ((d - 1 : ℕ) : ENNReal) ∧
    ¬ HasFractalBoundary Ω ∧
    volume (frontier Ω) = 0 :=
  ⟨isC2Boundary_dimH_le_pred hd hdom.2,
    isC2Boundary_not_hasFractalBoundary hd hdom.2,
    isC2Boundary_volume_frontier_eq_zero hd hdom.2⟩

end C2BoundaryDimensionAndMeasure

/-! ## Section 3: Orthogonal Laplacian Invariance, Odd Reflection & CKS Half-Space Uniqueness -/

section CKSHalfSpaceUniqueness

/--
**Exact `O(d)` Orthogonal Invariance of the Fréchet Laplacian (`laplacian_comp_linearIsometryEquiv`)**:
For every linear isometry equivalence `U : Euc d ≃ₗᵢ[ℝ] Euc d` and every `f : Euc d → ℝ` which is
`C²` at `U x`, `laplacian (fun y => f (U y)) x = laplacian f (U x)`.
-/
theorem laplacian_comp_linearIsometryEquiv {d : ℕ} (U : Euc d ≃ₗᵢ[ℝ] Euc d)
    {f : Euc d → ℝ} {x : Euc d} (hf : ContDiffAt ℝ 2 f (U x)) :
    laplacian (fun y => f (U y)) x = laplacian f (U x) := by
  let b : OrthonormalBasis (Fin d) ℝ (Euc d) := EuclideanSpace.basisFun (Fin d) ℝ
  have hb_apply : ∀ i : Fin d, b i = EuclideanSpace.single i (1 : ℝ) :=
    EuclideanSpace.basisFun_apply (Fin d) ℝ
  set D2 : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ f) (U x)
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) (U x) := hf.fderiv_right (m := 1) (by norm_num)
  have hD2_has : HasFDerivAt (fderiv ℝ f) D2 (U x) :=
    (hf1.differentiableAt (by norm_num)).hasFDerivAt
  have hU_clm : HasFDerivAt (fun y : Euc d => U y) U.toContinuousLinearMap x :=
    U.toContinuousLinearMap.hasFDerivAt
  have hf_diff_ev : ∀ᶠ z in 𝓝 (U x), DifferentiableAt ℝ f z :=
    (hf.eventually (by norm_num)).mono fun _ hz => hz.differentiableAt (by norm_num)
  have hf_diff_pull : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (U y) :=
    U.continuous.continuousAt.tendsto.eventually hf_diff_ev
  have hlhs_term : ∀ i : Fin d,
      fderiv ℝ (fun y : Euc d =>
        fderiv ℝ (fun z : Euc d => f (U z)) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) = D2 (U (b i)) (U (b i)) := by
    intro i
    rw [← hb_apply i]
    have heq :
        (fun y : Euc d => fderiv ℝ (fun z : Euc d => f (U z)) y (b i)) =ᶠ[𝓝 x]
        (fun y : Euc d => fderiv ℝ f (U y) (U (b i))) := by
      filter_upwards [hf_diff_pull] with y hy
      have hcomp : HasFDerivAt (fun z : Euc d => f (U z))
          ((fderiv ℝ f (U y)).comp U.toContinuousLinearMap) y :=
        hy.hasFDerivAt.comp y U.toContinuousLinearMap.hasFDerivAt
      rw [hcomp.fderiv]
      rfl
    rw [heq.fderiv_eq]
    have hcomp1 : HasFDerivAt (fun y : Euc d => fderiv ℝ f (U y))
        (D2.comp U.toContinuousLinearMap) x :=
      hD2_has.comp x hU_clm
    have hcomp2 : HasFDerivAt (fun y : Euc d => fderiv ℝ f (U y) (U (b i)))
        ((ContinuousLinearMap.apply ℝ ℝ (U (b i))).comp (D2.comp U.toContinuousLinearMap)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (U (b i))).hasFDerivAt.comp x hcomp1
    rw [hcomp2.fderiv]
    rfl
  have hrhs_term : ∀ i : Fin d,
      fderiv ℝ (fun y : Euc d => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) (U x)
        (EuclideanSpace.single i (1 : ℝ)) = D2 (b i) (b i) := by
    intro i
    rw [← hb_apply i]
    have hcomp : HasFDerivAt (fun y : Euc d => fderiv ℝ f y (b i))
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp D2) (U x) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp (U x) hD2_has
    rw [hcomp.fderiv]
    rfl
  -- Expand each `U (b i)` in the standard orthonormal basis `b`.
  have hexp_vec : ∀ i : Fin d, U (b i) = ∑ j : Fin d, ⟪b j, U (b i)⟫ • b j := by
    intro i
    have h := (b.sum_repr' (U (b i))).symm
    exact h
  have hquad_expand : ∀ i : Fin d,
      D2 (U (b i)) (U (b i)) =
        ∑ j : Fin d, ∑ k : Fin d, (⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫) * D2 (b j) (b k) := by
    intro i
    calc
      D2 (U (b i)) (U (b i))
          = D2 (∑ j : Fin d, ⟪b j, U (b i)⟫ • b j) (U (b i)) :=
            congrArg (fun u => D2 u (U (b i))) (hexp_vec i)
      _ = ∑ j : Fin d, ⟪b j, U (b i)⟫ * D2 (b j) (U (b i)) := by
            rw [map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      _ = ∑ j : Fin d, ∑ k : Fin d, (⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫) * D2 (b j) (b k) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hinner : D2 (b j) (U (b i)) = ∑ k : Fin d, ⟪b k, U (b i)⟫ * D2 (b j) (b k) := by
              conv_lhs => rw [hexp_vec i]
              rw [map_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [_root_.map_smul, smul_eq_mul]
            rw [hinner, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
  have hortho_sum : ∀ j k : Fin d,
      (∑ i : Fin d, ⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫) = if j = k then 1 else 0 := by
    intro j k
    have hrewrite : ∀ i : Fin d,
        ⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫ = ⟪U.symm (b j), b i⟫ * ⟪b i, U.symm (b k)⟫ := by
      intro i
      have h1 : ⟪b j, U (b i)⟫ = ⟪U.symm (b j), b i⟫ := by
        have h := U.inner_map_map (U.symm (b j)) (b i)
        simpa using h
      have h2 : ⟪b k, U (b i)⟫ = ⟪b i, U.symm (b k)⟫ := by
        have h := U.inner_map_map (U.symm (b k)) (b i)
        rw [LinearIsometryEquiv.apply_symm_apply] at h
        rw [h, real_inner_comm]
      rw [h1, h2]
    calc
      (∑ i : Fin d, ⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫)
          = ∑ i : Fin d, ⟪U.symm (b j), b i⟫ * ⟪b i, U.symm (b k)⟫ :=
            Finset.sum_congr rfl fun i _ => hrewrite i
      _ = ⟪U.symm (b j), U.symm (b k)⟫ := b.sum_inner_mul_inner (U.symm (b j)) (U.symm (b k))
      _ = ⟪b j, b k⟫ := U.symm.inner_map_map (b j) (b k)
      _ = if j = k then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal j k
  unfold laplacian
  calc
    (∑ i : Fin d,
      fderiv ℝ (fun y : Euc d =>
        fderiv ℝ (fun z : Euc d => f (U z)) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)))
        = ∑ i : Fin d, D2 (U (b i)) (U (b i)) :=
          Finset.sum_congr rfl fun i _ => hlhs_term i
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫) * D2 (b j) (b k) :=
          Finset.sum_congr rfl fun i _ => hquad_expand i
    _ = ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d,
          (⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫) * D2 (b j) (b k) :=
          Finset.sum_comm
    _ = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d,
          (⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫) * D2 (b j) (b k) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin d, ∑ k : Fin d,
          (∑ i : Fin d, ⟪b j, U (b i)⟫ * ⟪b k, U (b i)⟫) * D2 (b j) (b k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_mul]
    _ = ∑ j : Fin d, ∑ k : Fin d, (if j = k then (1 : ℝ) else 0) * D2 (b j) (b k) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hortho_sum j k]
    _ = ∑ j : Fin d, D2 (b j) (b j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
    _ = ∑ i : Fin d,
          fderiv ℝ (fun y : Euc d => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) (U x)
            (EuclideanSpace.single i (1 : ℝ)) :=
          Finset.sum_congr rfl fun i _ => (hrhs_term i).symm

/--
Orthogonal hyperplane reflection `R_n(x) = x - (2 * ⟪n, x⟫) • n` across `{x | ⟪n, x⟫ = 0}` for
any unit vector `n : Euc d` (`‖n‖ = 1`), bundled as a linear isometry equivalence `Euc d ≃ₗᵢ[ℝ] Euc d`.
-/
noncomputable def hyperplaneReflection {d : ℕ} (n : Euc d) (hn : ‖n‖ = 1) :
    Euc d ≃ₗᵢ[ℝ] Euc d where
  toFun x := x - (2 * ⟪n, x⟫) • n
  invFun x := x - (2 * ⟪n, x⟫) • n
  left_inv x := by
    dsimp only
    have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have h1 : ⟪n, x - (2 * ⟪n, x⟫) • n⟫ = -⟪n, x⟫ := by
      rw [inner_sub_right, inner_smul_right, hnn]
      ring
    rw [h1]
    have h2 : (2 * -⟪n, x⟫) • n = -((2 * ⟪n, x⟫) • n) := by
      rw [mul_neg, neg_smul]
    rw [h2, sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    dsimp only
    have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have h1 : ⟪n, x - (2 * ⟪n, x⟫) • n⟫ = -⟪n, x⟫ := by
      rw [inner_sub_right, inner_smul_right, hnn]
      ring
    rw [h1]
    have h2 : (2 * -⟪n, x⟫) • n = -((2 * ⟪n, x⟫) • n) := by
      rw [mul_neg, neg_smul]
    rw [h2, sub_neg_eq_add, sub_add_cancel]
  map_add' x y := by
    dsimp only
    rw [inner_add_right, mul_add, add_smul]
    abel
  map_smul' r x := by
    dsimp only
    rw [inner_smul_right, smul_sub, smul_smul]
    congr 2
    simp only [RingHom.id_apply]
    ring
  norm_map' x := by
    change ‖x - (2 * ⟪n, x⟫) • n‖ = ‖x‖
    have hsq : ‖x - (2 * ⟪n, x⟫) • n‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hn, mul_one,
        sq_abs, real_inner_comm x n]
      ring
    have hnn1 : 0 ≤ ‖x - (2 * ⟪n, x⟫) • n‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

@[simp]
theorem hyperplaneReflection_apply {d : ℕ} (n : Euc d) (hn : ‖n‖ = 1) (x : Euc d) :
    hyperplaneReflection n hn x = x - (2 * ⟪n, x⟫) • n := rfl

@[simp]
theorem hyperplaneReflection_involutive {d : ℕ} (n : Euc d) (hn : ‖n‖ = 1) (x : Euc d) :
    hyperplaneReflection n hn (hyperplaneReflection n hn x) = x :=
  (hyperplaneReflection n hn).left_inv x

@[simp]
theorem inner_hyperplaneReflection {d : ℕ} (n : Euc d) (hn : ‖n‖ = 1) (x : Euc d) :
    ⟪n, hyperplaneReflection n hn x⟫ = -⟪n, x⟫ := by
  rw [hyperplaneReflection_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow]
  ring

/--
If `w` is `C²` at `x` with `0 < ⟪n, x⟫` (`‖n‖ = 1`) and solves `laplacian w x = -1`, then the
defect `w - halfSpaceModel n` is harmonic at `x`: `laplacian (w - halfSpaceModel n) x = 0`.
-/
theorem laplacian_sub_halfSpaceModel_eq_zero {d : ℕ} {n x : Euc d} (hn : ‖n‖ = 1)
    (hx : 0 < ⟪n, x⟫) {w : Euc d → ℝ} (hw : ContDiffAt ℝ 2 w x)
    (hlap : laplacian w x = -1) :
    laplacian (fun y => w y - halfSpaceModel n y) x = 0 := by
  rw [laplacian_sub hw (contDiffAt_halfSpaceModel_pos hx), hlap,
    laplacian_halfSpaceModel_pos hn hx, sub_self]

/--
Global odd reflection of `h : Euc d → ℝ` across the hyperplane `{x | ⟪n, x⟫ = 0}`:
`oddReflection hn h x := h x - h (hyperplaneReflection n hn x)`.
When `h` vanishes on `{x | ⟪n, x⟫ ≤ 0}`, this coincides with `h x` on `{x | 0 < ⟪n, x⟫}` and with
`-h (R_n x)` on `{x | ⟪n, x⟫ < 0}`, while automatically preserving global `C¹` regularity.
-/
noncomputable def oddReflection {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1)
    (h : Euc d → ℝ) (x : Euc d) : ℝ :=
  h x - h (hyperplaneReflection n hn x)

/--
**Harmonic Odd-Reflection Properties for Half-Space Free-Boundary Solutions
(`harmonic_oddReflection_rigidity`)**:
Given a unit normal `n` (`‖n‖ = 1`) and a global `C¹` function `w : Euc d → ℝ` that vanishes on
`{x | ⟪n, x⟫ ≤ 0}` and satisfies `ContDiffOn ℝ 2 w {x | 0 < ⟪n, x⟫}` and `laplacian w x = -1` on
`{x | 0 < ⟪n, x⟫}`, the odd reflection `h_odd := oddReflection hn (fun x => w x - halfSpaceModel n x)`
is globally `C¹`, odd under `hyperplaneReflection n hn`, agrees with `w - halfSpaceModel n` on the
positive half-space and `-((w - halfSpaceModel n) ∘ R_n)` on the negative half-space, vanishes
together with its Fréchet gradient on the hyperplane `{x | ⟪n, x⟫ = 0}`, and is `C²` and harmonic
(`laplacian h_odd x = 0`) at every point off the hyperplane (`⟪n, x⟫ ≠ 0`).
-/
theorem harmonic_oddReflection_rigidity {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1)
    {w : Euc d → ℝ}
    (hw_c1 : ContDiff ℝ 1 w)
    (hw_nonpos : ∀ x : Euc d, ⟪n, x⟫ ≤ 0 → w x = 0)
    (hw_c2_pos : ContDiffOn ℝ 2 w {x : Euc d | 0 < ⟪n, x⟫})
    (hlap : ∀ x : Euc d, 0 < ⟪n, x⟫ → laplacian w x = -1) :
    let h : Euc d → ℝ := fun x => w x - halfSpaceModel n x
    let h_odd : Euc d → ℝ := oddReflection hn h
    ContDiff ℝ 1 h_odd ∧
    (∀ x : Euc d, h_odd (hyperplaneReflection n hn x) = -h_odd x) ∧
    (∀ x : Euc d, 0 < ⟪n, x⟫ → h_odd x = h x) ∧
    (∀ x : Euc d, ⟪n, x⟫ < 0 → h_odd x = -h (hyperplaneReflection n hn x)) ∧
    (∀ x : Euc d, ⟪n, x⟫ = 0 → h_odd x = 0 ∧ fderiv ℝ h_odd x = 0) ∧
    (∀ x : Euc d, ⟪n, x⟫ ≠ 0 → ContDiffAt ℝ 2 h_odd x ∧ laplacian h_odd x = 0) := by
  intro h h_odd
  set R : Euc d ≃ₗᵢ[ℝ] Euc d := hyperplaneReflection n hn
  have hHpos_open : IsOpen {x : Euc d | 0 < ⟪n, x⟫} :=
    isOpen_lt continuous_const (innerSL ℝ n).continuous
  have hHneg_open : IsOpen {x : Euc d | ⟪n, x⟫ < 0} :=
    isOpen_lt (innerSL ℝ n).continuous continuous_const
  -- Show `halfSpaceModel n` is globally `C¹`.
  have hmod_c1 : ContDiff ℝ 1 (halfSpaceModel n) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_halfSpaceModel_global n x).differentiableAt, ?_⟩
    have hfun : fderiv ℝ (halfSpaceModel n) = fun x => (-(max (0 : ℝ) ⟪n, x⟫)) • innerSL ℝ n := by
      ext x v
      rw [fderiv_halfSpaceModel_global]
    rw [hfun]
    exact Continuous.smul ((continuous_const.max (innerSL ℝ n).continuous).neg)
      (continuous_const : Continuous fun _ : Euc d => innerSL ℝ n)
  have hh_c1 : ContDiff ℝ 1 h := hw_c1.sub hmod_c1
  have hh_nonpos : ∀ x : Euc d, ⟪n, x⟫ ≤ 0 → h x = 0 := by
    intro x hx
    dsimp only [h]
    rw [hw_nonpos x hx, (halfSpaceModel_zero_and_grad_on_nonpos hx).1, sub_self]
  have hh_odd_c1 : ContDiff ℝ 1 h_odd :=
    hh_c1.sub (hh_c1.comp R.toContinuousLinearMap.contDiff)
  have hh_odd_symm : ∀ x : Euc d, h_odd (R x) = -h_odd x := by
    intro x
    dsimp only [h_odd, oddReflection]
    rw [hyperplaneReflection_involutive n hn x]
    ring
  have hh_odd_pos : ∀ x : Euc d, 0 < ⟪n, x⟫ → h_odd x = h x := by
    intro x hx
    dsimp only [h_odd, oddReflection]
    have hRx : ⟪n, R x⟫ ≤ 0 := by
      rw [inner_hyperplaneReflection]
      linarith
    rw [hh_nonpos (R x) hRx, sub_zero]
  have hh_odd_neg : ∀ x : Euc d, ⟪n, x⟫ < 0 → h_odd x = -h (R x) := by
    intro x hx
    dsimp only [h_odd, oddReflection]
    rw [hh_nonpos x hx.le, zero_sub]
  -- Gradient of `h` vanishes on `{x | ⟪n, x⟫ = 0}` by continuity from `{x | ⟪n, x⟫ < 0}`.
  have hh_grad_zero : ∀ x : Euc d, ⟪n, x⟫ = 0 → fderiv ℝ h x = 0 := by
    intro x hx0
    have hx_cl : x ∈ closure {y : Euc d | ⟪n, y⟫ < 0} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨x - (ε / 2) • n, ?_, ?_⟩
      · simp only [Set.mem_setOf_eq, inner_sub_right, inner_smul_right, hx0,
          real_inner_self_eq_norm_sq, hn, one_pow, mul_one, zero_sub]
        linarith
      · rw [dist_eq_norm]
        have hsub : x - (x - (ε / 2) • n) = (ε / 2) • n := by abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hn, mul_one]
        linarith
    have hsub : {y : Euc d | ⟪n, y⟫ < 0} ⊆ {y : Euc d | fderiv ℝ h y = 0} := by
      intro y hy
      have hev : h =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hHneg_open.mem_nhds hy] with z hz
        exact hh_nonpos z (le_of_lt hz)
      change fderiv ℝ h y = 0
      rw [hev.fderiv_eq]
      simp [fderiv_const]
    have hclosed : IsClosed {y : Euc d | fderiv ℝ h y = 0} :=
      isClosed_eq (hh_c1.continuous_fderiv le_rfl) continuous_const
    exact closure_minimal hsub hclosed hx_cl
  have hh_odd_plane : ∀ x : Euc d, ⟪n, x⟫ = 0 → h_odd x = 0 ∧ fderiv ℝ h_odd x = 0 := by
    intro x hx0
    have hRx : R x = x := by
      dsimp only [R]
      rw [hyperplaneReflection_apply, hx0, mul_zero, zero_smul, sub_zero]
    constructor
    · dsimp only [h_odd, oddReflection]
      rw [hRx, sub_self]
    · have h1 : HasFDerivAt h (0 : Euc d →L[ℝ] ℝ) x :=
        (hh_grad_zero x hx0) ▸ (hh_c1.differentiable le_rfl x).hasFDerivAt
      have h2 : HasFDerivAt (fun y : Euc d => h (R y))
          ((0 : Euc d →L[ℝ] ℝ).comp R.toContinuousLinearMap) x := by
        have hRx_fd : HasFDerivAt h (0 : Euc d →L[ℝ] ℝ) (R x) := by rwa [hRx]
        exact hRx_fd.comp x R.toContinuousLinearMap.hasFDerivAt
      have hdiff : HasFDerivAt h_odd (0 : Euc d →L[ℝ] ℝ) x := by
        simpa [h_odd, oddReflection] using h1.sub h2
      exact hdiff.fderiv
  have hh_c2_and_harm_pos : ∀ x : Euc d, 0 < ⟪n, x⟫ → ContDiffAt ℝ 2 h x ∧ laplacian h x = 0 := by
    intro x hx
    have hwx : ContDiffAt ℝ 2 w x := hw_c2_pos.contDiffAt (hHpos_open.mem_nhds hx)
    refine ⟨hwx.sub (contDiffAt_halfSpaceModel_pos hx),
      laplacian_sub_halfSpaceModel_eq_zero hn hx hwx (hlap x hx)⟩
  have hh_odd_off : ∀ x : Euc d, ⟪n, x⟫ ≠ 0 → ContDiffAt ℝ 2 h_odd x ∧ laplacian h_odd x = 0 := by
    intro x hxne
    rcases lt_or_gt_of_ne hxne with hx_neg | hx_pos
    · have hRx_pos : 0 < ⟪n, R x⟫ := by
        rw [inner_hyperplaneReflection]
        linarith
      have hev : h_odd =ᶠ[𝓝 x] (fun y : Euc d => -(h (R y))) := by
        filter_upwards [hHneg_open.mem_nhds hx_neg] with y hy
        exact hh_odd_neg y hy
      have hhRx := hh_c2_and_harm_pos (R x) hRx_pos
      have hcomp_c2 : ContDiffAt ℝ 2 (fun y : Euc d => h (R y)) x :=
        hhRx.1.comp x R.toContinuousLinearMap.contDiff.contDiffAt
      have hc2_x : ContDiffAt ℝ 2 h_odd x := hcomp_c2.neg.congr_of_eventuallyEq hev
      have hlap_x : laplacian h_odd x = 0 := by
        have hlap_eq : laplacian h_odd x = laplacian (fun y : Euc d => -(h (R y))) x := by
          unfold laplacian
          refine Finset.sum_congr rfl fun i _ => ?_
          set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
          have h1 : (fun y : Euc d => fderiv ℝ h_odd y ei) =ᶠ[𝓝 x]
              (fun y : Euc d => fderiv ℝ (fun z => -(h (R z))) y ei) := by
            filter_upwards [hev.eventuallyEq_nhds] with y hy
            rw [hy.fderiv_eq]
          rw [h1.fderiv_eq]
        rw [hlap_eq]
        have hneg_eq : (fun y : Euc d => -(h (R y))) = fun y => (-1 : ℝ) * h (R y) := by
          ext y; ring
        rw [hneg_eq, laplacian_const_mul (-1) hcomp_c2,
          laplacian_comp_linearIsometryEquiv R hhRx.1, hhRx.2, mul_zero]
      exact ⟨hc2_x, hlap_x⟩
    · have hev : h_odd =ᶠ[𝓝 x] h := by
        filter_upwards [hHpos_open.mem_nhds hx_pos] with y hy
        exact hh_odd_pos y hy
      have hhx := hh_c2_and_harm_pos x hx_pos
      have hc2_x : ContDiffAt ℝ 2 h_odd x := hhx.1.congr_of_eventuallyEq hev
      have hlap_x : laplacian h_odd x = 0 := by
        have hlap_eq : laplacian h_odd x = laplacian h x := by
          unfold laplacian
          refine Finset.sum_congr rfl fun i _ => ?_
          set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
          have h1 : (fun y : Euc d => fderiv ℝ h_odd y ei) =ᶠ[𝓝 x]
              (fun y : Euc d => fderiv ℝ h y ei) := by
            filter_upwards [hev.eventuallyEq_nhds] with y hy
            rw [hy.fderiv_eq]
          rw [h1.fderiv_eq]
        rw [hlap_eq, hhx.2]
      exact ⟨hc2_x, hlap_x⟩
  exact ⟨hh_odd_c1, hh_odd_symm, hh_odd_pos, hh_odd_neg, hh_odd_plane, hh_odd_off⟩

/--
Helper: if `g : ℝ → ℝ` is continuous on `[0, t]` (`t > 0`) and has derivative `0` everywhere on
`(0, t)`, then `g t = g 0`.
-/
private lemma eq_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousOn g (Set.Icc 0 t))
    (hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g 0 s) :
    g t = g 0 := by
  rcases exists_hasDerivAt_eq_slope g (fun _ => 0) ht hcont hderiv with ⟨ξ, _, hslope⟩
  rw [sub_zero] at hslope
  have hzero : (g t - g 0) / t = 0 := hslope.symm
  have hsub : g t - g 0 = 0 := (div_eq_zero_iff.mp hzero).resolve_right ht.ne'
  linarith

/--
**1D Normal-Profile Uniqueness for the CKS Half-Space Equation (`halfSpace_normal_profile_unique`)**:
If `n : Euc d` is a unit vector (`‖n‖ = 1`), `w x = f ⟪n, x⟫` for a `C¹` profile `f : ℝ → ℝ`
vanishing on `(-∞, 0]` that is `C²` on `(0, ∞)`, and `laplacian w x = -1` for all `x` with
`0 < ⟪n, x⟫`, then `w = halfSpaceModel n` identically on `Euc d`.
-/
theorem halfSpace_normal_profile_unique {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1)
    {w : Euc d → ℝ} {f : ℝ → ℝ}
    (hw_prof : ∀ x : Euc d, w x = f ⟪n, x⟫)
    (hf_c1 : ContDiff ℝ 1 f)
    (hf_nonpos : ∀ t : ℝ, t ≤ 0 → f t = 0)
    (hf_c2_pos : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ)))
    (hlap : ∀ x : Euc d, 0 < ⟪n, x⟫ → laplacian w x = -1) :
    w = halfSpaceModel n := by
  have hw_fun : w = fun x : Euc d => f ⟪n, x⟫ := funext hw_prof
  -- Step 1: Compute the first Fréchet derivative of `w` globally.
  have hfd_w : ∀ y : Euc d, fderiv ℝ w y = (deriv f ⟪n, y⟫) • innerSL ℝ n := by
    intro y
    have hf_d : HasDerivAt f (deriv f ⟪n, y⟫) ⟪n, y⟫ :=
      (hf_c1.differentiable le_rfl ⟪n, y⟫).hasDerivAt
    have hcomp : HasFDerivAt w ((deriv f ⟪n, y⟫) • innerSL ℝ n) y := by
      rw [hw_fun]
      exact hf_d.comp_hasFDerivAt y (innerSL ℝ n).hasFDerivAt
    exact hcomp.fderiv
  -- Step 2: Deduce `deriv (deriv f) t = -1` for every `t > 0` from `laplacian w (t • n) = -1`.
  have hf''_pos : ∀ t : ℝ, 0 < t → HasDerivAt (deriv f) (-1) t := by
    intro t ht
    have hf_c2_at : ContDiffAt ℝ 2 f t := hf_c2_pos.contDiffAt (isOpen_Ioi.mem_nhds ht)
    have hderiv_c1 : ContDiffAt ℝ 1 (deriv f) t := by
      have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ f) t := hf_c2_at.fderiv_right (m := 1) (by norm_num)
      have heq : deriv f = fun s => fderiv ℝ f s 1 := by
        ext s
        exact (fderiv_deriv (f := f) (x := s)).symm
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp t hfd1
    have hderiv_diff : DifferentiableAt ℝ (deriv f) t := hderiv_c1.differentiableAt (by norm_num)
    set x : Euc d := t • n
    have hinner_x : ⟪n, x⟫ = t := by
      dsimp only [x]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    have hlap_x : laplacian w x = -1 := hlap x (by rwa [hinner_x])
    have hlap_eval : laplacian w x = deriv (deriv f) t := by
      unfold laplacian
      have hterm : ∀ i : Fin d,
          fderiv ℝ (fun y : Euc d => fderiv ℝ w y (EuclideanSpace.single i (1 : ℝ))) x
            (EuclideanSpace.single i (1 : ℝ)) = deriv (deriv f) t * (n i) ^ 2 := by
        intro i
        set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
        have hinner_ei : ⟪n, ei⟫ = n i := by
          dsimp only [ei]
          rw [EuclideanSpace.inner_single_right]
          simp
        have hfun_i : (fun y : Euc d => fderiv ℝ w y ei) = fun y => deriv f ⟪n, y⟫ * n i := by
          ext y
          rw [hfd_w y]
          simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul, hinner_ei]
        rw [hfun_i]
        have hd_at : HasDerivAt (deriv f) (deriv (deriv f) t) ⟪n, x⟫ := by
          rw [hinner_x]
          exact hderiv_diff.hasDerivAt
        have hcomp : HasFDerivAt (fun y : Euc d => deriv f ⟪n, y⟫ * n i)
            ((deriv (deriv f) t • innerSL ℝ n).smulRight (n i)) x := by
          have h1 := hd_at.comp_hasFDerivAt x (innerSL ℝ n).hasFDerivAt
          have h2 := h1.mul_const (n i)
          convert h2 using 1
          ext v
          simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
            innerSL_apply, smul_eq_mul]
          ring
        rw [hcomp.fderiv]
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
          innerSL_apply, smul_eq_mul, hinner_ei]
        ring
      calc
        (∑ i : Fin d,
            fderiv ℝ (fun y : Euc d => fderiv ℝ w y (EuclideanSpace.single i (1 : ℝ))) x
              (EuclideanSpace.single i (1 : ℝ)))
            = ∑ i : Fin d, deriv (deriv f) t * (n i) ^ 2 :=
              Finset.sum_congr rfl fun i _ => hterm i
        _ = deriv (deriv f) t * ∑ i : Fin d, (n i) ^ 2 := by rw [← Finset.mul_sum]
        _ = deriv (deriv f) t * ‖n‖ ^ 2 := by
              congr 1
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Real.norm_eq_abs, sq_abs]
        _ = deriv (deriv f) t := by rw [hn]; ring
    have hval : deriv (deriv f) t = -1 := by linarith
    exact hval ▸ hderiv_diff.hasDerivAt
  -- Step 3: Show `f 0 = 0` and `deriv f 0 = 0`.
  have hf0 : f 0 = 0 := hf_nonpos 0 le_rfl
  have hf'0 : deriv f 0 = 0 := by
    have h1 : HasDerivWithinAt f (deriv f 0) (Set.Iic (0 : ℝ)) 0 :=
      (hf_c1.differentiable le_rfl 0).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt f 0 (Set.Iic (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs => hf_nonpos s hs) hf0
    have hu : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) 0 :=
      uniqueDiffOn_Iic (0 : ℝ) 0 Set.right_mem_Iic
    rw [← h1.derivWithin hu, h2.derivWithin hu]
  -- Step 4: Integrate `f''(t) = -1` twice on `[0, ∞)`.
  have hf'_eq : ∀ t : ℝ, 0 < t → deriv f t = -t := by
    intro t ht
    let g₁ : ℝ → ℝ := fun s => deriv f s + s
    have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 t) :=
      ((hf_c1.continuous_deriv le_rfl).add continuous_id).continuousOn
    have hg₁_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g₁ 0 s := by
      intro s hs
      have hsum := (hf''_pos s hs.1).add (hasDerivAt_id s)
      simpa [g₁] using hsum
    have hconst := eq_of_hasDerivAt_zero_Ioo ht hg₁_cont hg₁_deriv
    dsimp only [g₁] at hconst
    rw [hf'0, add_zero] at hconst
    linarith
  have hf_eq : ∀ t : ℝ, 0 < t → f t = -(1 / 2 : ℝ) * t ^ 2 := by
    intro t ht
    let g₂ : ℝ → ℝ := fun s => f s + (1 / 2 : ℝ) * s ^ 2
    have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 t) :=
      (hf_c1.continuous.add (continuous_const.mul (continuous_pow 2))).continuousOn
    have hg₂_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt g₂ 0 s := by
      intro s hs
      have hf_s : HasDerivAt f (-s) s := (hf'_eq s hs.1) ▸ (hf_c1.differentiable le_rfl s).hasDerivAt
      have hsq_s : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * u ^ 2) s s := by
        have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        convert hp.const_mul (1 / 2 : ℝ) using 1
        ring
      have hsum := hf_s.add hsq_s
      simpa [g₂] using hsum
    have hconst := eq_of_hasDerivAt_zero_Ioo ht hg₂_cont hg₂_deriv
    dsimp only [g₂] at hconst
    rw [hf0] at hconst
    linarith
  -- Step 5: Assemble the global identity `w = halfSpaceModel n`.
  ext x
  rw [hw_prof x]
  unfold halfSpaceModel
  rcases le_or_gt ⟪n, x⟫ 0 with hle | hgt
  · rw [hf_nonpos _ hle, max_eq_left hle]
    ring
  · rw [hf_eq _ hgt, max_eq_right hgt.le]

/--
**CKS Half-Space Uniqueness Under Tangential Translation Invariance (`cks_halfSpace_uniqueness`)**:
If `n : Euc d` is a unit vector (`‖n‖ = 1`) and `w : Euc d → ℝ` is globally `C¹`, vanishes on the
closed nonpositive half-space `{x | ⟪n, x⟫ ≤ 0}`, is `C²` and solves `laplacian w x = -1` on the
open positive half-space `{x | 0 < ⟪n, x⟫}`, and is invariant under translations parallel to the
hyperplane `nᗮ` (`∀ x v, ⟪n, v⟫ = 0 → w (x + v) = w x`), then `w = halfSpaceModel n` identically
on `Euc d`.
-/
theorem cks_halfSpace_uniqueness {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1)
    {w : Euc d → ℝ}
    (hw_c1 : ContDiff ℝ 1 w)
    (hw_nonpos : ∀ x : Euc d, ⟪n, x⟫ ≤ 0 → w x = 0)
    (hw_c2_pos : ContDiffOn ℝ 2 w {x : Euc d | 0 < ⟪n, x⟫})
    (hlap : ∀ x : Euc d, 0 < ⟪n, x⟫ → laplacian w x = -1)
    (htang : ∀ x v : Euc d, ⟪n, v⟫ = 0 → w (x + v) = w x) :
    w = halfSpaceModel n := by
  let f : ℝ → ℝ := fun t => w (t • n)
  have hline_inner : ∀ t : ℝ, ⟪n, t • n⟫ = t := fun t => by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hw_prof : ∀ x : Euc d, w x = f ⟪n, x⟫ := by
    intro x
    set v : Euc d := x - ⟪n, x⟫ • n
    have hv_orth : ⟪n, v⟫ = 0 := by
      dsimp only [v]
      rw [inner_sub_right, hline_inner, sub_self]
    have hx_split : ⟪n, x⟫ • n + v = x := by dsimp only [v]; abel
    have h1 := htang (⟪n, x⟫ • n) v hv_orth
    rw [hx_split] at h1
    exact h1
  have hline_smooth : ContDiff ℝ 2 (fun t : ℝ => t • n) :=
    contDiff_id.smul contDiff_const
  have hf_c1 : ContDiff ℝ 1 f := hw_c1.comp (hline_smooth.of_le (by norm_num))
  have hf_nonpos : ∀ t : ℝ, t ≤ 0 → f t = 0 := fun t ht =>
    hw_nonpos (t • n) (by rwa [hline_inner])
  have hf_c2_pos : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ)) := by
    refine hw_c2_pos.comp hline_smooth.contDiffOn ?_
    intro t ht
    change 0 < ⟪n, t • n⟫
    rwa [hline_inner]
  exact halfSpace_normal_profile_unique hn hw_prof hf_c1 hf_nonpos hf_c2_pos hlap

/--
Exact Fréchet derivative of a symmetric quadratic form `q(x) = ⟪x, A x⟫`:
`HasFDerivAt (fun y => ⟪y, A y⟫) ((2 : ℝ) • innerSL ℝ (A x)) x`.
-/
theorem hasFDerivAt_symmetric_quadraticForm {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    (hA_symm : ∀ x y : Euc d, ⟪A x, y⟫ = ⟪x, A y⟫) (x : Euc d) :
    HasFDerivAt (fun y : Euc d => ⟪y, A y⟫) ((2 : ℝ) • innerSL ℝ (A x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  have hA1_pos : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
  refine ⟨c / (‖A‖ + 1), div_pos hc hA1_pos, ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hdiff : ⟪x + h, A (x + h)⟫ - ⟪x, A x⟫ - ((2 : ℝ) • innerSL ℝ (A x)) h = ⟪h, A h⟫ := by
    simp only [map_add, inner_add_left, inner_add_right, ContinuousLinearMap.smul_apply,
      innerSL_apply, smul_eq_mul]
    rw [← hA_symm x h, real_inner_comm h (A x)]
    ring
  rw [hdiff, Real.norm_eq_abs]
  have h1 : |⟪h, A h⟫| ≤ ‖h‖ * ‖A h‖ := abs_real_inner_le_norm h (A h)
  have h2 : ‖A h‖ ≤ ‖A‖ * ‖h‖ := A.le_opNorm h
  have hnn : 0 ≤ ‖h‖ := norm_nonneg h
  have h3 : ‖h‖ * ‖A h‖ ≤ (‖A‖ + 1) * ‖h‖ * ‖h‖ := by nlinarith
  have h4 : (‖A‖ + 1) * ‖h‖ ≤ c := by
    have hmul := mul_le_mul_of_nonneg_left hh.le hA1_pos.le
    have hsimp : (‖A‖ + 1) * (c / (‖A‖ + 1)) = c := by field_simp [hA1_pos.ne']
    linarith
  nlinarith

/-- Exact `fderiv` of a symmetric quadratic form `q(x) = ⟪x, A x⟫`. -/
theorem fderiv_symmetric_quadraticForm {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    (hA_symm : ∀ x y : Euc d, ⟪A x, y⟫ = ⟪x, A y⟫) (x : Euc d) :
    fderiv ℝ (fun y : Euc d => ⟪y, A y⟫) x = (2 : ℝ) • innerSL ℝ (A x) :=
  (hasFDerivAt_symmetric_quadraticForm hA_symm x).fderiv

/--
Exact constant Laplacian of a symmetric quadratic form `q(x) = ⟪x, A x⟫`:
`laplacian (fun y => ⟪y, A y⟫) x = 2 * ∑ i : Fin d, ⟪A e_i, e_i⟫`.
-/
theorem laplacian_symmetric_quadraticForm {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    (hA_symm : ∀ x y : Euc d, ⟪A x, y⟫ = ⟪x, A y⟫) (x : Euc d) :
    laplacian (fun y : Euc d => ⟪y, A y⟫) x =
      2 * ∑ i : Fin d, ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫ := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hfun :
      (fun y : Euc d => fderiv ℝ (fun z : Euc d => ⟪z, A z⟫) y ei) =
      fun y : Euc d => ((2 : ℝ) • innerSL ℝ (A ei)) y := by
    ext y
    rw [fderiv_symmetric_quadraticForm hA_symm y]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]
    rw [hA_symm y ei, real_inner_comm (A ei) y]
  rw [hfun]
  have hfd : HasFDerivAt (fun y : Euc d => ((2 : ℝ) • innerSL ℝ (A ei)) y)
      ((2 : ℝ) • innerSL ℝ (A ei)) x :=
    ((2 : ℝ) • innerSL ℝ (A ei)).hasFDerivAt
  rw [hfd.fderiv]
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul]

/--
**General Quadratic-Form Half-Space Uniqueness (`cks_quadratic_form_halfSpace_unique`)**:
If `A : Euc d →L[ℝ] Euc d` is symmetric (`∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫`), `n : Euc d` is a unit
vector (`‖n‖ = 1`), the gradient of `q(x) = ⟪x, A x⟫` vanishes on the hyperplane
`{x | ⟪n, x⟫ = 0}` (which automatically implies `q(x) = 0` on `{x | ⟪n, x⟫ = 0}`), and
`laplacian q x = -1` on `{x | 0 < ⟪n, x⟫}`, then:
1. `∀ x : Euc d, ⟪x, A x⟫ = -(1 / 2 : ℝ) * ⟪n, x⟫ ^ 2`, and
2. `∀ x : Euc d, 0 < ⟪n, x⟫ → ⟪x, A x⟫ = halfSpaceModel n x`.
-/
theorem cks_quadratic_form_halfSpace_unique {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    {n : Euc d} (hn : ‖n‖ = 1)
    (hA_symm : ∀ x y : Euc d, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hgrad : ∀ x : Euc d, ⟪n, x⟫ = 0 → fderiv ℝ (fun y : Euc d => ⟪y, A y⟫) x = 0)
    (hlap : ∀ x : Euc d, 0 < ⟪n, x⟫ → laplacian (fun y : Euc d => ⟪y, A y⟫) x = -1) :
    (∀ x : Euc d, ⟪x, A x⟫ = -(1 / 2 : ℝ) * ⟪n, x⟫ ^ 2) ∧
    (∀ x : Euc d, 0 < ⟪n, x⟫ → ⟪x, A x⟫ = halfSpaceModel n x) := by
  -- Step 1: `A v = 0` for all `v ⊥ n`.
  have hA_orth : ∀ v : Euc d, ⟪n, v⟫ = 0 → A v = 0 := by
    intro v hv
    have hfd0 := hgrad v hv
    rw [fderiv_symmetric_quadraticForm hA_symm v] at hfd0
    have happ := congrArg (fun L : Euc d →L[ℝ] ℝ => L (A v)) hfd0
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul,
      ContinuousLinearMap.zero_apply, real_inner_self_eq_norm_sq] at happ
    have hnorm0 : ‖A v‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  -- Step 2: By symmetry, `A n = c • n` with `c = ⟪n, A n⟫`.
  set c : ℝ := ⟪n, A n⟫
  have hAn : A n = c • n := by
    set w : Euc d := A n - c • n
    have hw_orth : ⟪n, w⟫ = 0 := by
      dsimp only [w, c]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
        sub_self]
    have hAw : A w = 0 := hA_orth w hw_orth
    have hw_inner_An : ⟪w, A n⟫ = 0 := by
      rw [← hA_symm w n, hAw, inner_zero_left]
    have hww : ⟪w, w⟫ = 0 := by
      calc
        ⟪w, w⟫ = ⟪w, A n - c • n⟫ := rfl
        _ = ⟪w, A n⟫ - c * ⟪w, n⟫ := by rw [inner_sub_right, inner_smul_right]
        _ = 0 := by rw [hw_inner_An, real_inner_comm n w, hw_orth, mul_zero, sub_zero]
    have hw0 : w = 0 := inner_self_eq_zero.mp hww
    exact sub_eq_zero.mp hw0
  -- Step 3: For every `x`, `A x = (c * ⟪n, x⟫) • n` and `⟪x, A x⟫ = c * ⟪n, x⟫ ^ 2`.
  have hAx : ∀ x : Euc d, A x = (c * ⟪n, x⟫) • n := by
    intro x
    set v : Euc d := x - ⟪n, x⟫ • n
    have hv_orth : ⟪n, v⟫ = 0 := by
      dsimp only [v]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
        sub_self]
    have hx_split : x = ⟪n, x⟫ • n + v := by dsimp only [v]; abel
    conv_lhs => rw [hx_split]
    rw [map_add, _root_.map_smul, hA_orth v hv_orth, add_zero, hAn, smul_smul, mul_comm]
  -- Step 4: Determine `c = -1 / 2` from `laplacian q n = -1`.
  have hnn_pos : 0 < ⟪n, n⟫ := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hlap_n : laplacian (fun y : Euc d => ⟪y, A y⟫) n = -1 := hlap n hnn_pos
  have hlap_val : laplacian (fun y : Euc d => ⟪y, A y⟫) n = 2 * c := by
    rw [laplacian_symmetric_quadraticForm hA_symm n]
    have hsum : (∑ i : Fin d,
        ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫) = c := by
      have hterm : ∀ i : Fin d,
          ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫ =
            c * (n i) ^ 2 := by
        intro i
        rw [hAx (EuclideanSpace.single i (1 : ℝ)), real_inner_smul_left,
          EuclideanSpace.inner_single_right]
        simp only [conj_trivial, one_mul, sq]
        ring
      calc
        (∑ i : Fin d,
            ⟪A (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫)
            = ∑ i : Fin d, c * (n i) ^ 2 := Finset.sum_congr rfl fun i _ => hterm i
        _ = c * ∑ i : Fin d, (n i) ^ 2 := by rw [← Finset.mul_sum]
        _ = c * ‖n‖ ^ 2 := by
              congr 1
              rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Real.norm_eq_abs, sq_abs]
        _ = c := by rw [hn]; ring
    rw [hsum]
  have hc : c = -(1 / 2 : ℝ) := by linarith
  have hq_all : ∀ x : Euc d, ⟪x, A x⟫ = -(1 / 2 : ℝ) * ⟪n, x⟫ ^ 2 := by
    intro x
    rw [hAx x, inner_smul_right, real_inner_comm x n, hc]
    ring
  refine ⟨hq_all, fun x hx => ?_⟩
  rw [hq_all x]
  unfold halfSpaceModel
  rw [max_eq_right hx.le]

end CKSHalfSpaceUniqueness

/-! ## Section 4: Blow-Up Flatness Limit & Fractal Non-Flatness Contradiction -/

section BlowupFlatnessContradiction

/--
**Half-Space Blow-Up Limit Forces Asymptotic Flatness Along the Sequence
(`cks_blowup_nonflat_contradiction_of_halfSpace_limit`)**:
If `n : Euc d` is a unit vector (`‖n‖ = 1`), `r : ℕ → ℝ` is a sequence of positive scales, and
the rescaled boundaries `rescaleSet (frontier Ω) p₀ (r k)` converge inside `Metric.ball 0 1`
to the flat hyperplane `{x | ⟪n, x⟫ = 0}` in the `L^∞` slab sense
(`∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ rescaleSet (frontier Ω) p₀ (r k) ∩ Metric.ball 0 1, |⟪n, x⟫| ≤ ε`),
then `frontier Ω` is eventually `ε`-flat at `(p₀, r k)` for every `ε > 0`.
-/
theorem cks_blowup_nonflat_contradiction_of_halfSpace_limit {d : ℕ}
    {Ω : Set (Euc d)} {p₀ n : Euc d} (hn : ‖n‖ = 1)
    {r : ℕ → ℝ} (hr : ∀ k : ℕ, 0 < r k)
    (hconv : ∀ ε > 0, ∀ᶠ k in atTop,
      ∀ x ∈ rescaleSet (frontier Ω) p₀ (r k) ∩ Metric.ball (0 : Euc d) 1,
        |⟪n, x⟫| ≤ ε) :
    ∀ ε > 0, ∀ᶠ k in atTop, IsFlatAt (frontier Ω) p₀ (r k) ε := by
  intro ε hε
  filter_upwards [hconv ε hε] with k hk
  rw [isFlatAt_rescaleSet_iff (hr k)]
  refine ⟨n, hn, ?_⟩
  intro x hx
  unfold hyperplaneDist
  rw [sub_zero, mul_one]
  exact hk x hx

/--
**Contrapositive Blow-Up Obstruction Along Non-Flat Scales
(`cks_blowup_no_halfSpace_limit_along_nonflat_scales`)**:
Along any sequence of positive scales `r : ℕ → ℝ` where `IsFlatAt (frontier Ω) p₀ (r k) ε₀` fails
for a fixed tolerance `ε₀ > 0`, the rescaled boundaries `rescaleSet (frontier Ω) p₀ (r k)` cannot
converge inside `Metric.ball 0 1` to any flat hyperplane `{x | ⟪n, x⟫ = 0}` (`‖n‖ = 1`).
-/
theorem cks_blowup_no_halfSpace_limit_along_nonflat_scales {d : ℕ}
    {Ω : Set (Euc d)} {p₀ : Euc d}
    {r : ℕ → ℝ} (hr : ∀ k : ℕ, 0 < r k)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hnonflat : ∀ k : ℕ, ¬ IsFlatAt (frontier Ω) p₀ (r k) ε₀) :
    ¬ ∃ n : Euc d, ‖n‖ = 1 ∧
      ∀ ε > 0, ∀ᶠ k in atTop,
        ∀ x ∈ rescaleSet (frontier Ω) p₀ (r k) ∩ Metric.ball (0 : Euc d) 1,
          |⟪n, x⟫| ≤ ε := by
  rintro ⟨n, hn, hconv⟩
  have hev := cks_blowup_nonflat_contradiction_of_halfSpace_limit hn hr hconv ε₀ hε₀
  rcases Filter.eventually_atTop.mp hev with ⟨K, hK⟩
  exact hnonflat K (hK K le_rfl)

/--
**Fractal Boundary Blow-Up Sequence Without Any Flat Hyperplane Limit
(`hasFractalBoundary_exists_nonflat_scale_seq_no_halfSpace_limit`)**:
For every dimension `d ≥ 2` and every domain `Ω : Set (Euc d)` with `HasFractalBoundary Ω`,
there exist a boundary point `p₀ ∈ frontier Ω`, a flatness obstruction `ε₀ > 0`, and a sequence
of positive scales `r : ℕ → ℝ` with `Tendsto r atTop (𝓝 0)` such that `IsFlatAt (frontier Ω) p₀ (r k) ε₀`
fails for every `k` and NO subsequence `r ∘ φ` (`StrictMono φ`) can have
`rescaleSet (frontier Ω) p₀ (r (φ k))` converge in `Metric.ball 0 1` to any flat hyperplane.
-/
theorem hasFractalBoundary_exists_nonflat_scale_seq_no_halfSpace_limit {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hfrac : HasFractalBoundary Ω) :
    ∃ (p₀ : Euc d) (ε₀ : ℝ) (r : ℕ → ℝ),
      p₀ ∈ frontier Ω ∧
      0 < ε₀ ∧
      (∀ k : ℕ, 0 < r k) ∧
      Tendsto r atTop (𝓝 (0 : ℝ)) ∧
      (∀ k : ℕ, ¬ IsFlatAt (frontier Ω) p₀ (r k) ε₀) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ ∃ n : Euc d, ‖n‖ = 1 ∧
          ∀ ε > 0, ∀ᶠ k in atTop,
            ∀ x ∈ rescaleSet (frontier Ω) p₀ (r (φ k)) ∩ Metric.ball (0 : Euc d) 1,
              |⟪n, x⟫| ≤ ε) := by
  rcases hasFractalBoundary_implies_exists_nonflat_point hd hfrac with
    ⟨p₀, hp₀, ε₀, hε₀, hfail⟩
  have hex : ∀ k : ℕ, ∃ rk ∈ Set.Ioo (0 : ℝ) (1 / ((k + 1 : ℕ) : ℝ)),
      ¬ IsFlatAt (frontier Ω) p₀ rk ε₀ := fun k =>
    hfail (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)
  choose r hr_mem hr_nf using hex
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k => (hr_mem k).1
  have hr_tendsto : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    have hupper : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [one_div, Nat.cast_add, Nat.cast_one] using tendsto_inv_atTop_zero.comp h1
    exact squeeze_zero (fun k => (hr_pos k).le) (fun k => (hr_mem k).2.le) hupper
  refine ⟨p₀, ε₀, r, hp₀, hε₀, hr_pos, hr_tendsto, hr_nf, ?_⟩
  intro φ _
  exact cks_blowup_no_halfSpace_limit_along_nonflat_scales
    (fun k => hr_pos (φ k)) hε₀ (fun k => hr_nf (φ k))

end BlowupFlatnessContradiction

end PompeiuMathlib
