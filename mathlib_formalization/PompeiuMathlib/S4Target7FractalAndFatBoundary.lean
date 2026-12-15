import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S4DiskPolynomialInverseLaplacian
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# S4 Module: Advancing Part I Target 7 (`Target_FractalBoundaryExclusion`) —
# Fat-Boundary Exclusion (G7.1), Subharmonic Quadratic Non-Degeneracy (G7.2),
# Jones `β_∞` Flatness–Hausdorff Dimension Bridge (G7.3a) & Cone-Positivity Barrier (G7.3b)

This module formalizes four core analytic pillars of the minimal-boundary-regularity /
fractal-boundary exclusion pipeline (Monograph Theorems G7.1, G7.2, G7.3 & Lemma G7.3a) directly
over Mathlib 4's genuine `ℝ`, `Euc d = EuclideanSpace ℝ (Fin d)`, `laplacian`,
`MeasureTheory.volume`, and Hausdorff dimension `dimH`:

1. **Theorem G7.1 — Fat-Boundary Lebesgue-Density Exclusion**
   (`density_one_point_hits_directional_ball`,
   `c2_zero_on_set_deriv_and_laplacian_zero_at_density_point`,
   `fat_boundary_no_c2_helmholtz`, `fat_boundary_contradiction`,
   `fat_frontier_no_c2_helmholtz_rhs_neg_one`):
   - At any Lebesgue density-1 point `p ∈ S` (`volume (S ∩ closedBall p R) / volume (closedBall p R) → 1`),
     for every unit direction `e` and tolerance `ε > 0`, every sufficiently small off-center ball
     `Metric.ball (p + r • e) (ε * r)` must intersect `S`.
   - Consequently, any `C²` function `v` vanishing on a measurable set `S` of positive Lebesgue
     measure (`0 < volume S`, e.g. the boundary `frontier Ω` of an Osgood fat Jordan domain) must
     satisfy `v p = 0`, `fderiv ℝ v p = 0`, AND `laplacian v p = 0` at a density point `p ∈ S`.
   - In particular, no `C²` function vanishing on a positive-measure boundary `S` can solve
     `Δv + μv = -1` (or `|Δv + μv| ≥ c > 0`) on `S`.

2. **Theorem G7.2 — Unconditional Subharmonic Quadratic Non-Degeneracy**
   (`isLocalMax_laplacian_nonpos`, `subharmonic_max_on_frontier`,
   `superharmonic_min_on_frontier`, `laplacian_norm_sub_sq`,
   `subharmonic_quadratic_nondegeneracy`, `subharmonic_quadratic_nondegeneracy_sharp`):
   - Proves the interior maximum Laplacian non-positivity lemma `IsLocalMax h x₀ → Δh(x₀) ≤ 0`
     and the strict subharmonic/superharmonic maximum/minimum principles on bounded open sets.
   - Proves Monograph Theorem G7.2's quadratic non-degeneracy directly via the auxiliary
     subharmonic test function `h(x) = w(x) - (c₀ / (4 d)) * ‖x - y‖²`: any `C²` function `w`
     with `Δw ≥ c₀ > 0` on `Ω ∩ B(y, r/2)`, `w ≤ 0` on `∂Ω`, and `w(y) > 0` attains
     `w(z) ≥ (c₀ / (16 d)) * r²` at some `z ∈ ∂B(y, r/2)` (and sharp `(c₀ / (8 d)) * r²`
     when `Δw > c₀`, or under compactness on `closure (Ω ∩ B(y, r/2)) ∩ ∂B(y, r/2)`).

3. **Theorem G7.3a — Jones `β_∞` Flatness–Hausdorff Dimension Bridge Directly Over `dimH`**
   (`hyperplaneDist`, `IsFlatAt`, `dimH_le_pred_of_everywhere_asymptotically_flat`,
   `hasFractalBoundary_implies_exists_nonflat_point`):
   - Defines Peter Jones's `L^∞` hyperplane flatness predicate `IsFlatAt Γ p₀ r ε` in `Euc d`.
   - Proves by an explicit iterated orthogonal-hyperplane grid covering and Mathlib's
     `hausdorffMeasure_le_liminf_sum` that any set `Γ ⊂ ℝ^d` (`d ≥ 2`) which is everywhere
     asymptotically flat has Hausdorff dimension `dimH Γ ≤ d - 1`.
   - Deduces the unconditional flagship contrapositive directly over `CoreDefinitions.HasFractalBoundary`:
     every domain `Ω ⊂ ℝ^d` (`d ≥ 2`) with `HasFractalBoundary Ω` (`dimH (frontier Ω) > d - 1`)
     possesses a genuine Jones `β_∞` non-flat boundary point `p₀ ∈ frontier Ω` where flatness fails
     at arbitrarily small scales for a fixed tolerance `ε₀ > 0`.

4. **Theorem G7.3b — Real-Space Cone-Positivity Barrier**
   (`dirDeriv`, `cone_positivity_barrier_real`, `cone_positivity_barrier_from_pde`):
   - Formalizes Monograph §5.3's directional barrier
     `h̃(x) = 4 ∂_e w_j(x) - w_j(x) + (1 / (4 d)) ‖x - x₀‖²` on `Ω_j ∩ B(0, 1/2)`, deriving
     `0 ≤ 4 ∂_e w_j(x₀) - w_j(x₀)` via the strict superharmonic minimum principle both directly
     and from the PDE + boundary smallness estimates.

## References
- P. W. Jones (1990), *Rectifiable sets and the traveling salesman problem*,
  Invent. Math. 102, 1–15 (Jones `β_∞` flatness numbers).
- P. Mattila (1995), *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press (Hausdorff dimension covering estimates).
- L. A. Caffarelli, L. Karp, H. Shahgholian (2000), *Regularity of a free boundary with
  application to the Pompeiu problem*, Ann. of Math. 151, 269–292.
- H. Shahgholian (2003), *C^{1,1} regularity in semilinear elliptic problems*,
  Comm. Pure Appl. Math. 56, 278–281.
- D. Kinderlehrer & L. Nirenberg (1977), *Regularity in free boundary problems*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 4, 373–391.
- Monograph Theorems G7.1, G7.2, G7.3 & Lemma G7.3a.

## Honest Scope Note (What Remains Open for Full Part I Target 7)
While this module unconditionally proves the Lebesgue-density fat-boundary exclusion (G7.1),
subharmonic quadratic non-degeneracy (G7.2), the Jones `β_∞` flatness–Hausdorff dimension
bridge `HasFractalBoundary Ω → ∃ non-flat point p₀ ∈ ∂Ω` (G7.3a), and the real-space
cone-positivity barrier (G7.3b), closing Part I **Target 7**
(`ChallengeSpecs.Target_FractalBoundaryExclusion`) completely still requires formalizing:
1. Spectral-synthesis / Williams potential construction yielding the unsigned free-boundary
   potential `v` (`Δv + μv = -1` in `Ω`, `v = 0` outside `Ω`) from `¬ HasPompeiuProperty Ω`
   on an arbitrary bounded domain without `C²` boundary regularity;
2. Optimal `C^{1,1}` growth estimates (Shahgholian 2003) and the full Caffarelli–Karp–Shahgholian
   (2000) unsigned free-boundary blow-up classification via Weiss's monotonicity formula
   (classifying homogeneous degree-2 global solutions into half-space quadratics and global
   polynomials);
3. Flatness-implies-`C^{1,α}` improvement and Kinderlehrer–Nirenberg (1977) real-analyticity of
   flat free-boundary components, linking the non-flat boundary point `p₀` produced by
   `hasFractalBoundary_implies_exists_nonflat_point` to a contradiction with `¬ HasPompeiuProperty Ω`.

All theorems in this file are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace ENNReal NNReal

/-! ## Section 1: Theorem G7.1 — Fat-Boundary Lebesgue-Density Exclusion -/

section FatBoundaryLebesgueDensity

/--
**Geometric Density-1 Directional Ball Hitting Lemma**:
If `p : Euc d` is a Lebesgue density-1 point of `S : Set (Euc d)`, meaning
`volume (S ∩ closedBall p R) / volume (closedBall p R) → 1` as `R → 0+`, then for every unit
vector `e : Euc d` (`‖e‖ = 1`) and every `ε > 0`, there exists `r₀ > 0` such that for all
`r ∈ Set.Ioo 0 r₀`, the off-center ball `Metric.ball (p + r • e) (ε * r)` intersects `S`.
-/
theorem density_one_point_hits_directional_ball {d : ℕ} {S : Set (Euc d)} {p : Euc d}
    (hdens : Tendsto
      (fun R : ℝ => volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R))
      (𝓝[>] 0) (𝓝 1))
    {e : Euc d} (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀, (S ∩ Metric.ball (p + r • e) (ε * r)).Nonempty := by
  have h1ε : 0 < 1 + ε := by linarith
  set c : ℝ≥0∞ := ENNReal.ofReal ((ε / (1 + ε)) ^ d)
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact ENNReal.ofReal_pos.mpr (pow_pos (div_pos hε h1ε) d)
  have hlt : (1 : ℝ≥0∞) < 1 + c := ENNReal.lt_add_right ENNReal.one_ne_top hc_pos.ne'
  have hadd : Tendsto
      (fun R : ℝ => volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R) + c)
      (𝓝[>] 0) (𝓝 (1 + c)) :=
    hdens.add tendsto_const_nhds
  have hev : ∀ᶠ R : ℝ in 𝓝[>] 0,
      (1 : ℝ≥0∞) < volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R) + c :=
    hadd.eventually (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨R₀, hR₀, hR_prop⟩
  refine ⟨R₀ / (1 + ε), div_pos hR₀ h1ε, ?_⟩
  intro r hr
  set R : ℝ := (1 + ε) * r
  have hR_pos : 0 < R := mul_pos h1ε hr.1
  have hR_lt : R < R₀ := by
    have h1 := (lt_div_iff₀ h1ε).mp hr.2
    dsimp only [R]
    linarith
  have hR_dist : dist R (0 : ℝ) < R₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hR_pos]
    exact hR_lt
  have hgt1 : (1 : ℝ≥0∞) < volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R) + c :=
    hR_prop hR_dist hR_pos
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : Metric.ball (p + r • e) (ε * r) ⊆ Metric.closedBall p R := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri : ‖x - p‖ ≤ ‖x - (p + r • e)‖ + ‖r • e‖ := by
      have heq : x - p = (x - (p + r • e)) + r • e := by abel
      calc
        ‖x - p‖ = ‖(x - (p + r • e)) + r • e‖ := by rw [heq]
        _ ≤ ‖x - (p + r • e)‖ + ‖r • e‖ := norm_add_le _ _
    have hre : ‖r • e‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, he, mul_one]
    dsimp only [R]
    linarith
  have hdisj : Disjoint (S ∩ Metric.closedBall p R) (Metric.ball (p + r • e) (ε * r)) := by
    rw [Set.disjoint_iff]
    intro x ⟨⟨hxS, _⟩, hxB⟩
    have hmem : x ∈ S ∩ Metric.ball (p + r • e) (ε * r) := ⟨hxS, hxB⟩
    rw [hempty] at hmem
    exact hmem
  have hunion_sub :
      (S ∩ Metric.closedBall p R) ∪ Metric.ball (p + r • e) (ε * r) ⊆ Metric.closedBall p R :=
    Set.union_subset Set.inter_subset_right hsub
  have hmeas_sum :
      volume (S ∩ Metric.closedBall p R) + volume (Metric.ball (p + r • e) (ε * r)) ≤
        volume (Metric.closedBall p R) := by
    rw [← measure_union hdisj measurableSet_ball]
    exact measure_mono hunion_sub
  have hV1_ne0 : volume (Metric.ball (0 : Euc d) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one))
  have hV1_neTop : volume (Metric.ball (0 : Euc d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hfin : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have hvol_small :
      volume (Metric.ball (p + r • e) (ε * r)) =
        ENNReal.ofReal ((ε * r) ^ d) * volume (Metric.ball (0 : Euc d) 1) := by
    rw [Measure.addHaar_ball_of_pos volume (p + r • e) (mul_pos hε hr.1), hfin]
  have hvol_big :
      volume (Metric.closedBall p R) =
        ENNReal.ofReal (R ^ d) * volume (Metric.ball (0 : Euc d) 1) := by
    rw [Measure.addHaar_closedBall volume p hR_pos.le, hfin]
  have hVR_ne0 : volume (Metric.closedBall p R) ≠ 0 := by
    rw [hvol_big]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hR_pos d)).ne' hV1_ne0
  have hVR_neTop : volume (Metric.closedBall p R) ≠ ⊤ := by
    rw [hvol_big]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV1_neTop
  have hratio :
      volume (Metric.ball (p + r • e) (ε * r)) / volume (Metric.closedBall p R) = c := by
    rw [hvol_small, hvol_big, ENNReal.mul_div_mul_right _ _ hV1_ne0 hV1_neTop]
    have hRpow_pos : 0 < R ^ d := pow_pos hR_pos d
    rw [← ENNReal.ofReal_div_of_pos hRpow_pos]
    congr 1
    rw [← div_pow]
    congr 1
    dsimp only [R]
    field_simp [hr.1.ne', h1ε.ne']
    ring
  have hdiv_le :
      volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R) + c ≤ 1 := by
    calc
      volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R) + c
          = volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R) +
              volume (Metric.ball (p + r • e) (ε * r)) / volume (Metric.closedBall p R) := by
            rw [hratio]
      _ = (volume (S ∩ Metric.closedBall p R) + volume (Metric.ball (p + r • e) (ε * r))) /
            volume (Metric.closedBall p R) := by
            rw [ENNReal.add_div]
      _ ≤ volume (Metric.closedBall p R) / volume (Metric.closedBall p R) :=
            ENNReal.div_le_div_right hmeas_sum _
      _ = 1 := ENNReal.div_self hVR_ne0 hVR_neTop
  exact not_lt_of_ge hdiv_le hgt1

/--
**Density-Point First-Derivative Vanishing Lemma**:
If `p ∈ S` is a Lebesgue density-1 point of `S : Set (Euc d)`, `v : Euc d → ℝ` is differentiable
at `p`, and `v` vanishes on `S`, then `fderiv ℝ v p = 0`.
-/
private lemma c2_zero_on_set_fderiv_zero_at_density_point {d : ℕ}
    {S : Set (Euc d)} {p : Euc d} {v : Euc d → ℝ}
    (hp : p ∈ S)
    (hdens : Tendsto
      (fun R : ℝ => volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R))
      (𝓝[>] 0) (𝓝 1))
    (hv : DifferentiableAt ℝ v p)
    (hzero : ∀ x ∈ S, v x = 0) :
    fderiv ℝ v p = 0 := by
  have hvp : v p = 0 := hzero p hp
  set L : Euc d →L[ℝ] ℝ := fderiv ℝ v p
  have hL_unit : ∀ e : Euc d, ‖e‖ = 1 → L e = 0 := by
    intro e he
    by_contra hne
    have hpos : 0 < |L e| := abs_pos.mpr hne
    set ε : ℝ := min (1 : ℝ) (|L e| / (4 + 2 * ‖L‖))
    have hdenom_pos : 0 < 4 + 2 * ‖L‖ := by
      have := norm_nonneg L
      linarith
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos hdenom_pos)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_bound : ε * (2 + ‖L‖) ≤ |L e| / 2 := by
      have h1 : ε ≤ |L e| / (4 + 2 * ‖L‖) := min_le_right _ _
      have h2 : 0 ≤ 2 + ‖L‖ := by linarith [norm_nonneg L]
      calc
        ε * (2 + ‖L‖) ≤ (|L e| / (4 + 2 * ‖L‖)) * (2 + ‖L‖) :=
          mul_le_mul_of_nonneg_right h1 h2
        _ = |L e| / 2 := by
          field_simp [hdenom_pos.ne']
          ring
    have hdiff : HasFDerivAt v L p := hv.hasFDerivAt
    have hlo := hdiff.isLittleO.bound hε_pos
    rw [Metric.eventually_nhds_iff] at hlo
    rcases hlo with ⟨δ, hδ, hδ_prop⟩
    rcases density_one_point_hits_directional_ball hdens he hε_pos with ⟨r₀, hr₀, hr_hit⟩
    set r : ℝ := min (r₀ / 2) (δ / (2 * (1 + ε)))
    have h1ε : 0 < 1 + ε := by linarith
    have hr_pos : 0 < r := lt_min (half_pos hr₀) (div_pos hδ (by linarith))
    have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    rcases hr_hit r ⟨hr_pos, hr_lt⟩ with ⟨x, hxS, hxB⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxB
    set h : Euc d := x - p
    have hdiff_h : ‖h - r • e‖ < ε * r := by
      have heq : h - r • e = x - (p + r • e) := by dsimp only [h]; abel
      rw [heq]
      exact hxB
    have hh_lt : ‖h‖ < (1 + ε) * r := by
      have htri : ‖h‖ ≤ ‖h - r • e‖ + ‖r • e‖ := by
        simpa [sub_add_cancel] using norm_add_le (h - r • e) (r • e)
      have hre : ‖r • e‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, he, mul_one]
      linarith
    have hx_dist : dist x p < δ := by
      rw [dist_eq_norm]
      have hr_le : r ≤ δ / (2 * (1 + ε)) := min_le_right _ _
      have hmul : (1 + ε) * r ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_left hr_le h1ε.le
        have heq : (1 + ε) * (δ / (2 * (1 + ε))) = δ / 2 := by
          field_simp [h1ε.ne']
          ring
        linarith
      linarith
    have hLh_bound : |L h| ≤ ε * ‖h‖ := by
      have h1 := hδ_prop hx_dist
      have hvx : v x = 0 := hzero x hxS
      have hsimp : v x - v p - L (x - p) = -(L h) := by
        rw [hvx, hvp]
        dsimp only [h]
        ring
      rw [hsimp, norm_neg, Real.norm_eq_abs] at h1
      exact h1
    have hL_re : r * |L e| ≤ |L h| + ‖L‖ * ‖r • e - h‖ := by
      have h1 : L (r • e) = L h + L (r • e - h) := by
        rw [← map_add]
        congr 1
        abel
      have h2 : |L (r • e)| = r * |L e| := by
        rw [_root_.map_smul, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
      have h3 : |L (r • e - h)| ≤ ‖L‖ * ‖r • e - h‖ := L.le_opNorm (r • e - h)
      calc
        r * |L e| = |L h + L (r • e - h)| := by rw [← h2, h1]
        _ ≤ |L h| + |L (r • e - h)| := abs_add_le _ _
        _ ≤ |L h| + ‖L‖ * ‖r • e - h‖ := add_le_add_left h3 _
    have hnorm_symm : ‖r • e - h‖ = ‖h - r • e‖ := norm_sub_rev (r • e) h
    have hfinal : r * |L e| ≤ r * (ε * (2 + ‖L‖)) := by
      have h1 : |L h| ≤ ε * ((1 + ε) * r) := hLh_bound.trans (mul_le_mul_of_nonneg_left hh_lt.le hε_pos.le)
      have h2 : ‖L‖ * ‖r • e - h‖ ≤ ‖L‖ * (ε * r) := by
        rw [hnorm_symm]
        exact mul_le_mul_of_nonneg_left hdiff_h.le (norm_nonneg L)
      have h3 : ε * (1 + ε) ≤ 2 * ε := by nlinarith
      nlinarith
    have hdiv : |L e| ≤ ε * (2 + ‖L‖) := le_of_mul_le_mul_left hfinal hr_pos
    linarith
  ext w
  simp only [ContinuousLinearMap.zero_apply]
  by_cases hw : w = 0
  · simp [hw]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hunit : ‖‖w‖⁻¹ • w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    have h0 := hL_unit (‖w‖⁻¹ • w) hunit
    rw [_root_.map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hwn.ne')

/--
**Density-Point Second-Order Vanishing Theorem**:
If `p ∈ S` is a Lebesgue density-1 point of `S : Set (Euc d)` and `v : Euc d → ℝ` is `C²` at `p`
(`ContDiffAt ℝ 2 v p`) and vanishes identically on `S` (`∀ x ∈ S, v x = 0`), then:
`v p = 0`, `fderiv ℝ v p = 0`, AND `laplacian v p = 0`.
-/
theorem c2_zero_on_set_deriv_and_laplacian_zero_at_density_point {d : ℕ}
    {S : Set (Euc d)} {p : Euc d} {v : Euc d → ℝ}
    (hp : p ∈ S)
    (hdens : Tendsto
      (fun R : ℝ => volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R))
      (𝓝[>] 0) (𝓝 1))
    (hv : ContDiffAt ℝ 2 v p)
    (hzero : ∀ x ∈ S, v x = 0) :
    v p = 0 ∧ fderiv ℝ v p = 0 ∧ laplacian v p = 0 := by
  have hvp : v p = 0 := hzero p hp
  have hfd_zero : fderiv ℝ v p = 0 :=
    c2_zero_on_set_fderiv_zero_at_density_point hp hdens (hv.differentiableAt (by norm_num)) hzero
  -- Step 2: Second Fréchet derivative quadratic form vanishes on all unit vectors, hence `Δv(p) = 0`.
  have hv1 : ContDiffAt ℝ 1 (fderiv ℝ v) p := hv.fderiv_right (m := 1) (by norm_num)
  set D2 : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ v) p
  have hD2_has : HasFDerivAt (fderiv ℝ v) D2 p := (hv1.differentiableAt (by norm_num)).hasFDerivAt
  have hv_diff_ev : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ v y :=
    (hv.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  rw [Metric.eventually_nhds_iff] at hv_diff_ev
  rcases hv_diff_ev with ⟨δ₀, hδ₀, hδ₀_diff⟩
  have hD2_diag_zero : ∀ e : Euc d, ‖e‖ = 1 → D2 e e = 0 := by
    intro e he
    by_contra hne
    have hpos : 0 < |D2 e e| := abs_pos.mpr hne
    set C : ℝ := 8 + 3 * ‖D2‖
    have hC_pos : 0 < C := by
      dsimp only [C]
      linarith [norm_nonneg D2]
    set ε : ℝ := min (1 : ℝ) (|D2 e e| / (2 * C))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hεC : ε * C ≤ |D2 e e| / 2 := by
      have h1 : ε ≤ |D2 e e| / (2 * C) := min_le_right _ _
      calc
        ε * C ≤ (|D2 e e| / (2 * C)) * C := mul_le_mul_of_nonneg_right h1 hC_pos.le
        _ = |D2 e e| / 2 := by
          field_simp [hC_pos.ne']
          ring
    have hlo2 := hD2_has.isLittleO.bound hε_pos
    rw [Metric.eventually_nhds_iff] at hlo2
    rcases hlo2 with ⟨δ₁, hδ₁, hδ₁_prop⟩
    set δ : ℝ := min δ₀ δ₁
    have hδ_pos : 0 < δ := lt_min hδ₀ hδ₁
    rcases density_one_point_hits_directional_ball hdens he hε_pos with ⟨r₀, hr₀, hr_hit⟩
    have h1ε : 0 < 1 + ε := by linarith
    set r : ℝ := min (r₀ / 2) (δ / (2 * (1 + ε)))
    have hr_pos : 0 < r := lt_min (half_pos hr₀) (div_pos hδ_pos (by linarith))
    have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    rcases hr_hit r ⟨hr_pos, hr_lt⟩ with ⟨x, hxS, hxB⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxB
    set h : Euc d := x - p
    have hdiff_h : ‖h - r • e‖ < ε * r := by
      have heq : h - r • e = x - (p + r • e) := by dsimp only [h]; abel
      rw [heq]
      exact hxB
    have hh_lt : ‖h‖ < (1 + ε) * r := by
      have htri : ‖h‖ ≤ ‖h - r • e‖ + ‖r • e‖ := by
        simpa [sub_add_cancel] using norm_add_le (h - r • e) (r • e)
      have hre : ‖r • e‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, he, mul_one]
      linarith
    have hh_lt_δ : ‖h‖ < δ := by
      have hr_le : r ≤ δ / (2 * (1 + ε)) := min_le_right _ _
      have hmul : (1 + ε) * r ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_left hr_le h1ε.le
        have heq : (1 + ε) * (δ / (2 * (1 + ε))) = δ / 2 := by
          field_simp [h1ε.ne']
          ring
        linarith
      linarith
    -- Apply MVT on `[0, 1]` to `φ(t) = v (p + t • h) - (t ^ 2 / 2) * D2 h h`.
    let φ : ℝ → ℝ := fun t => v (p + t • h) - (t ^ 2 / 2) * D2 h h
    let φ' : ℝ → ℝ := fun t => fderiv ℝ v (p + t • h) h - t * D2 h h
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have hseg_dist : dist (p + t • h) p < δ₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        have h1 : t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
        linarith [min_le_left δ₀ δ₁]
      have hv_t : HasFDerivAt v (fderiv ℝ v (p + t • h)) (p + t • h) :=
        (hδ₀_diff hseg_dist).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => p + s • h) h t := by
        simpa using (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const h)
      have hcomp := hv_t.comp_hasDerivAt t hline
      have hquad : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * D2 h h) (t * D2 h h) t := by
        have hp2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hdiv2 := (hp2.div_const 2).mul_const (D2 h h)
        convert hdiv2 using 1
        ring
      exact hcomp.sub hquad
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    rcases exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφ_cont
        (fun t ht => hφ_deriv t ⟨ht.1.le, ht.2.le⟩) with ⟨ξ, hξ, hslope⟩
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ]
      simp [hvp]
    have hφ1 : φ 1 = -(1 / 2) * D2 h h := by
      dsimp only [φ]
      have hpx : p + (1 : ℝ) • h = x := by dsimp only [h]; simp
      rw [hpx, hzero x hxS]
      ring
    have hmvt_eq : -(1 / 2) * D2 h h = (fderiv ℝ v (p + ξ • h) - D2 (ξ • h)) h := by
      have h1 : φ' ξ = (φ 1 - φ 0) / (1 - 0) := hslope
      rw [hφ1, hφ0, sub_zero, sub_zero, div_one] at h1
      dsimp only [φ'] at h1
      rw [← h1]
      simp only [ContinuousLinearMap.sub_apply, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hξ_dist : dist (p + ξ • h) p < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1]
      have h1 : ξ * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right hξ.2.le (norm_nonneg h)
      linarith [min_le_right δ₀ δ₁]
    have hD2_err : ‖fderiv ℝ v (p + ξ • h) - D2 (ξ • h)‖ ≤ ε * ‖h‖ := by
      have h1 := hδ₁_prop hξ_dist
      rw [hfd_zero, sub_zero, add_sub_cancel_left] at h1
      have h2 : ‖ξ • h‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hξ.1]
        have := mul_le_mul_of_nonneg_right hξ.2.le (norm_nonneg h)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hε_pos.le)
    have hD2hh : |D2 h h| ≤ 2 * ε * ‖h‖ ^ 2 := by
      have h1 : |(1 / 2 : ℝ) * D2 h h| ≤ ‖fderiv ℝ v (p + ξ • h) - D2 (ξ • h)‖ * ‖h‖ := by
        have hneg : |(1 / 2 : ℝ) * D2 h h| = |-(1 / 2 : ℝ) * D2 h h| := by
          rw [← abs_neg]
          congr 1
          ring
        rw [hneg, hmvt_eq]
        exact (fderiv ℝ v (p + ξ • h) - D2 (ξ • h)).le_opNorm h
      have h2 : (1 / 2 : ℝ) * |D2 h h| ≤ ε * ‖h‖ ^ 2 := by
        have habs : |(1 / 2 : ℝ) * D2 h h| = (1 / 2 : ℝ) * |D2 h h| := by
          rw [abs_mul, abs_of_pos (by norm_num)]
        rw [← habs]
        calc
          |(1 / 2 : ℝ) * D2 h h| ≤ ‖fderiv ℝ v (p + ξ • h) - D2 (ξ • h)‖ * ‖h‖ := h1
          _ ≤ (ε * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hD2_err (norm_nonneg h)
          _ = ε * ‖h‖ ^ 2 := by ring
      linarith
    -- Compare `D2 (r • e) (r • e) = r ^ 2 * D2 e e` with `D2 h h`.
    have hdiff_quad :
        D2 (r • e) (r • e) - D2 h h = D2 (r • e - h) (r • e) + D2 h (r • e - h) := by
      have hsub1 : D2 (r • e) (r • e) - D2 h (r • e) = D2 (r • e - h) (r • e) :=
        (congrArg (fun L : Euc d →L[ℝ] ℝ => L (r • e)) (map_sub D2 (r • e) h)).symm
      have hsub2 : D2 h (r • e) - D2 h h = D2 h (r • e - h) :=
        (map_sub (D2 h) (r • e) h).symm
      linarith
    have hre_norm : ‖r • e‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, he, mul_one]
    have hnorm_symm : ‖r • e - h‖ = ‖h - r • e‖ := norm_sub_rev (r • e) h
    have hterm1 : |D2 (r • e - h) (r • e)| ≤ ‖D2‖ * (ε * r) * r := by
      calc
        |D2 (r • e - h) (r • e)| ≤ ‖D2 (r • e - h)‖ * ‖r • e‖ := (D2 (r • e - h)).le_opNorm (r • e)
        _ ≤ (‖D2‖ * ‖r • e - h‖) * ‖r • e‖ :=
          mul_le_mul_of_nonneg_right (D2.le_opNorm (r • e - h)) (norm_nonneg _)
        _ ≤ (‖D2‖ * (ε * r)) * r := by
          rw [hre_norm, hnorm_symm]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_h.le (norm_nonneg D2)) hr_pos.le
        _ = ‖D2‖ * (ε * r) * r := by ring
    have hterm2 : |D2 h (r • e - h)| ≤ ‖D2‖ * ((1 + ε) * r) * (ε * r) := by
      calc
        |D2 h (r • e - h)| ≤ ‖D2 h‖ * ‖r • e - h‖ := (D2 h).le_opNorm (r • e - h)
        _ ≤ (‖D2‖ * ‖h‖) * ‖r • e - h‖ :=
          mul_le_mul_of_nonneg_right (D2.le_opNorm h) (norm_nonneg _)
        _ ≤ (‖D2‖ * ((1 + ε) * r)) * (ε * r) := by
          rw [hnorm_symm]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hh_lt.le (norm_nonneg D2)) hdiff_h.le
            (norm_nonneg _) (mul_nonneg (norm_nonneg D2) (mul_nonneg h1ε.le hr_pos.le))
        _ = ‖D2‖ * ((1 + ε) * r) * (ε * r) := by ring
    have hr2_bound : r ^ 2 * |D2 e e| ≤ r ^ 2 * (ε * C) := by
      have hscale : |D2 (r • e) (r • e)| = r ^ 2 * |D2 e e| := by
        have h1 : D2 (r • e) (r • e) = r ^ 2 * D2 e e := by
          rw [D2.map_smul r e, ContinuousLinearMap.smul_apply, (D2 e).map_smul r e,
            smul_eq_mul, smul_eq_mul]
          ring
        rw [h1, abs_mul, abs_of_pos (pow_pos hr_pos 2)]
      have htri_val : |D2 (r • e) (r • e)| ≤ |D2 h h| + |D2 (r • e - h) (r • e)| + |D2 h (r • e - h)| := by
        have h1 : D2 (r • e) (r • e) = D2 h h + (D2 (r • e - h) (r • e) + D2 h (r • e - h)) := by
          linarith [hdiff_quad]
        rw [h1]
        calc
          |D2 h h + (D2 (r • e - h) (r • e) + D2 h (r • e - h))|
              ≤ |D2 h h| + |D2 (r • e - h) (r • e) + D2 h (r • e - h)| := abs_add_le _ _
          _ ≤ |D2 h h| + (|D2 (r • e - h) (r • e)| + |D2 h (r • e - h)|) :=
            add_le_add_left (abs_add_le _ _) _
          _ = |D2 h h| + |D2 (r • e - h) (r • e)| + |D2 h (r • e - h)| := by ring
      have hh_sq : ‖h‖ ^ 2 ≤ ((1 + ε) * r) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg h, mul_pos h1ε hr_pos]) hh_lt.le
      have hD2hh_r : |D2 h h| ≤ 2 * ε * ((1 + ε) * r) ^ 2 :=
        hD2hh.trans (mul_le_mul_of_nonneg_left hh_sq (by linarith))
      have hε_sq : (1 + ε) ^ 2 ≤ 4 := by nlinarith only [hε_pos, hε_le1]
      dsimp only [C]
      rw [← hscale]
      have hD2_nn : 0 ≤ ‖D2‖ := norm_nonneg D2
      have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
      have hsum_est :
          2 * ε * ((1 + ε) * r) ^ 2 + ‖D2‖ * (ε * r) * r + ‖D2‖ * ((1 + ε) * r) * (ε * r) ≤
            r ^ 2 * (ε * (8 + 3 * ‖D2‖)) := by
        have hA : 2 * ε * ((1 + ε) * r) ^ 2 = r ^ 2 * (2 * ε * (1 + ε) ^ 2) := by ring
        have hB : ‖D2‖ * (ε * r) * r + ‖D2‖ * ((1 + ε) * r) * (ε * r) =
            r ^ 2 * (ε * (2 + ε) * ‖D2‖) := by ring
        rw [add_assoc, hA, hB, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hr2_nn
        have h1 : 2 * ε * (1 + ε) ^ 2 ≤ ε * 8 := by nlinarith only [hε_pos, hε_sq]
        have h2 : ε * (2 + ε) * ‖D2‖ ≤ ε * (3 * ‖D2‖) := by
          have h2a : ε * (2 + ε) ≤ ε * 3 := by nlinarith only [hε_pos, hε_le1]
          have h2b := mul_le_mul_of_nonneg_right h2a hD2_nn
          linarith only [h2b]
        linarith only [h1, h2]
      linarith only [htri_val, hD2hh_r, hterm1, hterm2, hsum_est]
    have hdiv2 : |D2 e e| ≤ ε * C := le_of_mul_le_mul_left hr2_bound (pow_pos hr_pos 2)
    have hcontr : |D2 e e| ≤ |D2 e e| / 2 := hdiv2.trans hεC
    exact not_lt_of_ge hcontr (half_lt_self hpos)
  have hlap_zero : laplacian v p = 0 := by
    unfold laplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    have hei : ‖ei‖ = 1 := by
      dsimp only [ei]
      rw [EuclideanSpace.norm_single]
      norm_num
    have hcomp :
        HasFDerivAt (fun y : Euc d => fderiv ℝ v y ei)
          ((ContinuousLinearMap.apply ℝ ℝ ei).comp D2) p :=
      (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp p hD2_has
    rw [hcomp.fderiv]
    change D2 ei ei = 0
    exact hD2_diag_zero ei hei
  exact ⟨hvp, hfd_zero, hlap_zero⟩

/--
**Theorem G7.1 — Fat-Boundary Lebesgue-Density Exclusion (`fat_boundary_no_c2_helmholtz`)**:
For every dimension `d : ℕ`, if `S : Set (Euc d)` is measurable with positive Lebesgue measure
`0 < volume S` (for instance `S = frontier Ω` of an Osgood fat Jordan domain), and `v : Euc d → ℝ`
is `C²` (`ContDiff ℝ 2 v`) and vanishes on `S` (`∀ x ∈ S, v x = 0`), then there exists a Lebesgue
density point `p ∈ S` such that `v p = 0`, `fderiv ℝ v p = 0`, and `laplacian v p = 0`.
-/
theorem fat_boundary_no_c2_helmholtz {d : ℕ} {S : Set (Euc d)}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    {v : Euc d → ℝ} (hv : ContDiff ℝ 2 v) (hzero : ∀ x ∈ S, v x = 0) :
    ∃ p ∈ S, v p = 0 ∧ fderiv ℝ v p = 0 ∧ laplacian v p = 0 := by
  have hdens_ae := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure (Euc d))) S 0
  have hmem_ae : ∀ᵐ x ∂((volume : Measure (Euc d)).restrict S), x ∈ S := ae_restrict_mem hS_meas
  have hcomb := hdens_ae.and hmem_ae
  have hne_zero : (volume : Measure (Euc d)).restrict S ≠ 0 := by
    intro h0
    have h1 : ((volume : Measure (Euc d)).restrict S) Set.univ = 0 := by rw [h0]; simp
    rw [Measure.restrict_apply_univ] at h1
    exact hS_pos.ne' h1
  haveI : NeZero ((volume : Measure (Euc d)).restrict S) := ⟨hne_zero⟩
  rcases hcomb.exists with ⟨p, hpdens, hpS⟩
  have hlim : Tendsto
      (fun R : ℝ => volume (S ∩ Metric.closedBall p R) / volume (Metric.closedBall p R))
      (𝓝[>] 0) (𝓝 1) := by
    refine hpdens (fun _ : ℝ => p) (fun R : ℝ => R) tendsto_id ?_
    filter_upwards with R
    simp
  exact ⟨p, hpS, c2_zero_on_set_deriv_and_laplacian_zero_at_density_point hpS hlim hv.contDiffAt hzero⟩

/--
**Fat-Boundary Non-Degenerate Helmholtz Contradiction (`fat_boundary_contradiction`)**:
No `C²` function `v` vanishing on a positive-measure measurable set `S` (`0 < volume S`) can
satisfy `|laplacian v x + μ * v x| ≥ c > 0` on `S`.
-/
theorem fat_boundary_contradiction {d : ℕ} {S : Set (Euc d)}
    (hS_meas : MeasurableSet S) (hS_pos : 0 < volume S)
    {v : Euc d → ℝ} (hv : ContDiff ℝ 2 v) (hzero : ∀ x ∈ S, v x = 0)
    {μ c : ℝ} (hc : 0 < c) (hpde : ∀ x ∈ S, c ≤ |laplacian v x + μ * v x|) :
    False := by
  rcases fat_boundary_no_c2_helmholtz hS_meas hS_pos hv hzero with ⟨p, hpS, hvp, _, hlap⟩
  have h1 := hpde p hpS
  rw [hlap, hvp, mul_zero, add_zero, abs_zero] at h1
  linarith

/--
**Monograph Theorem G7.1 (Fat Frontier Exclusion for `Δv + μv = -1`)**:
If `Ω : Set (Euc d)` has a fat boundary `0 < volume (frontier Ω)`, then there is NO globally
`C²` function `v : Euc d → ℝ` vanishing on `frontier Ω` that satisfies `Δv + μv = -1` on
`frontier Ω`. (Measurability of `frontier Ω` holds automatically since `frontier Ω` is closed.)
-/
theorem fat_frontier_no_c2_helmholtz_rhs_neg_one {d : ℕ} {Ω : Set (Euc d)}
    (hfat : 0 < volume (frontier Ω))
    {v : Euc d → ℝ} (hv : ContDiff ℝ 2 v)
    (hzero : ∀ x ∈ frontier Ω, v x = 0)
    {μ : ℝ} (hpde : ∀ x ∈ frontier Ω, laplacian v x + μ * v x = -1) :
    False :=
  fat_boundary_contradiction isClosed_frontier.measurableSet hfat hv hzero zero_lt_one fun x hx => by
    rw [hpde x hx]
    norm_num

end FatBoundaryLebesgueDensity

/-! ## Section 2: Theorem G7.2 — Subharmonic Quadratic Non-Degeneracy -/

section SubharmonicQuadraticNondegeneracy

/--
**Interior Maximum Laplacian Non-Positivity Lemma (`isLocalMax_laplacian_nonpos`)**:
If `h : Euc d → ℝ` is `C²` at `x₀` and attains a local maximum at `x₀` (`IsLocalMax h x₀`),
then `laplacian h x₀ ≤ 0`.
-/
theorem isLocalMax_laplacian_nonpos {d : ℕ} {h : Euc d → ℝ} {x₀ : Euc d}
    (hh : ContDiffAt ℝ 2 h x₀) (hmax : IsLocalMax h x₀) :
    laplacian h x₀ ≤ 0 := by
  unfold laplacian
  refine Finset.sum_nonpos fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  set a : ℝ := fderiv ℝ (fun y : Euc d => fderiv ℝ h y ei) x₀ ei
  by_contra ha
  push_neg at ha
  -- Consider the 1D slice `g(t) = h (x₀ + t • ei)`.
  let g : ℝ → ℝ := fun t => h (x₀ + t • ei)
  let g' : ℝ → ℝ := fun t => fderiv ℝ h (x₀ + t • ei) ei
  have hline_cont : Continuous (fun t : ℝ => x₀ + t • ei) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hline0 : x₀ + (0 : ℝ) • ei = x₀ := by simp
  have hg_max : IsLocalMax g 0 := by
    have hcomp : Tendsto (fun t : ℝ => x₀ + t • ei) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa [hline0] using (hline_cont.continuousAt (x := (0 : ℝ))).tendsto
    show ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), g t ≤ g 0
    simpa [g, hline0] using hcomp.eventually hmax
  have hh_diff_ev : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ h y :=
    (hh.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hg_diff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (x₀ + t • ei) := by
    have hcomp : Tendsto (fun t : ℝ => x₀ + t • ei) (𝓝 (0 : ℝ)) (𝓝 x₀) := by
      simpa [hline0] using (hline_cont.continuousAt (x := (0 : ℝ))).tendsto
    exact hcomp.eventually hh_diff_ev
  have hg_deriv_at : ∀ t : ℝ, DifferentiableAt ℝ h (x₀ + t • ei) → HasDerivAt g (g' t) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ => x₀ + s • ei) ei t := by
      simpa using (hasDerivAt_const t x₀).add ((hasDerivAt_id t).smul_const ei)
    exact ht.hasFDerivAt.comp_hasDerivAt t hline
  have hg'0 : g' 0 = 0 := by
    have h0 : HasDerivAt g (g' 0) 0 := by
      apply hg_deriv_at 0
      rw [hline0]
      exact hh.differentiableAt (by norm_num)
    exact hg_max.hasDerivAt_eq_zero h0
  have hh1 : ContDiffAt ℝ 1 (fderiv ℝ h) x₀ := hh.fderiv_right (m := 1) (by norm_num)
  have hfd_ei_diff : DifferentiableAt ℝ (fun y : Euc d => fderiv ℝ h y ei) x₀ :=
    (hh1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const ei)
  have hg'_deriv : HasDerivAt g' a 0 := by
    have hline : HasDerivAt (fun s : ℝ => x₀ + s • ei) ei 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) x₀).add ((hasDerivAt_id (0 : ℝ)).smul_const ei)
    have hf : HasFDerivAt (fun y : Euc d => fderiv ℝ h y ei)
        (fderiv ℝ (fun y : Euc d => fderiv ℝ h y ei) x₀) (x₀ + (0 : ℝ) • ei) := by
      rw [hline0]
      exact hfd_ei_diff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline
  -- Since `g' 0 = 0` and `(g')'(0) = a > 0`, we have `g' t > 0` for all sufficiently small `t > 0`.
  have hslop : Tendsto (fun t : ℝ => (g' t - g' 0) / t) (𝓝[>] 0) (𝓝 a) := by
    simpa [slope_def_field, div_eq_inv_mul, sub_zero] using hg'_deriv.tendsto_slope_zero_right
  have hg'_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g' t := by
    filter_upwards [hslop.eventually (Ioi_mem_nhds ha), self_mem_nhdsWithin] with t ht htpos
    rw [hg'0, sub_zero] at ht
    have hpos_t : 0 < t := htpos
    exact (div_pos_iff_of_pos_right hpos_t).mp ht
  have hcomb_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < g' t ∧ g t ≤ g 0 ∧ DifferentiableAt ℝ h (x₀ + t • ei) := by
    have hmax_r : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≤ g 0 :=
      nhdsWithin_le_nhds hg_max
    have hdiff_r : ∀ᶠ t : ℝ in 𝓝[>] 0, DifferentiableAt ℝ h (x₀ + t • ei) :=
      nhdsWithin_le_nhds hg_diff_ev
    exact hg'_pos_ev.and (hmax_r.and hdiff_r)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb_ev
  rcases hcomb_ev with ⟨δ, hδ, hδ_prop⟩
  set t₀ : ℝ := δ / 2
  have ht₀_pos : 0 < t₀ := half_pos hδ
  have hmem_Ioc : ∀ t ∈ Set.Ioc (0 : ℝ) t₀,
      0 < g' t ∧ g t ≤ g 0 ∧ DifferentiableAt ℝ h (x₀ + t • ei) := by
    intro t ht
    refine hδ_prop ?_ ht.1
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    dsimp only [t₀] at ht
    linarith [ht.2]
  have hg_deriv_Icc : ∀ t ∈ Set.Icc (0 : ℝ) t₀, HasDerivAt g (g' t) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · apply hg_deriv_at 0
      rw [hline0]
      exact hh.differentiableAt (by norm_num)
    · exact hg_deriv_at t (hmem_Ioc t ⟨ht_pos, ht.2⟩).2.2
  have hg_cont : ContinuousOn g (Set.Icc 0 t₀) :=
    fun t ht => (hg_deriv_Icc t ht).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope g g' ht₀_pos hg_cont
      (fun t ht => hg_deriv_Icc t ⟨ht.1.le, ht.2.le⟩) with ⟨ξ, hξ, hslope⟩
  have hξ_pos : 0 < g' ξ := (hmem_Ioc ξ ⟨hξ.1, hξ.2.le⟩).1
  have hgt : g 0 < g t₀ := by
    have h1 : 0 < (g t₀ - g 0) / (t₀ - 0) := hslope ▸ hξ_pos
    rw [sub_zero] at h1
    have h2 : 0 < g t₀ - g 0 := (div_pos_iff_of_pos_right ht₀_pos).mp h1
    linarith
  have hle : g t₀ ≤ g 0 := (hmem_Ioc t₀ ⟨ht₀_pos, le_rfl⟩).2.1
  linarith

/--
**Strict Subharmonic Maximum Principle (`subharmonic_max_on_frontier`)**:
On a bounded open set `U : Set (Euc d)`, if `h : Euc d → ℝ` is continuous on `closure U`, `C²` on
`U`, and strictly subharmonic (`∀ x ∈ U, 0 < laplacian h x`), then `h` cannot attain its maximum
over `closure U` at any interior point of `U`; hence for every `y ∈ closure U` (in particular
every `y ∈ U`), there exists `z ∈ frontier U` with `h y ≤ h z`.
-/
theorem subharmonic_max_on_frontier {d : ℕ} {U : Set (Euc d)} {h : Euc d → ℝ}
    (hopen : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont : ContinuousOn h (closure U))
    (hc2 : ∀ x ∈ U, ContDiffAt ℝ 2 h x)
    (hsub : ∀ x ∈ U, 0 < laplacian h x)
    {y : Euc d} (hy : y ∈ closure U) :
    ∃ z ∈ frontier U, h y ≤ h z := by
  have hcomp : IsCompact (closure U) := hbdd.isCompact_closure
  rcases hcomp.exists_isMaxOn ⟨y, hy⟩ hcont with ⟨z, hz_cl, hz_max⟩
  refine ⟨z, ?_, hz_max hy⟩
  refine ⟨hz_cl, ?_⟩
  rw [hopen.interior_eq]
  intro hzU
  have hloc : IsLocalMax h z := by
    filter_upwards [hopen.mem_nhds hzU] with x hx
    exact hz_max (subset_closure hx)
  have hnonpos : laplacian h z ≤ 0 := isLocalMax_laplacian_nonpos (hc2 z hzU) hloc
  exact (not_lt_of_ge hnonpos) (hsub z hzU)

/--
**Strict Superharmonic Minimum Principle (`superharmonic_min_on_frontier`)**:
Dual to `subharmonic_max_on_frontier`: if `∀ x ∈ U, laplacian h x < 0` on a bounded open set `U`,
then for every `y ∈ closure U`, there exists `z ∈ frontier U` with `h z ≤ h y`.
-/
theorem superharmonic_min_on_frontier {d : ℕ} {U : Set (Euc d)} {h : Euc d → ℝ}
    (hopen : IsOpen U) (hbdd : Bornology.IsBounded U)
    (hcont : ContinuousOn h (closure U))
    (hc2 : ∀ x ∈ U, ContDiffAt ℝ 2 h x)
    (hsup : ∀ x ∈ U, laplacian h x < 0)
    {y : Euc d} (hy : y ∈ closure U) :
    ∃ z ∈ frontier U, h z ≤ h y := by
  have hneg_cont : ContinuousOn (fun x => -h x) (closure U) := hcont.neg
  have hneg_c2 : ∀ x ∈ U, ContDiffAt ℝ 2 (fun x => -h x) x :=
    fun x hx => (hc2 x hx).neg
  have hneg_sub : ∀ x ∈ U, 0 < laplacian (fun x => -h x) x := by
    intro x hx
    have heq : (fun z => -h z) = fun z => (-1 : ℝ) * h z := by ext z; ring
    rw [heq, laplacian_const_mul (-1) (hc2 x hx)]
    linarith [hsup x hx]
  rcases subharmonic_max_on_frontier hopen hbdd hneg_cont hneg_c2 hneg_sub hy with ⟨z, hz, hle⟩
  exact ⟨z, hz, by linarith⟩

/-- Squared Euclidean distance `x ↦ ‖x - y‖²` is `C^∞` on `Euc d`. -/
theorem contDiff_norm_sub_sq {d : ℕ} (y : Euc d) :
    ContDiff ℝ ⊤ (fun x : Euc d => ‖x - y‖ ^ 2) := by
  have heq : (fun x : Euc d => ‖x - y‖ ^ 2) = fun x => ∑ i : Fin d, (x i - y i) ^ 2 := by
    ext x
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ =>
    ((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2

/-- Exact `d`-dimensional Fréchet Laplacian of squared distance: `Δ(‖x - y‖²) = 2 d`. -/
theorem laplacian_norm_sub_sq {d : ℕ} (y x : Euc d) :
    laplacian (fun z : Euc d => ‖z - y‖ ^ 2) x = 2 * (d : ℝ) := by
  have heq : (fun z : Euc d => ‖z - y‖ ^ 2) = fun z => ∑ i : Fin d, (z i - y i) ^ 2 := by
    ext z
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hterm_c2 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ContDiffAt ℝ 2 (fun z : Euc d => (z i - y i) ^ 2) x := fun i _ =>
    ((((EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.sub contDiff_const).pow 2).of_le
      le_top).contDiffAt
  rw [laplacian_finset_sum Finset.univ (fun i z => (z i - y i) ^ 2) hterm_c2]
  have hcoord : ∀ i : Fin d, laplacian (fun z : Euc d => (z i - y i) ^ 2) x = 2 := by
    intro i
    unfold laplacian
    have hfirst : ∀ j : Fin d,
        (fun z : Euc d =>
          fderiv ℝ (fun w : Euc d => (w i - y i) ^ 2) z (EuclideanSpace.single j (1 : ℝ))) =
        fun z : Euc d => if j = i then 2 * (z i - y i) else 0 := by
      intro j
      ext z
      have hproj : HasFDerivAt (fun w : Euc d => w i - y i)
          (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) z :=
        (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).hasFDerivAt.sub_const (y i)
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (z i - y i)) (z i - y i) := by
        simpa using hasDerivAt_pow 2 (z i - y i)
      have hcomp : HasFDerivAt (fun w : Euc d => (w i - y i) ^ 2)
          ((2 * (z i - y i)) • (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ)) z := by
        simpa [Function.comp] using hsq.comp_hasFDerivAt z hproj
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      change 2 * (z i - y i) * (EuclideanSpace.single j (1 : ℝ)) i = _
      by_cases hji : j = i
      · subst hji; simp [EuclideanSpace.single_apply]
      · simp [EuclideanSpace.single_apply, Ne.symm hji, hji]
    have hsecond : ∀ j : Fin d,
        fderiv ℝ (fun z : Euc d =>
          fderiv ℝ (fun w : Euc d => (w i - y i) ^ 2) z (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single j (1 : ℝ)) = if j = i then 2 else 0 := by
      intro j
      rw [hfirst j]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        have hf : HasFDerivAt (fun z : Euc d => 2 * (z j - y j))
            ((2 : ℝ) • (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)) x := by
          simpa [smul_eq_mul] using
            ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).hasFDerivAt.sub_const (y j)).const_smul (2 : ℝ)
        rw [hf.fderiv]
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
        change 2 * (EuclideanSpace.single j (1 : ℝ)) j = 2
        simp [EuclideanSpace.single_apply]
      · simp [hji, fderiv_const]
    calc
      (∑ j : Fin d,
        fderiv ℝ (fun z : Euc d =>
          fderiv ℝ (fun w : Euc d => (w i - y i) ^ 2) z (EuclideanSpace.single j (1 : ℝ))) x
          (EuclideanSpace.single j (1 : ℝ)))
          = ∑ j : Fin d, (if j = i then (2 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j _ => hsecond j
      _ = 2 := by simp
  calc
    (∑ i : Fin d, laplacian (fun z : Euc d => (z i - y i) ^ 2) x)
        = ∑ _i : Fin d, (2 : ℝ) := Finset.sum_congr rfl fun i _ => hcoord i
    _ = 2 * (d : ℝ) := by simp [mul_comm]

/--
**Theorem G7.2 — Unconditional Subharmonic Quadratic Non-Degeneracy
(`subharmonic_quadratic_nondegeneracy`)**:
For every dimension `d ≥ 1`, `c₀ > 0`, `r > 0`, open set `Ω ⊂ ℝ^d`, `y ∈ Ω`, and `w : Euc d → ℝ`
continuous on `closure (Ω ∩ B(y, r/2))` and `C²` on `Ω ∩ B(y, r/2)` satisfying:
- `∀ x ∈ Ω ∩ B(y, r/2), c₀ ≤ laplacian w x`,
- `∀ x ∈ frontier Ω, w x ≤ 0`,
- `0 < w y`,
there exists `z ∈ Metric.sphere y (r / 2)` such that `(c₀ / (16 * d)) * r ^ 2 ≤ w z`.
(Proved by applying `subharmonic_max_on_frontier` to `h(x) = w(x) - (c₀ / (4 d)) * ‖x - y‖²`.)
-/
theorem subharmonic_quadratic_nondegeneracy {d : ℕ} (hd : 1 ≤ d)
    {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    {Ω : Set (Euc d)} (hΩ_open : IsOpen Ω) {y : Euc d} (hy : y ∈ Ω)
    {w : Euc d → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω ∩ Metric.ball y (r / 2))))
    (hw_c2 : ∀ x ∈ Ω ∩ Metric.ball y (r / 2), ContDiffAt ℝ 2 w x)
    (hw_lap : ∀ x ∈ Ω ∩ Metric.ball y (r / 2), c₀ ≤ laplacian w x)
    (hw_bdy : ∀ x ∈ frontier Ω, w x ≤ 0)
    (hwy : 0 < w y) :
    ∃ z ∈ Metric.sphere y (r / 2), (c₀ / (16 * (d : ℝ))) * r ^ 2 ≤ w z := by
  set U : Set (Euc d) := Ω ∩ Metric.ball y (r / 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hU_open : IsOpen U := hΩ_open.inter Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
  have hyU : y ∈ U := ⟨hy, Metric.mem_ball_self hr2_pos⟩
  let h : Euc d → ℝ := fun x => w x - (c₀ / (4 * (d : ℝ))) * ‖x - y‖ ^ 2
  have hq_c2 : ContDiff ℝ 2 (fun x : Euc d => (c₀ / (4 * (d : ℝ))) * ‖x - y‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sub_sq y)).of_le le_top
  have hh_cont : ContinuousOn h (closure U) :=
    hw_cont.sub hq_c2.continuous.continuousOn
  have hh_c2 : ∀ x ∈ U, ContDiffAt ℝ 2 h x :=
    fun x hx => (hw_c2 x hx).sub hq_c2.contDiffAt
  have hh_sub : ∀ x ∈ U, 0 < laplacian h x := by
    intro x hx
    dsimp only [h]
    rw [laplacian_sub (hw_c2 x hx) hq_c2.contDiffAt,
      laplacian_const_mul _ ((contDiff_norm_sub_sq y).of_le le_top).contDiffAt,
      laplacian_norm_sub_sq y x]
    have hcalc : c₀ / (4 * (d : ℝ)) * (2 * (d : ℝ)) = c₀ / 2 := by
      field_simp [hd_pos.ne']
      ring
    rw [hcalc]
    linarith [hw_lap x hx]
  rcases subharmonic_max_on_frontier hU_open hU_bdd hh_cont hh_c2 hh_sub (subset_closure hyU) with
    ⟨z, hz_fr, hz_ge⟩
  have hhy : h y = w y := by simp [h]
  have hhz_pos : 0 < h z := by linarith
  have hwz_pos : 0 < w z := by
    have hquad_nn : 0 ≤ (c₀ / (4 * (d : ℝ))) * ‖z - y‖ ^ 2 :=
      mul_nonneg (div_nonneg hc₀.le (by linarith)) (sq_nonneg _)
    dsimp only [h] at hhz_pos
    linarith
  have hz_sphere : z ∈ Metric.sphere y (r / 2) := by
    rcases frontier_inter_subset Ω (Metric.ball y (r / 2)) hz_fr with ⟨hzΩ, _⟩ | ⟨_, hzB⟩
    · exact absurd (hw_bdy z hzΩ) (not_le_of_gt hwz_pos)
    · rwa [frontier_ball y hr2_pos.ne'] at hzB
  have hnorm_z : ‖z - y‖ = r / 2 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hz_sphere
  refine ⟨z, hz_sphere, ?_⟩
  rw [hhy] at hz_ge
  dsimp only [h] at hz_ge
  rw [hnorm_z] at hz_ge
  have hcalc : (c₀ / (4 * (d : ℝ))) * (r / 2) ^ 2 = (c₀ / (16 * (d : ℝ))) * r ^ 2 := by
    field_simp [hd_pos.ne']
    ring
  rw [hcalc] at hz_ge
  linarith

/--
**Sharp Subharmonic Quadratic Non-Degeneracy (`subharmonic_quadratic_nondegeneracy_sharp`)**:
Under the strict subharmonic lower bound `∀ x ∈ Ω ∩ B(y, r/2), c₀ < laplacian w x`, the test
function `h(x) = w(x) - (c₀ / (2 d)) * ‖x - y‖²` yields the sharp Monograph constant
`∃ z ∈ Metric.sphere y (r / 2), (c₀ / (8 * d)) * r ^ 2 ≤ w z`.
-/
theorem subharmonic_quadratic_nondegeneracy_sharp {d : ℕ} (hd : 1 ≤ d)
    {c₀ r : ℝ} (hc₀ : 0 < c₀) (hr : 0 < r)
    {Ω : Set (Euc d)} (hΩ_open : IsOpen Ω) {y : Euc d} (hy : y ∈ Ω)
    {w : Euc d → ℝ}
    (hw_cont : ContinuousOn w (closure (Ω ∩ Metric.ball y (r / 2))))
    (hw_c2 : ∀ x ∈ Ω ∩ Metric.ball y (r / 2), ContDiffAt ℝ 2 w x)
    (hw_lap : ∀ x ∈ Ω ∩ Metric.ball y (r / 2), c₀ < laplacian w x)
    (hw_bdy : ∀ x ∈ frontier Ω, w x ≤ 0)
    (hwy : 0 < w y) :
    ∃ z ∈ Metric.sphere y (r / 2), (c₀ / (8 * (d : ℝ))) * r ^ 2 ≤ w z := by
  set U : Set (Euc d) := Ω ∩ Metric.ball y (r / 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hU_open : IsOpen U := hΩ_open.inter Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
  have hyU : y ∈ U := ⟨hy, Metric.mem_ball_self hr2_pos⟩
  let h : Euc d → ℝ := fun x => w x - (c₀ / (2 * (d : ℝ))) * ‖x - y‖ ^ 2
  have hq_c2 : ContDiff ℝ 2 (fun x : Euc d => (c₀ / (2 * (d : ℝ))) * ‖x - y‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sub_sq y)).of_le le_top
  have hh_cont : ContinuousOn h (closure U) :=
    hw_cont.sub hq_c2.continuous.continuousOn
  have hh_c2 : ∀ x ∈ U, ContDiffAt ℝ 2 h x :=
    fun x hx => (hw_c2 x hx).sub hq_c2.contDiffAt
  have hh_sub : ∀ x ∈ U, 0 < laplacian h x := by
    intro x hx
    dsimp only [h]
    rw [laplacian_sub (hw_c2 x hx) hq_c2.contDiffAt,
      laplacian_const_mul _ ((contDiff_norm_sub_sq y).of_le le_top).contDiffAt,
      laplacian_norm_sub_sq y x]
    have hcalc : c₀ / (2 * (d : ℝ)) * (2 * (d : ℝ)) = c₀ := by
      field_simp [hd_pos.ne']
    rw [hcalc]
    linarith [hw_lap x hx]
  rcases subharmonic_max_on_frontier hU_open hU_bdd hh_cont hh_c2 hh_sub (subset_closure hyU) with
    ⟨z, hz_fr, hz_ge⟩
  have hhy : h y = w y := by simp [h]
  have hhz_pos : 0 < h z := by linarith
  have hwz_pos : 0 < w z := by
    have hquad_nn : 0 ≤ (c₀ / (2 * (d : ℝ))) * ‖z - y‖ ^ 2 :=
      mul_nonneg (div_nonneg hc₀.le (by linarith)) (sq_nonneg _)
    dsimp only [h] at hhz_pos
    linarith
  have hz_sphere : z ∈ Metric.sphere y (r / 2) := by
    rcases frontier_inter_subset Ω (Metric.ball y (r / 2)) hz_fr with ⟨hzΩ, _⟩ | ⟨_, hzB⟩
    · exact absurd (hw_bdy z hzΩ) (not_le_of_gt hwz_pos)
    · rwa [frontier_ball y hr2_pos.ne'] at hzB
  have hnorm_z : ‖z - y‖ = r / 2 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hz_sphere
  refine ⟨z, hz_sphere, ?_⟩
  rw [hhy] at hz_ge
  dsimp only [h] at hz_ge
  rw [hnorm_z] at hz_ge
  have hcalc : (c₀ / (2 * (d : ℝ))) * (r / 2) ^ 2 = (c₀ / (8 * (d : ℝ))) * r ^ 2 := by
    field_simp [hd_pos.ne']
    ring
  rw [hcalc] at hz_ge
  linarith

end SubharmonicQuadraticNondegeneracy

/-! ## Section 3: Theorem G7.3a — Jones `β_∞` Flatness–Hausdorff Dimension Bridge -/

section JonesFlatnessHausdorffDimension

/-- Distance from `x` to the affine hyperplane `{y | ⟪n, y - p₀⟫ = 0}` with unit normal `n`. -/
noncomputable def hyperplaneDist {d : ℕ} (p₀ n x : Euc d) : ℝ :=
  |⟪n, x - p₀⟫|

/-- Set `Γ` is `ε`-flat at `(p₀, r)` if `Γ ∩ B(p₀, r)` lies inside a slab of half-width `ε * r`. -/
def IsFlatAt {d : ℕ} (Γ : Set (Euc d)) (p₀ : Euc d) (r ε : ℝ) : Prop :=
  ∃ n : Euc d, ‖n‖ = 1 ∧ ∀ x ∈ Γ ∩ Metric.ball p₀ r, hyperplaneDist p₀ n x ≤ ε * r

/-- Elementary 1D grid covering of `[-1, 1]` by `N` midpoints with error `≤ 1 / N`. -/
private lemma exists_grid_idx_Icc {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ m : Fin N, |t - (-1 + (2 * (m : ℝ) + 1) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have ht_bounds := abs_le.mp ht
  set u : ℝ := (t + 1) / 2
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hu1 : u ≤ 1 := by dsimp only [u]; linarith
  by_cases hu_eq : u = 1
  · refine ⟨⟨N - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) Nat.zero_lt_one⟩, ?_⟩
    have ht1 : t = 1 := by dsimp only [u] at hu_eq; linarith
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using (Nat.cast_sub hN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - (1 : ℕ))
    simp only [ht1, hcast]
    have hcalc : (1 : ℝ) - (-1 + (2 * ((N : ℝ) - 1) + 1) / (N : ℝ)) = 1 / (N : ℝ) := by
      field_simp [hN_pos.ne']
      ring
    rw [hcalc, abs_of_pos (div_pos one_pos hN_pos)]
  · have hu_lt : u < 1 := lt_of_le_of_ne hu1 hu_eq
    set k : ℕ := Nat.floor ((N : ℝ) * u)
    have hk_lt : k < N := by
      have h1 : (N : ℝ) * u < (N : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hN_pos.le hu0)).mpr h1
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hk_le : (k : ℝ) ≤ (N : ℝ) * u := Nat.floor_le (mul_nonneg hN_pos.le hu0)
    have hk_gt : (N : ℝ) * u < (k : ℝ) + 1 := Nat.lt_floor_add_one ((N : ℝ) * u)
    have hdiff : t - (-1 + (2 * (k : ℝ) + 1) / (N : ℝ)) =
        (2 * ((N : ℝ) * u - (k : ℝ)) - 1) / (N : ℝ) := by
      dsimp only [u]
      field_simp [hN_pos.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos hN_pos]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    rw [abs_le]
    constructor <;> linarith

/--
**One-Step Orthogonal Slab Covering Lemma**:
Given `d ≥ 1`, `N ≥ 1`, `E ⊆ Γ ∩ Metric.ball p r` (`r > 0`), and `IsFlatAt Γ p r (1 / N)`,
there exists a finite set `C : Finset (Euc d)` of centers in `E` with `C.card ≤ N ^ (d - 1)`
covering `E` by open balls of radius `(3 * √d / N) * r`.
-/
private lemma flat_ball_covered_by_smaller_balls {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {Γ E : Set (Euc d)} {p : Euc d} {r : ℝ} (hr : 0 < r)
    (hE_sub : E ⊆ Γ ∩ Metric.ball p r)
    (hflat : IsFlatAt Γ p r (1 / (N : ℝ))) :
    ∃ C : Finset (Euc d),
      (∀ q ∈ C, q ∈ E) ∧
      E ⊆ ⋃ q ∈ C, Metric.ball q ((3 * Real.sqrt (d : ℝ) / (N : ℝ)) * r) ∧
      C.card ≤ N ^ (d - 1) := by
  classical
  rcases hflat with ⟨n, hn_norm, hn_slab⟩
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn_norm
    norm_num at hn_norm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  -- Build an orthonormal basis `b` of the `(d - 1)`-dimensional hyperplane `(ℝ ∙ n)ᗮ`.
  let S : Submodule ℝ (Euc d) := Submodule.span ℝ ({n} : Set (Euc d))
  let K : Submodule ℝ (Euc d) := Sᗮ
  have hfin_S : Module.finrank ℝ S = 1 := finrank_span_singleton hn_ne
  have hfin_sum : Module.finrank ℝ S + Module.finrank ℝ K = Module.finrank ℝ (Euc d) :=
    S.finrank_add_finrank_orthogonal
  have hfin_K : Module.finrank ℝ K = d - 1 := by
    have hEuc : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    omega
  let b : OrthonormalBasis (Fin (d - 1)) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (finCongr hfin_K)
  let v : Fin (d - 1) → Euc d := fun k => (b k : Euc d)
  have hv_mem : ∀ k : Fin (d - 1), v k ∈ K := fun k => (b k).2
  have hv_orth_n : ∀ k : Fin (d - 1), ⟪n, v k⟫ = 0 := by
    intro k
    have hnS : n ∈ S := Submodule.subset_span (Set.mem_singleton n)
    exact (hv_mem k) n hnS
  have hv_norm : ∀ k : Fin (d - 1), ‖v k‖ = 1 := fun k => by
    change ‖b k‖ = 1
    exact b.orthonormal.1 k
  -- Grid centers `q_grid g` indexed by `g : Fin (d - 1) → Fin N`.
  let tVal : Fin N → ℝ := fun m => -1 + (2 * (m : ℝ) + 1) / (N : ℝ)
  let qGrid : (Fin (d - 1) → Fin N) → Euc d := fun g =>
    p + ∑ k : Fin (d - 1), (r * tVal (g k)) • v k
  set ρ : ℝ := Real.sqrt (d : ℝ) * r / (N : ℝ)
  -- Every point `x ∈ E` lies in `closedBall (qGrid g) ρ` for some grid index `g`.
  have hcover_grid : ∀ x ∈ E, ∃ g : Fin (d - 1) → Fin N, x ∈ Metric.closedBall (qGrid g) ρ := by
    intro x hxE
    have hxΓB := hE_sub hxE
    have hxB : ‖x - p‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hxΓB.2
    have hslab : |⟪n, x - p⟫| ≤ (1 / (N : ℝ)) * r := hn_slab x hxΓB
    -- For each coordinate `k`, `|⟪v k, x - p⟫ / r| ≤ 1`, so choose a grid index `g k`.
    have hcoord_le : ∀ k : Fin (d - 1), |⟪v k, x - p⟫ / r| ≤ 1 := by
      intro k
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      calc
        |⟪v k, x - p⟫| ≤ ‖v k‖ * ‖x - p‖ := abs_real_inner_le_norm (v k) (x - p)
        _ = ‖x - p‖ := by rw [hv_norm k, one_mul]
        _ ≤ r := hxB.le
    have hchoose : ∀ k : Fin (d - 1),
        ∃ m : Fin N, |⟪v k, x - p⟫ / r - tVal m| ≤ 1 / (N : ℝ) :=
      fun k => exists_grid_idx_Icc hN (hcoord_le k)
    choose g hg using hchoose
    refine ⟨g, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    -- Orthogonal decomposition `x - p = ⟪n, x - p⟫ • n + w_perp` with `w_perp ∈ K`.
    set w : Euc d := x - p
    have hw_perp_mem : w - ⟪n, w⟫ • n ∈ K := by
      intro z hz
      rcases Submodule.mem_span_singleton.mp hz with ⟨a, rfl⟩
      rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hn_norm, one_pow, mul_one, sub_self, mul_zero]
    let wK : K := ⟨w - ⟪n, w⟫ • n, hw_perp_mem⟩
    have hwK_inner : ∀ k : Fin (d - 1), ⟪b k, wK⟫ = ⟪v k, w⟫ := by
      intro k
      change ⟪v k, w - ⟪n, w⟫ • n⟫ = ⟪v k, w⟫
      rw [inner_sub_right, inner_smul_right, real_inner_comm n (v k), hv_orth_n k, mul_zero, sub_zero]
    have hw_decomp : w = ⟪n, w⟫ • n + ∑ k : Fin (d - 1), ⟪v k, w⟫ • v k := by
      have hrepr : ∑ k : Fin (d - 1), ⟪b k, wK⟫ • b k = wK := b.sum_repr' wK
      have hval : (∑ k : Fin (d - 1), ⟪v k, w⟫ • v k) = w - ⟪n, w⟫ • n := by
        have hcoe := congrArg (fun u : K => (u : Euc d)) hrepr
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, hwK_inner] at hcoe
        exact hcoe
      rw [hval, add_sub_cancel]
    let diffK : K := ∑ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) • b k
    have hx_sub_q : x - qGrid g = ⟪n, w⟫ • n + (diffK : Euc d) := by
      have h1 : x - qGrid g = w - ∑ k : Fin (d - 1), (r * tVal (g k)) • v k := by
        dsimp only [qGrid, w]
        exact sub_add_eq_sub_sub x p _
      have h2 : (diffK : Euc d) =
          (∑ k : Fin (d - 1), ⟪v k, w⟫ • v k) - ∑ k : Fin (d - 1), (r * tVal (g k)) • v k := by
        calc
          (diffK : Euc d) = ∑ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) • v k := by
            change (↑(∑ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) • b k) : Euc d) = _
            rw [AddSubmonoidClass.coe_finset_sum]
            rfl
          _ = ∑ k : Fin (d - 1), (⟪v k, w⟫ • v k - (r * tVal (g k)) • v k) :=
            Finset.sum_congr rfl fun k _ => sub_smul _ _ _
          _ = (∑ k : Fin (d - 1), ⟪v k, w⟫ • v k) - ∑ k : Fin (d - 1), (r * tVal (g k)) • v k :=
            Finset.sum_sub_distrib
      rw [h1, h2]
      conv_lhs => rw [hw_decomp]
      exact add_sub_assoc _ _ _
    have horth_diff : ⟪⟪n, w⟫ • n, (diffK : Euc d)⟫ = 0 := by
      rw [inner_smul_left]
      have h0 : ⟪n, (diffK : Euc d)⟫ = 0 := diffK.2 n (Submodule.subset_span (Set.mem_singleton n))
      simp [h0]
    have hnorm_diffK_sq : ‖(diffK : Euc d)‖ ^ 2 = ∑ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) ^ 2 := by
      have h1 : ‖(diffK : Euc d)‖ = ‖diffK‖ := rfl
      rw [h1, ← b.repr.norm_map diffK, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrepr_k : b.repr diffK k = ⟪v k, w⟫ - r * tVal (g k) := by
        rw [b.repr_apply_apply diffK k]
        dsimp only [diffK]
        rw [inner_sum]
        have hterm : ∀ j : Fin (d - 1),
            ⟪b k, (⟪v j, w⟫ - r * tVal (g j)) • b j⟫ =
              if k = j then ⟪v j, w⟫ - r * tVal (g j) else 0 := by
          intro j
          rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k j]
          split_ifs <;> ring
        calc
          (∑ j : Fin (d - 1), ⟪b k, (⟪v j, w⟫ - r * tVal (g j)) • b j⟫)
              = ∑ j : Fin (d - 1), (if k = j then ⟪v j, w⟫ - r * tVal (g j) else 0) :=
                Finset.sum_congr rfl fun j _ => hterm j
          _ = ⟪v k, w⟫ - r * tVal (g k) := by simp
      rw [hrepr_k, Real.norm_eq_abs, sq_abs]
    have hsq_bound : ‖x - qGrid g‖ ^ 2 ≤ ρ ^ 2 := by
      rw [hx_sub_q, norm_add_sq_real, horth_diff, mul_zero, add_zero, hnorm_diffK_sq]
      have hnorm_n_part : ‖⟪n, w⟫ • n‖ ^ 2 = |⟪n, w⟫| ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, hn_norm, mul_one]
      rw [hnorm_n_part]
      have hterm_n : |⟪n, w⟫| ^ 2 ≤ (r / (N : ℝ)) ^ 2 := by
        have h1 : |⟪n, w⟫| ≤ r / (N : ℝ) := by simpa [one_div, div_eq_inv_mul] using hslab
        exact sq_le_sq' (by linarith [abs_nonneg ⟪n, w⟫, div_pos hr hN_pos]) h1
      have hterm_k : ∀ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) ^ 2 ≤ (r / (N : ℝ)) ^ 2 := by
        intro k
        have hk := hg k
        have hmul : |⟪v k, w⟫ - r * tVal (g k)| ≤ r / (N : ℝ) := by
          have h1 : |⟪v k, w⟫ - r * tVal (g k)| = r * |⟪v k, w⟫ / r - tVal (g k)| := by
            have harg : ⟪v k, w⟫ - r * tVal (g k) = r * (⟪v k, w⟫ / r - tVal (g k)) := by
              field_simp [hr.ne']
            rw [harg, abs_mul, abs_of_pos hr]
          rw [h1]
          calc
            r * |⟪v k, w⟫ / r - tVal (g k)| ≤ r * (1 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hk hr.le
            _ = r / (N : ℝ) := by ring
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (⟪v k, w⟫ - r * tVal (g k)), div_pos hr hN_pos]) hmul
      have hsum_k :
          (∑ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) ^ 2) ≤ ((d - 1 : ℕ) : ℝ) * (r / (N : ℝ)) ^ 2 := by
        calc
          (∑ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) ^ 2)
              ≤ ∑ _k : Fin (d - 1), (r / (N : ℝ)) ^ 2 :=
                Finset.sum_le_sum fun k _ => hterm_k k
          _ = ((d - 1 : ℕ) : ℝ) * (r / (N : ℝ)) ^ 2 := by simp
      have hcast_d : 1 + ((d - 1 : ℕ) : ℝ) = (d : ℝ) := by
        rw [Nat.cast_sub hd]
        ring
      have hρ_sq : ρ ^ 2 = (d : ℝ) * (r / (N : ℝ)) ^ 2 := by
        dsimp only [ρ]
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt hd_pos.le]
      rw [hρ_sq]
      calc
        |⟪n, w⟫| ^ 2 + ∑ k : Fin (d - 1), (⟪v k, w⟫ - r * tVal (g k)) ^ 2
            ≤ (r / (N : ℝ)) ^ 2 + ((d - 1 : ℕ) : ℝ) * (r / (N : ℝ)) ^ 2 :=
              add_le_add hterm_n hsum_k
        _ = (1 + ((d - 1 : ℕ) : ℝ)) * (r / (N : ℝ)) ^ 2 := by ring
        _ = (d : ℝ) * (r / (N : ℝ)) ^ 2 := by rw [hcast_d]
    have hρ_nn : 0 ≤ ρ := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr.le) hN_pos.le
    exact le_of_sq_le_sq hsq_bound hρ_nn
  -- Filter grid indices whose closed ball intersects `E`, and pick one representative in `E` per cell.
  let activeGrid : Finset (Fin (d - 1) → Fin N) :=
    Finset.univ.filter (fun g => (E ∩ Metric.closedBall (qGrid g) ρ).Nonempty)
  let pick : (Fin (d - 1) → Fin N) → Euc d := fun g =>
    if h : (E ∩ Metric.closedBall (qGrid g) ρ).Nonempty then h.choose else p
  let C : Finset (Euc d) := activeGrid.image pick
  refine ⟨C, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨g, hg, rfl⟩
    have hne : (E ∩ Metric.closedBall (qGrid g) ρ).Nonempty := (Finset.mem_filter.mp hg).2
    dsimp only [pick]
    rw [dif_pos hne]
    exact hne.choose_spec.1
  · intro x hxE
    rcases hcover_grid x hxE with ⟨g, hxg⟩
    have hne : (E ∩ Metric.closedBall (qGrid g) ρ).Nonempty := ⟨x, hxE, hxg⟩
    have hg_act : g ∈ activeGrid := Finset.mem_filter.mpr ⟨Finset.mem_univ g, hne⟩
    have hq_mem : pick g ∈ C := Finset.mem_image_of_mem pick hg_act
    refine Set.mem_iUnion₂.mpr ⟨pick g, hq_mem, ?_⟩
    have hpick_spec : pick g ∈ Metric.closedBall (qGrid g) ρ := by
      dsimp only [pick]
      rw [dif_pos hne]
      exact hne.choose_spec.2
    rw [Metric.mem_ball]
    have hρ_pos : 0 < ρ := div_pos (mul_pos (Real.sqrt_pos.mpr hd_pos) hr) hN_pos
    have htri : dist x (pick g) ≤ 2 * ρ := by
      calc
        dist x (pick g) ≤ dist x (qGrid g) + dist (qGrid g) (pick g) := dist_triangle _ _ _
        _ = dist x (qGrid g) + dist (pick g) (qGrid g) := by rw [dist_comm (qGrid g) (pick g)]
        _ ≤ ρ + ρ := add_le_add (Metric.mem_closedBall.mp hxg) (Metric.mem_closedBall.mp hpick_spec)
        _ = 2 * ρ := by ring
    have h3ρ : 3 * ρ = (3 * Real.sqrt (d : ℝ) / (N : ℝ)) * r := by
      dsimp only [ρ]
      ring
    linarith
  · calc
      C.card ≤ activeGrid.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin (d - 1) → Fin N)).card := Finset.card_filter_le _ _
      _ = N ^ (d - 1) := by simp

/--
**Local Hausdorff Measure Zero for Uniformly Flat Balls**:
If `E ⊆ Γ`, `r₀ > 0`, `N ≥ 1`, every point `p ∈ E` is `(1 / N)`-flat in `Γ` at all scales
`r ∈ (0, r₀]`, and the single-step scaling factor satisfies `λ = 3 √d / N < 1` and
`θ = N^(d-1) * λ^s < 1`, then for any `p₀ ∈ E`, `μH[s] (E ∩ Metric.ball p₀ r₀) = 0`.
-/
private lemma hausdorffMeasure_zero_of_uniformly_flat_ball {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {s : ℝ≥0} {Γ E : Set (Euc d)} {p₀ : Euc d} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hE_sub : E ⊆ Γ) (hp₀ : p₀ ∈ E)
    (hflat : ∀ p ∈ E, ∀ r ∈ Set.Ioo 0 (2 * r₀), IsFlatAt Γ p r (1 / (N : ℝ)))
    (hlam_lt : 3 * Real.sqrt (d : ℝ) / (N : ℝ) < 1)
    (htheta_lt : (N : ℝ) ^ (d - 1) * (3 * Real.sqrt (d : ℝ) / (N : ℝ)) ^ (s : ℝ) < 1) :
    μH[(s : ℝ)] (E ∩ Metric.ball p₀ r₀) = 0 := by
  classical
  set lam : ℝ := 3 * Real.sqrt (d : ℝ) / (N : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hlam_pos : 0 < lam := div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hN_pos
  -- Build by induction a sequence of finite covers `C L` of `E ∩ B(p₀, r₀)` by balls of radius `lam^L * r₀`.
  have hstep : ∀ L : ℕ, ∃ C : Finset (Euc d),
      (∀ q ∈ C, q ∈ E) ∧
      E ∩ Metric.ball p₀ r₀ ⊆ ⋃ q ∈ C, Metric.ball q (lam ^ L * r₀) ∧
      C.card ≤ (N ^ (d - 1)) ^ L := by
    intro L
    induction L with
    | zero =>
      refine ⟨{p₀}, ?_, ?_, ?_⟩
      · intro q hq
        rw [Finset.mem_singleton.mp hq]
        exact hp₀
      · intro x hx
        refine Set.mem_iUnion₂.mpr ⟨p₀, Finset.mem_singleton_self p₀, ?_⟩
        simpa using hx.2
      · simp
    | succ L ih =>
      rcases ih with ⟨C, hC_mem, hC_cov, hC_card⟩
      have hrL_pos : 0 < lam ^ L * r₀ := mul_pos (pow_pos hlam_pos L) hr₀
      have hlamL_le1 : lam ^ L ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt.le
      have hrL_lt : lam ^ L * r₀ < 2 * r₀ := by nlinarith
      have hchild_ex : ∀ p ∈ C, ∃ D : Finset (Euc d),
          (∀ q ∈ D, q ∈ E) ∧
          E ∩ Metric.ball p (lam ^ L * r₀) ⊆ ⋃ q ∈ D, Metric.ball q (lam * (lam ^ L * r₀)) ∧
          D.card ≤ N ^ (d - 1) := by
        intro p hpC
        have hpE : p ∈ E := hC_mem p hpC
        have hfl := hflat p hpE (lam ^ L * r₀) ⟨hrL_pos, hrL_lt⟩
        have hsub : E ∩ Metric.ball p (lam ^ L * r₀) ⊆ Γ ∩ Metric.ball p (lam ^ L * r₀) :=
          Set.inter_subset_inter_left _ hE_sub
        rcases flat_ball_covered_by_smaller_balls hd hN hrL_pos hsub hfl with ⟨D, hD_mem, hD_cov, hD_card⟩
        exact ⟨D, fun q hq => (hD_mem q hq).1, hD_cov, hD_card⟩
      let child : Euc d → Finset (Euc d) := fun p =>
        if h : p ∈ C then (hchild_ex p h).choose else ∅
      refine ⟨C.biUnion child, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨p, hpC, hqD⟩
        dsimp only [child] at hqD
        rw [dif_pos hpC] at hqD
        exact (hchild_ex p hpC).choose_spec.1 q hqD
      · intro x hx
        rcases Set.mem_iUnion₂.mp (hC_cov hx) with ⟨p, hpC, hxBp⟩
        have hxEp : x ∈ E ∩ Metric.ball p (lam ^ L * r₀) := ⟨hx.1, hxBp⟩
        rcases Set.mem_iUnion₂.mp ((hchild_ex p hpC).choose_spec.2.1 hxEp) with ⟨q, hqD, hxBq⟩
        have hqU : q ∈ C.biUnion child := by
          refine Finset.mem_biUnion.mpr ⟨p, hpC, ?_⟩
          dsimp only [child]
          rw [dif_pos hpC]
          exact hqD
        refine Set.mem_iUnion₂.mpr ⟨q, hqU, ?_⟩
        have hrad : lam ^ (L + 1) * r₀ = lam * (lam ^ L * r₀) := by rw [pow_succ']; ring
        rw [hrad]
        exact hxBq
      · calc
          (C.biUnion child).card ≤ ∑ p ∈ C, (child p).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ C, N ^ (d - 1) := by
            refine Finset.sum_le_sum fun p hpC => ?_
            dsimp only [child]
            rw [dif_pos hpC]
            exact (hchild_ex p hpC).choose_spec.2.2
          _ = C.card * N ^ (d - 1) := by simp
          _ ≤ (N ^ (d - 1)) ^ L * N ^ (d - 1) := Nat.mul_le_mul_right _ hC_card
          _ = (N ^ (d - 1)) ^ (L + 1) := by rw [pow_succ]
  choose C _hC_mem hC_cov hC_card using hstep
  -- Apply `hausdorffMeasure_le_liminf_sum` to the finite covers `{Metric.ball q (lam^L * r₀) | q ∈ C L}`.
  let ρ : ℕ → ℝ≥0∞ := fun L => ENNReal.ofReal (2 * (lam ^ L * r₀))
  have hρ_tendsto : Tendsto ρ atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => 2 * (lam ^ L * r₀)) atTop (𝓝 (2 * (0 * r₀))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt).mul_const r₀).const_mul 2
    rw [zero_mul, mul_zero] at h1
    simpa [ρ] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  let ι : ℕ → Type := fun L => {q : Euc d // q ∈ C L}
  let t : ∀ L : ℕ, ι L → Set (Euc d) := fun L q => Metric.ball q.1 (lam ^ L * r₀)
  have hball_diam : ∀ (q : Euc d) (R : ℝ), EMetric.diam (Metric.ball q R) ≤ ENNReal.ofReal (2 * R) := by
    intro q R
    refine EMetric.diam_le fun a ha b hb => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : dist a q < R := Metric.mem_ball.mp ha
    have h2 : dist b q < R := Metric.mem_ball.mp hb
    have h3 : dist a b ≤ dist a q + dist b q := dist_triangle_right a b q
    linarith
  have ht_diam : ∀ᶠ L in atTop, ∀ i : ι L, EMetric.diam (t L i) ≤ ρ L :=
    Filter.Eventually.of_forall fun L i => hball_diam i.1 (lam ^ L * r₀)
  have ht_cov : ∀ᶠ L in atTop, E ∩ Metric.ball p₀ r₀ ⊆ ⋃ i : ι L, t L i := by
    refine Filter.Eventually.of_forall fun L x hx => ?_
    rcases Set.mem_iUnion₂.mp (hC_cov L hx) with ⟨q, hq, hxq⟩
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
  have hle_liminf := Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) (E ∩ Metric.ball p₀ r₀) ρ hρ_tendsto t ht_diam ht_cov
  set θ : ℝ := (N : ℝ) ^ (d - 1) * lam ^ (s : ℝ)
  have hθ_nn : 0 ≤ θ := mul_nonneg (pow_nonneg hN_pos.le _) (Real.rpow_nonneg hlam_pos.le _)
  have hsum_le : ∀ L : ℕ,
      (∑ i : ι L, (EMetric.diam (t L i)) ^ (s : ℝ)) ≤
        ENNReal.ofReal ((2 * r₀) ^ (s : ℝ) * θ ^ L) := by
    intro L
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    have hdiam_pow : ∀ i : ι L,
        (EMetric.diam (t L i)) ^ (s : ℝ) ≤ ENNReal.ofReal ((2 * (lam ^ L * r₀)) ^ (s : ℝ)) := by
      intro i
      have h1 : EMetric.diam (t L i) ≤ ρ L := hball_diam i.1 (lam ^ L * r₀)
      calc
        (EMetric.diam (t L i)) ^ (s : ℝ) ≤ (ρ L) ^ (s : ℝ) :=
          ENNReal.rpow_le_rpow h1 hs_nn
        _ = ENNReal.ofReal ((2 * (lam ^ L * r₀)) ^ (s : ℝ)) := by
          dsimp only [ρ]
          have h2_nn : 0 ≤ 2 * (lam ^ L * r₀) := by positivity
          exact ENNReal.ofReal_rpow_of_nonneg h2_nn hs_nn
    calc
      (∑ i : ι L, (EMetric.diam (t L i)) ^ (s : ℝ))
          ≤ ∑ _i : ι L, ENNReal.ofReal ((2 * (lam ^ L * r₀)) ^ (s : ℝ)) :=
            Finset.sum_le_sum fun i _ => hdiam_pow i
      _ = (Fintype.card (ι L) : ℝ≥0∞) * ENNReal.ofReal ((2 * (lam ^ L * r₀)) ^ (s : ℝ)) := by
            simp
      _ = ((C L).card : ℝ≥0∞) * ENNReal.ofReal ((2 * (lam ^ L * r₀)) ^ (s : ℝ)) := by
            simp [ι]
      _ ≤ (((N ^ (d - 1)) ^ L : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * (lam ^ L * r₀)) ^ (s : ℝ)) :=
            mul_le_mul_right' (Nat.cast_le.mpr (hC_card L)) _
      _ = ENNReal.ofReal ((((N ^ (d - 1)) ^ L : ℕ) : ℝ) * (2 * (lam ^ L * r₀)) ^ (s : ℝ)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal ((2 * r₀) ^ (s : ℝ) * θ ^ L) := by
            congr 1
            have hpow_split : (2 * (lam ^ L * r₀)) ^ (s : ℝ) =
                (2 * r₀) ^ (s : ℝ) * (lam ^ (s : ℝ)) ^ L := by
              have hrearr : 2 * (lam ^ L * r₀) = (2 * r₀) * lam ^ L := by ring
              rw [hrearr, Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast lam L, ← Real.rpow_mul hlam_pos.le,
                mul_comm (L : ℝ) (s : ℝ), Real.rpow_mul hlam_pos.le, Real.rpow_natCast]
            rw [hpow_split]
            push_cast
            dsimp only [θ]
            rw [mul_pow]
            ring
  have hupper_tendsto : Tendsto (fun L : ℕ => ENNReal.ofReal ((2 * r₀) ^ (s : ℝ) * θ ^ L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => (2 * r₀) ^ (s : ℝ) * θ ^ L) atTop (𝓝 ((2 * r₀) ^ (s : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn htheta_lt).const_mul _
    rw [mul_zero] at h1
    simpa using (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hliminf_zero : liminf (fun L : ℕ => ∑ i : ι L, (EMetric.diam (t L i)) ^ (s : ℝ)) atTop = 0 := by
    refine le_antisymm ?_ (zero_le _)
    calc
      liminf (fun L : ℕ => ∑ i : ι L, (EMetric.diam (t L i)) ^ (s : ℝ)) atTop
          ≤ liminf (fun L : ℕ => ENNReal.ofReal ((2 * r₀) ^ (s : ℝ) * θ ^ L)) atTop :=
            Filter.liminf_le_liminf (Filter.Eventually.of_forall hsum_le)
      _ = 0 := hupper_tendsto.liminf_eq
  exact le_antisymm (hle_liminf.trans_eq hliminf_zero) (zero_le _)

/--
**Theorem G7.3a — Jones `β_∞` Flatness–Hausdorff Dimension Theorem
(`dimH_le_pred_of_everywhere_asymptotically_flat`)**:
For every dimension `d ≥ 2` and every subset `Γ : Set (Euc d)`, if `Γ` is everywhere
asymptotically flat (`∀ p ∈ Γ, ∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, IsFlatAt Γ p r ε`), then
`dimH Γ ≤ ((d - 1 : ℕ) : ENNReal)`.
-/
theorem dimH_le_pred_of_everywhere_asymptotically_flat {d : ℕ} (hd : 2 ≤ d)
    {Γ : Set (Euc d)}
    (hflat : ∀ p ∈ Γ, ∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀, IsFlatAt Γ p r ε) :
    dimH Γ ≤ ((d - 1 : ℕ) : ENNReal) := by
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
  -- It suffices to show `dimH Γ ≤ s` for every `s : ℝ≥0` with `((d - 1 : ℕ) : ℝ) < s`.
  by_contra hgt
  push_neg at hgt
  rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hgt with ⟨s, hs_gt, hs_lt⟩
  have hs_real : ((d - 1 : ℕ) : ℝ) < (s : ℝ) := by
    have h1 : (((d - 1 : ℕ) : ℝ≥0) : ℝ≥0∞) < (s : ℝ≥0∞) := by simpa using hs_gt
    exact_mod_cast (ENNReal.coe_lt_coe.mp h1)
  set α : ℝ := (s : ℝ) - ((d - 1 : ℕ) : ℝ)
  have hα_pos : 0 < α := sub_pos.mpr hs_real
  -- Choose `N : ℕ` large enough that `3 √d / N < 1` and `N^(d-1) * (3 √d / N)^s < 1`.
  set K₀ : ℝ := (3 * Real.sqrt (d : ℝ)) ^ (s : ℝ)
  have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) _
  -- Note `N^(d-1) * (3 √d / N)^s = K₀ * N^(-α) < 1 ↔ K₀ < N^α ↔ K₀^(1/α) < N`.
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (max (1 : ℝ) (3 * Real.sqrt (d : ℝ))) (K₀ ^ (1 / α)))
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt
    exact_mod_cast h1.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hlam_lt : 3 * Real.sqrt (d : ℝ) / (N : ℝ) < 1 := by
    rw [div_lt_one hN_pos]
    exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt
  have htheta_lt : (N : ℝ) ^ (d - 1) * (3 * Real.sqrt (d : ℝ) / (N : ℝ)) ^ (s : ℝ) < 1 := by
    have hK_lt_Nα : K₀ < (N : ℝ) ^ α := by
      have h1 : K₀ ^ (1 / α) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hK₀_pos.le _) h1 hα_pos
      rwa [← Real.rpow_mul hK₀_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h2
    have heq : (N : ℝ) ^ (d - 1) * (3 * Real.sqrt (d : ℝ) / (N : ℝ)) ^ (s : ℝ) =
        K₀ / (N : ℝ) ^ α := by
      rw [Real.div_rpow (by positivity) hN_pos.le]
      dsimp only [K₀, α]
      rw [Real.rpow_sub hN_pos, Real.rpow_natCast]
      have hNs_ne : (N : ℝ) ^ (s : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hNd_ne : (N : ℝ) ^ (d - 1) ≠ 0 := (pow_pos hN_pos _).ne'
      field_simp [hNs_ne, hNd_ne]
      ring
    rw [heq, div_lt_one (Real.rpow_pos_of_pos hN_pos _)]
    exact hK_lt_Nα
  -- Decompose `Γ = ⋃ m : ℕ, Γ_m` by uniform flatness threshold `1 / (m + 1)`.
  set ε : ℝ := 1 / (N : ℝ)
  have hε_pos : 0 < ε := div_pos one_pos hN_pos
  let Γm : ℕ → Set (Euc d) := fun m =>
    {p ∈ Γ | ∀ r ∈ Set.Ioo (0 : ℝ) (1 / ((m + 1 : ℕ) : ℝ)), IsFlatAt Γ p r ε}
  have hΓ_eq : Γ = ⋃ m : ℕ, Γm m := by
    ext p
    simp only [Set.mem_iUnion, Γm, Set.mem_setOf_eq]
    constructor
    · intro hp
      rcases hflat p hp ε hε_pos with ⟨r₀, hr₀, hr_fl⟩
      rcases exists_nat_one_div_lt hr₀ with ⟨m, hm⟩
      have hm' : 1 / ((m + 1 : ℕ) : ℝ) < r₀ := by simpa [Nat.cast_add, Nat.cast_one] using hm
      refine ⟨m, hp, fun r hr => hr_fl r ⟨hr.1, hr.2.trans hm'⟩⟩
    · rintro ⟨_, hp, _⟩
      exact hp
  -- Show `dimH (Γm m) ≤ s` for every `m : ℕ` using a countable dense cover of `Euc d`.
  have hdim_m : ∀ m : ℕ, dimH (Γm m) ≤ (s : ℝ≥0∞) := by
    intro m
    set r₀ : ℝ := 1 / (2 * ((m + 1 : ℕ) : ℝ))
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hr₀_pos : 0 < r₀ := div_pos one_pos (by linarith)
    have h2r₀ : 2 * r₀ = 1 / ((m + 1 : ℕ) : ℝ) := by
      dsimp only [r₀]
      field_simp [hm_pos.ne']
    rcases TopologicalSpace.exists_countable_dense (Euc d) with ⟨D, hD_count, hD_dense⟩
    have hcov_D : Γm m = ⋃ q ∈ D, (Γm m ∩ Metric.ball q (r₀ / 2)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        rcases Metric.dense_iff.mp hD_dense x (r₀ / 2) (half_pos hr₀_pos) with ⟨q, hqx, hqD⟩
        exact ⟨q, hqD, hx, by rwa [Metric.mem_ball, dist_comm]⟩
      · rintro ⟨_, _, hx, _⟩
        exact hx
    rw [hcov_D, dimH_bUnion hD_count]
    refine iSup₂_le fun q _ => ?_
    by_cases hne : (Γm m ∩ Metric.ball q (r₀ / 2)).Nonempty
    · rcases hne with ⟨p₀, hp₀m, hp₀B⟩
      have hsub_ball : Γm m ∩ Metric.ball q (r₀ / 2) ⊆ Γm m ∩ Metric.ball p₀ r₀ := by
        intro x ⟨hxm, hxB⟩
        refine ⟨hxm, ?_⟩
        rw [Metric.mem_ball] at hxB hp₀B ⊢
        calc
          dist x p₀ ≤ dist x q + dist q p₀ := dist_triangle _ _ _
          _ = dist x q + dist p₀ q := by rw [dist_comm q p₀]
          _ < r₀ / 2 + r₀ / 2 := add_lt_add hxB hp₀B
          _ = r₀ := add_halves r₀
      have hμ0 : μH[(s : ℝ)] (Γm m ∩ Metric.ball p₀ r₀) = 0 := by
        refine hausdorffMeasure_zero_of_uniformly_flat_ball hd1 hN1 hr₀_pos
          (fun _ hx => hx.1) hp₀m ?_ hlam_lt htheta_lt
        intro p hp r hr
        rw [h2r₀] at hr
        exact hp.2 r hr
      exact (dimH_mono hsub_ball).trans
        (dimH_le_of_hausdorffMeasure_ne_top (by rw [hμ0]; exact ENNReal.zero_ne_top))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, dimH_empty]
      exact zero_le _
  have hdim_le : dimH Γ ≤ (s : ℝ≥0∞) := by
    rw [hΓ_eq, dimH_iUnion]
    exact iSup_le hdim_m
  exact not_lt_of_ge hdim_le hs_lt

/--
**Flagship Contrapositive Directly Over `CoreDefinitions.HasFractalBoundary`
(`hasFractalBoundary_implies_exists_nonflat_point`)**:
For every dimension `d ≥ 2` and every domain `Ω : Set (Euc d)` with fractal boundary
(`HasFractalBoundary Ω`, i.e., `((d - 1 : ℕ) : ENNReal) < dimH (frontier Ω)`), there exists a
boundary point `p₀ ∈ frontier Ω` and a fixed flatness obstruction `ε₀ > 0` such that `frontier Ω`
fails to be `ε₀`-flat at `(p₀, r)` at arbitrarily small scales `r > 0`.
-/
theorem hasFractalBoundary_implies_exists_nonflat_point {d : ℕ} (hd : 2 ≤ d)
    {Ω : Set (Euc d)} (hfrac : HasFractalBoundary Ω) :
    ∃ p₀ ∈ frontier Ω, ∃ ε₀ > 0, ∀ r₀ > 0, ∃ r ∈ Set.Ioo (0 : ℝ) r₀,
      ¬ IsFlatAt (frontier Ω) p₀ r ε₀ := by
  by_contra h
  push_neg at h
  have hle : dimH (frontier Ω) ≤ ((d - 1 : ℕ) : ENNReal) :=
    dimH_le_pred_of_everywhere_asymptotically_flat hd h
  exact (not_lt_of_ge hle) hfrac

end JonesFlatnessHausdorffDimension

/-! ## Section 4: Theorem G7.3b — Real-Space Cone-Positivity Barrier -/

section ConePositivityBarrier

/-- Directional derivative `∂_e v(x) = D v(x)[e]` in `Euc d` via Mathlib `fderiv`. -/
noncomputable def dirDeriv {d : ℕ} (v : Euc d → ℝ) (e x : Euc d) : ℝ :=
  fderiv ℝ v x e

/--
**Theorem G7.3b — Real-Space Cone-Positivity Barrier (`cone_positivity_barrier_real`)**:
On `U := Ω_j ∩ Metric.ball 0 (1 / 2)`, if the Monograph §5.3 auxiliary barrier
`h̃(x) := 4 * ∂_e w_j(x) - w_j(x) + (1 / (4 d)) * ‖x - x₀‖²`
is continuous on `closure U`, `C²` on `U`, strictly superharmonic (`laplacian h̃ < 0`) on `U`,
and nonnegative on `frontier U`, then at `x₀ ∈ U`:
`0 ≤ 4 * ∂_e w_j(x₀) - w_j(x₀)`.
-/
theorem cone_positivity_barrier_real {d : ℕ} {Ω_j : Set (Euc d)}
    (hΩ_open : IsOpen Ω_j) {x₀ : Euc d}
    (hx₀ : x₀ ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2))
    (e : Euc d) (w_j : Euc d → ℝ)
    (hcont : ContinuousOn
      (fun x : Euc d => 4 * dirDeriv w_j e x - w_j x + (1 / (4 * (d : ℝ))) * ‖x - x₀‖ ^ 2)
      (closure (Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2))))
    (hc2 : ∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2),
      ContDiffAt ℝ 2
        (fun y : Euc d => 4 * dirDeriv w_j e y - w_j y + (1 / (4 * (d : ℝ))) * ‖y - x₀‖ ^ 2) x)
    (hsup : ∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2),
      laplacian
        (fun y : Euc d => 4 * dirDeriv w_j e y - w_j y + (1 / (4 * (d : ℝ))) * ‖y - x₀‖ ^ 2) x < 0)
    (hbdy : ∀ z ∈ frontier (Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2)),
      0 ≤ 4 * dirDeriv w_j e z - w_j z + (1 / (4 * (d : ℝ))) * ‖z - x₀‖ ^ 2) :
    0 ≤ 4 * dirDeriv w_j e x₀ - w_j x₀ := by
  set U : Set (Euc d) := Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2)
  let htilde : Euc d → ℝ :=
    fun x => 4 * dirDeriv w_j e x - w_j x + (1 / (4 * (d : ℝ))) * ‖x - x₀‖ ^ 2
  have hU_open : IsOpen U := hΩ_open.inter Metric.isOpen_ball
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_right
  rcases superharmonic_min_on_frontier hU_open hU_bdd hcont hc2 hsup (subset_closure hx₀) with
    ⟨z, hz_fr, hz_le⟩
  have h0 : 0 ≤ htilde z := hbdy z hz_fr
  have hx0_eval : htilde x₀ = 4 * dirDeriv w_j e x₀ - w_j x₀ := by
    simp [htilde]
  have hz_le' : htilde z ≤ htilde x₀ := hz_le
  linarith

/--
**PDE & Boundary-Data Instantiation of the Cone-Positivity Barrier (`cone_positivity_barrier_from_pde`)**:
Explicitly computes `laplacian h̃ = 4 Δ(∂_e w_j) - Δw_j + 1 / 2 < 0` from the PDE inequality
`4 Δ(∂_e w_j) - Δw_j < -(1 / 2)` on `Ω_j ∩ B(0, 1/2)`, and checks `0 ≤ h̃` on
`frontier (Ω_j ∩ B(0, 1/2))` from:
1. vanishing free-boundary data `w_j = 0` and `∂_e w_j = 0` on `frontier Ω_j ∩ closedBall 0 (1/2)`,
2. smallness `-(1 / (64 d)) ≤ 4 ∂_e w_j - w_j` on `closure Ω_j ∩ sphere 0 (1/2)` when
   `x₀ ∈ Ω_j ∩ B(0, 1/4)`,
yielding `0 ≤ 4 * dirDeriv w_j e x₀ - w_j x₀`.
-/
theorem cone_positivity_barrier_from_pde {d : ℕ} (hd : 1 ≤ d) {Ω_j : Set (Euc d)}
    (hΩ_open : IsOpen Ω_j) {x₀ : Euc d}
    (hx₀_Ω : x₀ ∈ Ω_j) (hx₀_ball : x₀ ∈ Metric.ball (0 : Euc d) (1 / 4))
    (e : Euc d) (w_j : Euc d → ℝ)
    (hw_cont : ContinuousOn w_j (closure (Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2))))
    (hdw_cont : ContinuousOn (dirDeriv w_j e) (closure (Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2))))
    (hw_c2 : ∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2), ContDiffAt ℝ 2 w_j x)
    (hdw_c2 : ∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2), ContDiffAt ℝ 2 (dirDeriv w_j e) x)
    (hpde : ∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2),
      4 * laplacian (dirDeriv w_j e) x - laplacian w_j x < -(1 / 2))
    (hfb : ∀ z ∈ frontier Ω_j ∩ Metric.closedBall (0 : Euc d) (1 / 2),
      w_j z = 0 ∧ dirDeriv w_j e z = 0)
    (hsph : ∀ z ∈ closure Ω_j ∩ Metric.sphere (0 : Euc d) (1 / 2),
      -(1 / (64 * (d : ℝ))) ≤ 4 * dirDeriv w_j e z - w_j z) :
    0 ≤ 4 * dirDeriv w_j e x₀ - w_j x₀ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hx₀_half : x₀ ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2) := by
    refine ⟨hx₀_Ω, ?_⟩
    rw [Metric.mem_ball] at hx₀_ball ⊢
    linarith
  have hq_c2 : ContDiff ℝ 2 (fun x : Euc d => (1 / (4 * (d : ℝ))) * ‖x - x₀‖ ^ 2) :=
    (contDiff_const.mul (contDiff_norm_sub_sq x₀)).of_le le_top
  refine cone_positivity_barrier_real hΩ_open hx₀_half e w_j ?_ ?_ ?_ ?_
  · exact ((continuousOn_const.mul hdw_cont).sub hw_cont).add hq_c2.continuous.continuousOn
  · intro x hx
    exact ((contDiffAt_const.mul (hdw_c2 x hx)).sub (hw_c2 x hx)).add hq_c2.contDiffAt
  · intro x hx
    have hlin_c2 : ContDiffAt ℝ 2 (fun y : Euc d => 4 * dirDeriv w_j e y - w_j y) x :=
      (contDiffAt_const.mul (hdw_c2 x hx)).sub (hw_c2 x hx)
    rw [laplacian_add hlin_c2 hq_c2.contDiffAt,
      laplacian_sub (contDiffAt_const.mul (hdw_c2 x hx)) (hw_c2 x hx),
      laplacian_const_mul 4 (hdw_c2 x hx),
      laplacian_const_mul _ ((contDiff_norm_sub_sq x₀).of_le le_top).contDiffAt,
      laplacian_norm_sub_sq x₀ x]
    have hcalc : 1 / (4 * (d : ℝ)) * (2 * (d : ℝ)) = 1 / 2 := by
      field_simp [hd_pos.ne']
      ring
    rw [hcalc]
    linarith [hpde x hx]
  · intro z hz_fr
    have hz_cl : z ∈ closure Ω_j ∩ Metric.closedBall (0 : Euc d) (1 / 2) := by
      have h1 : closure (Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2)) ⊆
          closure Ω_j ∩ closure (Metric.ball (0 : Euc d) (1 / 2)) := closure_inter_subset_inter_closure _ _
      have h2 := h1 (frontier_subset_closure hz_fr)
      rwa [closure_ball (0 : Euc d) (by norm_num : (1 / 2 : ℝ) ≠ 0)] at h2
    rcases frontier_inter_subset Ω_j (Metric.ball (0 : Euc d) (1 / 2)) hz_fr with ⟨hzΩ, _⟩ | ⟨_, hzB⟩
    · rcases hfb z ⟨hzΩ, hz_cl.2⟩ with ⟨hw0, hdw0⟩
      rw [hw0, hdw0]
      have hquad_nn : 0 ≤ (1 / (4 * (d : ℝ))) * ‖z - x₀‖ ^ 2 :=
        mul_nonneg (div_nonneg zero_le_one (by linarith)) (sq_nonneg _)
      linarith
    · rw [frontier_ball (0 : Euc d) (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hzB
      have hz_norm : ‖z‖ = 1 / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hzB
      have hx0_norm : ‖x₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀_ball
      have hdist_ge : 1 / 4 ≤ ‖z - x₀‖ := by
        have htri : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - x₀) x₀
        linarith
      have hsq_ge : (1 / 4 : ℝ) ^ 2 ≤ ‖z - x₀‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (z - x₀)]) hdist_ge
      have hquad_ge : 1 / (64 * (d : ℝ)) ≤ (1 / (4 * (d : ℝ))) * ‖z - x₀‖ ^ 2 := by
        have h1 : (1 / (4 * (d : ℝ))) * (1 / 4 : ℝ) ^ 2 ≤ (1 / (4 * (d : ℝ))) * ‖z - x₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (div_nonneg zero_le_one (by linarith))
        have hcalc : (1 / (4 * (d : ℝ))) * (1 / 4 : ℝ) ^ 2 = 1 / (64 * (d : ℝ)) := by
          field_simp [hd_pos.ne']
          ring
        linarith
      have hsph_z := hsph z ⟨hz_cl.1, hzB⟩
      linarith

end ConePositivityBarrier

end PompeiuMathlib
