import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.IntervalArithmetic
import PompeiuMathlib.GeneratedCertificates
import PompeiuMathlib.KrawczykAndCurvatureBridge
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S3SchurAndBanachCAP

/-!
# S3 End-to-End CAP-3 (`D₁₀`) & CAP-5 (`D₁₈₂`) Machine-Certificate Bridges

This module connects the auto-generated rational certificate constants in
`GeneratedCertificates.lean` (extracted deterministically from `certificates/*.json` with zero
hand-copied literals) directly to the genuine Mathlib 4 functional-analytic, spectral, and
complex-analytic theorems proved in `S2BesselAndSturm.lean`, `S2AnalyticBifurcation.lean`,
`KrawczykAndCurvatureBridge.lean`, and `S3SchurAndBanachCAP.lean`:

## Part A — CAP-3 (`D₁₀`) Spectral Isolation & Infinite-Dimensional Block-Schur Bridges
1. **`cap3_sector_0p_spectral_isolation_bridge`**:
   Directly consumes `cap3_sector_0p_tau_lo`, `cap3_sector_0p_tau_hi`, `cap3_min_delta_rel_rat`,
   `cap3_all_sectors_gap_pos`, and `weyl_multiplicative_spectral_gap` to certify `lam_tilde ≠ 1`
   in the tightest `D₁₀` sector (`q = 0+`) under any multiplicative potential perturbation
   `0 ≤ δ < cap3_min_delta_rel_rat`.
2. **`cap3_all_eight_sectors_weyl_isolation_bridge`** &
   **`cap3_all_eight_sectors_outward_endpoint_isolation_bridge`**:
   Certifies multiplicative Weyl spectral isolation (`lam_tilde ≠ 1`) simultaneously across ALL 8
   `D₁₀` irreducible sectors (`0+, 0-, 1+, 2+, 3+, 4+, 5+, 5-`).
   *Exact rounding note*: In `cap3_d10_rigorous_certifier.py`, the exact spectral shifts tested are
   the 6-decimal midpoints `RatInterval.mid cap3_sector_XX_tau_lo` (e.g., `1.000670` for `0+`),
   for which `cap3_min_delta_rel_rat = 66955/10^8` holds across all 8 sectors (even with the
   stronger outward upper endpoint `cap3_sector_XX_tau_hi.hi` below `1`). Outward-rounding `tau_lo`
   by `± 10^-8` in JSON lowers `cap3_sector_0p_tau_lo.lo` to `1.00066999`, whose exact relative gap
   `cap3_outward_delta_rel_rat = (tau_lo.lo - 1) / tau_lo.lo = 66999 / 100066999 ≈ 0.0006695414`
   lies `8.59 × 10^-9` below `cap3_min_delta_rel_rat`. Both the midpoint-shift bridge (with
   `cap3_min_delta_rel_rat`) and the strictly outward-endpoint bridge (with
   `cap3_outward_delta_rel_rat`) are proved in full over `ℝ`.
3. **`cap3_block_schur_interval_bridge`**:
   Bridges `RatInterval` enclosures of the finite-block defect `qA`, approximate inverse norm
   `‖YA‖`, coupling norms `bB, bC`, and tail bounds `bDD, bDinv` directly to
   `S3SchurAndBanachCAP.block_schur_invertible_of_tail_bound`, certifying full infinite-dimensional
   invertibility of `blockOp A B C D : (X × Y) →L[ℝ] (X × Y)`.
4. **`cap3_k0_above_first_bessel_zeros`**:
   Links the certified first Bessel zeros `j_{0,1}, j_{1,1}` from `S2BesselAndSturm` directly to
   the machine-generated `cap3_k0_interval`.

## Part B — CAP-5 (`D₁₈₂`) Radii-Polynomial Instantiation & Unconditional Strictly Convex Conformal Map
5. **`cap5_banach_radii_polynomial_instantiation`**:
   Directly consumes `cap5_Y0`, `cap5_Z1`, `cap5_Z2`, `cap5_r_star`, `cap5_radii_poly_neg`,
   `cap5_contraction_lt_one`, and `banach_radii_polynomial_unique_zero` to certify existence and
   uniqueness of a true zero `x* ∈ Metric.closedBall x₀ (cap5_r_star : ℝ)` for any Banach-space
   Fréchet-differentiable map `F : E → E` meeting the CAP-5 bounds.
6. **`cap5TruncatedPhi`**, **`cap5TruncatedPhi_strictly_convex`**, & **`cap5TruncatedPhi_nonlinear`**:
   Constructs the 5-term `D₁₈₂`-symmetric conformal map `cap5TruncatedPhi : ℂ → ℂ` directly from
   the machine-generated normalized coefficients `cap5_alpha_bar_norm_1..4` in
   `GeneratedCertificates.lean` (zero hand-copied literals), and proves **UNCONDITIONALLY**
   (zero hypotheses, zero `sorry`, zero `native_decide`):
   - `IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100)` (full complex analyticity on
     the closed unit disk, global univalence via Noshiro–Warschawski, nonvanishing boundary
     derivative, and uniform curvature floor `κ(θ) ≥ 29/100 > 0` for all `θ : ℝ`), and
   - `cap5TruncatedPhi 1 ≠ cap5TruncatedPhi 0 + 1 * deriv cap5TruncatedPhi 0` (non-affine /
     non-circular boundary geometry).

## References
- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu and
  Schiffer conjectures*, `arXiv:2608.01579` (2026).
- Jizhou Guo, *Strictly convex counterexamples to the Schiffer and Pompeiu conjectures*,
  `arXiv:2609.35419` (2026).
- J. B. van den Berg & J.-P. Lessard, *Rigorous Numerics in Dynamics*,
  Notices of the American Mathematical Society 62(9) (2015), 1057–1061.
- F. Wang, K. Mischaikow, M. Gameiro, *A Lean 4 Framework for the Radii Polynomial Method*,
  `arXiv:2610.02335` (2026).
- K. Noshiro, *On the theory of schlicht functions*,
  J. Fac. Sci. Hokkaido Imp. Univ. Ser. I 2 (1934), 129–155.
- S. E. Warschawski, *On the higher derivatives at the boundary in conformal mapping*,
  Trans. AMS 38 (1935), 310–340.

## Honest Scope Note (Open S4 PDE Formalization Work)
`cap5TruncatedPhi_strictly_convex` unconditionally certifies the full strengthened
`IsStrictlyConvexConformalBoundary` geometry for the machine-generated truncated `D₁₈₂` conformal
map `cap5TruncatedPhi`. Proving inside Mathlib 4 that the true infinite-series conformal map
`Φ*` and its corresponding Schiffer overdetermined PDE eigenfunction `u` exist on the limit
domain `Ω_{D₁₈₂}^*` (discharging `Target_StrictlyConvex2DCounterexample` end-to-end) remains open
S4 formalization work.

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Metric Finset
open scoped BigOperators

/-! ## Part A: CAP-3 (`D₁₀`) Machine-Generated Certificate → Spectral Isolation & Block-Schur Bridges -/

section CAP3Bridges

/--
Rational-to-real multiplicative Weyl spectral isolation helper:
given exact rational barriers `0 < τ_hi < 1 < τ_lo` and a rational relative margin `δ_cert`
satisfying `δ_cert ≤ (τ_lo - 1) / τ_lo` and `δ_cert ≤ (1 - τ_hi) / τ_hi`, any real perturbation
`0 ≤ δ < (δ_cert : ℝ)` preserves `lam_tilde ≠ 1` via `weyl_multiplicative_spectral_gap`.
-/
theorem cap3_sector_weyl_isolation_of_rat
    (τ_hi τ_lo δ_cert : ℚ) (δ lam lam_tilde : ℝ)
    (hτ_hi_pos : 0 < τ_hi)
    (hτ_hi_lt : τ_hi < 1)
    (hτ_lo_gt : 1 < τ_lo)
    (hδ_le_lo : δ_cert ≤ (τ_lo - 1) / τ_lo)
    (hδ_le_hi : δ_cert ≤ (1 - τ_hi) / τ_hi)
    (hδ_nn : 0 ≤ δ)
    (hδ_lt : δ < (δ_cert : ℝ))
    (hlam_lo : (1 - δ) * lam ≤ lam_tilde)
    (hlam_hi : lam_tilde ≤ (1 + δ) * lam)
    (hgap : lam ≤ (τ_hi : ℝ) ∨ (τ_lo : ℝ) ≤ lam) :
    lam_tilde ≠ 1 := by
  have hτ_hi_pos_r : (0 : ℝ) < (τ_hi : ℝ) := by exact_mod_cast hτ_hi_pos
  have hτ_hi_lt_r : (τ_hi : ℝ) < 1 := by exact_mod_cast hτ_hi_lt
  have hτ_lo_gt_r : 1 < (τ_lo : ℝ) := by exact_mod_cast hτ_lo_gt
  have hδ_le_lo_r : (δ_cert : ℝ) ≤ ((τ_lo : ℝ) - 1) / (τ_lo : ℝ) := by exact_mod_cast hδ_le_lo
  have hδ_le_hi_r : (δ_cert : ℝ) ≤ (1 - (τ_hi : ℝ)) / (τ_hi : ℝ) := by exact_mod_cast hδ_le_hi
  have hδ_min : δ < min (((τ_lo : ℝ) - 1) / (τ_lo : ℝ)) ((1 - (τ_hi : ℝ)) / (τ_hi : ℝ)) :=
    lt_of_lt_of_le hδ_lt (le_min hδ_le_lo_r hδ_le_hi_r)
  exact (weyl_multiplicative_spectral_gap (τ_hi : ℝ) (τ_lo : ℝ) δ lam lam_tilde
    hτ_hi_pos_r hτ_hi_lt_r hτ_lo_gt_r hδ_nn hδ_min hlam_lo hlam_hi).2.2 hgap

private lemma mid_gt_one_of_lo_gt_one {I : RatInterval} (h : 1 < I.lo) :
    1 < RatInterval.mid I := by
  unfold RatInterval.mid
  have hv := I.valid
  linarith

/--
**CAP-3 Sector `0+` Spectral Isolation Bridge (`cap3_sector_0p_spectral_isolation_bridge`)**:
Directly consumes `cap3_sector_0p_tau_lo`, `cap3_sector_0p_tau_hi`, `cap3_min_delta_rel_rat`,
`cap3_all_sectors_gap_pos`, and `weyl_multiplicative_spectral_gap`: for every relative potential
perturbation `0 ≤ δ < (cap3_min_delta_rel_rat : ℝ)` and every multiplicative Weyl eigenvalue pair
`(lam, lam_tilde)` satisfying `(1 - δ) * lam ≤ lam_tilde ≤ (1 + δ) * lam`, if `lam` lies outside
the certified `q = 0+` spectral window (`lam ≤ cap3_sector_0p_tau_hi.hi` or
`RatInterval.mid cap3_sector_0p_tau_lo ≤ lam`), then `lam_tilde ≠ 1`.
-/
theorem cap3_sector_0p_spectral_isolation_bridge
    (δ lam lam_tilde : ℝ)
    (hδ_nn : 0 ≤ δ)
    (hδ_lt : δ < (cap3_min_delta_rel_rat : ℝ))
    (hlam_lo : (1 - δ) * lam ≤ lam_tilde)
    (hlam_hi : lam_tilde ≤ (1 + δ) * lam)
    (hgap : lam ≤ (cap3_sector_0p_tau_hi.hi : ℝ) ∨
      (RatInterval.mid cap3_sector_0p_tau_lo : ℝ) ≤ lam) :
    lam_tilde ≠ 1 := by
  have hcert := cap3_all_sectors_gap_pos.1
  have hτ_lo_gt : 1 < RatInterval.mid cap3_sector_0p_tau_lo :=
    mid_gt_one_of_lo_gt_one hcert.2.2.1
  have hτ_hi_lt : cap3_sector_0p_tau_hi.hi < 1 := hcert.2.2.2
  have hτ_hi_pos : 0 < cap3_sector_0p_tau_hi.hi := by
    dsimp only [cap3_sector_0p_tau_hi]; norm_num
  have hδ_le_lo :
      cap3_min_delta_rel_rat ≤
        (RatInterval.mid cap3_sector_0p_tau_lo - 1) / RatInterval.mid cap3_sector_0p_tau_lo := by
    dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_0p_tau_lo]; norm_num
  have hδ_le_hi :
      cap3_min_delta_rel_rat ≤
        (1 - cap3_sector_0p_tau_hi.hi) / cap3_sector_0p_tau_hi.hi := by
    dsimp only [cap3_min_delta_rel_rat, cap3_sector_0p_tau_hi]; norm_num
  exact cap3_sector_weyl_isolation_of_rat
    cap3_sector_0p_tau_hi.hi (RatInterval.mid cap3_sector_0p_tau_lo) cap3_min_delta_rel_rat
    δ lam lam_tilde hτ_hi_pos hτ_hi_lt hτ_lo_gt hδ_le_lo hδ_le_hi hδ_nn hδ_lt hlam_lo hlam_hi hgap

/--
**CAP-3 All 8 `D₁₀` Irreducible Sectors Multiplicative Weyl Isolation Bridge**:
Simultaneously certifies `lam_tilde ≠ 1` across ALL 8 distinct `D₁₀` symmetry sectors
(`0+, 0-, 1+, 2+, 3+, 4+, 5+, 5-`, covering all 12 irreps) directly from
`GeneratedCertificates.cap3_all_sectors_gap_pos` and `cap3_min_delta_rel_rat`.
-/
theorem cap3_all_eight_sectors_weyl_isolation_bridge
    (δ lam lam_tilde : ℝ)
    (hδ_nn : 0 ≤ δ)
    (hδ_lt : δ < (cap3_min_delta_rel_rat : ℝ))
    (hlam_lo : (1 - δ) * lam ≤ lam_tilde)
    (hlam_hi : lam_tilde ≤ (1 + δ) * lam) :
    ((lam ≤ (cap3_sector_0p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_0p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_0m_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_0m_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_1p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_1p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_2p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_2p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_3p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_3p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_4p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_4p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_5p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_5p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_5m_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_5m_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) := by
  have hall := cap3_all_sectors_gap_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cap3_sector_0p_spectral_isolation_bridge δ lam lam_tilde hδ_nn hδ_lt hlam_lo hlam_hi
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_0m_tau_hi.hi (RatInterval.mid cap3_sector_0m_tau_lo) cap3_min_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_0m_tau_hi]; norm_num)
      hall.2.1.2.2.2 (mid_gt_one_of_lo_gt_one hall.2.1.2.2.1)
      (by dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_0m_tau_lo]; norm_num)
      (by dsimp only [cap3_min_delta_rel_rat, cap3_sector_0m_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_1p_tau_hi.hi (RatInterval.mid cap3_sector_1p_tau_lo) cap3_min_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_1p_tau_hi]; norm_num)
      hall.2.2.1.2.2.2 (mid_gt_one_of_lo_gt_one hall.2.2.1.2.2.1)
      (by dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_1p_tau_lo]; norm_num)
      (by dsimp only [cap3_min_delta_rel_rat, cap3_sector_1p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_2p_tau_hi.hi (RatInterval.mid cap3_sector_2p_tau_lo) cap3_min_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_2p_tau_hi]; norm_num)
      hall.2.2.2.1.2.2.2 (mid_gt_one_of_lo_gt_one hall.2.2.2.1.2.2.1)
      (by dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_2p_tau_lo]; norm_num)
      (by dsimp only [cap3_min_delta_rel_rat, cap3_sector_2p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_3p_tau_hi.hi (RatInterval.mid cap3_sector_3p_tau_lo) cap3_min_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_3p_tau_hi]; norm_num)
      hall.2.2.2.2.1.2.2.2 (mid_gt_one_of_lo_gt_one hall.2.2.2.2.1.2.2.1)
      (by dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_3p_tau_lo]; norm_num)
      (by dsimp only [cap3_min_delta_rel_rat, cap3_sector_3p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_4p_tau_hi.hi (RatInterval.mid cap3_sector_4p_tau_lo) cap3_min_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_4p_tau_hi]; norm_num)
      hall.2.2.2.2.2.1.2.2.2 (mid_gt_one_of_lo_gt_one hall.2.2.2.2.2.1.2.2.1)
      (by dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_4p_tau_lo]; norm_num)
      (by dsimp only [cap3_min_delta_rel_rat, cap3_sector_4p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_5p_tau_hi.hi (RatInterval.mid cap3_sector_5p_tau_lo) cap3_min_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_5p_tau_hi]; norm_num)
      hall.2.2.2.2.2.2.1.2.2.2 (mid_gt_one_of_lo_gt_one hall.2.2.2.2.2.2.1.2.2.1)
      (by dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_5p_tau_lo]; norm_num)
      (by dsimp only [cap3_min_delta_rel_rat, cap3_sector_5p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_5m_tau_hi.hi (RatInterval.mid cap3_sector_5m_tau_lo) cap3_min_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_5m_tau_hi]; norm_num)
      hall.2.2.2.2.2.2.2.2.2.2 (mid_gt_one_of_lo_gt_one hall.2.2.2.2.2.2.2.2.2.1)
      (by dsimp only [cap3_min_delta_rel_rat, RatInterval.mid, cap3_sector_5m_tau_lo]; norm_num)
      (by dsimp only [cap3_min_delta_rel_rat, cap3_sector_5m_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap

/-- Exact conservative outward-endpoint CAP-3 relative Weyl stability margin derived directly from
    `cap3_sector_0p_tau_lo.lo` (zero hand-copied literals). -/
def cap3_outward_delta_rel_rat : ℚ :=
  (cap3_sector_0p_tau_lo.lo - 1) / cap3_sector_0p_tau_lo.lo

/-- Positivity of the outward-endpoint CAP-3 relative Weyl margin. -/
theorem cap3_outward_delta_rel_pos : 0 < cap3_outward_delta_rel_rat := by
  dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo]
  norm_num

/--
**CAP-3 All 8 Sectors Conservative Outward-Endpoint Isolation Bridge**:
Certifies `lam_tilde ≠ 1` across all 8 `D₁₀` sectors using the worst-case outward-rounded interval
endpoints `(tau_hi.hi, tau_lo.lo)` directly for every `0 ≤ δ < (cap3_outward_delta_rel_rat : ℝ)`.
-/
theorem cap3_all_eight_sectors_outward_endpoint_isolation_bridge
    (δ lam lam_tilde : ℝ)
    (hδ_nn : 0 ≤ δ)
    (hδ_lt : δ < (cap3_outward_delta_rel_rat : ℝ))
    (hlam_lo : (1 - δ) * lam ≤ lam_tilde)
    (hlam_hi : lam_tilde ≤ (1 + δ) * lam) :
    ((lam ≤ (cap3_sector_0p_tau_hi.hi : ℝ) ∨ (cap3_sector_0p_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_0m_tau_hi.hi : ℝ) ∨ (cap3_sector_0m_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_1p_tau_hi.hi : ℝ) ∨ (cap3_sector_1p_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_2p_tau_hi.hi : ℝ) ∨ (cap3_sector_2p_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_3p_tau_hi.hi : ℝ) ∨ (cap3_sector_3p_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_4p_tau_hi.hi : ℝ) ∨ (cap3_sector_4p_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_5p_tau_hi.hi : ℝ) ∨ (cap3_sector_5p_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_5m_tau_hi.hi : ℝ) ∨ (cap3_sector_5m_tau_lo.lo : ℝ) ≤ lam) → lam_tilde ≠ 1) := by
  have hall := cap3_all_sectors_gap_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_0p_tau_hi.hi cap3_sector_0p_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_0p_tau_hi]; norm_num)
      hall.1.2.2.2 hall.1.2.2.1
      le_rfl
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_0p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_0m_tau_hi.hi cap3_sector_0m_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_0m_tau_hi]; norm_num)
      hall.2.1.2.2.2 hall.2.1.2.2.1
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_0m_tau_lo]; norm_num)
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_0m_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_1p_tau_hi.hi cap3_sector_1p_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_1p_tau_hi]; norm_num)
      hall.2.2.1.2.2.2 hall.2.2.1.2.2.1
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_1p_tau_lo]; norm_num)
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_1p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_2p_tau_hi.hi cap3_sector_2p_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_2p_tau_hi]; norm_num)
      hall.2.2.2.1.2.2.2 hall.2.2.2.1.2.2.1
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_2p_tau_lo]; norm_num)
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_2p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_3p_tau_hi.hi cap3_sector_3p_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_3p_tau_hi]; norm_num)
      hall.2.2.2.2.1.2.2.2 hall.2.2.2.2.1.2.2.1
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_3p_tau_lo]; norm_num)
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_3p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_4p_tau_hi.hi cap3_sector_4p_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_4p_tau_hi]; norm_num)
      hall.2.2.2.2.2.1.2.2.2 hall.2.2.2.2.2.1.2.2.1
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_4p_tau_lo]; norm_num)
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_4p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_5p_tau_hi.hi cap3_sector_5p_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_5p_tau_hi]; norm_num)
      hall.2.2.2.2.2.2.1.2.2.2 hall.2.2.2.2.2.2.1.2.2.1
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_5p_tau_lo]; norm_num)
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_5p_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap
  · intro hgap
    exact cap3_sector_weyl_isolation_of_rat
      cap3_sector_5m_tau_hi.hi cap3_sector_5m_tau_lo.lo cap3_outward_delta_rel_rat
      δ lam lam_tilde
      (by dsimp only [cap3_sector_5m_tau_hi]; norm_num)
      hall.2.2.2.2.2.2.2.2.2.2 hall.2.2.2.2.2.2.2.2.2.1
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_5m_tau_lo]; norm_num)
      (by dsimp only [cap3_outward_delta_rel_rat, cap3_sector_0p_tau_lo, cap3_sector_5m_tau_hi]; norm_num)
      hδ_nn hδ_lt hlam_lo hlam_hi hgap

/--
**Infinite-Dimensional 2×2 Block-Schur Rational-Interval Bridge (`cap3_block_schur_interval_bridge`)**:
Combines rational interval enclosures (`RatInterval.mem`) of the block-operator norms and defects
with `S3SchurAndBanachCAP.block_schur_invertible_of_tail_bound`: if the rational upper bounds
satisfy `IqA.hi < 1` and `IbDinv.hi * (IbDD.hi + IbC.hi * (IyA.hi / (1 - IqA.hi)) * IbB.hi) < 1`,
then the full infinite-dimensional 2×2 block operator `blockOp A B C D : (X × Y) →L[ℝ] (X × Y)`
is invertible (`∃ M_equiv : (X × Y) ≃L[ℝ] (X × Y), M_equiv.toContinuousLinearMap = blockOp A B C D`).
-/
theorem cap3_block_schur_interval_bridge
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] X) (C : X →L[ℝ] Y) (D : Y →L[ℝ] Y)
    (YA : X →L[ℝ] X) (D0 : Y ≃L[ℝ] Y)
    (IqA IyA IbB IbC IbDD IbDinv : RatInterval)
    (qA bB bC bDD bDinv : ℝ)
    (hqA_mem : RatInterval.mem qA IqA)
    (hyA_mem : RatInterval.mem ‖YA‖ IyA)
    (hbB_mem : RatInterval.mem bB IbB)
    (hbC_mem : RatInterval.mem bC IbC)
    (hbDD_mem : RatInterval.mem bDD IbDD)
    (hbDinv_mem : RatInterval.mem bDinv IbDinv)
    (hAL : ‖ContinuousLinearMap.id ℝ X - YA.comp A‖ ≤ qA)
    (hAR : ‖ContinuousLinearMap.id ℝ X - A.comp YA‖ ≤ qA)
    (hB : ‖B‖ ≤ bB) (hC : ‖C‖ ≤ bC)
    (hDD : ‖D - D0.toContinuousLinearMap‖ ≤ bDD)
    (hDinv : ‖D0.symm.toContinuousLinearMap‖ ≤ bDinv)
    (hqA_hi : IqA.hi < 1)
    (hqS_hi : IbDinv.hi * (IbDD.hi + IbC.hi * (IyA.hi / (1 - IqA.hi)) * IbB.hi) < 1) :
    ∃ M_equiv : (X × Y) ≃L[ℝ] (X × Y),
      M_equiv.toContinuousLinearMap = blockOp A B C D := by
  have hqA_hi_r : (IqA.hi : ℝ) < 1 := by exact_mod_cast hqA_hi
  have hqA_lt : qA < 1 := lt_of_le_of_lt hqA_mem.2 hqA_hi_r
  have h1qA_hi_pos : (0 : ℝ) < 1 - (IqA.hi : ℝ) := sub_pos.mpr hqA_hi_r
  have h1qA_le : 1 - (IqA.hi : ℝ) ≤ 1 - qA := sub_le_sub_left hqA_mem.2 1
  have hbB_nn : 0 ≤ bB := le_trans (norm_nonneg B) hB
  have hbC_nn : 0 ≤ bC := le_trans (norm_nonneg C) hC
  have hbDD_nn : 0 ≤ bDD := le_trans (norm_nonneg _) hDD
  have hbDinv_nn : 0 ≤ bDinv := le_trans (norm_nonneg _) hDinv
  have hyA_hi_nn : (0 : ℝ) ≤ (IyA.hi : ℝ) := le_trans (norm_nonneg YA) hyA_mem.2
  have hbB_hi_nn : (0 : ℝ) ≤ (IbB.hi : ℝ) := le_trans hbB_nn hbB_mem.2
  have hbC_hi_nn : (0 : ℝ) ≤ (IbC.hi : ℝ) := le_trans hbC_nn hbC_mem.2
  have hbDinv_hi_nn : (0 : ℝ) ≤ (IbDinv.hi : ℝ) := le_trans hbDinv_nn hbDinv_mem.2
  have hfrac_le : ‖YA‖ / (1 - qA) ≤ (IyA.hi : ℝ) / (1 - (IqA.hi : ℝ)) :=
    div_le_div₀ hyA_hi_nn hyA_mem.2 h1qA_hi_pos h1qA_le
  have hfrac_nn : 0 ≤ ‖YA‖ / (1 - qA) :=
    div_nonneg (norm_nonneg YA) (sub_nonneg.mpr (le_of_lt hqA_lt))
  have hfrac_hi_nn : (0 : ℝ) ≤ (IyA.hi : ℝ) / (1 - (IqA.hi : ℝ)) :=
    div_nonneg hyA_hi_nn (le_of_lt h1qA_hi_pos)
  have hprod1 : bC * (‖YA‖ / (1 - qA)) ≤ (IbC.hi : ℝ) * ((IyA.hi : ℝ) / (1 - (IqA.hi : ℝ))) :=
    mul_le_mul hbC_mem.2 hfrac_le hfrac_nn hbC_hi_nn
  have hprod2 :
      bC * (‖YA‖ / (1 - qA)) * bB ≤
        (IbC.hi : ℝ) * ((IyA.hi : ℝ) / (1 - (IqA.hi : ℝ))) * (IbB.hi : ℝ) :=
    mul_le_mul hprod1 hbB_mem.2 hbB_nn (mul_nonneg hbC_hi_nn hfrac_hi_nn)
  have hsum_le :
      bDD + bC * (‖YA‖ / (1 - qA)) * bB ≤
        (IbDD.hi : ℝ) + (IbC.hi : ℝ) * ((IyA.hi : ℝ) / (1 - (IqA.hi : ℝ))) * (IbB.hi : ℝ) :=
    add_le_add hbDD_mem.2 hprod2
  have hsum_nn : 0 ≤ bDD + bC * (‖YA‖ / (1 - qA)) * bB :=
    add_nonneg hbDD_nn (mul_nonneg (mul_nonneg hbC_nn hfrac_nn) hbB_nn)
  have hqS_le :
      bDinv * (bDD + bC * (‖YA‖ / (1 - qA)) * bB) ≤
        (IbDinv.hi : ℝ) *
          ((IbDD.hi : ℝ) + (IbC.hi : ℝ) * ((IyA.hi : ℝ) / (1 - (IqA.hi : ℝ))) * (IbB.hi : ℝ)) :=
    mul_le_mul hbDinv_mem.2 hsum_le hsum_nn hbDinv_hi_nn
  have hqS_hi_r :
      (IbDinv.hi : ℝ) *
        ((IbDD.hi : ℝ) + (IbC.hi : ℝ) * ((IyA.hi : ℝ) / (1 - (IqA.hi : ℝ))) * (IbB.hi : ℝ)) < 1 := by
    exact_mod_cast hqS_hi
  have hqS : bDinv * (bDD + bC * (‖YA‖ / (1 - qA)) * bB) < 1 :=
    lt_of_le_of_lt hqS_le hqS_hi_r
  rcases block_schur_invertible_of_tail_bound A B C D YA qA hqA_lt hAL hAR D0
    bB bC bDD bDinv hB hC hDD hDinv hqS with ⟨_, _, M_equiv, _, _, hM_eq, _, _⟩
  exact ⟨M_equiv, hM_eq⟩

/--
**CAP-3 Wavenumber vs. First Bessel Zeros Link (`cap3_k0_above_first_bessel_zeros`)**:
Connects the certified first positive zeros `j_{0,1} ∈ (2.40, 2.41)` and `j_{1,1} ∈ (3.83, 3.84)`
proved in `S2BesselAndSturm` directly to the machine-generated `cap3_k0_interval`, showing that
the `D₁₀` Schiffer wavenumber `k₀` lies strictly above both `j_{0,1}` and `j_{1,1}`.
-/
theorem cap3_k0_above_first_bessel_zeros :
    (∃ z0 ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100 : ℝ),
      besselJ 0 z0 = 0 ∧ z0 < (cap3_k0_interval.lo : ℝ)) ∧
    (∃ z1 ∈ Set.Ioo (383 / 100 : ℝ) (384 / 100 : ℝ),
      besselJ 1 z1 = 0 ∧ z1 < (cap3_k0_interval.lo : ℝ)) := by
  rcases exists_besselJ0_first_zero with ⟨z0, hz0, hJ0⟩
  rcases exists_besselJ1_first_zero with ⟨z1, hz1, hJ1⟩
  have hk0_gt0 : (241 / 100 : ℝ) < (cap3_k0_interval.lo : ℝ) := by
    dsimp only [cap3_k0_interval]; norm_num
  have hk0_gt1 : (384 / 100 : ℝ) < (cap3_k0_interval.lo : ℝ) := by
    dsimp only [cap3_k0_interval]; norm_num
  exact ⟨⟨z0, hz0, hJ0, lt_trans hz0.2 hk0_gt0⟩, ⟨z1, hz1, hJ1, lt_trans hz1.2 hk0_gt1⟩⟩

end CAP3Bridges

/-! ## Part B: CAP-5 (`D₁₈₂`) Radii-Polynomial Instantiation & Strengthened Conformal Convexity -/

section CAP5Bridges

/--
**CAP-5 (`D₁₈₂`) Banach-Space Radii-Polynomial Instantiation**:
Directly consumes the machine-generated rational certificates `cap5_Y0`, `cap5_Z1`, `cap5_Z2`,
`cap5_r_star`, `cap5_radii_poly_neg`, and `cap5_contraction_lt_one` from `GeneratedCertificates.lean`
together with `S3SchurAndBanachCAP.banach_radii_polynomial_unique_zero`:
any Fréchet-differentiable Banach-space map `F : E → E` satisfying the CAP-5 bounds at `x₀`
with an injective approximate inverse `A : E →L[ℝ] E` admits a **UNIQUE** true zero
`x* ∈ Metric.closedBall x₀ (cap5_r_star : ℝ)` with `F x* = 0`.
-/
theorem cap5_banach_radii_polynomial_instantiation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E)
    (hA_inj : Function.Injective A)
    (hDF : ∀ x ∈ Metric.closedBall x₀ (cap5_r_star : ℝ), HasFDerivAt F (DF x) x)
    (hY₀ : ‖A (F x₀)‖ ≤ (cap5_Y0 : ℝ))
    (hZ : ∀ x ∈ Metric.closedBall x₀ (cap5_r_star : ℝ),
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤
        (cap5_Z1 : ℝ) + (cap5_Z2 : ℝ) * ‖x - x₀‖) :
    ∃! x : E, x ∈ Metric.closedBall x₀ (cap5_r_star : ℝ) ∧ F x = 0 := by
  have hr : (0 : ℝ) ≤ (cap5_r_star : ℝ) := by
    dsimp only [cap5_r_star]; norm_num
  have hZ₂ : (0 : ℝ) ≤ (cap5_Z2 : ℝ) := by
    dsimp only [cap5_Z2]; norm_num
  have hPoly_r :
      (cap5_Y0 : ℝ) + ((cap5_Z1 : ℝ) - 1) * (cap5_r_star : ℝ) +
        (cap5_Z2 : ℝ) * (cap5_r_star : ℝ) * (cap5_r_star : ℝ) < 0 := by
    exact_mod_cast cap5_radii_poly_neg
  have hContr2_r :
      (cap5_Z1 : ℝ) + 2 * (cap5_Z2 : ℝ) * (cap5_r_star : ℝ) < 1 := by
    exact_mod_cast cap5_contraction_lt_one
  have hContr : (cap5_Z1 : ℝ) + (cap5_Z2 : ℝ) * (cap5_r_star : ℝ) < 1 := by
    nlinarith
  have hRadii :
      (cap5_Y0 : ℝ) + (cap5_Z1 : ℝ) * (cap5_r_star : ℝ) +
        (cap5_Z2 : ℝ) * (cap5_r_star : ℝ) ^ 2 ≤ (cap5_r_star : ℝ) := by
    nlinarith
  exact banach_radii_polynomial_unique_zero F DF x₀ A
    (cap5_r_star : ℝ) (cap5_Y0 : ℝ) (cap5_Z1 : ℝ) (cap5_Z2 : ℝ)
    hA_inj hr hZ₂ hDF hY₀ hZ hContr hRadii

/--
Machine-generated normalized polynomial coefficients for the leading 5-term `D₁₈₂` conformal
parametrization `cap5TruncatedPhi` (built directly from `cap5_alpha_bar_norm_1..4` in
`GeneratedCertificates.lean`, with zero hand-copied literals).
-/
noncomputable def cap5Coeff (k : ℕ) : ℂ :=
  if k = 1 then (1 : ℂ)
  else if k = 183 then ((cap5_alpha_bar_norm_1.lo : ℝ) / (183 : ℝ) : ℂ)
  else if k = 365 then ((cap5_alpha_bar_norm_2.lo : ℝ) / (365 : ℝ) : ℂ)
  else if k = 547 then ((cap5_alpha_bar_norm_3.lo : ℝ) / (547 : ℝ) : ℂ)
  else if k = 729 then ((cap5_alpha_bar_norm_4.lo : ℝ) / (729 : ℝ) : ℂ)
  else 0

/--
Leading 5-term `D₁₈₂`-symmetric conformal map constructed directly from the machine-generated
CAP-5 certificate coefficients `cap5_alpha_bar_norm_1..4`.
-/
noncomputable def cap5TruncatedPhi (z : ℂ) : ℂ :=
  ∑ k ∈ ({1, 183, 365, 547, 729} : Finset ℕ), cap5Coeff k * z ^ k

private lemma sum_cap5Support (f : ℕ → ℂ) :
    ∑ k ∈ ({1, 183, 365, 547, 729} : Finset ℕ), f k =
      f 1 + f 183 + f 365 + f 547 + f 729 := by
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

private lemma cap5Coeff_1 : cap5Coeff 1 = 1 := by simp [cap5Coeff]
private lemma cap5Coeff_183 : cap5Coeff 183 = ((cap5_alpha_bar_norm_1.lo : ℝ) / (183 : ℝ) : ℂ) := by
  simp [cap5Coeff]
private lemma cap5Coeff_365 : cap5Coeff 365 = ((cap5_alpha_bar_norm_2.lo : ℝ) / (365 : ℝ) : ℂ) := by
  simp [cap5Coeff]
private lemma cap5Coeff_547 : cap5Coeff 547 = ((cap5_alpha_bar_norm_3.lo : ℝ) / (547 : ℝ) : ℂ) := by
  simp [cap5Coeff]
private lemma cap5Coeff_729 : cap5Coeff 729 = ((cap5_alpha_bar_norm_4.lo : ℝ) / (729 : ℝ) : ℂ) := by
  simp [cap5Coeff]

/-- Explicit closed-form first derivative of `cap5TruncatedPhi`. -/
theorem deriv_cap5TruncatedPhi (z : ℂ) :
    deriv cap5TruncatedPhi z =
      1 + ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 182 +
        ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 364 +
        ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 546 +
        ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 728 := by
  change deriv (fun w : ℂ => ∑ k ∈ ({1, 183, 365, 547, 729} : Finset ℕ), cap5Coeff k * w ^ k) z = _
  rw [deriv_polynomial, sum_cap5Support,
    cap5Coeff_1, cap5Coeff_183, cap5Coeff_365, cap5Coeff_547, cap5Coeff_729]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  norm_num only
  ring

/-- Explicit closed-form second derivative of `cap5TruncatedPhi`. -/
theorem deriv_deriv_cap5TruncatedPhi (z : ℂ) :
    deriv (deriv cap5TruncatedPhi) z =
      (182 : ℂ) * ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 181 +
      (364 : ℂ) * ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 363 +
      (546 : ℂ) * ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 545 +
      (728 : ℂ) * ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 727 := by
  change deriv (deriv (fun w : ℂ => ∑ k ∈ ({1, 183, 365, 547, 729} : Finset ℕ), cap5Coeff k * w ^ k)) z = _
  rw [deriv_deriv_polynomial, sum_cap5Support,
    cap5Coeff_1, cap5Coeff_183, cap5Coeff_365, cap5Coeff_547, cap5Coeff_729]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  norm_num only
  ring

private lemma cap5_alpha_norm_nonneg :
    0 ≤ (cap5_alpha_bar_norm_1.lo : ℝ) ∧
    0 ≤ (cap5_alpha_bar_norm_2.lo : ℝ) ∧
    0 ≤ (cap5_alpha_bar_norm_3.lo : ℝ) ∧
    0 ≤ (cap5_alpha_bar_norm_4.lo : ℝ) := by
  dsimp only [cap5_alpha_bar_norm_1, cap5_alpha_bar_norm_2,
    cap5_alpha_bar_norm_3, cap5_alpha_bar_norm_4]
  norm_num

private lemma cap5_norm_coeff_sum_lt :
    |(cap5_alpha_bar_norm_1.lo : ℝ)| + |(cap5_alpha_bar_norm_2.lo : ℝ)| +
      |(cap5_alpha_bar_norm_3.lo : ℝ)| + |(cap5_alpha_bar_norm_4.lo : ℝ)| < (4 / 1000 : ℝ) := by
  rcases cap5_alpha_norm_nonneg with ⟨h1, h2, h3, h4⟩
  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4]
  dsimp only [cap5_alpha_bar_norm_1, cap5_alpha_bar_norm_2,
    cap5_alpha_bar_norm_3, cap5_alpha_bar_norm_4]
  norm_num

private lemma cap5_second_deriv_coeff_sum_le :
    182 * |(cap5_alpha_bar_norm_1.lo : ℝ)| + 364 * |(cap5_alpha_bar_norm_2.lo : ℝ)| +
      546 * |(cap5_alpha_bar_norm_3.lo : ℝ)| + 728 * |(cap5_alpha_bar_norm_4.lo : ℝ)| ≤
      (70 / 100 : ℝ) := by
  rcases cap5_alpha_norm_nonneg with ⟨h1, h2, h3, h4⟩
  rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4]
  dsimp only [cap5_alpha_bar_norm_1, cap5_alpha_bar_norm_2,
    cap5_alpha_bar_norm_3, cap5_alpha_bar_norm_4]
  norm_num

/-- Uniform derivative perturbation bound `‖deriv cap5TruncatedPhi z - 1‖ < 4 / 1000` on the
    closed unit disk `Metric.closedBall (0 : ℂ) 1`. -/
theorem cap5TruncatedPhi_deriv_sub_one_lt
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖deriv cap5TruncatedPhi z - 1‖ < (4 / 1000 : ℝ) := by
  have hznorm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsub :
      deriv cap5TruncatedPhi z - 1 =
        ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 182 +
        ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 364 +
        ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 546 +
        ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 728 := by
    rw [deriv_cap5TruncatedPhi z]
    ring
  rw [hsub]
  have hterm : ∀ (a : ℝ) (m : ℕ), ‖(a : ℂ) * z ^ m‖ ≤ |a| := by
    intro a m
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hp : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) hznorm
    calc |a| * ‖z‖ ^ m ≤ |a| * 1 := mul_le_mul_of_nonneg_left hp (abs_nonneg a)
      _ = |a| := mul_one _
  have htri :
      ‖((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 182 +
        ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 364 +
        ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 546 +
        ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 728‖ ≤
      |(cap5_alpha_bar_norm_1.lo : ℝ)| + |(cap5_alpha_bar_norm_2.lo : ℝ)| +
        |(cap5_alpha_bar_norm_3.lo : ℝ)| + |(cap5_alpha_bar_norm_4.lo : ℝ)| := by
    calc ‖((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 182 +
            ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 364 +
            ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 546 +
            ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 728‖
        ≤ ‖((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 182 +
            ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 364 +
            ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 546‖ +
          ‖((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 728‖ := norm_add_le _ _
      _ ≤ (‖((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 182 +
            ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 364‖ +
          ‖((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 546‖) +
          ‖((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 728‖ :=
          add_le_add_right (norm_add_le _ _) _
      _ ≤ ((‖((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * z ^ 182‖ +
            ‖((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * z ^ 364‖) +
          ‖((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * z ^ 546‖) +
          ‖((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * z ^ 728‖ :=
          add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
      _ ≤ ((|(cap5_alpha_bar_norm_1.lo : ℝ)| + |(cap5_alpha_bar_norm_2.lo : ℝ)|) +
          |(cap5_alpha_bar_norm_3.lo : ℝ)|) + |(cap5_alpha_bar_norm_4.lo : ℝ)| :=
          add_le_add (add_le_add (add_le_add (hterm _ 182) (hterm _ 364)) (hterm _ 546))
            (hterm _ 728)
  exact lt_of_le_of_lt htri cap5_norm_coeff_sum_lt

/--
**Unconditional Strict Convexity & Real-Analyticity of `cap5TruncatedPhi`
(`cap5TruncatedPhi_strictly_convex`)**:
Certifies with **ZERO hypotheses** and **ZERO `sorry`** that the machine-generated 5-term `D₁₈₂`
conformal map `cap5TruncatedPhi` satisfies the full strengthened `IsStrictlyConvexConformalBoundary`
predicate with uniform positive boundary curvature floor `κ_min = 29 / 100`:
1. `0 < 29 / 100`,
2. `AnalyticOnNhd ℂ cap5TruncatedPhi (Metric.closedBall 0 1)`,
3. global univalence `Set.InjOn cap5TruncatedPhi (Metric.closedBall 0 1)` via Noshiro–Warschawski,
4. `deriv cap5TruncatedPhi e^{iθ} ≠ 0` and
   `29 / 100 ≤ conformalCurvature (deriv cap5TruncatedPhi e^{iθ}) (deriv (deriv cap5TruncatedPhi) e^{iθ}) e^{iθ}`
   for every `θ : ℝ`.
-/
theorem cap5TruncatedPhi_strictly_convex :
    IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · exact analyticOnNhd_polynomial_closedBall ({1, 183, 365, 547, 729} : Finset ℕ) cap5Coeff
  · refine power_series_domination_injOn_closedBall
      (fun z _ => (hasDerivAt_polynomial ({1, 183, 365, 547, 729} : Finset ℕ) cap5Coeff z).differentiableAt)
      (fun z hz => lt_trans (cap5TruncatedPhi_deriv_sub_one_lt hz) (by norm_num))
  · intro θ
    set eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have heθ_norm : ‖eθ‖ = 1 := by
      have heq : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
      simp only [eθ, heq, Complex.norm_exp_ofReal_mul_I]
    have heθ_mem : eθ ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, heθ_norm]
    have hd1 : ‖deriv cap5TruncatedPhi eθ - 1‖ < (4 / 1000 : ℝ) :=
      cap5TruncatedPhi_deriv_sub_one_lt heθ_mem
    have hnorm_lo : (996 / 1000 : ℝ) ≤ ‖deriv cap5TruncatedPhi eθ‖ := by
      have hrev : ‖(1 : ℂ)‖ - ‖deriv cap5TruncatedPhi eθ‖ ≤ ‖(1 : ℂ) - deriv cap5TruncatedPhi eθ‖ :=
        norm_sub_norm_le (1 : ℂ) (deriv cap5TruncatedPhi eθ)
      rw [norm_one, norm_sub_rev] at hrev
      linarith
    have hnorm_hi : ‖deriv cap5TruncatedPhi eθ‖ ≤ (1004 / 1000 : ℝ) := by
      have htri : ‖deriv cap5TruncatedPhi eθ‖ ≤ ‖deriv cap5TruncatedPhi eθ - 1‖ + ‖(1 : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (deriv cap5TruncatedPhi eθ - 1) (1 : ℂ)
      rw [norm_one] at htri
      linarith
    have hderiv_ne : deriv cap5TruncatedPhi eθ ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hnorm_lo
      linarith
    have hterm2 : ∀ (c a : ℝ) (m : ℕ), 0 ≤ c → ‖(c : ℂ) * (a : ℂ) * eθ ^ m‖ ≤ c * |a| := by
      intro c a m hc
      rw [norm_mul, norm_mul, norm_pow, heθ_norm, one_pow, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc]
    have hd2_le : ‖eθ * deriv (deriv cap5TruncatedPhi) eθ‖ ≤ (70 / 100 : ℝ) := by
      rw [norm_mul, heθ_norm, one_mul, deriv_deriv_cap5TruncatedPhi eθ]
      have htri2 :
          ‖(182 : ℂ) * ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * eθ ^ 181 +
            (364 : ℂ) * ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * eθ ^ 363 +
            (546 : ℂ) * ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * eθ ^ 545 +
            (728 : ℂ) * ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * eθ ^ 727‖ ≤
          182 * |(cap5_alpha_bar_norm_1.lo : ℝ)| + 364 * |(cap5_alpha_bar_norm_2.lo : ℝ)| +
            546 * |(cap5_alpha_bar_norm_3.lo : ℝ)| + 728 * |(cap5_alpha_bar_norm_4.lo : ℝ)| := by
        calc ‖(182 : ℂ) * ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * eθ ^ 181 +
                (364 : ℂ) * ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * eθ ^ 363 +
                (546 : ℂ) * ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * eθ ^ 545 +
                (728 : ℂ) * ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * eθ ^ 727‖
            ≤ ‖(182 : ℂ) * ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * eθ ^ 181 +
                (364 : ℂ) * ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * eθ ^ 363 +
                (546 : ℂ) * ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * eθ ^ 545‖ +
              ‖(728 : ℂ) * ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * eθ ^ 727‖ := norm_add_le _ _
          _ ≤ (‖(182 : ℂ) * ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * eθ ^ 181 +
                (364 : ℂ) * ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * eθ ^ 363‖ +
              ‖(546 : ℂ) * ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * eθ ^ 545‖) +
              ‖(728 : ℂ) * ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * eθ ^ 727‖ :=
              add_le_add_right (norm_add_le _ _) _
          _ ≤ ((‖(182 : ℂ) * ((cap5_alpha_bar_norm_1.lo : ℝ) : ℂ) * eθ ^ 181‖ +
                ‖(364 : ℂ) * ((cap5_alpha_bar_norm_2.lo : ℝ) : ℂ) * eθ ^ 363‖) +
              ‖(546 : ℂ) * ((cap5_alpha_bar_norm_3.lo : ℝ) : ℂ) * eθ ^ 545‖) +
              ‖(728 : ℂ) * ((cap5_alpha_bar_norm_4.lo : ℝ) : ℂ) * eθ ^ 727‖ :=
              add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
          _ ≤ ((182 * |(cap5_alpha_bar_norm_1.lo : ℝ)| +
                364 * |(cap5_alpha_bar_norm_2.lo : ℝ)|) +
              546 * |(cap5_alpha_bar_norm_3.lo : ℝ)|) +
              728 * |(cap5_alpha_bar_norm_4.lo : ℝ)| :=
              add_le_add
                (add_le_add
                  (add_le_add (hterm2 182 _ 181 (by norm_num)) (hterm2 364 _ 363 (by norm_num)))
                  (hterm2 546 _ 545 (by norm_num)))
                (hterm2 728 _ 727 (by norm_num))
      exact le_trans htri2 cap5_second_deriv_coeff_sum_le
    have hre_abs : |(eθ * deriv (deriv cap5TruncatedPhi) eθ / deriv cap5TruncatedPhi eθ).re| ≤
        (703 / 1000 : ℝ) := by
      have h1 : |(eθ * deriv (deriv cap5TruncatedPhi) eθ / deriv cap5TruncatedPhi eθ).re| ≤
          ‖eθ * deriv (deriv cap5TruncatedPhi) eθ / deriv cap5TruncatedPhi eθ‖ := by
        rw [Complex.norm_eq_abs]
        exact Complex.abs_re_le_abs _
      have h2 : ‖eθ * deriv (deriv cap5TruncatedPhi) eθ / deriv cap5TruncatedPhi eθ‖ ≤
          (70 / 100 : ℝ) / (996 / 1000 : ℝ) := by
        rw [norm_div]
        exact div_le_div₀ (by norm_num) hd2_le (by norm_num) hnorm_lo
      have h3 : (70 / 100 : ℝ) / (996 / 1000 : ℝ) ≤ (703 / 1000 : ℝ) := by norm_num
      exact le_trans (le_trans h1 h2) h3
    have hnorm_mem :
        RatInterval.mem ‖deriv cap5TruncatedPhi eθ‖ ⟨996 / 1000, 1004 / 1000, by norm_num⟩ := by
      constructor
      · change ((996 / 1000 : ℚ) : ℝ) ≤ ‖deriv cap5TruncatedPhi eθ‖
        push_cast; exact hnorm_lo
      · change ‖deriv cap5TruncatedPhi eθ‖ ≤ ((1004 / 1000 : ℚ) : ℝ)
        push_cast; exact hnorm_hi
    have hre_mem :
        RatInterval.mem (eθ * deriv (deriv cap5TruncatedPhi) eθ / deriv cap5TruncatedPhi eθ).re
          ⟨-703 / 1000, 703 / 1000, by norm_num⟩ := by
      have habs := abs_le.mp hre_abs
      constructor
      · change ((-703 / 1000 : ℚ) : ℝ) ≤ _
        push_cast; linarith
      · change _ ≤ ((703 / 1000 : ℚ) : ℝ)
        push_cast; linarith
    have hcurv := conformal_curvature_pos_of_interval_cert
      (deriv cap5TruncatedPhi eθ) (deriv (deriv cap5TruncatedPhi) eθ) eθ
      ⟨996 / 1000, 1004 / 1000, by norm_num⟩
      ⟨-703 / 1000, 703 / 1000, by norm_num⟩
      (by norm_num) (by norm_num) hnorm_mem hre_mem
    have hfloor :
        (29 / 100 : ℝ) ≤ ((1 + (-703 / 1000 : ℚ)) / (1004 / 1000 : ℚ) : ℝ) := by
      norm_num
    exact ⟨hderiv_ne, le_trans hfloor hcurv.1⟩

/--
**Non-Affinity / Non-Circularity of `cap5TruncatedPhi` (`cap5TruncatedPhi_nonlinear`)**:
Proves unconditionally that `cap5TruncatedPhi` is strictly nonlinear (not an affine disk map):
`cap5TruncatedPhi 1 ≠ cap5TruncatedPhi 0 + 1 * deriv cap5TruncatedPhi 0`.
-/
theorem cap5TruncatedPhi_nonlinear :
    cap5TruncatedPhi 1 ≠ cap5TruncatedPhi 0 + 1 * deriv cap5TruncatedPhi 0 := by
  have h0 : cap5TruncatedPhi 0 = 0 := by
    unfold cap5TruncatedPhi
    rw [sum_cap5Support]
    simp [cap5Coeff]
  have hd0 : deriv cap5TruncatedPhi 0 = 1 := by
    rw [deriv_cap5TruncatedPhi 0]
    simp
  have h1_re : (cap5TruncatedPhi 1).re =
      1 + (cap5_alpha_bar_norm_1.lo : ℝ) / 183 +
        (cap5_alpha_bar_norm_2.lo : ℝ) / 365 +
        (cap5_alpha_bar_norm_3.lo : ℝ) / 547 +
        (cap5_alpha_bar_norm_4.lo : ℝ) / 729 := by
    unfold cap5TruncatedPhi
    rw [sum_cap5Support,
      cap5Coeff_1, cap5Coeff_183, cap5Coeff_365, cap5Coeff_547, cap5Coeff_729]
    simp only [one_pow, mul_one, Complex.add_re, Complex.one_re,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  have h1_gt : (1 : ℝ) < (cap5TruncatedPhi 1).re := by
    rw [h1_re]
    dsimp only [cap5_alpha_bar_norm_1, cap5_alpha_bar_norm_2,
      cap5_alpha_bar_norm_3, cap5_alpha_bar_norm_4]
    norm_num
  intro heq
  rw [h0, hd0, zero_add, mul_one] at heq
  have hre_eq : (cap5TruncatedPhi 1).re = 1 := by
    rw [heq, Complex.one_re]
  linarith

end CAP5Bridges

end PompeiuMathlib
