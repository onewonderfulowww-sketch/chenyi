import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.IntervalArithmetic
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S4ConformalGeometryAndGreen
import PompeiuMathlib.S4WeightedBanachAndDiskWitness
import PompeiuMathlib.S4DiskPolynomialInverseLaplacian
import PompeiuMathlib.ChallengeSpecs

/-!
# S4 Module: Unified End-to-End Reduction Pipeline for Part I Targets 1, 2, 3
# (`RatInterval → WeightedL1 → k0CLM → Banach Radii Polynomial → Conformal Schiffer / Pompeiu`)

This module closes the end-to-end structural reduction from infinite-dimensional Banach-space
Radii-Polynomial certification on the weighted analytic sequence algebra `WeightedL1 ν` (`1 < ν`)
directly to all three planar Part I open targets in `ChallengeSpecs` simultaneously, together with
a concrete, unconditional, in-kernel verified nonlinear operator contraction demonstration using
`RatInterval`, `WeightedL1 (11 / 10)`, `k0CLM`, `WeightedL1.cauchyMul`, and
`banach_radii_polynomial_unique_zero`:

1. **Direct Part I Target Hierarchy (`target3_implies_target2`, `target3_implies_target2_and_target1`)**:
   Proves unconditionally that `ChallengeSpecs.Target_StrictlyConvex2DCounterexample` (Target 3)
   implies both `ChallengeSpecs.Target_MainSchifferOverdetermined2D` (Target 2) and
   `ChallengeSpecs.Target_MainPompeiuCounterexample2D` (Target 1, via `target3_implies_target1`).

2. **Exact Termwise Complex Differentiation & Binomial Weight Bounds on `WeightedL1 ν` (`1 < ν`)**:
   Using elementary inductive binomial inequalities `(k : ℝ) ≤ ν ^ k / (ν - 1)` and
   `(k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (2 / (ν - 1) ^ 2) * ν ^ k` (without needing Cauchy integral
   formulas), proves exact termwise complex derivatives of `WeightedL1.evalSeries b` on
   `Metric.closedBall (0 : ℂ) 1` together with explicit uniform Banach-norm bounds:
   - `deriv_evalSeries_norm_le`: `‖deriv (WeightedL1.evalSeries b) z‖ ≤ ‖b‖ / (ν - 1)`,
   - `deriv2_evalSeries_norm_le`:
     `‖deriv (deriv (WeightedL1.evalSeries b)) z‖ ≤ (2 / (ν - 1) ^ 2) * ‖b‖`.

3. **Strict-Convexity, `IsC2Domain`, & Non-Circularity Perturbation Bridge
   (`weightedL1_conformal_strictly_convex_ball`,
    `weightedL1_ball_preserves_strict_convexity_and_c2domain`,
    `not_congruentToBall_of_radial_discrepancy`, `not_congruentToBall_of_antipodal_radii_gap`)**:
   Proves that around ANY frozen conformal center `a_bar : WeightedL1 ν` (`1 < ν`) with
   near-identity derivative control `‖deriv Φ_bar - 1‖ ≤ c₀`, curvature floor `κ_bar > 0`, and
   second-derivative bound `M₂`, every `a* ∈ Metric.closedBall a_bar r` (`a*.coeff 0 = 0`) with
   `c₀ + r / (ν - 1) < 1 / 4` and positive perturbed curvature floor `κ_min > 0` automatically
   produces a real-analytic, globally univalent, strictly convex `C²` domain `Ω*` with exact
   boundary correspondence, and satisfies `¬ CongruentToBall Ω*` whenever `Φ_bar` has either a
   universal radial discrepancy `> 2 * r` (covering chiral/asymmetric domains) or an antipodal
   4-point radii gap `8 * r < ‖Φ_bar z₁‖² - ‖Φ_bar z₂‖²` (covering `D₁₈₂` / `D₁₀` domains).

4. **Master Unified S4 Reduction Theorems for Part I Targets 1, 2, 3
   (`targets_1_2_3_of_weightedL1_radii_polynomial`,
    `target3_target2_target1_of_disk_radii_polynomial`)**:
   Combines `banach_radii_polynomial_unique_zero`,
   `weightedL1_ball_preserves_strict_convexity_and_c2domain`,
   `conformal_schiffer_of_disk_solution`, and `target3_implies_target2_and_target1` into a single
   zero-`sorry` master theorem discharging all three planar targets
   `Target_StrictlyConvex2DCounterexample ∧ Target_MainSchifferOverdetermined2D ∧
    Target_MainPompeiuCounterexample2D` simultaneously from a single Banach-space Radii-Polynomial
   certificate. This cleanly isolates the sole remaining gap for unconditional Part I Targets 1–3
   to supplying the high-degree in-kernel rational matrix certificate for the full coupled
   conformal–Schiffer operator `F` (cf. the 111,000+ generated Lean modules and ~63 GiB RAM build
   footprint required for unconditional degree-301 verification in `MColbrook/Pompeiu_Schiffer`).

5. **Concrete In-Kernel Verified End-to-End `RatInterval → WeightedL1 → k0CLM → Banach`
   Demonstration (`verified_model_weightedL1_k0_contraction`)**:
   Constructs the explicit quadratic integral/differential operator
   `modelOp a := a - modelA0 - (1 / 100 : ℝ) • modelK0 (WeightedL1.cauchyMul a a)` on
   `WeightedL1 (11 / 10)` using the genuine `k0CLM` (mode `m = 2`) and `WeightedL1.cauchyMul`,
   computes its exact Fréchet derivative `modelDF`, certifies `Y₀, Z₁, Z₂, r = 1 / 500` purely via
   `RatInterval`, `opNorm_k0CLM_le`, `norm_cauchyMul_le`, and `norm_num`, and invokes
   `banach_radii_polynomial_unique_zero` to produce an **unconditional, zero-`sorry`, unique
   nontrivial analytic solution** `a* ∈ Metric.closedBall modelA0 (1 / 500)` (`a* ≠ 0`,
   `a* ≠ modelA0`) with `AnalyticOnNhd ℂ (WeightedL1.evalSeries a*) (Metric.closedBall 0 1)` and
   certified uniform derivative enclosures on the closed unit disk.

## References

- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu and
  Schiffer conjectures*, `arXiv:2608.01579` (Aug 2026) / `MColbrook/Pompeiu_Schiffer`
  (explicitly noting its 111,000+ generated module / 63 GiB RAM build footprint for unconditional
  degree-301 verification).
- J. Guo, *Convex counterexamples to the Schiffer and Pompeiu conjectures in dimensions two to
  eighteen*, `arXiv:2609.35419` (Sep 2026).
- F. Wang, K. Mischaikow, M. Gameiro, *A Lean 4 Framework for the Radii Polynomial Method*,
  `arXiv:2610.02335` (Oct 2026).
- J. B. van den Berg & J.-P. Lessard, *Rigorous Numerics in Dynamics*,
  *Notices of the American Mathematical Society* 62(9) (2015), 1057–1061.

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric Topology
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Direct Part I Target Hierarchy (`Target 3 → Target 2 ∧ Target 1`) -/

section TargetHierarchy

/--
**Direct `Target 3 → Target 2` Reduction (`target3_implies_target2`)**:
Every strictly convex real-analytic 2D conformal Schiffer counterexample
(`ChallengeSpecs.Target_StrictlyConvex2DCounterexample`) directly yields a 2D `C²` non-ball
Schiffer overdetermined counterexample (`ChallengeSpecs.Target_MainSchifferOverdetermined2D`).
-/
theorem target3_implies_target2 :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample →
    ChallengeSpecs.Target_MainSchifferOverdetermined2D := by
  rintro ⟨Ω, u, μ, _, _, hdom, hnotball, hsch, _, _, _⟩
  exact ⟨Ω, u, μ, hdom, hnotball, hsch⟩

/--
**Simultaneous `Target 3 → Target 2 ∧ Target 1` Reduction (`target3_implies_target2_and_target1`)**:
Combines `target3_implies_target2` with the unconditional conformal Green-second-identity bridge
`target3_implies_target1` from `S4ConformalGeometryAndGreen.lean`.
-/
theorem target3_implies_target2_and_target1 :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample →
    ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
      ChallengeSpecs.Target_MainPompeiuCounterexample2D :=
  fun h => ⟨target3_implies_target2 h, target3_implies_target1 h⟩

end TargetHierarchy

/-! ## 2. Exact Termwise Complex Derivatives & Binomial Weight Bounds on `WeightedL1 ν` -/

section WeightedL1Derivatives

/--
Elementary inductive first-order binomial weight inequality:
for every `k : ℕ` and every `ν > 1`, `(k : ℝ) * (ν - 1) ≤ ν ^ k`.
-/
theorem mul_sub_one_le_pow {ν : ℝ} (hν : 1 < ν) (k : ℕ) :
    (k : ℝ) * (ν - 1) ≤ ν ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hpow_ge : (1 : ℝ) ≤ ν ^ k := one_le_pow₀ hν.le
    have hδ_pos : 0 < ν - 1 := sub_pos.mpr hν
    have hstep : ν - 1 ≤ (ν - 1) * ν ^ k := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hpow_ge hδ_pos.le
    push_cast
    rw [pow_succ]
    linarith

/--
First-derivative binomial weight bound:
for every `k : ℕ` and every `ν > 1`, `(k : ℝ) ≤ ν ^ k / (ν - 1)`.
-/
theorem nat_le_pow_div_sub_one {ν : ℝ} (hν : 1 < ν) (k : ℕ) :
    (k : ℝ) ≤ ν ^ k / (ν - 1) := by
  rw [le_div_iff₀ (sub_pos.mpr hν)]
  exact mul_sub_one_le_pow hν k

/--
Elementary inductive second-order binomial weight inequality:
for every `k : ℕ` and every `ν > 1`,
`(k : ℝ) * ((k - 1 : ℕ) : ℝ) * (ν - 1) ^ 2 ≤ 2 * ν ^ k`.
-/
theorem mul_pred_mul_sub_one_sq_le_two_mul_pow {ν : ℝ} (hν : 1 < ν) (k : ℕ) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (ν - 1) ^ 2 ≤ 2 * ν ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hδ_nn : 0 ≤ ν - 1 := (sub_pos.mpr hν).le
    have hfirst : (k : ℝ) * (ν - 1) ≤ ν ^ k := mul_sub_one_le_pow hν k
    have hquad : ((k + 1 : ℕ) : ℝ) * (k : ℝ) =
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) + 2 * (k : ℝ) := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    have hstep : 2 * ((k : ℝ) * (ν - 1)) * (ν - 1) ≤ 2 * ν ^ k * (ν - 1) := by
      nlinarith
    simp only [Nat.add_sub_cancel]
    rw [hquad]
    have hexp :
        ((k : ℝ) * ((k - 1 : ℕ) : ℝ) + 2 * (k : ℝ)) * (ν - 1) ^ 2 =
          (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (ν - 1) ^ 2 +
            2 * ((k : ℝ) * (ν - 1)) * (ν - 1) := by ring
    rw [hexp, pow_succ ν k]
    linarith

/--
Second-derivative binomial weight bound:
for every `k : ℕ` and every `ν > 1`,
`(k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (2 / (ν - 1) ^ 2) * ν ^ k`.
-/
theorem nat_mul_pred_le_two_div_sq_mul_pow {ν : ℝ} (hν : 1 < ν) (k : ℕ) :
    (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (2 / (ν - 1) ^ 2) * ν ^ k := by
  have hsq_pos : 0 < (ν - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hν)
  have h := mul_pred_mul_sub_one_sq_le_two_mul_pow hν k
  rw [div_mul_eq_mul_div, le_div_iff₀ hsq_pos]
  exact h

/-- Evaluation of `WeightedL1.evalSeries a` at `z = 0` equals `a.coeff 0`. -/
@[simp]
theorem evalSeries_zero {ν : ℝ} (a : WeightedL1 ν) :
    WeightedL1.evalSeries a 0 = a.coeff 0 := by
  unfold WeightedL1.evalSeries
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

/-- Subtraction linearity of `WeightedL1.evalSeries` on the closed disk `‖z‖ ≤ ν`. -/
theorem evalSeries_sub {ν : ℝ} (hν : 0 < ν) (a b : WeightedL1 ν) {z : ℂ} (hz : ‖z‖ ≤ ν) :
    WeightedL1.evalSeries (a - b) z =
      WeightedL1.evalSeries a z - WeightedL1.evalSeries b z := by
  unfold WeightedL1.evalSeries
  have ha := WeightedL1.evalSeries_summable hν a hz
  have hb := WeightedL1.evalSeries_summable hν b hz
  rw [← tsum_sub ha hb]
  refine tsum_congr fun k => ?_
  rw [WeightedL1.coeff_sub]
  ring

/-- Uniform norm bound for the difference of two `WeightedL1 ν` series on `closedBall 0 1`. -/
theorem evalSeries_sub_norm_le {ν : ℝ} (hν : 1 ≤ ν) (a b : WeightedL1 ν) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖WeightedL1.evalSeries a z - WeightedL1.evalSeries b z‖ ≤ ‖a - b‖ := by
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [← evalSeries_sub hν_pos a b (le_trans hz1 hν)]
  exact WeightedL1.evalSeries_norm_le hν (a - b) hz

/-- Exact norm of a natural number cast into `ℂ`. -/
private lemma norm_natCast_complex (n : ℕ) : ‖(n : ℂ)‖ = (n : ℝ) := by
  rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)]

/-- Summability of the differentiated complex power series at any radius `0 < R < ν`. -/
private lemma summable_deriv_complex_series {c : ℕ → ℂ} {R ν : ℝ}
    (hR_pos : 0 < R) (hR_lt : R < ν)
    (hc : Summable (fun k : ℕ => ‖c k‖ * ν ^ k)) :
    Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * c (k + 1)‖ * R ^ k) := by
  have hν_pos : 0 < ν := lt_trans hR_pos hR_lt
  set q : ℝ := ν / R
  have hq_gt : 1 < q := (one_lt_div hR_pos).mpr hR_lt
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt
  have hshift : Summable (fun k : ℕ => (1 / (R * (q - 1))) * (‖c (k + 1)‖ * ν ^ (k + 1))) :=
    ((summable_nat_add_iff 1).mpr hc).mul_left (1 / (R * (q - 1)))
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hR_pos.le k))
    (fun k => ?_) hshift
  have hk_bound : ((k + 1 : ℕ) : ℝ) ≤ q ^ (k + 1) / (q - 1) :=
    nat_le_pow_div_sub_one hq_gt (k + 1)
  have hnorm_k : ‖((k + 1 : ℕ) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) := norm_natCast_complex (k + 1)
  rw [norm_mul, hnorm_k]
  have hqpow : q ^ (k + 1) * R ^ (k + 1) = ν ^ (k + 1) := by
    dsimp only [q]
    rw [← mul_pow, div_mul_cancel₀ _ hR_pos.ne']
  have hmul : ((k + 1 : ℕ) : ℝ) * R ^ k ≤ (1 / (R * (q - 1))) * ν ^ (k + 1) := by
    have h1 : ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) ≤ (q ^ (k + 1) / (q - 1)) * R ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hk_bound (pow_nonneg hR_pos.le (k + 1))
    have h2 : (q ^ (k + 1) / (q - 1)) * R ^ (k + 1) = ν ^ (k + 1) / (q - 1) := by
      rw [div_mul_eq_mul_div, hqpow]
    have h3 : ((k + 1 : ℕ) : ℝ) * R ^ (k + 1) ≤ ν ^ (k + 1) / (q - 1) := h2 ▸ h1
    have h4 : ((k + 1 : ℕ) : ℝ) * R ^ k * R ≤ ν ^ (k + 1) / (q - 1) := by
      simpa [pow_succ, mul_assoc] using h3
    have h5 : ((k + 1 : ℕ) : ℝ) * R ^ k ≤ (ν ^ (k + 1) / (q - 1)) / R :=
      (le_div_iff₀ hR_pos).mpr h4
    have h6 : (ν ^ (k + 1) / (q - 1)) / R = (1 / (R * (q - 1))) * ν ^ (k + 1) := by
      field_simp [hR_pos.ne', hq_sub_pos.ne']
      ring
    linarith
  calc
    ((k + 1 : ℕ) : ℝ) * ‖c (k + 1)‖ * R ^ k
        = ‖c (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * R ^ k) := by ring
    _ ≤ ‖c (k + 1)‖ * ((1 / (R * (q - 1))) * ν ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
    _ = (1 / (R * (q - 1))) * (‖c (k + 1)‖ * ν ^ (k + 1)) := by ring

/-- Termwise complex differentiation of an absolutely convergent complex power series on `‖z‖ < ν`. -/
private lemma hasDerivAt_complex_power_series {c : ℕ → ℂ} {ν : ℝ}
    (hc : Summable (fun k : ℕ => ‖c k‖ * ν ^ k)) {z₀ : ℂ} (hz₀ : ‖z₀‖ < ν) :
    HasDerivAt (fun z : ℂ => ∑' k : ℕ, c k * z ^ k)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * z₀ ^ k) z₀ := by
  set R : ℝ := (‖z₀‖ + ν) / 2
  have hR_gt : ‖z₀‖ < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z₀) hR_gt
  have hR_lt : R < ν := by dsimp only [R]; linarith
  let s : Set ℂ := Metric.ball (0 : ℂ) R
  let F : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range (N + 1), c k * z ^ k
  let F' : ℕ → ℂ → ℂ := fun N z => ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) * c (k + 1) * z ^ k
  let g' : ℂ → ℂ := fun z => ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * c (k + 1) * z ^ k
  have hF_deriv : ∀ N : ℕ, ∀ z : ℂ, HasDerivAt (F N) (F' N z) z := by
    intro N z
    have hsum : HasDerivAt (F N)
        (∑ k ∈ Finset.range (N + 1), c k * ((k : ℂ) * z ^ (k - 1))) z := by
      simpa [F] using HasDerivAt.sum (u := Finset.range (N + 1))
        (A := fun k w => c k * w ^ k) (A' := fun k => c k * ((k : ℂ) * z ^ (k - 1))) (x := z)
        fun k _ => (hasDerivAt_pow k z).const_mul (c k)
    convert hsum using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hF_tendsto : ∀ z ∈ s, Tendsto (fun N => F N z) atTop (𝓝 (∑' k : ℕ, c k * z ^ k)) := by
    intro z hz
    have hz_le : ‖z‖ ≤ ν := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact (lt_trans hz hR_lt).le
    have hsum_z : Summable (fun k : ℕ => c k * z ^ k) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hc
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le k) (norm_nonneg _)
    exact hsum_z.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hu : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * c (k + 1)‖ * R ^ k) :=
    summable_deriv_complex_series hR_pos hR_lt hc
  have hF'_unif : TendstoUniformlyOn F' g' atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let u : ℕ → ℝ := fun k => ‖((k + 1 : ℕ) : ℂ) * c (k + 1)‖ * R ^ k
    have hu' : Summable u := hu
    have htail_zero : Tendsto (fun N : ℕ => ∑' k : ℕ, u (k + N)) atTop (𝓝 0) := by
      have hsub : (fun N : ℕ => ∑' k : ℕ, u (k + N)) =
          fun N : ℕ => (∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k := by
        ext N
        linarith [sum_add_tsum_nat_add N hu']
      rw [hsub]
      have ht := (tendsto_const_nhds (x := ∑' k : ℕ, u k)).sub hu'.hasSum.tendsto_sum_nat
      simpa [sub_self] using ht
    have hEv : ∀ᶠ N : ℕ in atTop, ∑' k : ℕ, u (k + N) < ε :=
      htail_zero.eventually (Iio_mem_nhds hε)
    filter_upwards [hEv] with N hN z hz
    have hz_le : ‖z‖ ≤ R := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact hz.le
    have hg'_sum_norm : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * c (k + 1) * z ^ k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hu
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le k) (norm_nonneg _)
    have hg'_sum : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * c (k + 1) * z ^ k) :=
      hg'_sum_norm.of_norm
    have hdiff : g' z - F' N z =
        ∑' k : ℕ, ((k + N + 1 : ℕ) : ℂ) * c (k + N + 1) * z ^ (k + N) := by
      dsimp only [g', F']
      have hsplit := sum_add_tsum_nat_add N hg'_sum
      exact (eq_sub_of_add_eq' hsplit).symm
    rw [dist_eq_norm, hdiff]
    have hsum_shift :
        Summable (fun k : ℕ => ‖((k + N + 1 : ℕ) : ℂ) * c (k + N + 1) * z ^ (k + N)‖) := by
      refine (hu.comp_injective (add_left_injective N)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun k => ?_
      dsimp only [Function.comp_apply, u]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le (k + N))
        (norm_nonneg _)
    calc
      ‖∑' k : ℕ, ((k + N + 1 : ℕ) : ℂ) * c (k + N + 1) * z ^ (k + N)‖
          ≤ ∑' k : ℕ, ‖((k + N + 1 : ℕ) : ℂ) * c (k + N + 1) * z ^ (k + N)‖ :=
            norm_tsum_le_tsum_norm hsum_shift
      _ ≤ ∑' k : ℕ, u (k + N) := by
            refine tsum_le_tsum (fun k => ?_) hsum_shift
              (hu.comp_injective (add_left_injective N))
            dsimp only [u]
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le (k + N))
              (norm_nonneg _)
      _ < ε := hN
  have hz₀_mem : z₀ ∈ s := by simpa [s, Metric.mem_ball, dist_zero_right] using hR_gt
  exact hasDerivAt_of_tendstoLocallyUniformlyOn Metric.isOpen_ball
    hF'_unif.tendstoLocallyUniformlyOn (Eventually.of_forall fun N z _ => hF_deriv N z)
    hF_tendsto hz₀_mem

/-- Exact first-derivative `HasDerivAt` formula for `WeightedL1.evalSeries b` on `‖z‖ < ν`. -/
theorem hasDerivAt_evalSeries {ν : ℝ} (hν : 0 < ν) (b : WeightedL1 ν) {z : ℂ} (hz : ‖z‖ < ν) :
    HasDerivAt (WeightedL1.evalSeries b)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * z ^ k) z :=
  hasDerivAt_complex_power_series (WeightedL1.summable_weighted hν b) hz

/-- Exact closed-form first derivative of `WeightedL1.evalSeries b` on `‖z‖ < ν`. -/
theorem deriv_evalSeries_eq {ν : ℝ} (hν : 0 < ν) (b : WeightedL1 ν) {z : ℂ} (hz : ‖z‖ < ν) :
    deriv (WeightedL1.evalSeries b) z =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * z ^ k :=
  (hasDerivAt_evalSeries hν b hz).deriv

/-- Exact second-derivative `HasDerivAt` formula for `WeightedL1.evalSeries b` on `‖z‖ < ν`. -/
theorem hasDerivAt_deriv_evalSeries {ν : ℝ} (hν : 0 < ν) (b : WeightedL1 ν) {z : ℂ}
    (hz : ‖z‖ < ν) :
    HasDerivAt (deriv (WeightedL1.evalSeries b))
      (∑' k : ℕ, ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * z ^ k) z := by
  set R : ℝ := (‖z‖ + ν) / 2
  have hR_gt : ‖z‖ < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg z) hR_gt
  have hR_lt : R < ν := by dsimp only [R]; linarith
  let c' : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1)
  have hc' : Summable (fun k : ℕ => ‖c' k‖ * R ^ k) :=
    summable_deriv_complex_series hR_pos hR_lt (WeightedL1.summable_weighted hν b)
  have h1 := hasDerivAt_complex_power_series hc' hR_gt
  have hev : deriv (WeightedL1.evalSeries b) =ᶠ[𝓝 z] (fun w : ℂ => ∑' k : ℕ, c' k * w ^ k) := by
    have hmem : Metric.ball (0 : ℂ) ν ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    filter_upwards [hmem] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact deriv_evalSeries_eq hν b hw
  have h2 := h1.congr_of_eventuallyEq hev
  convert h2 using 1
  refine tsum_congr fun k => ?_
  dsimp only [c']
  ring

/-- Exact closed-form second derivative of `WeightedL1.evalSeries b` on `‖z‖ < ν`. -/
theorem deriv2_evalSeries_eq {ν : ℝ} (hν : 0 < ν) (b : WeightedL1 ν) {z : ℂ} (hz : ‖z‖ < ν) :
    deriv (deriv (WeightedL1.evalSeries b)) z =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * z ^ k :=
  (hasDerivAt_deriv_evalSeries hν b hz).deriv

/--
**Uniform First-Derivative `WeightedL1 ν` Bound (`deriv_evalSeries_norm_le`)**:
For every decay weight `1 < ν`, every `b : WeightedL1 ν`, and every `z ∈ Metric.closedBall (0 : ℂ) 1`:
`‖deriv (WeightedL1.evalSeries b) z‖ ≤ ‖b‖ / (ν - 1)`.
-/
theorem deriv_evalSeries_norm_le {ν : ℝ} (hν : 1 < ν) (b : WeightedL1 ν) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖deriv (WeightedL1.evalSeries b) z‖ ≤ ‖b‖ / (ν - 1) := by
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  have hδ_pos : 0 < ν - 1 := sub_pos.mpr hν
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz_lt : ‖z‖ < ν := lt_of_le_of_lt hz1 hν
  rw [deriv_evalSeries_eq hν_pos b hz_lt]
  have hmaj : Summable (fun k : ℕ => (1 / (ν - 1)) * (‖b.coeff (k + 1)‖ * ν ^ (k + 1))) :=
    ((summable_nat_add_iff 1).mpr (WeightedL1.summable_weighted hν_pos b)).mul_left (1 / (ν - 1))
  have hterm : ∀ k : ℕ,
      ‖((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * z ^ k‖ ≤
        (1 / (ν - 1)) * (‖b.coeff (k + 1)‖ * ν ^ (k + 1)) := by
    intro k
    have hzpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
    have hbin : ((k + 1 : ℕ) : ℝ) ≤ ν ^ (k + 1) / (ν - 1) :=
      nat_le_pow_div_sub_one hν (k + 1)
    have hnorm_k : ‖((k + 1 : ℕ) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) := norm_natCast_complex (k + 1)
    rw [norm_mul, norm_mul, hnorm_k, norm_pow]
    calc
      ((k + 1 : ℕ) : ℝ) * ‖b.coeff (k + 1)‖ * ‖z‖ ^ k
          ≤ ((k + 1 : ℕ) : ℝ) * ‖b.coeff (k + 1)‖ * 1 :=
            mul_le_mul_of_nonneg_left hzpow (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = ((k + 1 : ℕ) : ℝ) * ‖b.coeff (k + 1)‖ := mul_one _
      _ ≤ (ν ^ (k + 1) / (ν - 1)) * ‖b.coeff (k + 1)‖ :=
            mul_le_mul_of_nonneg_right hbin (norm_nonneg _)
      _ = (1 / (ν - 1)) * (‖b.coeff (k + 1)‖ * ν ^ (k + 1)) := by ring
  have hsum_norm : Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * z ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  have htail_le :
      (∑' k : ℕ, ‖b.coeff (k + 1)‖ * ν ^ (k + 1)) ≤ ‖b‖ := by
    rw [WeightedL1.norm_eq_tsum_weighted hν_pos b,
      tsum_eq_zero_add (WeightedL1.summable_weighted hν_pos b)]
    have h0 : 0 ≤ ‖b.coeff 0‖ * ν ^ 0 := mul_nonneg (norm_nonneg _) (pow_nonneg hν_pos.le 0)
    linarith
  calc
    ‖∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * z ^ k‖
        ≤ ∑' k : ℕ, ‖((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * z ^ k‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (1 / (ν - 1)) * (‖b.coeff (k + 1)‖ * ν ^ (k + 1)) :=
          tsum_le_tsum hterm hsum_norm hmaj
    _ = (1 / (ν - 1)) * ∑' k : ℕ, ‖b.coeff (k + 1)‖ * ν ^ (k + 1) := tsum_mul_left
    _ ≤ (1 / (ν - 1)) * ‖b‖ := mul_le_mul_of_nonneg_left htail_le (by positivity)
    _ = ‖b‖ / (ν - 1) := by ring

/--
**Uniform Second-Derivative `WeightedL1 ν` Bound (`deriv2_evalSeries_norm_le`)**:
For every decay weight `1 < ν`, every `b : WeightedL1 ν`, and every `z ∈ Metric.closedBall (0 : ℂ) 1`:
`‖deriv (deriv (WeightedL1.evalSeries b)) z‖ ≤ (2 / (ν - 1) ^ 2) * ‖b‖`.
-/
theorem deriv2_evalSeries_norm_le {ν : ℝ} (hν : 1 < ν) (b : WeightedL1 ν) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖deriv (deriv (WeightedL1.evalSeries b)) z‖ ≤ (2 / (ν - 1) ^ 2) * ‖b‖ := by
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  have hδ_pos : 0 < ν - 1 := sub_pos.mpr hν
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz_lt : ‖z‖ < ν := lt_of_le_of_lt hz1 hν
  rw [deriv2_evalSeries_eq hν_pos b hz_lt]
  have hmaj : Summable (fun k : ℕ => (2 / (ν - 1) ^ 2) * (‖b.coeff (k + 2)‖ * ν ^ (k + 2))) :=
    ((summable_nat_add_iff 2).mpr (WeightedL1.summable_weighted hν_pos b)).mul_left
      (2 / (ν - 1) ^ 2)
  have hterm : ∀ k : ℕ,
      ‖((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * z ^ k‖ ≤
        (2 / (ν - 1) ^ 2) * (‖b.coeff (k + 2)‖ * ν ^ (k + 2)) := by
    intro k
    have hzpow : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz1
    have hbin : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (2 / (ν - 1) ^ 2) * ν ^ (k + 2) := by
      simpa [Nat.add_sub_cancel] using nat_mul_pred_le_two_div_sq_mul_pow hν (k + 2)
    have hnorm2 : ‖((k + 2 : ℕ) : ℂ)‖ = ((k + 2 : ℕ) : ℝ) := norm_natCast_complex (k + 2)
    have hnorm1 : ‖((k + 1 : ℕ) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) := norm_natCast_complex (k + 1)
    rw [norm_mul, norm_mul, norm_mul, hnorm2, hnorm1, norm_pow]
    calc
      ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ‖b.coeff (k + 2)‖ * ‖z‖ ^ k
          ≤ ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ‖b.coeff (k + 2)‖ * 1 :=
            mul_le_mul_of_nonneg_left hzpow (by positivity)
      _ = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ‖b.coeff (k + 2)‖ := mul_one _
      _ ≤ ((2 / (ν - 1) ^ 2) * ν ^ (k + 2)) * ‖b.coeff (k + 2)‖ :=
            mul_le_mul_of_nonneg_right hbin (norm_nonneg _)
      _ = (2 / (ν - 1) ^ 2) * (‖b.coeff (k + 2)‖ * ν ^ (k + 2)) := by ring
  have hsum_norm :
      Summable (fun k : ℕ => ‖((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * z ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  have htail_le :
      (∑' k : ℕ, ‖b.coeff (k + 2)‖ * ν ^ (k + 2)) ≤ ‖b‖ := by
    rw [WeightedL1.norm_eq_tsum_weighted hν_pos b]
    have hsum0 := WeightedL1.summable_weighted hν_pos b
    have hsum1 : Summable (fun k : ℕ => ‖b.coeff (k + 1)‖ * ν ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsum0
    rw [tsum_eq_zero_add hsum0, tsum_eq_zero_add hsum1]
    have h0 : 0 ≤ ‖b.coeff 0‖ * ν ^ 0 := mul_nonneg (norm_nonneg _) (pow_nonneg hν_pos.le 0)
    have h1 : 0 ≤ ‖b.coeff (0 + 1)‖ * ν ^ (0 + 1) :=
      mul_nonneg (norm_nonneg _) (pow_nonneg hν_pos.le 1)
    have hshift_eq :
        (∑' k : ℕ, ‖b.coeff (k + 1 + 1)‖ * ν ^ (k + 1 + 1)) =
          ∑' k : ℕ, ‖b.coeff (k + 2)‖ * ν ^ (k + 2) := rfl
    rw [hshift_eq]
    linarith
  calc
    ‖∑' k : ℕ, ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * z ^ k‖
        ≤ ∑' k : ℕ, ‖((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * z ^ k‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, (2 / (ν - 1) ^ 2) * (‖b.coeff (k + 2)‖ * ν ^ (k + 2)) :=
          tsum_le_tsum hterm hsum_norm hmaj
    _ = (2 / (ν - 1) ^ 2) * ∑' k : ℕ, ‖b.coeff (k + 2)‖ * ν ^ (k + 2) := tsum_mul_left
    _ ≤ (2 / (ν - 1) ^ 2) * ‖b‖ := mul_le_mul_of_nonneg_left htail_le (by positivity)

/-- Uniform first-derivative difference bound on `Metric.closedBall (0 : ℂ) 1`. -/
theorem deriv_evalSeries_sub_norm_le {ν : ℝ} (hν : 1 < ν) (a b : WeightedL1 ν) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖deriv (WeightedL1.evalSeries a) z - deriv (WeightedL1.evalSeries b) z‖ ≤
      ‖a - b‖ / (ν - 1) := by
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  have hz_lt : ‖z‖ < ν := lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hν
  have hev : WeightedL1.evalSeries (a - b) =ᶠ[𝓝 z]
      (fun w => WeightedL1.evalSeries a w - WeightedL1.evalSeries b w) := by
    have hmem : Metric.ball (0 : ℂ) ν ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz_lt)
    filter_upwards [hmem] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact evalSeries_sub hν_pos a b hw.le
  have hdiff : deriv (WeightedL1.evalSeries (a - b)) z =
      deriv (WeightedL1.evalSeries a) z - deriv (WeightedL1.evalSeries b) z := by
    have hsub := (hasDerivAt_evalSeries hν_pos a hz_lt).sub (hasDerivAt_evalSeries hν_pos b hz_lt)
    rw [hev.deriv_eq, hsub.deriv, deriv_evalSeries_eq hν_pos a hz_lt,
      deriv_evalSeries_eq hν_pos b hz_lt]
  rw [← hdiff]
  exact deriv_evalSeries_norm_le hν (a - b) hz

/-- Uniform second-derivative difference bound on `Metric.closedBall (0 : ℂ) 1`. -/
theorem deriv2_evalSeries_sub_norm_le {ν : ℝ} (hν : 1 < ν) (a b : WeightedL1 ν) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖deriv (deriv (WeightedL1.evalSeries a)) z - deriv (deriv (WeightedL1.evalSeries b)) z‖ ≤
      (2 / (ν - 1) ^ 2) * ‖a - b‖ := by
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  have hz_lt : ‖z‖ < ν := lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz) hν
  have hev : deriv (WeightedL1.evalSeries (a - b)) =ᶠ[𝓝 z]
      (fun w => deriv (WeightedL1.evalSeries a) w - deriv (WeightedL1.evalSeries b) w) := by
    have hmem : Metric.ball (0 : ℂ) ν ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz_lt)
    filter_upwards [hmem] with w hw
    have hw_lt : ‖w‖ < ν := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hev_w : WeightedL1.evalSeries (a - b) =ᶠ[𝓝 w]
        (fun u => WeightedL1.evalSeries a u - WeightedL1.evalSeries b u) := by
      have hmem_w : Metric.ball (0 : ℂ) ν ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
      filter_upwards [hmem_w] with u hu
      exact evalSeries_sub hν_pos a b (by simpa [Metric.mem_ball, dist_zero_right] using hu : ‖u‖ < ν).le
    have hsub := (hasDerivAt_evalSeries hν_pos a hw_lt).sub (hasDerivAt_evalSeries hν_pos b hw_lt)
    rw [hev_w.deriv_eq, hsub.deriv, deriv_evalSeries_eq hν_pos a hw_lt,
      deriv_evalSeries_eq hν_pos b hw_lt]
  have hdiff : deriv (deriv (WeightedL1.evalSeries (a - b))) z =
      deriv (deriv (WeightedL1.evalSeries a)) z - deriv (deriv (WeightedL1.evalSeries b)) z := by
    have hsub := (hasDerivAt_deriv_evalSeries hν_pos a hz_lt).sub
      (hasDerivAt_deriv_evalSeries hν_pos b hz_lt)
    rw [hev.deriv_eq, hsub.deriv, deriv2_evalSeries_eq hν_pos a hz_lt,
      deriv2_evalSeries_eq hν_pos b hz_lt]
  rw [← hdiff]
  exact deriv2_evalSeries_norm_le hν (a - b) hz

end WeightedL1Derivatives

/-! ## 3. Strict-Convexity, `IsC2Domain`, & Non-Circularity Perturbation Bridge -/

section ConformalPerturbationBridge

/--
Explicit perturbed boundary curvature lower bound across a `WeightedL1 ν` ball of radius `r`
around a frozen conformal map `Φ_bar` with derivative defect `c₀`, curvature floor `κ_bar`, and
boundary second-derivative upper bound `M₂`. As `r → 0`, `perturbedCurvatureFloor → κ_bar`.
-/
noncomputable def perturbedCurvatureFloor (ν r c₀ κ_bar M₂ : ℝ) : ℝ :=
  let δ₁ : ℝ := r / (ν - 1)
  let δ₂ : ℝ := (2 / (ν - 1) ^ 2) * r
  let m_bar : ℝ := 1 - c₀
  let m_star : ℝ := 1 - (c₀ + δ₁)
  let Δ_ratio : ℝ := δ₂ / m_star + M₂ * δ₁ / (m_star * m_bar)
  (1 - δ₁ / m_star) * κ_bar - Δ_ratio / m_star

/--
Pointwise complex conformal curvature stability lemma:
if `‖eθ‖ = 1`, `‖f' - 1‖ ≤ c₀`, `‖g' - f'‖ ≤ δ₁`, `‖f''‖ ≤ M₂`, `‖g'' - f''‖ ≤ δ₂`,
`c₀ + δ₁ < 1`, and `κ_bar ≤ conformalCurvature f' f'' eθ`, then
`conformalCurvature g' g'' eθ ≥ (1 - δ₁ / m_star) * κ_bar - Δ_ratio / m_star`.
-/
theorem conformalCurvature_perturbation_ge
    {f' f'' g' g'' eθ : ℂ} {c₀ δ₁ δ₂ κ_bar M₂ : ℝ}
    (heθ : ‖eθ‖ = 1)
    (hδ₁_nn : 0 ≤ δ₁) (hδ₂_nn : 0 ≤ δ₂) (hM₂_nn : 0 ≤ M₂)
    (hκ_bar_pos : 0 < κ_bar)
    (hc_lt : c₀ + δ₁ < 1)
    (hf'_near : ‖f' - 1‖ ≤ c₀)
    (hf''_le : ‖f''‖ ≤ M₂)
    (hg'_diff : ‖g' - f'‖ ≤ δ₁)
    (hg''_diff : ‖g'' - f''‖ ≤ δ₂)
    (hκ_bar : κ_bar ≤ conformalCurvature f' f'' eθ)
    (hκ_min_pos :
      let m_bar : ℝ := 1 - c₀
      let m_star : ℝ := 1 - (c₀ + δ₁)
      let Δ_ratio : ℝ := δ₂ / m_star + M₂ * δ₁ / (m_star * m_bar)
      0 < (1 - δ₁ / m_star) * κ_bar - Δ_ratio / m_star) :
    let m_bar : ℝ := 1 - c₀
    let m_star : ℝ := 1 - (c₀ + δ₁)
    let Δ_ratio : ℝ := δ₂ / m_star + M₂ * δ₁ / (m_star * m_bar)
    (1 - δ₁ / m_star) * κ_bar - Δ_ratio / m_star ≤ conformalCurvature g' g'' eθ := by
  dsimp only
  set m_bar : ℝ := 1 - c₀
  set m_star : ℝ := 1 - (c₀ + δ₁)
  set Δ_ratio : ℝ := δ₂ / m_star + M₂ * δ₁ / (m_star * m_bar)
  have hm_star_pos : 0 < m_star := by dsimp only [m_star]; linarith
  have hm_bar_pos : 0 < m_bar := by dsimp only [m_bar]; linarith
  have hΔ_nn : 0 ≤ Δ_ratio := by
    dsimp only [Δ_ratio]
    positivity
  have hfac_pos : 0 < 1 - δ₁ / m_star := by
    have h1 : 0 < (1 - δ₁ / m_star) * κ_bar := by
      have hdiv_nn : 0 ≤ Δ_ratio / m_star := div_nonneg hΔ_nn hm_star_pos.le
      linarith
    exact pos_of_mul_pos_left h1 hκ_bar_pos.le
  have hf'_ge : m_bar ≤ ‖f'‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖f'‖ ≤ ‖(1 : ℂ) - f'‖ := norm_sub_norm_le 1 f'
    rw [norm_one, norm_sub_rev] at h1
    dsimp only [m_bar]
    linarith
  have hg'_near : ‖g' - 1‖ ≤ c₀ + δ₁ := by
    calc
      ‖g' - 1‖ = ‖(g' - f') + (f' - 1)‖ := by ring_nf
      _ ≤ ‖g' - f'‖ + ‖f' - 1‖ := norm_add_le _ _
      _ ≤ δ₁ + c₀ := add_le_add hg'_diff hf'_near
      _ = c₀ + δ₁ := by ring
  have hg'_ge : m_star ≤ ‖g'‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖g'‖ ≤ ‖(1 : ℂ) - g'‖ := norm_sub_norm_le 1 g'
    rw [norm_one, norm_sub_rev] at h1
    dsimp only [m_star]
    linarith
  have hf'_pos : 0 < ‖f'‖ := lt_of_lt_of_le hm_bar_pos hf'_ge
  have hg'_pos : 0 < ‖g'‖ := lt_of_lt_of_le hm_star_pos hg'_ge
  have hf'_ne : f' ≠ 0 := norm_ne_zero_iff.mp hf'_pos.ne'
  have hg'_ne : g' ≠ 0 := norm_ne_zero_iff.mp hg'_pos.ne'
  -- Exact decomposition of conformalCurvature g' g'' eθ relative to f' f'' eθ.
  have hcurv_eq :
      conformalCurvature g' g'' eθ =
        (‖f'‖ / ‖g'‖) * conformalCurvature f' f'' eθ +
        (1 / ‖g'‖) * ((eθ * g'' / g').re - (eθ * f'' / f').re) := by
    unfold conformalCurvature
    set nf : ℝ := ‖f'‖
    set ng : ℝ := ‖g'‖
    have hnf : nf ≠ 0 := hf'_pos.ne'
    have hng : ng ≠ 0 := hg'_pos.ne'
    field_simp [hnf, hng]
    ring
  -- Bound the first factor: ‖f'‖ / ‖g'‖ ≥ 1 - δ₁ / m_star.
  have hscale_ge : 1 - δ₁ / m_star ≤ ‖f'‖ / ‖g'‖ := by
    have htri : ‖g'‖ - ‖f'‖ ≤ ‖g' - f'‖ := norm_sub_norm_le g' f'
    have hf_lo : ‖g'‖ - δ₁ ≤ ‖f'‖ := by linarith
    have hdiv1 : 1 - δ₁ / ‖g'‖ ≤ ‖f'‖ / ‖g'‖ := by
      have hrew : (‖g'‖ - δ₁) / ‖g'‖ = 1 - δ₁ / ‖g'‖ := by
        set ng : ℝ := ‖g'‖
        have hng : ng ≠ 0 := hg'_pos.ne'
        field_simp [hng]
      rw [← hrew]
      exact div_le_div_of_nonneg_right hf_lo hg'_pos.le
    have hdiv2 : δ₁ / ‖g'‖ ≤ δ₁ / m_star :=
      div_le_div_of_nonneg_left hδ₁_nn hm_star_pos hg'_ge
    linarith
  have hfirst_ge : (1 - δ₁ / m_star) * κ_bar ≤ (‖f'‖ / ‖g'‖) * conformalCurvature f' f'' eθ := by
    calc
      (1 - δ₁ / m_star) * κ_bar
          ≤ (1 - δ₁ / m_star) * conformalCurvature f' f'' eθ :=
            mul_le_mul_of_nonneg_left hκ_bar hfac_pos.le
      _ ≤ (‖f'‖ / ‖g'‖) * conformalCurvature f' f'' eθ :=
            mul_le_mul_of_nonneg_right hscale_ge (le_trans hκ_bar_pos.le hκ_bar)
  -- Bound the ratio perturbation |(eθ * g'' / g').re - (eθ * f'' / f').re| ≤ Δ_ratio.
  have hratio_abs : |(eθ * g'' / g').re - (eθ * f'' / f').re| ≤ Δ_ratio := by
    have hre : |(eθ * g'' / g').re - (eθ * f'' / f').re| ≤ ‖eθ * g'' / g' - eθ * f'' / f'‖ := by
      rw [← Complex.sub_re, Complex.norm_eq_abs]
      exact Complex.abs_re_le_abs _
    have hsplit : eθ * g'' / g' - eθ * f'' / f' =
        eθ * ((g'' - f'') / g' + f'' * (f' - g') / (g' * f')) := by
      field_simp [hf'_ne, hg'_ne]
      ring
    have hnorm_split : ‖eθ * g'' / g' - eθ * f'' / f'‖ ≤ Δ_ratio := by
      rw [hsplit, norm_mul, heθ, one_mul]
      calc
        ‖(g'' - f'') / g' + f'' * (f' - g') / (g' * f')‖
            ≤ ‖(g'' - f'') / g'‖ + ‖f'' * (f' - g') / (g' * f')‖ := norm_add_le _ _
        _ = ‖g'' - f''‖ / ‖g'‖ + ‖f''‖ * ‖g' - f'‖ / (‖g'‖ * ‖f'‖) := by
              rw [norm_div, norm_div, norm_mul, norm_mul, norm_sub_rev f' g']
        _ ≤ δ₂ / m_star + M₂ * δ₁ / (m_star * m_bar) := by
              refine add_le_add ?_ ?_
              · calc
                  ‖g'' - f''‖ / ‖g'‖ ≤ δ₂ / ‖g'‖ :=
                    div_le_div_of_nonneg_right hg''_diff hg'_pos.le
                  _ ≤ δ₂ / m_star := div_le_div_of_nonneg_left hδ₂_nn hm_star_pos hg'_ge
              · have hnum : ‖f''‖ * ‖g' - f'‖ ≤ M₂ * δ₁ :=
                  mul_le_mul hf''_le hg'_diff (norm_nonneg _) hM₂_nn
                have hden : m_star * m_bar ≤ ‖g'‖ * ‖f'‖ :=
                  mul_le_mul hg'_ge hf'_ge hm_bar_pos.le hg'_pos.le
                calc
                  ‖f''‖ * ‖g' - f'‖ / (‖g'‖ * ‖f'‖)
                      ≤ (M₂ * δ₁) / (‖g'‖ * ‖f'‖) :=
                        div_le_div_of_nonneg_right hnum (mul_nonneg hg'_pos.le hf'_pos.le)
                  _ ≤ (M₂ * δ₁) / (m_star * m_bar) :=
                        div_le_div_of_nonneg_left (mul_nonneg hM₂_nn hδ₁_nn)
                          (mul_nonneg hm_star_pos.le hm_bar_pos.le |>.lt_of_ne'
                            (mul_pos hm_star_pos hm_bar_pos).ne') hden
    exact le_trans hre hnorm_split
  have hsecond_ge : -(Δ_ratio / m_star) ≤
      (1 / ‖g'‖) * ((eθ * g'' / g').re - (eθ * f'' / f').re) := by
    have hlo : -Δ_ratio ≤ (eθ * g'' / g').re - (eθ * f'' / f').re := (abs_le.mp hratio_abs).1
    have h1 : -(Δ_ratio / ‖g'‖) ≤ (1 / ‖g'‖) * ((eθ * g'' / g').re - (eθ * f'' / f').re) := by
      have hmul := mul_le_mul_of_nonneg_left hlo (one_div_nonneg.mpr hg'_pos.le)
      have hrew : (1 / ‖g'‖) * (-Δ_ratio) = -(Δ_ratio / ‖g'‖) := by ring
      linarith
    have h2 : Δ_ratio / ‖g'‖ ≤ Δ_ratio / m_star :=
      div_le_div_of_nonneg_left hΔ_nn hm_star_pos hg'_ge
    linarith
  rw [hcurv_eq]
  linarith

/--
**Universal Non-Circularity Criterion from Radial Discrepancy `> 2 * r`
(`not_congruentToBall_of_radial_discrepancy`)**:
If `frontier Ω* = (complexToEuc2 ∘ Φ*) '' Metric.sphere 0 1`, `‖Φ* z - Φ_bar z‖ ≤ r` on
`Metric.sphere 0 1`, and for every candidate center `c : ℂ` there exist `z₁, z₂ ∈ Metric.sphere 0 1`
with `2 * r < ‖Φ_bar z₁ - c‖ - ‖Φ_bar z₂ - c‖`, then `¬ CongruentToBall Ω*`.
(Works for completely general domains, including chiral/asymmetric domains with no symmetry.)
-/
theorem not_congruentToBall_of_radial_discrepancy
    {Ω_star : Set (Euc 2)} {Φ_bar Φ_star : ℂ → ℂ} {r : ℝ}
    (hfr : frontier Ω_star = (fun z : ℂ => complexToEuc2 (Φ_star z)) '' Metric.sphere (0 : ℂ) 1)
    (hclose : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Φ_star z - Φ_bar z‖ ≤ r)
    (hgap : ∀ c : ℂ, ∃ z₁ ∈ Metric.sphere (0 : ℂ) 1, ∃ z₂ ∈ Metric.sphere (0 : ℂ) 1,
      2 * r < ‖Φ_bar z₁ - c‖ - ‖Φ_bar z₂ - c‖) :
    ¬ CongruentToBall Ω_star := by
  rintro ⟨c_euc, R, hR_pos, hball⟩
  have hfr_ball : frontier Ω_star = Metric.sphere c_euc R := by
    rw [hball, frontier, Metric.isOpen_ball.interior_eq, closure_ball c_euc hR_pos.ne',
      Metric.closedBall_diff_ball]
  set c : ℂ := complexToEuc2.symm c_euc
  have hmem_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Φ_star z - c‖ = R := by
    intro z hz
    have hmem : complexToEuc2 (Φ_star z) ∈ frontier Ω_star := hfr ▸ ⟨z, hz, rfl⟩
    rw [hfr_ball, Metric.mem_sphere, dist_eq_norm] at hmem
    have heq : ‖Φ_star z - c‖ = ‖complexToEuc2 (Φ_star z) - c_euc‖ := by
      rw [← norm_complexToEuc2, map_sub]
      simp [c]
    rw [heq, hmem]
  rcases hgap c with ⟨z₁, hz₁, z₂, hz₂, hstrict⟩
  have hup : ‖Φ_bar z₁ - c‖ ≤ R + r := by
    have h1 : ‖Φ_bar z₁ - c‖ ≤ ‖Φ_star z₁ - c‖ + ‖Φ_bar z₁ - Φ_star z₁‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (Φ_star z₁ - c) (Φ_bar z₁ - Φ_star z₁)
    rw [hmem_sph z₁ hz₁, norm_sub_rev (Φ_bar z₁) (Φ_star z₁)] at h1
    linarith [hclose z₁ hz₁]
  have hlo : R - r ≤ ‖Φ_bar z₂ - c‖ := by
    have h1 : ‖Φ_star z₂ - c‖ ≤ ‖Φ_bar z₂ - c‖ + ‖Φ_star z₂ - Φ_bar z₂‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (Φ_bar z₂ - c) (Φ_star z₂ - Φ_bar z₂)
    rw [hmem_sph z₂ hz₂] at h1
    linarith [hclose z₂ hz₂]
  linarith

/--
**Concrete 4-Point Antipodal Non-Circularity Criterion
(`not_congruentToBall_of_antipodal_radii_gap`)**:
Eliminates the universal quantifier over candidate centers `c : ℂ` via the exact parallelogram law:
if `Ω* ⊆ Metric.ball (0 : Euc 2) M`, `frontier Ω* = (complexToEuc2 ∘ Φ*) '' Metric.sphere 0 1`,
`‖Φ* z - Φ_bar z‖ ≤ r` on `Metric.sphere 0 1`, and `Φ_bar` has two antipodal pairs
`z₁, -z₁` and `z₂, -z₂` on `Metric.sphere 0 1` with `Φ_bar (-z₁) = -Φ_bar z₁`,
`Φ_bar (-z₂) = -Φ_bar z₂`, `2 * r ≤ ‖Φ_bar z₁‖`, and
`4 * M * r < ‖Φ_bar z₁‖ ^ 2 - ‖Φ_bar z₂‖ ^ 2`, then `¬ CongruentToBall Ω*`.
(Applies directly to `D₁₈₂`, `D₁₀`, and any 2-fold symmetric domain without needing `Φ*` itself
to be assumed symmetric.)
-/
theorem not_congruentToBall_of_antipodal_radii_gap
    {Ω_star : Set (Euc 2)} {Φ_bar Φ_star : ℂ → ℂ} {r M : ℝ}
    (hr_nn : 0 ≤ r)
    (hbdd : Ω_star ⊆ Metric.ball (0 : Euc 2) M)
    (hfr : frontier Ω_star = (fun z : ℂ => complexToEuc2 (Φ_star z)) '' Metric.sphere (0 : ℂ) 1)
    (hclose : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Φ_star z - Φ_bar z‖ ≤ r)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.sphere (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.sphere (0 : ℂ) 1)
    (hodd₁ : Φ_bar (-z₁) = -Φ_bar z₁) (hodd₂ : Φ_bar (-z₂) = -Φ_bar z₂)
    (h2r_le : 2 * r ≤ ‖Φ_bar z₁‖)
    (hgap : 4 * M * r < ‖Φ_bar z₁‖ ^ 2 - ‖Φ_bar z₂‖ ^ 2) :
    ¬ CongruentToBall Ω_star := by
  rintro ⟨c_euc, R, hR_pos, hball⟩
  -- Step 1: Bound the ball radius R ≤ M from Metric.ball c_euc R ⊆ Metric.ball 0 M.
  have hR_le_M : R ≤ M := by
    by_contra hlt
    push_neg at hlt
    have hc_in : c_euc ∈ Metric.ball (0 : Euc 2) M :=
      hbdd (hball ▸ Metric.mem_ball_self hR_pos)
    have hM_pos : 0 < M := lt_of_le_of_lt (norm_nonneg c_euc) (by simpa [Metric.mem_ball, dist_zero_right] using hc_in)
    set t : ℝ := (M + R) / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht_lt : t < R := by dsimp only [t]; linarith
    let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.norm_single]
    have hp_mem : c_euc + t • e0 ∈ Metric.ball (0 : Euc 2) M := by
      refine hbdd (hball ▸ ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos, he0_norm, mul_one]
      exact ht_lt
    have hm_mem : c_euc - t • e0 ∈ Metric.ball (0 : Euc 2) M := by
      refine hbdd (hball ▸ ?_)
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht_pos, he0_norm, mul_one]
      exact ht_lt
    rw [Metric.mem_ball, dist_zero_right] at hp_mem hm_mem
    have hdiam : 2 * t ≤ ‖c_euc + t • e0‖ + ‖c_euc - t • e0‖ := by
      have hdiff : (c_euc + t • e0) - (c_euc - t • e0) = (2 * t) • e0 := by
        rw [mul_smul, two_smul]
        abel
      have hnorm_diff : ‖(c_euc + t • e0) - (c_euc - t • e0)‖ = 2 * t := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he0_norm, mul_one]
      rw [← hnorm_diff]
      exact norm_sub_le _ _
    dsimp only [t] at hdiam
    linarith
  -- Step 2: Parallelogram identities at ±Φ_bar z₁ and ±Φ_bar z₂ cancel ‖c‖².
  have hfr_ball : frontier Ω_star = Metric.sphere c_euc R := by
    rw [hball, frontier, Metric.isOpen_ball.interior_eq, closure_ball c_euc hR_pos.ne',
      Metric.closedBall_diff_ball]
  set c : ℂ := complexToEuc2.symm c_euc
  have hmem_sph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖Φ_star z - c‖ = R := by
    intro z hz
    have hmem : complexToEuc2 (Φ_star z) ∈ frontier Ω_star := hfr ▸ ⟨z, hz, rfl⟩
    rw [hfr_ball, Metric.mem_sphere, dist_eq_norm] at hmem
    have heq : ‖Φ_star z - c‖ = ‖complexToEuc2 (Φ_star z) - c_euc‖ := by
      rw [← norm_complexToEuc2, map_sub]
      simp [c]
    rw [heq, hmem]
  have hneg_mem : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) 1 → -z ∈ Metric.sphere (0 : ℂ) 1 := by
    intro z hz
    simpa [Metric.mem_sphere, dist_zero_right] using hz
  set p : ℂ := Φ_bar z₁
  set q : ℂ := Φ_bar z₂
  have hp_up1 : ‖p - c‖ ≤ R + r := by
    have h1 : ‖p - c‖ ≤ ‖Φ_star z₁ - c‖ + ‖Φ_star z₁ - p‖ := by
      have h2 := norm_add_le (Φ_star z₁ - c) (p - Φ_star z₁)
      rw [norm_sub_rev p (Φ_star z₁)] at h2
      simpa [sub_add_sub_cancel] using h2
    rw [hmem_sph z₁ hz₁] at h1
    linarith [hclose z₁ hz₁]
  have hp_up2 : ‖p + c‖ ≤ R + r := by
    have h1 : ‖-p - c‖ ≤ ‖Φ_star (-z₁) - c‖ + ‖Φ_star (-z₁) - (-p)‖ := by
      have h2 := norm_add_le (Φ_star (-z₁) - c) (-p - Φ_star (-z₁))
      rw [norm_sub_rev (-p) (Φ_star (-z₁))] at h2
      simpa [sub_add_sub_cancel] using h2
    have hneg_eq : ‖-p - c‖ = ‖p + c‖ := by
      have hr : -p - c = -(p + c) := by ring
      rw [hr, norm_neg]
    rw [hneg_eq, hmem_sph (-z₁) (hneg_mem hz₁), ← hodd₁] at h1
    linarith [hclose (-z₁) (hneg_mem hz₁)]
  have hR_ge_r : r ≤ R := by
    have htri : 2 * ‖p‖ ≤ ‖p - c‖ + ‖p + c‖ := by
      have hsum : (p - c) + (p + c) = (2 : ℝ) • p := by
        rw [two_smul]
        ring
      have h1 : ‖(2 : ℝ) • p‖ ≤ ‖p - c‖ + ‖p + c‖ := by
        rw [← hsum]
        exact norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h1
      exact h1
    linarith
  have hq_lo1 : R - r ≤ ‖q - c‖ := by
    have h1 : ‖Φ_star z₂ - c‖ ≤ ‖q - c‖ + ‖Φ_star z₂ - q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (q - c) (Φ_star z₂ - q)
    rw [hmem_sph z₂ hz₂] at h1
    linarith [hclose z₂ hz₂]
  have hq_lo2 : R - r ≤ ‖q + c‖ := by
    have h1 : ‖Φ_star (-z₂) - c‖ ≤ ‖-q - c‖ + ‖Φ_star (-z₂) - (-q)‖ := by
      have hrew : Φ_star (-z₂) - c = (-q - c) + (Φ_star (-z₂) - (-q)) := by ring
      rw [hrew]
      exact norm_add_le _ _
    have hneg_eq : ‖-q - c‖ = ‖q + c‖ := by
      have hr : -q - c = -(q + c) := by ring
      rw [hr, norm_neg]
    rw [hneg_eq, hmem_sph (-z₂) (hneg_mem hz₂), ← hodd₂] at h1
    linarith [hclose (-z₂) (hneg_mem hz₂)]
  have hpara_p : ‖p - c‖ ^ 2 + ‖p + c‖ ^ 2 = 2 * ‖p‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  have hpara_q : ‖q - c‖ ^ 2 + ‖q + c‖ ^ 2 = 2 * ‖q‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_add_sq_real]
    ring
  have hp_sq : ‖p‖ ^ 2 + ‖c‖ ^ 2 ≤ (R + r) ^ 2 := by
    have h1 : ‖p - c‖ ^ 2 ≤ (R + r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp_up1 2
    have h2 : ‖p + c‖ ^ 2 ≤ (R + r) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp_up2 2
    linarith
  have hq_sq : (R - r) ^ 2 ≤ ‖q‖ ^ 2 + ‖c‖ ^ 2 := by
    have h1 : (R - r) ^ 2 ≤ ‖q - c‖ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hR_ge_r) hq_lo1 2
    have h2 : (R - r) ^ 2 ≤ ‖q + c‖ ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hR_ge_r) hq_lo2 2
    linarith
  have h4Rr : ‖p‖ ^ 2 - ‖q‖ ^ 2 ≤ 4 * R * r := by
    have hdiff : (R + r) ^ 2 - (R - r) ^ 2 = 4 * R * r := by ring
    linarith
  have h4Mr : 4 * R * r ≤ 4 * M * r := by nlinarith
  linarith

/--
**Ball-Wide `WeightedL1 ν` Strict-Convexity & Near-Identity Perturbation Theorem
(`weightedL1_conformal_strictly_convex_ball`)**:
Every element `a ∈ Metric.closedBall a_bar r` in `WeightedL1 ν` (`1 < ν`) inherits complex
analyticity on `Metric.closedBall 0 1`, near-identity derivative control
`‖deriv Φ z - 1‖ ≤ c₀ + r / (ν - 1) < 1 / 4`, global univalence, and uniform strict convexity
`IsStrictlyConvexConformalBoundary (WeightedL1.evalSeries a) (perturbedCurvatureFloor ν r c₀ κ_bar M₂)`.
-/
theorem weightedL1_conformal_strictly_convex_ball
    {ν : ℝ} (hν : 1 < ν)
    {a_bar : WeightedL1 ν} {r c₀ κ_bar M₂ : ℝ}
    (hr : 0 ≤ r)
    (hc_lt : c₀ + r / (ν - 1) < 1 / 4)
    (hderiv_bar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (WeightedL1.evalSeries a_bar) z - 1‖ ≤ c₀)
    (hM₂_nn : 0 ≤ M₂)
    (hderiv2_bar : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖deriv (deriv (WeightedL1.evalSeries a_bar)) z‖ ≤ M₂)
    (hκ_bar_pos : 0 < κ_bar)
    (hcurv_bar : ∀ θ : ℝ,
      let eθ : ℂ := Complex.exp (Complex.I * θ)
      κ_bar ≤ conformalCurvature (deriv (WeightedL1.evalSeries a_bar) eθ)
        (deriv (deriv (WeightedL1.evalSeries a_bar)) eθ) eθ)
    (hκ_min_pos : 0 < perturbedCurvatureFloor ν r c₀ κ_bar M₂) :
    ∀ a ∈ Metric.closedBall a_bar r,
      AnalyticOnNhd ℂ (WeightedL1.evalSeries a) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖deriv (WeightedL1.evalSeries a) z - 1‖ ≤ c₀ + r / (ν - 1)) ∧
      IsStrictlyConvexConformalBoundary (WeightedL1.evalSeries a)
        (perturbedCurvatureFloor ν r c₀ κ_bar M₂) := by
  intro a ha
  have hdist : ‖a - a_bar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using ha
  have hδ_pos : 0 < ν - 1 := sub_pos.mpr hν
  have hΦ_an : AnalyticOnNhd ℂ (WeightedL1.evalSeries a) (Metric.closedBall (0 : ℂ) 1) :=
    WeightedL1.evalSeries_analyticOnNhd_closedBall hν a
  have hΦ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (WeightedL1.evalSeries a) z - 1‖ ≤ c₀ + r / (ν - 1) := by
    intro z hz
    have hdiff := deriv_evalSeries_sub_norm_le hν a a_bar hz
    have hdiv : ‖a - a_bar‖ / (ν - 1) ≤ r / (ν - 1) :=
      div_le_div_of_nonneg_right hdist hδ_pos.le
    calc
      ‖deriv (WeightedL1.evalSeries a) z - 1‖
          = ‖(deriv (WeightedL1.evalSeries a) z - deriv (WeightedL1.evalSeries a_bar) z) +
              (deriv (WeightedL1.evalSeries a_bar) z - 1)‖ := by ring_nf
      _ ≤ ‖deriv (WeightedL1.evalSeries a) z - deriv (WeightedL1.evalSeries a_bar) z‖ +
            ‖deriv (WeightedL1.evalSeries a_bar) z - 1‖ := norm_add_le _ _
      _ ≤ r / (ν - 1) + c₀ := add_le_add (le_trans hdiff hdiv) (hderiv_bar z hz)
      _ = c₀ + r / (ν - 1) := by ring
  have hΦ_inj : Set.InjOn (WeightedL1.evalSeries a) (Metric.closedBall (0 : ℂ) 1) :=
    power_series_domination_injOn_closedBall
      (fun z hz => (hΦ_an z hz).differentiableAt)
      (fun z hz => lt_of_le_of_lt (hΦ_deriv z hz) (by linarith))
  refine ⟨hΦ_an, hΦ_deriv, hκ_min_pos, hΦ_an, hΦ_inj, ?_⟩
  intro θ
  set eθ : ℂ := Complex.exp (Complex.I * θ)
  have heθ_norm : ‖eθ‖ = 1 := by
    dsimp only [eθ]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have heθ_sph : eθ ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using heθ_norm
  have heθ_cl : eθ ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall heθ_sph
  have hderiv_ne : deriv (WeightedL1.evalSeries a) eθ ≠ 0 := by
    intro hzero
    have h1 := hΦ_deriv eθ heθ_cl
    rw [hzero, zero_sub, norm_neg, norm_one] at h1
    linarith
  have hd1 : ‖deriv (WeightedL1.evalSeries a) eθ - deriv (WeightedL1.evalSeries a_bar) eθ‖ ≤
      r / (ν - 1) :=
    le_trans (deriv_evalSeries_sub_norm_le hν a a_bar heθ_cl)
      (div_le_div_of_nonneg_right hdist hδ_pos.le)
  have hd2 : ‖deriv (deriv (WeightedL1.evalSeries a)) eθ -
      deriv (deriv (WeightedL1.evalSeries a_bar)) eθ‖ ≤ (2 / (ν - 1) ^ 2) * r :=
    le_trans (deriv2_evalSeries_sub_norm_le hν a a_bar heθ_cl)
      (mul_le_mul_of_nonneg_left hdist (by positivity))
  refine ⟨hderiv_ne, ?_⟩
  exact conformalCurvature_perturbation_ge heθ_norm (by positivity) (by positivity)
    hM₂_nn hκ_bar_pos (by linarith) (hderiv_bar eθ heθ_cl) (hderiv2_bar eθ heθ_sph)
    hd1 hd2 (hcurv_bar θ) hκ_min_pos

/--
**Bundled `WeightedL1 ν` Ball Strict-Convexity, `IsC2Domain`, Boundary Correspondence &
Non-Circularity Corollary (`weightedL1_ball_preserves_strict_convexity_and_c2domain`)**:
Combines `weightedL1_conformal_strictly_convex_ball`, `isC2Domain_of_conformal_near_id`, and
`not_congruentToBall_of_radial_discrepancy` for any true solution `a_star ∈ Metric.closedBall a_bar r`
with `a_star.coeff 0 = 0`.
-/
theorem weightedL1_ball_preserves_strict_convexity_and_c2domain
    {ν : ℝ} (hν : 1 < ν)
    {a_bar a_star : WeightedL1 ν} {r c₀ κ_bar M₂ : ℝ}
    (hr : 0 ≤ r)
    (ha_star_mem : a_star ∈ Metric.closedBall a_bar r)
    (ha_star_zero : a_star.coeff 0 = 0)
    (hc₀_nn : 0 ≤ c₀)
    (hc_lt : c₀ + r / (ν - 1) < 1 / 4)
    (hderiv_bar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (WeightedL1.evalSeries a_bar) z - 1‖ ≤ c₀)
    (hM₂_nn : 0 ≤ M₂)
    (hderiv2_bar : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖deriv (deriv (WeightedL1.evalSeries a_bar)) z‖ ≤ M₂)
    (hκ_bar_pos : 0 < κ_bar)
    (hcurv_bar : ∀ θ : ℝ,
      let eθ : ℂ := Complex.exp (Complex.I * θ)
      κ_bar ≤ conformalCurvature (deriv (WeightedL1.evalSeries a_bar) eθ)
        (deriv (deriv (WeightedL1.evalSeries a_bar)) eθ) eθ)
    (hκ_min_pos : 0 < perturbedCurvatureFloor ν r c₀ κ_bar M₂)
    (hnonball : ∀ c : ℂ, ∃ z₁ ∈ Metric.sphere (0 : ℂ) 1, ∃ z₂ ∈ Metric.sphere (0 : ℂ) 1,
      2 * r < ‖WeightedL1.evalSeries a_bar z₁ - c‖ - ‖WeightedL1.evalSeries a_bar z₂ - c‖) :
    let Φ_star : ℂ → ℂ := WeightedL1.evalSeries a_star
    let Ω_star : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ_star z)) '' Metric.ball (0 : ℂ) 1
    AnalyticOnNhd ℂ Φ_star (Metric.closedBall (0 : ℂ) 1) ∧
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ_star z - 1‖ ≤ c₀ + r / (ν - 1)) ∧
    IsC2Domain Ω_star ∧
    frontier Ω_star = (fun z : ℂ => complexToEuc2 (Φ_star z)) '' Metric.sphere (0 : ℂ) 1 ∧
    IsStrictlyConvexConformalBoundary Φ_star (perturbedCurvatureFloor ν r c₀ κ_bar M₂) ∧
    ¬ CongruentToBall Ω_star := by
  dsimp only
  have hball := weightedL1_conformal_strictly_convex_ball hν hr hc_lt hderiv_bar
    hM₂_nn hderiv2_bar hκ_bar_pos hcurv_bar hκ_min_pos a_star ha_star_mem
  rcases hball with ⟨hΦ_an, hΦ_deriv, hΦ_sc⟩
  have hΦ0 : WeightedL1.evalSeries a_star 0 = 0 := by rw [evalSeries_zero, ha_star_zero]
  have hc_nn : 0 ≤ c₀ + r / (ν - 1) := by
    have hδ : 0 < ν - 1 := sub_pos.mpr hν
    positivity
  have hgeom := isC2Domain_of_conformal_near_id hc_nn hc_lt hΦ0 hΦ_an hΦ_deriv
  have hdist : ‖a_star - a_bar‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha_star_mem
  have hclose : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖WeightedL1.evalSeries a_star z - WeightedL1.evalSeries a_bar z‖ ≤ r := by
    intro z hz
    exact le_trans
      (evalSeries_sub_norm_le hν.le a_star a_bar (Metric.sphere_subset_closedBall hz))
      hdist
  have hnotball := not_congruentToBall_of_radial_discrepancy hgeom.2 hclose hnonball
  exact ⟨hΦ_an, hΦ_deriv, hgeom.1, hgeom.2, hΦ_sc, hnotball⟩

end ConformalPerturbationBridge

/-! ## 4. Master Unified S4 Reduction Theorems for Part I Targets 1, 2, 3 -/

section MasterTarget123Reduction

/--
**Master Unified S4 Reduction Theorem (`targets_1_2_3_of_weightedL1_radii_polynomial`)**:
Combines:
1. `banach_radii_polynomial_unique_zero` (from `S3SchurAndBanachCAP.lean`),
2. `weightedL1_ball_preserves_strict_convexity_and_c2domain` (Section 3),
3. `conformal_schiffer_of_disk_solution` (from `S4DiskPolynomialInverseLaplacian.lean`), and
4. `target3_implies_target2_and_target1` (Section 1).

If a Fréchet-differentiable Banach-space fixed-point map `F : E → E` satisfies the
Radii-Polynomial contraction hypotheses `(Y₀, Z₁, Z₂, r)` around `x₀` whose solution
`x* ∈ Metric.closedBall x₀ r` decodes to `(a* ∈ Metric.closedBall a_bar r, U*, μ*)` solving
`IsDiskWeightedSchiffer (WeightedL1.evalSeries a*) U* μ*` with `a*.coeff 0 = 0`, certified
`a_bar` curvature margin `0 < perturbedCurvatureFloor ν r c₀ κ_bar M₂`, and certified non-ball
radial discrepancy `> 2 * r`, then **ALL THREE PART I OPEN TARGETS HOLD SIMULTANEOUSLY**:
`Target_StrictlyConvex2DCounterexample ∧ Target_MainSchifferOverdetermined2D ∧
 Target_MainPompeiuCounterexample2D`.
-/
theorem targets_1_2_3_of_weightedL1_radii_polynomial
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
    (hRadii : Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r)
    {ν : ℝ} (hν : 1 < ν)
    (a_bar : WeightedL1 ν) (c₀ κ_bar M₂ : ℝ)
    (hc₀_nn : 0 ≤ c₀)
    (hc_lt : c₀ + r / (ν - 1) < 1 / 4)
    (hderiv_bar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (WeightedL1.evalSeries a_bar) z - 1‖ ≤ c₀)
    (hM₂_nn : 0 ≤ M₂)
    (hderiv2_bar : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖deriv (deriv (WeightedL1.evalSeries a_bar)) z‖ ≤ M₂)
    (hκ_bar_pos : 0 < κ_bar)
    (hcurv_bar : ∀ θ : ℝ,
      let eθ : ℂ := Complex.exp (Complex.I * θ)
      κ_bar ≤ conformalCurvature (deriv (WeightedL1.evalSeries a_bar) eθ)
        (deriv (deriv (WeightedL1.evalSeries a_bar)) eθ) eθ)
    (hκ_min_pos : 0 < perturbedCurvatureFloor ν r c₀ κ_bar M₂)
    (hnonball : ∀ c : ℂ, ∃ z₁ ∈ Metric.sphere (0 : ℂ) 1, ∃ z₂ ∈ Metric.sphere (0 : ℂ) 1,
      2 * r < ‖WeightedL1.evalSeries a_bar z₁ - c‖ - ‖WeightedL1.evalSeries a_bar z₂ - c‖)
    (hdecode : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∃ (a : WeightedL1 ν) (U : Euc 2 → ℝ) (μ : ℝ),
        a ∈ Metric.closedBall a_bar r ∧
        a.coeff 0 = 0 ∧
        IsDiskWeightedSchiffer (WeightedL1.evalSeries a) U μ) :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample ∧
    ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
    ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  rcases banach_radii_polynomial_unique_zero F DF x₀ A r Y₀ Z₁ Z₂ hA_inj hr hZ₂
    hDF hY₀ hZ hContr hRadii with ⟨x_star, ⟨hx_mem, hx_zero⟩, _⟩
  rcases hdecode x_star hx_mem hx_zero with
    ⟨a_star, U_star, μ_star, ha_mem, ha_zero, hμ, hU_c2, hU_pde, hU_bd, hU_grad⟩
  have hgeom := weightedL1_ball_preserves_strict_convexity_and_c2domain hν hr ha_mem ha_zero
    hc₀_nn hc_lt hderiv_bar hM₂_nn hderiv2_bar hκ_bar_pos hcurv_bar hκ_min_pos hnonball
  rcases hgeom with ⟨hΦ_an, hΦ_deriv, hΩ_c2, hΩ_fr, hΦ_sc, hΩ_notball⟩
  have hΦ0 : WeightedL1.evalSeries a_star 0 = 0 := by rw [evalSeries_zero, ha_zero]
  have hc_nn : 0 ≤ c₀ + r / (ν - 1) := by
    have hδ : 0 < ν - 1 := sub_pos.mpr hν
    positivity
  have hsch := (conformal_schiffer_of_disk_solution hc_nn hc_lt hΦ0 hΦ_an hΦ_deriv
    hμ hU_c2 hU_pde hU_bd hU_grad).1
  have hT3 : ChallengeSpecs.Target_StrictlyConvex2DCounterexample :=
    ⟨(fun z : ℂ => complexToEuc2 (WeightedL1.evalSeries a_star z)) '' Metric.ball (0 : ℂ) 1,
     conformalPushforward (WeightedL1.evalSeries a_star) U_star,
     μ_star,
     WeightedL1.evalSeries a_star,
     perturbedCurvatureFloor ν r c₀ κ_bar M₂,
     hΩ_c2, hΩ_notball, hsch, rfl, hΩ_fr, hΦ_sc⟩
  rcases target3_implies_target2_and_target1 hT3 with ⟨hT2, hT1⟩
  exact ⟨hT3, hT2, hT1⟩

/--
**Antipodal 4-Point Master Reduction Theorem (`target3_target2_target1_of_disk_radii_polynomial`)**:
Specialization of the unified S4 pipeline for 2-fold / `D_{2k}`-symmetric frozen conformal maps
(such as CAP-5 `D₁₈₂` and CAP-3 `D₁₀`), replacing the universal center check with just two
antipodal pairs `(z₁, -z₁)` and `(z₂, -z₂)` on `Metric.sphere 0 1` satisfying
`2 * r ≤ ‖Φ_bar z₁‖` and `8 * r < ‖Φ_bar z₁‖ ^ 2 - ‖Φ_bar z₂‖ ^ 2`.
-/
theorem target3_target2_target1_of_disk_radii_polynomial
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
    (hRadii : Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r)
    {ν : ℝ} (hν : 1 < ν)
    (a_bar : WeightedL1 ν) (c₀ κ_bar M₂ : ℝ)
    (hc₀_nn : 0 ≤ c₀)
    (hc_lt : c₀ + r / (ν - 1) < 1 / 4)
    (hderiv_bar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (WeightedL1.evalSeries a_bar) z - 1‖ ≤ c₀)
    (hM₂_nn : 0 ≤ M₂)
    (hderiv2_bar : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖deriv (deriv (WeightedL1.evalSeries a_bar)) z‖ ≤ M₂)
    (hκ_bar_pos : 0 < κ_bar)
    (hcurv_bar : ∀ θ : ℝ,
      let eθ : ℂ := Complex.exp (Complex.I * θ)
      κ_bar ≤ conformalCurvature (deriv (WeightedL1.evalSeries a_bar) eθ)
        (deriv (deriv (WeightedL1.evalSeries a_bar)) eθ) eθ)
    (hκ_min_pos : 0 < perturbedCurvatureFloor ν r c₀ κ_bar M₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.sphere (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.sphere (0 : ℂ) 1)
    (hodd₁ : WeightedL1.evalSeries a_bar (-z₁) = -WeightedL1.evalSeries a_bar z₁)
    (hodd₂ : WeightedL1.evalSeries a_bar (-z₂) = -WeightedL1.evalSeries a_bar z₂)
    (h2r_le : 2 * r ≤ ‖WeightedL1.evalSeries a_bar z₁‖)
    (hgap : 8 * r < ‖WeightedL1.evalSeries a_bar z₁‖ ^ 2 - ‖WeightedL1.evalSeries a_bar z₂‖ ^ 2)
    (hdecode : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∃ (a : WeightedL1 ν) (U : Euc 2 → ℝ) (μ : ℝ),
        a ∈ Metric.closedBall a_bar r ∧
        a.coeff 0 = 0 ∧
        IsDiskWeightedSchiffer (WeightedL1.evalSeries a) U μ) :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample ∧
    ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
    ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  rcases banach_radii_polynomial_unique_zero F DF x₀ A r Y₀ Z₁ Z₂ hA_inj hr hZ₂
    hDF hY₀ hZ hContr hRadii with ⟨x_star, ⟨hx_mem, hx_zero⟩, _⟩
  rcases hdecode x_star hx_mem hx_zero with
    ⟨a_star, U_star, μ_star, ha_mem, ha_zero, hμ, hU_c2, hU_pde, hU_bd, hU_grad⟩
  rcases weightedL1_conformal_strictly_convex_ball hν hr hc_lt hderiv_bar
    hM₂_nn hderiv2_bar hκ_bar_pos hcurv_bar hκ_min_pos a_star ha_mem with
    ⟨hΦ_an, hΦ_deriv, hΦ_sc⟩
  have hΦ0 : WeightedL1.evalSeries a_star 0 = 0 := by rw [evalSeries_zero, ha_zero]
  have hc_nn : 0 ≤ c₀ + r / (ν - 1) := by
    have hδ : 0 < ν - 1 := sub_pos.mpr hν
    positivity
  have hgeom := isC2Domain_of_conformal_near_id hc_nn hc_lt hΦ0 hΦ_an hΦ_deriv
  set Φ_star : ℂ → ℂ := WeightedL1.evalSeries a_star
  set Ω_star : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ_star z)) '' Metric.ball (0 : ℂ) 1
  -- Show Ω_star ⊆ Metric.ball (0 : Euc 2) 2 via MVT on Φ_star - id.
  have hΩ_bdd2 : Ω_star ⊆ Metric.ball (0 : Euc 2) 2 := by
    rintro _ ⟨z, hz_ball, rfl⟩
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz_ball
    have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
    let Rfun : ℂ → ℂ := fun w => Φ_star w - w
    have hRdiff : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        HasFDerivWithinAt Rfun ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv Φ_star w - 1))
          (Metric.closedBall (0 : ℂ) 1) w := by
      intro w hw
      exact (((hΦ_an w hw).differentiableAt.hasDerivAt).sub (hasDerivAt_id w)).hasFDerivAt.hasFDerivWithinAt
    have hRbound : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        ‖(1 : ℂ →L[ℂ] ℂ).smulRight (deriv Φ_star w - 1)‖ ≤ c₀ + r / (ν - 1) := by
      intro w hw
      rw [ContinuousLinearMap.norm_smulRight_apply]
      simpa [norm_one] using hΦ_deriv w hw
    have hmvt := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hRdiff hRbound (by simp : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1) hz_cl
    simp only [Rfun, hΦ0, sub_zero] at hmvt
    rw [Metric.mem_ball, dist_zero_right, norm_complexToEuc2]
    have htri : ‖Φ_star z‖ ≤ ‖Φ_star z - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (Φ_star z - z) z
    nlinarith [norm_nonneg z]
  have hdist : ‖a_star - a_bar‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha_mem
  have hclose : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖Φ_star z - WeightedL1.evalSeries a_bar z‖ ≤ r := fun z hz =>
    le_trans (evalSeries_sub_norm_le hν.le a_star a_bar (Metric.sphere_subset_closedBall hz)) hdist
  have hΩ_notball : ¬ CongruentToBall Ω_star :=
    not_congruentToBall_of_antipodal_radii_gap (M := 2) hr hΩ_bdd2 hgeom.2 hclose hz₁ hz₂
      hodd₁ hodd₂ h2r_le (by linarith)
  have hsch := (conformal_schiffer_of_disk_solution hc_nn hc_lt hΦ0 hΦ_an hΦ_deriv
    hμ hU_c2 hU_pde hU_bd hU_grad).1
  have hT3 : ChallengeSpecs.Target_StrictlyConvex2DCounterexample :=
    ⟨Ω_star, conformalPushforward Φ_star U_star, μ_star, Φ_star,
     perturbedCurvatureFloor ν r c₀ κ_bar M₂, hgeom.1, hΩ_notball, hsch, rfl, hgeom.2, hΦ_sc⟩
  rcases target3_implies_target2_and_target1 hT3 with ⟨hT2, hT1⟩
  exact ⟨hT3, hT2, hT1⟩

end MasterTarget123Reduction

/-! ## 5. Concrete In-Kernel Verified `RatInterval → WeightedL1 → k0CLM → Banach` Demo -/

section ConcreteVerifiedOperatorDemo

/-- Left Cauchy multiplication `h ↦ WeightedL1.cauchyMul a h` as a bounded `ℝ`-linear operator
    on `WeightedL1 ν` with operator norm `≤ ‖a‖`. -/
noncomputable def cauchyMulLeftCLM {ν : ℝ} (a : WeightedL1 ν) :
    WeightedL1 ν →L[ℝ] WeightedL1 ν :=
  LinearMap.mkContinuous
    { toFun := fun h => WeightedL1.cauchyMul a h
      map_add' := fun h₁ h₂ => by
        apply Subtype.ext
        funext n
        change ∑ k ∈ Finset.range (n + 1), a.toLp k * (h₁.toLp (n - k) + h₂.toLp (n - k)) =
          (∑ k ∈ Finset.range (n + 1), a.toLp k * h₁.toLp (n - k)) +
          (∑ k ∈ Finset.range (n + 1), a.toLp k * h₂.toLp (n - k))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => mul_add _ _ _
      map_smul' := fun r h => by
        apply Subtype.ext
        funext n
        change ∑ k ∈ Finset.range (n + 1), a.toLp k * ((r : ℂ) * h.toLp (n - k)) =
          (r : ℂ) * ∑ k ∈ Finset.range (n + 1), a.toLp k * h.toLp (n - k)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
    ‖a‖
    (fun h => WeightedL1.norm_cauchyMul_le a h)

@[simp]
theorem cauchyMulLeftCLM_apply {ν : ℝ} (a h : WeightedL1 ν) :
    cauchyMulLeftCLM a h = WeightedL1.cauchyMul a h := rfl

theorem opNorm_cauchyMulLeftCLM_le {ν : ℝ} (a : WeightedL1 ν) :
    ‖cauchyMulLeftCLM a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

/--
Exact Fréchet derivative of the quadratic Banach-algebra squaring map
`a ↦ WeightedL1.cauchyMul a a` on `WeightedL1 ν`:
`D(a ↦ a * a)(a) = 2 • cauchyMulLeftCLM a`.
-/
theorem hasFDerivAt_cauchyMul_sq {ν : ℝ} (a : WeightedL1 ν) :
    HasFDerivAt (fun x : WeightedL1 ν => WeightedL1.cauchyMul x x)
      ((2 : ℝ) • cauchyMulLeftCLM a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : WeightedL1 ν,
      WeightedL1.cauchyMul (a + h) (a + h) - WeightedL1.cauchyMul a a -
        ((2 : ℝ) • cauchyMulLeftCLM a) h = WeightedL1.cauchyMul h h := by
    intro h
    have hexpand :
        WeightedL1.cauchyMul (a + h) (a + h) =
          WeightedL1.cauchyMul a a + (2 : ℝ) • WeightedL1.cauchyMul a h +
            WeightedL1.cauchyMul h h := by
      have hL : WeightedL1.cauchyMul (a + h) (a + h) =
          WeightedL1.cauchyMul (a + h) a + WeightedL1.cauchyMul (a + h) h :=
        (cauchyMulLeftCLM (a + h)).map_add a h
      have h1 : WeightedL1.cauchyMul (a + h) a =
          WeightedL1.cauchyMul a a + WeightedL1.cauchyMul a h := by
        rw [WeightedL1.cauchyMul_comm (a + h) a]
        exact (cauchyMulLeftCLM a).map_add a h
      have h2 : WeightedL1.cauchyMul (a + h) h =
          WeightedL1.cauchyMul a h + WeightedL1.cauchyMul h h := by
        rw [WeightedL1.cauchyMul_comm (a + h) h]
        have hadd := (cauchyMulLeftCLM h).map_add a h
        simp only [cauchyMulLeftCLM_apply] at hadd
        rw [hadd, WeightedL1.cauchyMul_comm h a]
      rw [hL, h1, h2, two_smul]
      abel
    rw [hexpand]
    simp only [ContinuousLinearMap.smul_apply, cauchyMulLeftCLM_apply]
    abel
  have hfn :
      (fun h : WeightedL1 ν =>
        WeightedL1.cauchyMul (a + h) (a + h) - WeightedL1.cauchyMul a a -
          ((2 : ℝ) • cauchyMulLeftCLM a) h) =
      fun h : WeightedL1 ν => WeightedL1.cauchyMul h h := funext hrem
  rw [hfn, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : WeightedL1 ν) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  calc
    ‖WeightedL1.cauchyMul h h‖ ≤ ‖h‖ * ‖h‖ := WeightedL1.norm_cauchyMul_le h h
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Concrete rational weight `ν = 11 / 10` for the in-kernel verified operator demo. -/
def model_nu_rat : ℚ := 11 / 10

/-- Concrete rational coupling `ε = 1 / 100`. -/
def model_eps_rat : ℚ := 1 / 100

/-- Concrete rational Radii-Polynomial certification radius `r = 1 / 500`. -/
def model_r_rat : ℚ := 1 / 500

/-- Exact rational interval enclosure `[31/40, 31/40]` of `‖modelA0‖` in `WeightedL1 (11 / 10)`. -/
def model_norm_a0_iv : RatInterval := RatInterval.point (31 / 40)

/-- Exact rational interval enclosure `[0, 7/40]` of `‖k0CLM (ν = 11/10) (m = 2)‖`. -/
def model_opNorm_k0_iv : RatInterval := ⟨0, 7 / 40, by norm_num⟩

/-- Verified `RatInterval` enclosure of the residual bound `Y₀ = ε * ‖K₀‖ * ‖a₀‖²`. -/
def model_Y0_iv : RatInterval :=
  RatInterval.mul (RatInterval.point model_eps_rat)
    (RatInterval.mul model_opNorm_k0_iv (RatInterval.mul model_norm_a0_iv model_norm_a0_iv))

/-- Verified `RatInterval` enclosure of the linear defect `Z₁ = 2 ε * ‖K₀‖ * ‖a₀‖`. -/
def model_Z1_iv : RatInterval :=
  RatInterval.mul (RatInterval.point (2 * model_eps_rat))
    (RatInterval.mul model_opNorm_k0_iv model_norm_a0_iv)

/-- Verified `RatInterval` enclosure of the quadratic Lipschitz constant `Z₂ = 2 ε * ‖K₀‖`. -/
def model_Z2_iv : RatInterval :=
  RatInterval.mul (RatInterval.point (2 * model_eps_rat)) model_opNorm_k0_iv

/-- Concrete nontrivial polynomial forcing `a₀(z) = 1/2 + (1/4) z` in `WeightedL1 (11 / 10)`. -/
noncomputable def modelA0 : WeightedL1 (11 / 10) :=
  polyToWeightedL1 (by norm_num : (0 : ℝ) < 11 / 10) 2
    (fun j => if j = 0 then (1 / 2 : ℝ) else if j = 1 then (1 / 4 : ℝ) else 0)

/-- Real-linear restriction of the genuine zero-Dirichlet inverse Laplacian `k0CLM` (mode `m = 2`)
    on `WeightedL1 (11 / 10)`. -/
noncomputable def modelK0 : WeightedL1 (11 / 10) →L[ℝ] WeightedL1 (11 / 10) :=
  (k0CLM (by norm_num : (1 : ℝ) ≤ 11 / 10) 2).restrictScalars ℝ

/-- Concrete nonlinear fixed-point operator `F(a) = a - a₀ - (1/100) • K₀(a * a)` on
    `WeightedL1 (11 / 10)`. -/
noncomputable def modelOp (a : WeightedL1 (11 / 10)) : WeightedL1 (11 / 10) :=
  a - modelA0 - (1 / 100 : ℝ) • modelK0 (WeightedL1.cauchyMul a a)

/-- Exact Fréchet derivative `DF(a) = id - (1/50) • K₀ ∘ cauchyMulLeftCLM a` of `modelOp`. -/
noncomputable def modelDF (a : WeightedL1 (11 / 10)) :
    WeightedL1 (11 / 10) →L[ℝ] WeightedL1 (11 / 10) :=
  ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10)) -
    (1 / 50 : ℝ) • modelK0.comp (cauchyMulLeftCLM a)

private lemma norm_modelA0_eq : ‖modelA0‖ = 31 / 40 := by
  unfold modelA0
  rw [norm_polyToWeightedL1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [↓reduceIte, one_ne_zero, pow_zero, pow_one, mul_one]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num

private lemma opNorm_modelK0_le : ‖modelK0‖ ≤ 7 / 40 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => ?_
  have h := norm_k0Seq_le (by norm_num : (1 : ℝ) ≤ 11 / 10) 2 a
  have hconst : ((11 / 10 : ℝ) + 1) / (4 * ((2 + 1 : ℕ) : ℝ)) = 7 / 40 := by norm_num
  rw [hconst] at h
  exact h

private lemma hasFDerivAt_modelOp (a : WeightedL1 (11 / 10)) :
    HasFDerivAt modelOp (modelDF a) a := by
  have hlin : HasFDerivAt (fun x : WeightedL1 (11 / 10) => x - modelA0)
      (ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10))) a := by
    simpa using (hasFDerivAt_id a).sub (hasFDerivAt_const modelA0 a)
  have hquad : HasFDerivAt
      (fun x : WeightedL1 (11 / 10) => (1 / 100 : ℝ) • modelK0 (WeightedL1.cauchyMul x x))
      ((1 / 50 : ℝ) • modelK0.comp (cauchyMulLeftCLM a)) a := by
    have h1 := (modelK0.hasFDerivAt.comp a (hasFDerivAt_cauchyMul_sq a)).const_smul (1 / 100 : ℝ)
    convert h1 using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      cauchyMulLeftCLM_apply, map_smul, smul_smul]
    norm_num
  exact hlin.sub hquad

/--
**In-Kernel Verified End-to-End `RatInterval → WeightedL1 → k0CLM → Banach → AnalyticOnNhd`
Demonstration (`verified_model_weightedL1_k0_contraction`)**:
Unconditionally certifies (ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`) that the
nonlinear operator `modelOp a = a - modelA0 - (1/100) • K₀(a * a)` on `WeightedL1 (11 / 10)`
admits a **unique** true solution `a* ∈ Metric.closedBall modelA0 (1 / 500)` which is:
1. nontrivial (`a* ≠ 0` and `a* ≠ modelA0`),
2. complex-analytic across the entire closed unit disk
   `AnalyticOnNhd ℂ (WeightedL1.evalSeries a*) (Metric.closedBall (0 : ℂ) 1)`, and
3. uniformly enclosed in value, first derivative, and second derivative on `Metric.closedBall 0 1`
   around `WeightedL1.evalSeries modelA0`.
-/
theorem verified_model_weightedL1_k0_contraction :
    (∃! a_star : WeightedL1 (11 / 10),
      a_star ∈ Metric.closedBall modelA0 (model_r_rat : ℝ) ∧ modelOp a_star = 0) ∧
    (∀ a_star : WeightedL1 (11 / 10),
      a_star ∈ Metric.closedBall modelA0 (model_r_rat : ℝ) →
      modelOp a_star = 0 →
      a_star ≠ 0 ∧
      a_star ≠ modelA0 ∧
      AnalyticOnNhd ℂ (WeightedL1.evalSeries a_star) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖WeightedL1.evalSeries a_star z - WeightedL1.evalSeries modelA0 z‖ ≤ 1 / 500 ∧
        ‖deriv (WeightedL1.evalSeries a_star) z - deriv (WeightedL1.evalSeries modelA0) z‖ ≤ 1 / 50 ∧
        ‖deriv (deriv (WeightedL1.evalSeries a_star)) z -
          deriv (deriv (WeightedL1.evalSeries modelA0)) z‖ ≤ 2 / 5)) := by
  -- Step 1: Certify interval memberships for ‖modelA0‖, ‖modelK0‖, Y₀, Z₁, Z₂.
  have ha0_mem : RatInterval.mem ‖modelA0‖ model_norm_a0_iv := by
    rw [norm_modelA0_eq]
    simp [model_norm_a0_iv, RatInterval.mem, RatInterval.point]
  have hk0_mem : RatInterval.mem ‖modelK0‖ model_opNorm_k0_iv := by
    refine ⟨by simp [model_opNorm_k0_iv], ?_⟩
    simpa [model_opNorm_k0_iv] using opNorm_modelK0_le
  have hY0_iv_mem :
      RatInterval.mem ((model_eps_rat : ℝ) * (‖modelK0‖ * (‖modelA0‖ * ‖modelA0‖))) model_Y0_iv :=
    RatInterval.mem_mul (RatInterval.mem_point model_eps_rat)
      (RatInterval.mem_mul hk0_mem (RatInterval.mem_mul ha0_mem ha0_mem))
  have hZ1_iv_mem :
      RatInterval.mem (((2 * model_eps_rat : ℚ) : ℝ) * (‖modelK0‖ * ‖modelA0‖)) model_Z1_iv :=
    RatInterval.mem_mul (RatInterval.mem_point (2 * model_eps_rat))
      (RatInterval.mem_mul hk0_mem ha0_mem)
  have hZ2_iv_mem :
      RatInterval.mem (((2 * model_eps_rat : ℚ) : ℝ) * ‖modelK0‖) model_Z2_iv :=
    RatInterval.mem_mul (RatInterval.mem_point (2 * model_eps_rat)) hk0_mem
  -- Step 2: Discharge the exact Radii-Polynomial inequalities in ℚ via norm_num and cast to ℝ.
  have hContr_q : model_Z1_iv.hi + model_Z2_iv.hi * model_r_rat < 1 := by
    dsimp only [model_Z1_iv, model_Z2_iv, model_opNorm_k0_iv, model_norm_a0_iv,
      model_eps_rat, model_r_rat, RatInterval.mul, RatInterval.point]
    norm_num
  have hRadii_q :
      model_Y0_iv.hi + model_Z1_iv.hi * model_r_rat + model_Z2_iv.hi * model_r_rat ^ 2 ≤
        model_r_rat := by
    dsimp only [model_Y0_iv, model_Z1_iv, model_Z2_iv, model_opNorm_k0_iv, model_norm_a0_iv,
      model_eps_rat, model_r_rat, RatInterval.mul, RatInterval.point]
    norm_num
  have hZ2_nn_q : (0 : ℚ) ≤ model_Z2_iv.hi := by
    dsimp only [model_Z2_iv, model_opNorm_k0_iv, model_eps_rat, RatInterval.mul, RatInterval.point]
    norm_num
  have hr_nn : (0 : ℝ) ≤ (model_r_rat : ℝ) := by dsimp only [model_r_rat]; norm_num
  have hZ2_nn : (0 : ℝ) ≤ (model_Z2_iv.hi : ℝ) := by exact_mod_cast hZ2_nn_q
  have hContr_r : (model_Z1_iv.hi : ℝ) + (model_Z2_iv.hi : ℝ) * (model_r_rat : ℝ) < 1 := by
    exact_mod_cast hContr_q
  have hRadii_r :
      (model_Y0_iv.hi : ℝ) + (model_Z1_iv.hi : ℝ) * (model_r_rat : ℝ) +
        (model_Z2_iv.hi : ℝ) * (model_r_rat : ℝ) ^ 2 ≤ (model_r_rat : ℝ) := by
    exact_mod_cast hRadii_q
  -- Step 3: Verify residual bound ‖modelOp modelA0‖ ≤ Y₀ and derivative defect bound ≤ Z₁ + Z₂‖a - a₀‖.
  have hY0 : ‖ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10)) (modelOp modelA0)‖ ≤
      (model_Y0_iv.hi : ℝ) := by
    simp only [ContinuousLinearMap.id_apply, modelOp, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
    have h1 : (1 / 100 : ℝ) * ‖modelK0 (WeightedL1.cauchyMul modelA0 modelA0)‖ ≤
        (1 / 100 : ℝ) * (‖modelK0‖ * (‖modelA0‖ * ‖modelA0‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        ‖modelK0 (WeightedL1.cauchyMul modelA0 modelA0)‖
            ≤ ‖modelK0‖ * ‖WeightedL1.cauchyMul modelA0 modelA0‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖modelK0‖ * (‖modelA0‖ * ‖modelA0‖) :=
              mul_le_mul_of_nonneg_left (WeightedL1.norm_cauchyMul_le modelA0 modelA0)
                (norm_nonneg _)
    have h2 : (1 / 100 : ℝ) * (‖modelK0‖ * (‖modelA0‖ * ‖modelA0‖)) ≤ (model_Y0_iv.hi : ℝ) := by
      simpa [model_eps_rat] using hY0_iv_mem.2
    exact le_trans h1 h2
  have hZ : ∀ a ∈ Metric.closedBall modelA0 (model_r_rat : ℝ),
      ‖ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10)) -
          (ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10))).comp (modelDF a)‖ ≤
        (model_Z1_iv.hi : ℝ) + (model_Z2_iv.hi : ℝ) * ‖a - modelA0‖ := by
    intro a _
    have hsub_eq :
        ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10)) -
          (ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10))).comp (modelDF a) =
        (1 / 50 : ℝ) • modelK0.comp (cauchyMulLeftCLM a) := by
      ext v
      simp [modelDF]
    have hnorm_smul :
        ‖(1 / 50 : ℝ) • modelK0.comp (cauchyMulLeftCLM a)‖ ≤
          (1 / 50 : ℝ) * ‖modelK0.comp (cauchyMulLeftCLM a)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 50), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (by norm_num)
    rw [hsub_eq]
    refine le_trans hnorm_smul ?_
    have h1 :
        (1 / 50 : ℝ) * ‖modelK0.comp (cauchyMulLeftCLM a)‖ ≤
          (1 / 50 : ℝ) * ‖modelK0‖ * (‖modelA0‖ + ‖a - modelA0‖) := by
      have ha_tri : ‖a‖ ≤ ‖modelA0‖ + ‖a - modelA0‖ := by
        simpa [add_sub_cancel] using norm_add_le modelA0 (a - modelA0)
      calc
        (1 / 50 : ℝ) * ‖modelK0.comp (cauchyMulLeftCLM a)‖
            ≤ (1 / 50 : ℝ) * (‖modelK0‖ * ‖cauchyMulLeftCLM a‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by norm_num)
        _ ≤ (1 / 50 : ℝ) * (‖modelK0‖ * ‖a‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (opNorm_cauchyMulLeftCLM_le a) (norm_nonneg _))
                (by norm_num)
        _ ≤ (1 / 50 : ℝ) * (‖modelK0‖ * (‖modelA0‖ + ‖a - modelA0‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ha_tri (norm_nonneg _)) (by norm_num)
        _ = (1 / 50 : ℝ) * ‖modelK0‖ * (‖modelA0‖ + ‖a - modelA0‖) := by ring
    have hZ1_le : (1 / 50 : ℝ) * (‖modelK0‖ * ‖modelA0‖) ≤ (model_Z1_iv.hi : ℝ) := by
      have h := hZ1_iv_mem.2
      have hq : (((2 * model_eps_rat : ℚ) : ℝ)) = 1 / 50 := by
        dsimp only [model_eps_rat]; norm_num
      rwa [hq] at h
    have hZ2_le : (1 / 50 : ℝ) * ‖modelK0‖ ≤ (model_Z2_iv.hi : ℝ) := by
      have h := hZ2_iv_mem.2
      have hq : (((2 * model_eps_rat : ℚ) : ℝ)) = 1 / 50 := by
        dsimp only [model_eps_rat]; norm_num
      rwa [hq] at h
    calc
      (1 / 50 : ℝ) * ‖modelK0.comp (cauchyMulLeftCLM a)‖
          ≤ (1 / 50 : ℝ) * ‖modelK0‖ * (‖modelA0‖ + ‖a - modelA0‖) := h1
      _ = (1 / 50 : ℝ) * (‖modelK0‖ * ‖modelA0‖) + ((1 / 50 : ℝ) * ‖modelK0‖) * ‖a - modelA0‖ := by
            ring
      _ ≤ (model_Z1_iv.hi : ℝ) + (model_Z2_iv.hi : ℝ) * ‖a - modelA0‖ :=
            add_le_add hZ1_le (mul_le_mul_of_nonneg_right hZ2_le (norm_nonneg _))
  -- Step 4: Invoke banach_radii_polynomial_unique_zero and derive analyticity & enclosures.
  have huniq := banach_radii_polynomial_unique_zero modelOp modelDF modelA0
    (ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10)))
    (model_r_rat : ℝ) (model_Y0_iv.hi : ℝ) (model_Z1_iv.hi : ℝ) (model_Z2_iv.hi : ℝ)
    Function.injective_id hr_nn hZ2_nn (fun a _ => hasFDerivAt_modelOp a) hY0 hZ
    hContr_r hRadii_r
  refine ⟨huniq, ?_⟩
  intro a_star ha_mem ha_zero
  have hdist : ‖a_star - modelA0‖ ≤ 1 / 500 := by
    have h1 : ‖a_star - modelA0‖ ≤ (model_r_rat : ℝ) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using ha_mem
    have hr_eq : (model_r_rat : ℝ) = 1 / 500 := by dsimp only [model_r_rat]; norm_num
    rwa [hr_eq] at h1
  have hne0 : a_star ≠ 0 := by
    intro h0
    subst h0
    rw [zero_sub, norm_neg, norm_modelA0_eq] at hdist
    norm_num at hdist
  have hne_a0 : a_star ≠ modelA0 := by
    intro heq
    subst heq
    have h0 : modelOp modelA0 = 0 := ha_zero
    have hk0_zero : modelK0 (WeightedL1.cauchyMul modelA0 modelA0) = 0 := by
      have hsmul : (1 / 100 : ℝ) • modelK0 (WeightedL1.cauchyMul modelA0 modelA0) = 0 := by
        have h1 : -((1 / 100 : ℝ) • modelK0 (WeightedL1.cauchyMul modelA0 modelA0)) = 0 := by
          simpa [modelOp] using h0
        exact neg_eq_zero.mp h1
      exact (smul_eq_zero.mp hsmul).resolve_left (by norm_num)
    have hcoeff1 : (modelK0 (WeightedL1.cauchyMul modelA0 modelA0)).coeff 1 = 0 := by
      rw [hk0_zero, WeightedL1.coeff_zero]
    have hcoeff1_val : (modelK0 (WeightedL1.cauchyMul modelA0 modelA0)).coeff 1 = (1 / 48 : ℂ) := by
      change (k0Seq (by norm_num : (1 : ℝ) ≤ 11 / 10) 2
        (WeightedL1.cauchyMul modelA0 modelA0)).coeff 1 = (1 / 48 : ℂ)
      rw [coeff_k0Seq_succ,
        WeightedL1.coeff_cauchyMul (by norm_num : (0 : ℝ) < 11 / 10) modelA0 modelA0 0,
        Finset.sum_range_one]
      have hc0 : modelA0.coeff 0 = (1 / 2 : ℂ) := by
        simp [modelA0]
      rw [Nat.sub_self, hc0]
      norm_num
    rw [hcoeff1_val] at hcoeff1
    norm_num at hcoeff1
  have hν_gt : (1 : ℝ) < 11 / 10 := by norm_num
  have hanal : AnalyticOnNhd ℂ (WeightedL1.evalSeries a_star) (Metric.closedBall (0 : ℂ) 1) :=
    WeightedL1.evalSeries_analyticOnNhd_closedBall hν_gt a_star
  refine ⟨hne0, hne_a0, hanal, ?_⟩
  intro z hz
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (evalSeries_sub_norm_le hν_gt.le a_star modelA0 hz) hdist
  · have h1 := deriv_evalSeries_sub_norm_le hν_gt a_star modelA0 hz
    have h2 : ‖a_star - modelA0‖ / ((11 / 10 : ℝ) - 1) ≤ (1 / 500) / ((11 / 10 : ℝ) - 1) :=
      div_le_div_of_nonneg_right hdist (by norm_num)
    have h3 : (1 / 500 : ℝ) / ((11 / 10 : ℝ) - 1) = 1 / 50 := by norm_num
    linarith
  · have h1 := deriv2_evalSeries_sub_norm_le hν_gt a_star modelA0 hz
    have h2 : (2 / ((11 / 10 : ℝ) - 1) ^ 2) * ‖a_star - modelA0‖ ≤
        (2 / ((11 / 10 : ℝ) - 1) ^ 2) * (1 / 500) :=
      mul_le_mul_of_nonneg_left hdist (by norm_num)
    have h3 : (2 / ((11 / 10 : ℝ) - 1) ^ 2) * (1 / 500 : ℝ) = 2 / 5 := by norm_num
    linarith

end ConcreteVerifiedOperatorDemo

end PompeiuMathlib
