import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S4WeightedBanachAndDiskWitness
import PompeiuMathlib.S4ConvexGreenAndHighDimWitness
import PompeiuMathlib.S4GeneralGreenAndTarget2To1
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# S4 Module: Unconditional All-Dimensional (`∀ d ≥ 2`) Unit-Ball Schiffer & Non-Pompeiu Witness

This module establishes the complete, unconditional, all-dimensional (`∀ d ≥ 2`) Euclidean unit-ball
Schiffer overdetermined eigenfunction and non-Pompeiu theorem in Mathlib 4 via a single unified,
singularity-free analytic construction (with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom `axiom`s, and ZERO compiler warnings).

## Mathematical Overview

1. **Singularity-Free All-Dimensional Hyperspherical Bessel Series (`hypersphericalBesselSq d t`)**:
   - Defines the rising half-integer Pochhammer symbol
     `halfDimPoch d k = ∏ j ∈ Finset.range k, (d / 2 + j)` (strictly positive for every `d ≥ 1`)
     and the entire real-analytic normalized radial Bessel profile
     `hypersphericalBesselSq d t = ∑' k, (-1)^k * t^k / (4^k * k! * halfDimPoch d k)`,
     representing `Γ(d/2) * (√t / 2)^{1 - d/2} J_{d/2 - 1}(√t)` without any `r = 0` singularity.
   - Generalizes both our 2D disk witness (`hypersphericalBesselSq 2 t = j0Sq t`) and our 3D ball
     witness (`hypersphericalBesselSq 3 t = sincSq t`) into one unified family for all `d ≥ 1`.
   - Proves global real-analyticity and smoothness (`hasFPowerSeriesOnBall_hypersphericalBesselSq`,
     `contDiff_hypersphericalBesselSq`), origin normalization (`hypersphericalBesselSq_zero`),
     the exact dimension-raising derivative shift
     `HasDerivAt (hypersphericalBesselSq d) (-(1 / (2 * d)) * hypersphericalBesselSq (d + 2) t) t`,
     the singularity-free radial Helmholtz ODE
     `4 * t * F''(t) + 2 * d * F'(t) + F(t) = 0` on all of `ℝ`, and the exact `d`-dimensional
     Euclidean Helmholtz equation
     `laplacian (fun y => hypersphericalBesselSq d (μ * ‖y‖^2)) x + μ * hypersphericalBesselSq d (μ * ‖x‖^2) = 0`.

2. **All-Dimensional Positive Zeros via Sturm Comparison (`exists_pos_zero_hypersphericalBesselSq_add_two`)**:
   - Defines the Liouville-transformed radial oscillation function
     `besselRadialOsc d r = r ^ ((d + 1) / 2) * hypersphericalBesselSq (d + 2) (r ^ 2)` on `(0, ∞)`
     and derives its exact Sturm–Liouville equation
     `v''(r) + (1 - (d + 1)(d - 1) / (4 r^2)) * v(r) = 0`.
   - Comparing against `u(r) = sin((r - R₀) / 2)` on `[R₀, R₀ + 2π]` with `R₀ = d + 1` (where
     `1 - (d + 1)(d - 1) / (4 r^2) ≥ 3/4 > 1/4`) via `S2BesselAndSturm.sturm_comparison_zero`
     proves unconditionally that for every `d ≥ 1`, there exists `r > 0` with
     `hypersphericalBesselSq (d + 2) (r ^ 2) = 0` (and hence `μ = r ^ 2 > 0` with
     `hypersphericalBesselSq (d + 2) μ = 0`).

3. **Non-Simultaneous Vanishing via Exact Lyapunov Energy (`hypersphericalBesselSq_ne_zero_of_deriv_zero`)**:
   - Introduces the weighted nonnegative energy
     `G(t) = t ^ (d - 1) * F(t)^2 + 4 * t ^ d * F'(t)^2` for `F = hypersphericalBesselSq d` (`d ≥ 1`).
   - Using `hypersphericalBesselSq_ode`, establishes the exact algebraic identity
     `G'(t) = (d - 1) * t ^ (d - 2) * F(t)^2 ≥ 0` on `[0, ∞)` (and `G'(t) = 0` when `d = 1`).
   - Thus `G` is nondecreasing on `[0, μ]`, so `F(μ) = 0` and `F'(μ) = 0` force `G ≡ 0` on `[0, μ]`,
     hence `F ≡ 0` on `(0, μ]` and by continuity `F(0) = 0`, contradicting `F(0) = 1`.

4. **Unconditional All-Dimensional Unit-Ball Schiffer, Non-Pompeiu & Fourier-Sphere Theorems**:
   - `unitBall_allDim_isSchifferOverdetermined_smooth` & `unitBall_allDim_isSchifferOverdetermined`
     (`∀ d ≥ 1`),
   - `unitBall_allDim_not_pompeiu` (`∀ d ≥ 1`),
   - `unitBall_allDim_schiffer_and_not_pompeiu` (`∀ d ≥ 2`): `IsC2Domain`, `IsSchifferOverdetermined`,
     and `¬ HasPompeiuProperty` simultaneously for the unit ball in every dimension `d ≥ 2`,
   - `unitBall_allDim_fourierChar_sphere_zero` (`∀ d ≥ 2`): existence of a positive radius sphere
     `‖ξ‖^2 = μ` on which `fourierChar (Metric.ball 0 1) ξ = 0`,
   - `unitBall_allDim_target5_both_sides` (`∀ d ≥ 2`): unconditional equivalence of
     `¬ HasPompeiuProperty` and `IsSchifferOverdetermined` on the unit ball in every dimension `d ≥ 2`.

## References
- G. N. Watson, *A Treatise on the Theory of Bessel Functions* (2nd ed., Cambridge Univ. Press,
  1944), Ch. II (§2.1), Ch. III (§3.2), and Ch. XV (§15.2–15.3).
- L. Brown, B. M. Schreiber, and B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  *Ann. Inst. Fourier* 23(3) (1973), 125–154.
- S. A. Williams, *A partial solution of the Pompeiu problem*,
  *Indiana Univ. Math. J.* 25 (1976), 183–190.
- L. Zalcman, *A bibliographic survey of the Pompeiu problem*, in *Approximation by Solutions of
  Partial Differential Equations* (B. Fuglede et al., eds.), NATO ASI Series C 365, Kluwer (1992),
  185–194.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: Singularity-Free All-Dimensional Hyperspherical Bessel Series -/

section HypersphericalBesselSeries

/-- Rising half-integer Pochhammer denominator `(d / 2)_k = ∏_{j < k} (d / 2 + j)`. -/
noncomputable def halfDimPoch (d k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((d : ℝ) / 2 + (j : ℝ))

/-- Power-series coefficient `(-1)^k / (4^k * k! * halfDimPoch d k)` of `hypersphericalBesselSq d`. -/
noncomputable def hypersphericalCoeff (d k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ) * halfDimPoch d k)

/-- The `k`-th term `(-1)^k * t^k / (4^k * k! * halfDimPoch d k)` of `hypersphericalBesselSq d t`. -/
noncomputable def hypersphericalTerm (d k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * t ^ k / ((4 : ℝ) ^ k * (k.factorial : ℝ) * halfDimPoch d k)

/--
Singularity-free all-dimensional normalized radial Bessel series
`hypersphericalBesselSq d t = ∑' k, (-1)^k * t^k / (4^k * k! * halfDimPoch d k)`.
For `t = r^2` (`r > 0`), this equals `Γ(d / 2) * (r / 2)^(1 - d / 2) * J_{d / 2 - 1}(r)`,
extending smoothly across `t = 0` as an entire function on `ℝ` with `hypersphericalBesselSq d 0 = 1`.
-/
noncomputable def hypersphericalBesselSq (d : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, hypersphericalTerm d k t

lemma hypersphericalTerm_eq_coeff_mul (d k : ℕ) (t : ℝ) :
    hypersphericalTerm d k t = hypersphericalCoeff d k * t ^ k := by
  unfold hypersphericalTerm hypersphericalCoeff
  ring

@[simp]
theorem halfDimPoch_zero (d : ℕ) : halfDimPoch d 0 = 1 := by
  simp [halfDimPoch]

theorem halfDimPoch_succ (d k : ℕ) :
    halfDimPoch d (k + 1) = halfDimPoch d k * ((d : ℝ) / 2 + (k : ℝ)) := by
  unfold halfDimPoch
  exact Finset.prod_range_succ (fun j => (d : ℝ) / 2 + (j : ℝ)) k

/-- Exact dimension-shift identity `halfDimPoch d (k + 1) = (d / 2) * halfDimPoch (d + 2) k`. -/
theorem halfDimPoch_succ_shift (d k : ℕ) :
    halfDimPoch d (k + 1) = ((d : ℝ) / 2) * halfDimPoch (d + 2) k := by
  unfold halfDimPoch
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Exact cross-identity `halfDimPoch d k * (d / 2 + k) = (d / 2) * halfDimPoch (d + 2) k`. -/
theorem halfDimPoch_mul_eq_shift (d k : ℕ) :
    halfDimPoch d k * ((d : ℝ) / 2 + (k : ℝ)) = ((d : ℝ) / 2) * halfDimPoch (d + 2) k := by
  rw [← halfDimPoch_succ, halfDimPoch_succ_shift]

/-- Strict positivity of `halfDimPoch d k` for every `d ≥ 1` and every `k : ℕ`. -/
theorem halfDimPoch_pos {d : ℕ} (hd : 1 ≤ d) (k : ℕ) : 0 < halfDimPoch d k := by
  unfold halfDimPoch
  refine Finset.prod_pos fun j _ => ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

/-- Lower bound `1 ≤ 4^k * halfDimPoch d k` for every `d ≥ 1` and every `k : ℕ`. -/
theorem one_le_four_pow_mul_halfDimPoch {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (1 : ℝ) ≤ (4 : ℝ) ^ k * halfDimPoch d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, halfDimPoch_succ]
    have hfac : (1 : ℝ) ≤ 4 * ((d : ℝ) / 2 + (k : ℝ)) := by
      have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hmul : (1 : ℝ) * 1 ≤ ((4 : ℝ) ^ k * halfDimPoch d k) * (4 * ((d : ℝ) / 2 + (k : ℝ))) :=
      mul_le_mul ih hfac zero_le_one (le_trans zero_le_one ih)
    linarith

/-- Uniform factorial domination `‖hypersphericalCoeff d k‖ ≤ 1 / k!` for all `d ≥ 1`. -/
theorem norm_hypersphericalCoeff_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ‖hypersphericalCoeff d k‖ ≤ 1 / (k.factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h4p : (1 : ℝ) ≤ (4 : ℝ) ^ k * halfDimPoch d k := one_le_four_pow_mul_halfDimPoch hd k
  have hden_pos : (0 : ℝ) < (4 : ℝ) ^ k * (k.factorial : ℝ) * halfDimPoch d k :=
    mul_pos (mul_pos (by positivity) hk_pos) (halfDimPoch_pos hd k)
  rw [hypersphericalCoeff, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_left zero_le_one hk_pos ?_
  have hmul : (k.factorial : ℝ) * 1 ≤ (k.factorial : ℝ) * ((4 : ℝ) ^ k * halfDimPoch d k) :=
    mul_le_mul_of_nonneg_left h4p hk_pos.le
  linarith

/-- Exact algebraic derivative-coefficient shift for `d ≥ 1`. -/
theorem hypersphericalCoeff_succ_mul {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff d (k + 1) =
      -(1 / (2 * (d : ℝ))) * hypersphericalCoeff (d + 2) k := by
  unfold hypersphericalCoeff
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hp_pos : (0 : ℝ) < halfDimPoch (d + 2) k := halfDimPoch_pos (by omega) k
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  rw [pow_succ (-1 : ℝ), pow_succ (4 : ℝ), hfac, halfDimPoch_succ_shift]
  field_simp [hd_pos.ne', hk_pos.ne', hk1_pos.ne', h4_pos.ne', hp_pos.ne']
  ring

/-- Global domination summability for `hypersphericalCoeff d` (`d ≥ 1`) at every radius `R ≥ 0`. -/
theorem summable_hypersphericalCoeff_dom {d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => ‖hypersphericalCoeff d k‖ * R ^ k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hR k))
    (fun k => ?_) (Real.summable_pow_div_factorial R)
  have h := mul_le_mul_of_nonneg_right (norm_hypersphericalCoeff_le hd k) (pow_nonneg hR k)
  simpa [one_div, div_eq_inv_mul] using h

private lemma summable_hypersphericalCoeff_deriv_dom {d : ℕ} (hd : 1 ≤ d) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun k : ℕ => ‖((k + 1 : ℕ) : ℝ) * hypersphericalCoeff d (k + 1)‖ * R ^ k) := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have h := (summable_hypersphericalCoeff_dom (d := d + 2) (by omega) R hR).mul_left
    (1 / (2 * (d : ℝ)))
  refine h.congr fun k => ?_
  simp only [hypersphericalCoeff_succ_mul hd k, norm_mul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (div_pos zero_lt_one hd_pos), mul_assoc]

/-- Absolute summability of `hypersphericalTerm d k t` for all `d ≥ 1` and all `t : ℝ`. -/
theorem summable_norm_hypersphericalTerm {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    Summable (fun k : ℕ => ‖hypersphericalTerm d k t‖) := by
  refine (summable_hypersphericalCoeff_dom hd ‖t‖ (norm_nonneg t)).congr fun k => ?_
  rw [hypersphericalTerm_eq_coeff_mul, norm_mul, norm_pow]

/-- Summability of `hypersphericalTerm d k t` for all `d ≥ 1` and all `t : ℝ`. -/
theorem summable_hypersphericalTerm {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    Summable (fun k : ℕ => hypersphericalTerm d k t) :=
  (summable_norm_hypersphericalTerm hd t).of_norm

/-- Normalization at the origin: `hypersphericalBesselSq d 0 = 1` for every `d : ℕ`. -/
@[simp]
theorem hypersphericalBesselSq_zero (d : ℕ) : hypersphericalBesselSq d 0 = 1 := by
  unfold hypersphericalBesselSq
  rw [tsum_eq_single 0]
  · simp [hypersphericalTerm]
  · intro k hk
    simp [hypersphericalTerm, zero_pow hk]

/-- Specialization to `d = 2`: `hypersphericalBesselSq 2` coincides identically with `j0Sq`. -/
theorem hypersphericalBesselSq_two_eq_j0Sq (t : ℝ) :
    hypersphericalBesselSq 2 t = j0Sq t := by
  have hpoch2 : ∀ k : ℕ, halfDimPoch 2 k = (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [halfDimPoch_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  unfold hypersphericalBesselSq j0Sq
  refine tsum_congr fun k => ?_
  rw [hypersphericalTerm_eq_coeff_mul]
  unfold hypersphericalCoeff j0SqCoeff
  rw [hpoch2 k]
  ring

/-- Specialization to `d = 3`: `hypersphericalBesselSq 3` coincides identically with `sincSq`. -/
theorem hypersphericalBesselSq_three_eq_sincSq (t : ℝ) :
    hypersphericalBesselSq 3 t = sincSq t := by
  have hpoch3 : ∀ k : ℕ,
      (4 : ℝ) ^ k * (k.factorial : ℝ) * halfDimPoch 3 k = ((2 * k + 1).factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hfac_odd : ((2 * (k + 1) + 1).factorial : ℝ) =
          ((2 * k + 3 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
        have hnat : (2 * (k + 1) + 1).factorial =
            (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
          have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
          rw [h1, Nat.factorial_succ, Nat.factorial_succ]
          ring
        exact_mod_cast hnat
      rw [hfac_odd, ← ih, pow_succ, Nat.factorial_succ, halfDimPoch_succ]
      push_cast
      ring
  unfold hypersphericalBesselSq sincSq
  refine tsum_congr fun k => ?_
  rw [hypersphericalTerm_eq_coeff_mul]
  unfold hypersphericalCoeff sincSqCoeff
  rw [hpoch3 k]

private lemma norm_ofScalars_le_allDim (c : ℕ → ℝ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℝ c n‖ ≤ ‖c n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun m => ?_
  change ‖c n • (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ m)‖ ≤ ‖c n‖ * ∏ i : Fin n, ‖m i‖
  rw [norm_smul, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have hprod : ‖∏ i : Fin n, m i‖ = ∏ i : Fin n, ‖m i‖ := norm_prod _ _
  rw [hprod]

private lemma summable_real_power_of_dom_allDim (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m)) (t : ℝ) :
    Summable (fun m : ℕ => c m * t ^ m) := by
  refine Summable.of_norm ?_
  refine (hc ‖t‖ (norm_nonneg t)).congr fun m => ?_
  rw [norm_mul, norm_pow]

private lemma hasDerivAt_real_power_series_allDim (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m))
    (hc' : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖((m + 1 : ℕ) : ℝ) * c (m + 1)‖ * R ^ m))
    (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∑' m : ℕ, c m * t ^ m)
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * t₀ ^ m) t₀ := by
  let s : Set ℝ := Metric.ball t₀ 1
  set R : ℝ := ‖t₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let F : ℕ → ℝ → ℝ := fun N t => ∑ m ∈ Finset.range (N + 1), c m * t ^ m
  let F' : ℕ → ℝ → ℝ := fun N t => ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c (m + 1) * t ^ m
  let g' : ℝ → ℝ := fun t => ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * t ^ m
  have hF_deriv : ∀ N : ℕ, ∀ t : ℝ, HasDerivAt (F N) (F' N t) t := by
    intro N t
    have hsum : HasDerivAt (F N)
        (∑ m ∈ Finset.range (N + 1), c m * ((m : ℝ) * t ^ (m - 1))) t := by
      simpa [F] using HasDerivAt.sum (u := Finset.range (N + 1))
        (A := fun m x => c m * x ^ m) (A' := fun m => c m * ((m : ℝ) * t ^ (m - 1))) (x := t)
        fun m _ => (hasDerivAt_pow m t).const_mul (c m)
    convert hsum using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hF_tendsto : ∀ t ∈ s, Tendsto (fun N => F N t) atTop (𝓝 (∑' m : ℕ, c m * t ^ m)) := by
    intro t _
    have hs : HasSum (fun m : ℕ => c m * t ^ m) (∑' m : ℕ, c m * t ^ m) :=
      (summable_real_power_of_dom_allDim c hc t).hasSum
    exact hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hF'_unif : TendstoUniformlyOn F' g' atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let u : ℕ → ℝ := fun m => ‖((m + 1 : ℕ) : ℝ) * c (m + 1)‖ * R ^ m
    have hu : Summable u := hc' R hR
    have htail_zero : Tendsto (fun N : ℕ => ∑' k : ℕ, u (k + N)) atTop (𝓝 0) := by
      have hsub : (fun N : ℕ => ∑' k : ℕ, u (k + N)) =
          fun N : ℕ => (∑' m : ℕ, u m) - ∑ m ∈ Finset.range N, u m := by
        ext N
        linarith [sum_add_tsum_nat_add N hu]
      rw [hsub]
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' m : ℕ, u m)).sub hu.hasSum.tendsto_sum_nat
    have hEv : ∀ᶠ N : ℕ in atTop, ∑' k : ℕ, u (k + N) < ε :=
      htail_zero.eventually (Iio_mem_nhds hε)
    filter_upwards [hEv] with N hN t ht
    have ht_norm : ‖t‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at ht
      have h1 : ‖t‖ - ‖t₀‖ ≤ ‖t - t₀‖ := norm_sub_norm_le t t₀
      dsimp only [R]
      linarith
    have hg'_sum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * c (m + 1) * t ^ m) :=
      summable_real_power_of_dom_allDim (fun m => ((m + 1 : ℕ) : ℝ) * c (m + 1)) hc' t
    have hdiff : g' t - F' N t = ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N) := by
      dsimp only [g', F']
      linarith [sum_add_tsum_nat_add N hg'_sum]
    rw [dist_eq_norm, hdiff]
    have hsum_shift : Summable (fun k : ℕ => ‖((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N)‖) := by
      refine (hu.comp_injective (add_left_injective N)).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun k => ?_
      dsimp only [Function.comp_apply, u]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht_norm (k + N)) (norm_nonneg _)
    calc
      ‖∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N)‖
          ≤ ∑' k : ℕ, ‖((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N)‖ :=
            norm_tsum_le_tsum_norm hsum_shift
      _ ≤ ∑' k : ℕ, u (k + N) := by
            refine tsum_le_tsum (fun k => ?_) hsum_shift (hu.comp_injective (add_left_injective N))
            dsimp only [u]
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht_norm (k + N))
              (norm_nonneg _)
      _ < ε := hN
  exact hasDerivAt_of_tendstoLocallyUniformlyOn Metric.isOpen_ball
    hF'_unif.tendstoLocallyUniformlyOn (Eventually.of_forall fun N t _ => hF_deriv N t)
    hF_tendsto (Metric.mem_ball_self zero_lt_one)

/--
Entire real power-series expansion of `hypersphericalBesselSq d` at `0` with infinite radius `⊤`
for every dimension `d ≥ 1`.
-/
theorem hasFPowerSeriesOnBall_hypersphericalBesselSq {d : ℕ} (hd : 1 ≤ d) :
    HasFPowerSeriesOnBall (hypersphericalBesselSq d)
      (FormalMultilinearSeries.ofScalars ℝ (hypersphericalCoeff d)) 0 ⊤ := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (hypersphericalCoeff d)
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    refine p.le_radius_of_summable ?_
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg m))
      (fun m => mul_le_mul_of_nonneg_right (norm_ofScalars_le_allDim (hypersphericalCoeff d) m)
        (pow_nonneg r.coe_nonneg m))
      (summable_hypersphericalCoeff_dom hd r r.coe_nonneg)
  refine
    { r_le := hrad.symm.le
      r_pos := ENNReal.zero_lt_top
      hasSum := fun {y} _ => ?_ }
  have hs : HasSum (fun k : ℕ => hypersphericalTerm d k y) (hypersphericalBesselSq d y) :=
    (summable_hypersphericalTerm hd y).hasSum
  rw [zero_add]
  refine hs.congr_fun fun k => ?_
  rw [hypersphericalTerm_eq_coeff_mul]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Global smoothness (`ContDiff ℝ ⊤`) of `hypersphericalBesselSq d` on all of `ℝ` for every `d ≥ 1`. -/
theorem contDiff_hypersphericalBesselSq {d : ℕ} (hd : 1 ≤ d) :
    ContDiff ℝ ⊤ (hypersphericalBesselSq d) := by
  have hball_univ : EMetric.ball (0 : ℝ) ⊤ = Set.univ := by
    ext y
    simp [EMetric.mem_ball, edist_lt_top]
  have hanal : AnalyticOnNhd ℝ (hypersphericalBesselSq d) Set.univ := by
    simpa [hball_univ] using (hasFPowerSeriesOnBall_hypersphericalBesselSq hd).analyticOnNhd
  exact hanal.contDiff

/--
**Exact Dimension-Raising Derivative Identity (`hasDerivAt_hypersphericalBesselSq`)**:
For every dimension `d ≥ 1` and every `t : ℝ`,
`HasDerivAt (hypersphericalBesselSq d) (-(1 / (2 * (d : ℝ))) * hypersphericalBesselSq (d + 2) t) t`.
-/
theorem hasDerivAt_hypersphericalBesselSq {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    HasDerivAt (hypersphericalBesselSq d)
      (-(1 / (2 * (d : ℝ))) * hypersphericalBesselSq (d + 2) t) t := by
  have hfun : hypersphericalBesselSq d = fun s : ℝ => ∑' k : ℕ, hypersphericalCoeff d k * s ^ k := by
    ext s
    unfold hypersphericalBesselSq
    exact tsum_congr fun k => hypersphericalTerm_eq_coeff_mul d k s
  rw [hfun]
  have h := hasDerivAt_real_power_series_allDim (hypersphericalCoeff d)
    (summable_hypersphericalCoeff_dom hd) (summable_hypersphericalCoeff_deriv_dom hd) t
  convert h using 1
  unfold hypersphericalBesselSq
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [hypersphericalTerm_eq_coeff_mul, hypersphericalCoeff_succ_mul hd k]
  ring

/--
**Singularity-Free All-Dimensional Radial Helmholtz ODE (`hypersphericalBesselSq_ode`)**:
For every `d ≥ 1` and every `t : ℝ` (including `t = 0`),
`4 * t * deriv (deriv (hypersphericalBesselSq d)) t + 2 * d * deriv (hypersphericalBesselSq d) t + hypersphericalBesselSq d t = 0`.
-/
theorem hypersphericalBesselSq_ode {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    4 * t * deriv (deriv (hypersphericalBesselSq d)) t +
      2 * (d : ℝ) * deriv (hypersphericalBesselSq d) t +
      hypersphericalBesselSq d t = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1 : deriv (hypersphericalBesselSq d) =
      fun s : ℝ => -(1 / (2 * (d : ℝ))) * hypersphericalBesselSq (d + 2) s := by
    ext s
    exact (hasDerivAt_hypersphericalBesselSq hd s).deriv
  have hfun2 : hypersphericalBesselSq (d + 2) =
      fun s : ℝ => ∑' k : ℕ, hypersphericalCoeff (d + 2) k * s ^ k := by
    ext s
    unfold hypersphericalBesselSq
    exact tsum_congr fun k => hypersphericalTerm_eq_coeff_mul (d + 2) k s
  have hderiv2 : HasDerivAt (hypersphericalBesselSq (d + 2))
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1) * t ^ k) t := by
    rw [hfun2]
    exact hasDerivAt_real_power_series_allDim (hypersphericalCoeff (d + 2))
      (summable_hypersphericalCoeff_dom (by omega))
      (summable_hypersphericalCoeff_deriv_dom (by omega)) t
  have hd2 : deriv (deriv (hypersphericalBesselSq d)) t =
      -(1 / (2 * (d : ℝ))) *
        ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1) * t ^ k := by
    rw [hd1]
    exact (hderiv2.const_mul (-(1 / (2 * (d : ℝ))))).deriv
  have hsum_0 : Summable (fun k : ℕ => hypersphericalCoeff d k * t ^ k) :=
    summable_real_power_of_dom_allDim (hypersphericalCoeff d)
      (summable_hypersphericalCoeff_dom hd) t
  have hsum_2 : Summable (fun k : ℕ => hypersphericalCoeff (d + 2) k * t ^ k) :=
    summable_real_power_of_dom_allDim (hypersphericalCoeff (d + 2))
      (summable_hypersphericalCoeff_dom (by omega)) t
  have hsum_2' : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1) * t ^ k) :=
    summable_real_power_of_dom_allDim
      (fun k => ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1))
      (summable_hypersphericalCoeff_deriv_dom (by omega)) t
  have hsum_term1 : Summable (fun k : ℕ => -(2 / (d : ℝ)) * (k : ℝ) * hypersphericalCoeff (d + 2) k * t ^ k) := by
    rw [← summable_nat_add_iff 1]
    have h := hsum_2'.mul_left (-(2 / (d : ℝ)) * t)
    refine h.congr fun k => ?_
    rw [pow_succ]
    ring
  have hterm1 :
      4 * t * deriv (deriv (hypersphericalBesselSq d)) t =
        ∑' k : ℕ, -(2 / (d : ℝ)) * (k : ℝ) * hypersphericalCoeff (d + 2) k * t ^ k := by
    rw [hd2]
    have hmul :
        4 * t * (-(1 / (2 * (d : ℝ))) *
          ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1) * t ^ k) =
        (-(2 / (d : ℝ)) * t) *
          ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1) * t ^ k := by
      field_simp [hd_pos.ne']
      ring
    rw [hmul, ← tsum_mul_left]
    have h1 :
        (∑' k : ℕ, (-(2 / (d : ℝ)) * t) *
          (((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1) * t ^ k)) =
        ∑' k : ℕ, -(2 / (d : ℝ)) * ((k + 1 : ℕ) : ℝ) * hypersphericalCoeff (d + 2) (k + 1) * t ^ (k + 1) := by
      refine tsum_congr fun k => ?_
      rw [pow_succ]
      ring
    rw [h1, tsum_eq_zero_add hsum_term1]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  have hterm2 :
      2 * (d : ℝ) * deriv (hypersphericalBesselSq d) t =
        ∑' k : ℕ, -(hypersphericalCoeff (d + 2) k * t ^ k) := by
    rw [hd1]
    have hmul :
        2 * (d : ℝ) * (-(1 / (2 * (d : ℝ))) * hypersphericalBesselSq (d + 2) t) =
        -hypersphericalBesselSq (d + 2) t := by
      field_simp [hd_pos.ne']
      ring
    rw [hmul, hfun2, ← tsum_neg]
  have hterm0 : hypersphericalBesselSq d t = ∑' k : ℕ, hypersphericalCoeff d k * t ^ k := by
    unfold hypersphericalBesselSq
    exact tsum_congr fun k => hypersphericalTerm_eq_coeff_mul d k t
  rw [hterm1, hterm2, hterm0, ← tsum_add hsum_term1 hsum_2.neg,
    ← tsum_add (hsum_term1.add hsum_2.neg) hsum_0]
  have hzero : ∀ k : ℕ,
      -(2 / (d : ℝ)) * (k : ℝ) * hypersphericalCoeff (d + 2) k * t ^ k +
        -(hypersphericalCoeff (d + 2) k * t ^ k) +
        hypersphericalCoeff d k * t ^ k = 0 := by
    intro k
    have hstep :
        (-(2 / (d : ℝ)) * (k : ℝ) - 1) * hypersphericalCoeff (d + 2) k +
          hypersphericalCoeff d k = 0 := by
      unfold hypersphericalCoeff
      have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hp_pos : (0 : ℝ) < halfDimPoch d k := halfDimPoch_pos hd k
      have hp2_pos : (0 : ℝ) < halfDimPoch (d + 2) k := halfDimPoch_pos (by omega) k
      have hrel2 : (2 * (k : ℝ) + (d : ℝ)) * halfDimPoch d k = (d : ℝ) * halfDimPoch (d + 2) k := by
        linarith [halfDimPoch_mul_eq_shift d k]
      have hden1 : (4 : ℝ) ^ k * (k.factorial : ℝ) * halfDimPoch (d + 2) k ≠ 0 := by positivity
      have hden2 : (4 : ℝ) ^ k * (k.factorial : ℝ) * halfDimPoch d k ≠ 0 := by positivity
      rw [show -(2 / (d : ℝ)) * (k : ℝ) - 1 = -((2 * (k : ℝ) + (d : ℝ)) / (d : ℝ)) by
        field_simp [hd_pos.ne']; ring]
      rw [neg_mul, neg_add_eq_zero, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero hd_pos.ne' hden1) hden2]
      linear_combination (4 : ℝ) ^ k * (k.factorial : ℝ) * (-1 : ℝ) ^ k * hrel2
    linear_combination t ^ k * hstep
  have hzero' : ∀ k : ℕ,
      -(2 / (d : ℝ) * (k : ℝ) * hypersphericalCoeff (d + 2) k * t ^ k) +
        -(hypersphericalCoeff (d + 2) k * t ^ k) +
        hypersphericalCoeff d k * t ^ k = 0 := by
    intro k
    linarith [hzero k]
  simp [hzero']

end HypersphericalBesselSeries

/-! ## Section 2: All-Dimensional Radial Laplacian & Helmholtz Equation -/

section AllDimRadialLaplacian

private lemma norm_sq_euc_allDim {d : ℕ} (x : Euc d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_single_euc_allDim {d : ℕ} (x : Euc d) (i : Fin d) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j _ hji
    simp [EuclideanSpace.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma contDiff_norm_sq_euc_allDim {d : ℕ} :
    ContDiff ℝ ⊤ (fun x : Euc d => ‖x‖ ^ 2) := by
  have heq : (fun x : Euc d => ‖x‖ ^ 2) = fun x : Euc d => ∑ i : Fin d, (x i) ^ 2 := by
    ext x
    exact norm_sq_euc_allDim x
  rw [heq]
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.pow 2

private lemma hasFDerivAt_norm_sq_euc_allDim {d : ℕ} (x : Euc d) :
    HasFDerivAt (fun y : Euc d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have hfun : (fun y : Euc d => ‖y‖ ^ 2) = fun y : Euc d => ⟪y, y⟫ := by
    ext y
    exact (real_inner_self_eq_norm_sq y).symm
  rw [hfun]
  have hprod := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  convert hprod using 1
  ext v
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply, real_inner_comm v x,
    smul_eq_mul, id_eq]
  ring

/-- Exact Fréchet derivative of any differentiable radial profile `y ↦ g (μ * ‖y‖^2)` on `Euc d`. -/
theorem hasFDerivAt_radial_mul_norm_sq {d : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (μ : ℝ) (x : Euc d) :
    HasFDerivAt (fun y : Euc d => g (μ * ‖y‖ ^ 2))
      ((2 * μ * deriv g (μ * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have harg : HasFDerivAt (fun y : Euc d => μ * ‖y‖ ^ 2) ((2 * μ) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_norm_sq_euc_allDim x).const_mul μ
    convert h using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hcomp := (hg (μ * ‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x harg
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/--
**Exact `d`-Dimensional Laplacian of Radial Profiles `y ↦ g (μ * ‖y‖^2)`**:
For every dimension `d : ℕ`, any `C²` profile `g : ℝ → ℝ`, any `μ : ℝ`, and every `x : Euc d`
(including `x = 0`),
`laplacian (fun y => g (μ * ‖y‖^2)) x = μ * (4 * (μ * ‖x‖^2) * g''(μ * ‖x‖^2) + 2d * g'(μ * ‖x‖^2))`.
-/
theorem laplacian_radial_mul_norm_sq {d : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (μ : ℝ) (x : Euc d) :
    laplacian (fun y : Euc d => g (μ * ‖y‖ ^ 2)) x =
      μ * (4 * (μ * ‖x‖ ^ 2) * deriv (deriv g) (μ * ‖x‖ ^ 2) +
        (2 * (d : ℝ)) * deriv g (μ * ‖x‖ ^ 2)) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : ContDiff ℝ ((1 : ℕ) + 1) g := hg
  have hg'_c1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg2).2.2
  have hg'_diff : Differentiable ℝ (deriv g) := hg'_c1.differentiable (by norm_num)
  have hfirst : ∀ (i : Fin d) (y : Euc d),
      fderiv ℝ (fun z : Euc d => g (μ * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ)) =
        (2 * μ) * (deriv g (μ * ‖y‖ ^ 2) * y i) := by
    intro i y
    rw [(hasFDerivAt_radial_mul_norm_sq hg_diff μ y).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, inner_single_euc_allDim]
    ring
  have hsecond : ∀ i : Fin d,
      fderiv ℝ (fun y : Euc d =>
          fderiv ℝ (fun z : Euc d => g (μ * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      4 * μ ^ 2 * (x i) ^ 2 * deriv (deriv g) (μ * ‖x‖ ^ 2) +
        2 * μ * deriv g (μ * ‖x‖ ^ 2) := by
    intro i
    have hfun :
        (fun y : Euc d =>
          fderiv ℝ (fun z : Euc d => g (μ * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) =
        fun y : Euc d => (2 * μ) * (deriv g (μ * ‖y‖ ^ 2) * y i) := by
      ext y
      exact hfirst i y
    rw [hfun]
    have hdg : HasFDerivAt (fun y : Euc d => deriv g (μ * ‖y‖ ^ 2))
        ((2 * μ * deriv (deriv g) (μ * ‖x‖ ^ 2)) • innerSL ℝ x) x :=
      hasFDerivAt_radial_mul_norm_sq hg'_diff μ x
    have hproj : HasFDerivAt (fun y : Euc d => y i)
        (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).hasFDerivAt
    have hprod := (hdg.mul hproj).const_mul (2 * μ)
    rw [hprod.fderiv]
    have hproj_val : (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)) i = 1
      simp [EuclideanSpace.single_apply]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      innerSL_apply, inner_single_euc_allDim, hproj_val]
    ring
  unfold laplacian
  calc
    (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (fun z : Euc d => g (μ * ‖z‖ ^ 2)) y
            (EuclideanSpace.single i (1 : ℝ))) x (EuclideanSpace.single i (1 : ℝ)))
        = ∑ i : Fin d,
            (4 * μ ^ 2 * (x i) ^ 2 * deriv (deriv g) (μ * ‖x‖ ^ 2) +
              2 * μ * deriv g (μ * ‖x‖ ^ 2)) :=
          Finset.sum_congr rfl fun i _ => hsecond i
    _ = (∑ i : Fin d, 4 * μ ^ 2 * deriv (deriv g) (μ * ‖x‖ ^ 2) * (x i) ^ 2) +
          ∑ _i : Fin d, (2 * μ * deriv g (μ * ‖x‖ ^ 2)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = 4 * μ ^ 2 * deriv (deriv g) (μ * ‖x‖ ^ 2) * (∑ i : Fin d, (x i) ^ 2) +
          (d : ℝ) * (2 * μ * deriv g (μ * ‖x‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = μ * (4 * (μ * ‖x‖ ^ 2) * deriv (deriv g) (μ * ‖x‖ ^ 2) +
          (2 * (d : ℝ)) * deriv g (μ * ‖x‖ ^ 2)) := by
          rw [← norm_sq_euc_allDim x]
          ring

/-- Global smoothness (`ContDiff ℝ ⊤`) of `x ↦ hypersphericalBesselSq d (μ * ‖x‖^2)` on `Euc d`. -/
theorem contDiff_hypersphericalBesselSq_radial {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) :
    ContDiff ℝ ⊤ (fun x : Euc d => hypersphericalBesselSq d (μ * ‖x‖ ^ 2)) :=
  (contDiff_hypersphericalBesselSq hd).comp (contDiff_const.mul contDiff_norm_sq_euc_allDim)

/--
**All-Dimensional Euclidean Radial Helmholtz Equation (`laplacian_hypersphericalBesselSq`)**:
For every dimension `d ≥ 1`, every spectral parameter `μ : ℝ`, and every `x : Euc d` (including `x = 0`),
`laplacian (fun y => hypersphericalBesselSq d (μ * ‖y‖^2)) x + μ * hypersphericalBesselSq d (μ * ‖x‖^2) = 0`.
-/
theorem laplacian_hypersphericalBesselSq {d : ℕ} (hd : 1 ≤ d) (μ : ℝ) (x : Euc d) :
    laplacian (fun y : Euc d => hypersphericalBesselSq d (μ * ‖y‖ ^ 2)) x +
      μ * hypersphericalBesselSq d (μ * ‖x‖ ^ 2) = 0 := by
  rw [laplacian_radial_mul_norm_sq ((contDiff_hypersphericalBesselSq hd).of_le le_top) μ x]
  have hode := hypersphericalBesselSq_ode hd (μ * ‖x‖ ^ 2)
  linear_combination μ * hode

/-- Vanishing of the full Fréchet gradient on the unit sphere `‖x‖ = 1` whenever
    `hypersphericalBesselSq (d + 2) μ = 0`. -/
theorem fderiv_hypersphericalBesselSq_radial_eq_zero {d : ℕ} (hd : 1 ≤ d) {μ : ℝ}
    (hzero : hypersphericalBesselSq (d + 2) μ = 0) {x : Euc d} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : Euc d => hypersphericalBesselSq d (μ * ‖y‖ ^ 2)) x = 0 := by
  rw [(hasFDerivAt_radial_mul_norm_sq ((contDiff_hypersphericalBesselSq hd).differentiable le_top)
    μ x).fderiv]
  have hderiv_zero : deriv (hypersphericalBesselSq d) (μ * ‖x‖ ^ 2) = 0 := by
    rw [hx, one_pow, mul_one, (hasDerivAt_hypersphericalBesselSq hd μ).deriv, hzero, mul_zero]
  rw [hderiv_zero, mul_zero, zero_smul]

end AllDimRadialLaplacian

/-! ## Section 3: Existence of Positive Zeros via Sturm Comparison (`∀ d ≥ 1`) -/

section SturmZerosAllDim

/--
Liouville-transformed radial oscillation function
`besselRadialOsc d r = r ^ ((d + 1) / 2) * hypersphericalBesselSq (d + 2) (r ^ 2)`.
For `r > 0`, it solves the Sturm–Liouville ODE
`v''(r) + (1 - (d + 1)(d - 1) / (4 r^2)) * v(r) = 0`.
-/
noncomputable def besselRadialOsc (d : ℕ) (r : ℝ) : ℝ :=
  r ^ (((d : ℝ) + 1) / 2) * hypersphericalBesselSq (d + 2) (r ^ 2)

/--
Exact Sturm–Liouville ODE for `besselRadialOsc d` on `(0, ∞)`:
there exists `v' : ℝ → ℝ` such that for all `r > 0`,
`HasDerivAt (besselRadialOsc d) (v' r) r` and
`HasDerivAt v' (-(1 - ((d : ℝ) + 1) * ((d : ℝ) - 1) / (4 * r ^ 2)) * besselRadialOsc d r) r`.
-/
theorem hasDerivAt_besselRadialOsc_sturm {d : ℕ} (hd : 1 ≤ d) :
    ∃ v' : ℝ → ℝ,
      (∀ r : ℝ, 0 < r → HasDerivAt (besselRadialOsc d) (v' r) r) ∧
      (∀ r : ℝ, 0 < r →
        HasDerivAt v'
          (-(1 - ((d : ℝ) + 1) * ((d : ℝ) - 1) / (4 * r ^ 2)) * besselRadialOsc d r) r) := by
  let p : ℝ := ((d : ℝ) + 1) / 2
  let F : ℝ → ℝ := hypersphericalBesselSq (d + 2)
  have hF_smooth : ContDiff ℝ ⊤ F := contDiff_hypersphericalBesselSq (by omega)
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable le_top
  have hF'_diff : Differentiable ℝ (deriv F) := by
    have hF2 : ContDiff ℝ ((1 : ℕ) + 1) F := hF_smooth.of_le le_top
    exact (contDiff_succ_iff_deriv.mp hF2).2.2.differentiable (by norm_num)
  let y : ℝ → ℝ := fun r => F (r ^ 2)
  let y' : ℝ → ℝ := fun r => 2 * r * deriv F (r ^ 2)
  let y'' : ℝ → ℝ := fun r => 4 * r ^ 2 * deriv (deriv F) (r ^ 2) + 2 * deriv F (r ^ 2)
  have hy_deriv : ∀ r : ℝ, HasDerivAt y (y' r) r := by
    intro r
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hcomp := (hF_diff (r ^ 2)).hasDerivAt.comp r hsq
    convert hcomp using 1
    dsimp only [y']
    ring
  have hy'_deriv : ∀ r : ℝ, HasDerivAt y' (y'' r) r := by
    intro r
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by
      simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
    have hcomp := (hF'_diff (r ^ 2)).hasDerivAt.comp r hsq
    have hmul := hlin.mul hcomp
    convert hmul using 1
    dsimp only [y'', Function.comp_apply]
    ring
  let v' : ℝ → ℝ := fun r => p * r ^ (p - 1) * y r + r ^ p * y' r
  refine ⟨v', ?_, ?_⟩
  · intro r hr
    have hrp : HasDerivAt (fun x : ℝ => x ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    exact hrp.mul (hy_deriv r)
  · intro r hr
    have hrp : HasDerivAt (fun x : ℝ => x ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hrp1 : HasDerivAt (fun x : ℝ => x ^ (p - 1)) ((p - 1) * r ^ (p - 1 - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hterm1 : HasDerivAt (fun x : ℝ => p * x ^ (p - 1) * y x)
        ((p * ((p - 1) * r ^ (p - 1 - 1))) * y r + (p * r ^ (p - 1)) * y' r) r :=
      (hrp1.const_mul p).mul (hy_deriv r)
    have hterm2 : HasDerivAt (fun x : ℝ => x ^ p * y' x)
        ((p * r ^ (p - 1)) * y' r + r ^ p * y'' r) r :=
      hrp.mul (hy'_deriv r)
    have hsum := hterm1.add hterm2
    convert hsum using 1
    have hr_ne : r ≠ 0 := hr.ne'
    have hrpow1 : r ^ (p - 1) * r = r ^ p := by
      calc
        r ^ (p - 1) * r = r ^ (p - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ ((p - 1) + 1) := (Real.rpow_add hr (p - 1) 1).symm
        _ = r ^ p := by ring_nf
    have hrpow2 : r ^ (p - 1 - 1) * r ^ 2 = r ^ p := by
      calc
        r ^ (p - 1 - 1) * r ^ 2 = r ^ (p - 1 - 1) * r ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = r ^ ((p - 1 - 1) + (2 : ℝ)) := (Real.rpow_add hr (p - 1 - 1) 2).symm
        _ = r ^ p := by ring_nf
    have hrpow2_div : r ^ (p - 1 - 1) = r ^ p / r ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hr_ne)]
      exact hrpow2
    have hode := hypersphericalBesselSq_ode (d := d + 2) (by omega) (r ^ 2)
    have hode' :
        4 * r ^ 2 * deriv (deriv F) (r ^ 2) + 2 * ((d : ℝ) + 2) * deriv F (r ^ 2) + F (r ^ 2) = 0 := by
      simpa [F, Nat.cast_add] using hode
    have hp_val : p = ((d : ℝ) + 1) / 2 := rfl
    dsimp only [besselRadialOsc, y, y', y'']
    change -(1 - ((d : ℝ) + 1) * ((d : ℝ) - 1) / (4 * r ^ 2)) * (r ^ p * F (r ^ 2)) =
      p * ((p - 1) * r ^ (p - 1 - 1)) * F (r ^ 2) + p * r ^ (p - 1) * (2 * r * deriv F (r ^ 2)) +
        (p * r ^ (p - 1) * (2 * r * deriv F (r ^ 2)) +
          r ^ p * (4 * r ^ 2 * deriv (deriv F) (r ^ 2) + 2 * deriv F (r ^ 2)))
    have hlin :
        p * r ^ (p - 1) * (2 * r * deriv F (r ^ 2)) =
          2 * p * r ^ p * deriv F (r ^ 2) := by
      calc
        p * r ^ (p - 1) * (2 * r * deriv F (r ^ 2))
            = 2 * p * (r ^ (p - 1) * r) * deriv F (r ^ 2) := by ring
        _ = 2 * p * r ^ p * deriv F (r ^ 2) := by rw [hrpow1]
    have h1 :
        p * ((p - 1) * (r ^ p / r ^ 2)) * F (r ^ 2) =
          (((d : ℝ) + 1) * ((d : ℝ) - 1) / (4 * r ^ 2)) * (r ^ p * F (r ^ 2)) := by
      rw [hp_val]
      field_simp [hr_ne]
      ring
    have h2 :
        2 * p * r ^ p * deriv F (r ^ 2) +
          (2 * p * r ^ p * deriv F (r ^ 2) +
            r ^ p * (4 * r ^ 2 * deriv (deriv F) (r ^ 2) + 2 * deriv F (r ^ 2))) =
        -(r ^ p * F (r ^ 2)) := by
      rw [hp_val]
      linear_combination r ^ p * hode'
    rw [hlin, hrpow2_div, h1]
    linear_combination -h2

/--
**Existence of a Positive Radial Zero of `hypersphericalBesselSq (d + 2)` (`∀ d ≥ 1`)**:
Comparing `besselRadialOsc d` with `u(r) = sin((r - (d + 1)) / 2)` on `[d + 1, d + 1 + 2π]`
via `sturm_comparison_zero` proves unconditionally that `hypersphericalBesselSq (d + 2) (r ^ 2) = 0`
for some `r > 0` in every dimension `d ≥ 1`.
-/
theorem exists_pos_zero_hypersphericalBesselSq_add_two (d : ℕ) (hd : 1 ≤ d) :
    ∃ r : ℝ, 0 < r ∧ hypersphericalBesselSq (d + 2) (r ^ 2) = 0 := by
  let R₀ : ℝ := (d : ℝ) + 1
  let a : ℝ := R₀
  let b : ℝ := R₀ + 2 * Real.pi
  have hR₀_pos : 0 < R₀ := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [R₀]
    linarith
  have hab : a < b := by
    dsimp only [a, b]
    linarith [Real.pi_pos]
  let u : ℝ → ℝ := fun r => Real.sin ((r - R₀) / 2)
  let u' : ℝ → ℝ := fun r => (1 / 2 : ℝ) * Real.cos ((r - R₀) / 2)
  let q₁ : ℝ → ℝ := fun _ => 1 / 4
  let q₂ : ℝ → ℝ := fun r => 1 - ((d : ℝ) + 1) * ((d : ℝ) - 1) / (4 * r ^ 2)
  have hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ => (s - R₀) / 2) (1 / 2 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const R₀).div_const 2
    have hcomp := (Real.hasDerivAt_sin ((t - R₀) / 2)).comp t harg
    convert hcomp using 1
    dsimp only [u']
    ring
  have hu' : ∀ t ∈ Set.Icc a b, HasDerivAt u' (-q₁ t * u t) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ => (s - R₀) / 2) (1 / 2 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const R₀).div_const 2
    have hcomp := ((Real.hasDerivAt_cos ((t - R₀) / 2)).comp t harg).const_mul (1 / 2 : ℝ)
    convert hcomp using 1
    dsimp only [q₁, u]
    ring
  rcases hasDerivAt_besselRadialOsc_sturm hd with ⟨v', hv_d, hv'_d⟩
  have hv : ∀ t ∈ Set.Icc a b, HasDerivAt (besselRadialOsc d) (v' t) t := fun t ht =>
    hv_d t (lt_of_lt_of_le hR₀_pos ht.1)
  have hv' : ∀ t ∈ Set.Icc a b, HasDerivAt v' (-q₂ t * besselRadialOsc d t) t := fun t ht =>
    hv'_d t (lt_of_lt_of_le hR₀_pos ht.1)
  have hua : u a = 0 := by simp [u, a]
  have hub : u b = 0 := by
    dsimp only [u, b]
    have harg : (R₀ + 2 * Real.pi - R₀) / 2 = Real.pi := by ring
    rw [harg, Real.sin_pi]
  have hu_pos : ∀ t ∈ Set.Ioo a b, 0 < u t := by
    intro t ht
    have ht1 : R₀ < t := ht.1
    have ht2 : t < R₀ + 2 * Real.pi := ht.2
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · exact div_pos (sub_pos.mpr ht1) (by norm_num)
    · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
  have hu'a : 0 < u' a := by
    dsimp only [u', a]
    simp only [sub_self, zero_div, Real.cos_zero, mul_one]
    norm_num
  have hu'b : u' b < 0 := by
    dsimp only [u', b]
    have harg : (R₀ + 2 * Real.pi - R₀) / 2 = Real.pi := by ring
    rw [harg, Real.cos_pi]
    norm_num
  have hq_strict : ∀ t ∈ Set.Icc a b, q₁ t < q₂ t := by
    intro t ht
    have ht_ge : (d : ℝ) + 1 ≤ t := ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le hR₀_pos ht.1
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hnum_le : ((d : ℝ) + 1) * ((d : ℝ) - 1) ≤ t ^ 2 := by nlinarith
    have h4t2_pos : (0 : ℝ) < 4 * t ^ 2 := by positivity
    have hfrac_le : ((d : ℝ) + 1) * ((d : ℝ) - 1) / (4 * t ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ h4t2_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    dsimp only [q₁, q₂]
    linarith
  have hq_le : ∀ t ∈ Set.Icc a b, q₁ t ≤ q₂ t := fun t ht => (hq_strict t ht).le
  have hq_lt : ∃ t₀ ∈ Set.Ioo a b, q₁ t₀ < q₂ t₀ := by
    refine ⟨R₀ + Real.pi, ⟨?_, ?_⟩, ?_⟩
    · dsimp only [a]; linarith [Real.pi_pos]
    · dsimp only [b]; linarith [Real.pi_pos]
    · exact hq_strict (R₀ + Real.pi) ⟨by dsimp only [a]; linarith [Real.pi_pos],
        by dsimp only [b]; linarith [Real.pi_pos]⟩
  rcases sturm_comparison_zero hab hu hu' hv hv' hua hub hu_pos hu'a hu'b hq_le hq_lt with
    ⟨c, hc, hvc⟩
  have hc_pos : 0 < c := lt_trans hR₀_pos hc.1
  have hrpow_pos : 0 < c ^ (((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hc_pos _
  have hzero : hypersphericalBesselSq (d + 2) (c ^ 2) = 0 :=
    (mul_eq_zero.mp hvc).resolve_left hrpow_pos.ne'
  exact ⟨c, hc_pos, hzero⟩

/--
Existence of a strictly positive eigenvalue `μ > 0` with `hypersphericalBesselSq (d + 2) μ = 0`
for every dimension `d ≥ 1`.
-/
theorem exists_pos_mu_zero_hypersphericalBesselSq_add_two (d : ℕ) (hd : 1 ≤ d) :
    ∃ μ : ℝ, 0 < μ ∧ hypersphericalBesselSq (d + 2) μ = 0 := by
  rcases exists_pos_zero_hypersphericalBesselSq_add_two d hd with ⟨r, hr_pos, hr_zero⟩
  exact ⟨r ^ 2, pow_pos hr_pos 2, hr_zero⟩

end SturmZerosAllDim

/-! ## Section 4: Non-Simultaneous Vanishing via Exact Weighted Lyapunov Energy -/

section NonSimultaneousVanishing

/--
**Non-Simultaneous Vanishing of `hypersphericalBesselSq d` and its Derivative (`∀ d ≥ 1`)**:
For every dimension `d ≥ 1` and every `μ > 0`, `hypersphericalBesselSq d μ` and
`deriv (hypersphericalBesselSq d) μ` cannot both vanish.

**Proof via exact weighted energy**:
Write `d = m + 1` (`m : ℕ`) and define `G(t) = t^m F(t)^2 + 4 t^(m+1) F'(t)^2`.
From `hypersphericalBesselSq_ode`, `G'(t) = m * t^(m - 1) * F(t)^2 ≥ 0` on `[0, ∞)`,
so `G` is nondecreasing on `[0, μ]`. Thus `F(μ) = 0` and `F'(μ) = 0` imply `G(μ) = 0`,
forcing `F(t) = 0` for all `t ∈ (0, μ]`, and by continuity `F(0) = 0`, contradicting `F(0) = 1`.
-/
theorem hypersphericalBesselSq_ne_zero_of_deriv_zero {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (hderiv : deriv (hypersphericalBesselSq d) μ = 0) :
    hypersphericalBesselSq d μ ≠ 0 := by
  intro hval
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let F : ℝ → ℝ := hypersphericalBesselSq (m + 1)
  have hF_smooth : ContDiff ℝ ⊤ F := contDiff_hypersphericalBesselSq (by omega)
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable le_top
  have hF'_diff : Differentiable ℝ (deriv F) := by
    have hF2 : ContDiff ℝ ((1 : ℕ) + 1) F := hF_smooth.of_le le_top
    exact (contDiff_succ_iff_deriv.mp hF2).2.2.differentiable (by norm_num)
  let G : ℝ → ℝ := fun t => t ^ m * (F t) ^ 2 + 4 * t ^ (m + 1) * (deriv F t) ^ 2
  have hG_deriv : ∀ t : ℝ, HasDerivAt G ((m : ℝ) * t ^ (m - 1) * (F t) ^ 2) t := by
    intro t
    have ht_m : HasDerivAt (fun s : ℝ => s ^ m) ((m : ℝ) * t ^ (m - 1)) t := hasDerivAt_pow m t
    have hF2 : HasDerivAt (fun s : ℝ => (F s) ^ 2) (2 * F t * deriv F t) t := by
      have h := (hasDerivAt_pow 2 (F t)).comp t (hF_diff t).hasDerivAt
      convert h using 1
      ring
    have ht_m1 : HasDerivAt (fun s : ℝ => 4 * s ^ (m + 1))
        (4 * (((m + 1 : ℕ) : ℝ) * t ^ m)) t := by
      have h := (hasDerivAt_pow (m + 1) t).const_mul (4 : ℝ)
      simpa using h
    have hF'2 : HasDerivAt (fun s : ℝ => (deriv F s) ^ 2)
        (2 * deriv F t * deriv (deriv F) t) t := by
      have h := (hasDerivAt_pow 2 (deriv F t)).comp t (hF'_diff t).hasDerivAt
      convert h using 1
      ring
    have hsum := (ht_m.mul hF2).add (ht_m1.mul hF'2)
    convert hsum using 1
    have hode := hypersphericalBesselSq_ode (d := m + 1) (by omega) t
    have hode' :
        4 * t * deriv (deriv F) t + 2 * ((m : ℝ) + 1) * deriv F t + F t = 0 := by
      simpa [F, Nat.cast_add] using hode
    rw [pow_succ t m]
    push_cast
    linear_combination -(2 * t ^ m * deriv F t) * hode'
  have hG_cont : ContinuousOn G (Set.Icc 0 μ) :=
    fun t _ => (hG_deriv t).continuousAt.continuousWithinAt
  have hG_diffOn : DifferentiableOn ℝ G (interior (Set.Icc 0 μ)) :=
    fun t _ => (hG_deriv t).differentiableAt.differentiableWithinAt
  have hG_mono : MonotoneOn G (Set.Icc 0 μ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 μ) hG_cont hG_diffOn ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hG_deriv t).deriv]
    have ht_nn : 0 ≤ t := ht.1.le
    positivity
  have hG_mu : G μ = 0 := by
    dsimp only [G, F]
    rw [hval, hderiv]
    ring
  have hF_zero_Ioo : ∀ t ∈ Set.Ioo 0 μ, F t = 0 := by
    intro t ht
    have hGt_le : G t ≤ 0 := by
      rw [← hG_mu]
      exact hG_mono (Set.Ioo_subset_Icc_self ht) (Set.right_mem_Icc.mpr hμ.le) ht.2.le
    have htm_pos : 0 < t ^ m := pow_pos ht.1 m
    have hterm2_nn : 0 ≤ 4 * t ^ (m + 1) * (deriv F t) ^ 2 := by
      have ht_nn : 0 ≤ t := ht.1.le
      positivity
    have hterm1_nn : 0 ≤ t ^ m * (F t) ^ 2 := by
      have ht_nn : 0 ≤ t := ht.1.le
      positivity
    have hterm1_zero : t ^ m * (F t) ^ 2 = 0 := by
      dsimp only [G] at hGt_le
      linarith
    have hsq_zero : (F t) ^ 2 = 0 := (mul_eq_zero.mp hterm1_zero).resolve_left htm_pos.ne'
    exact sq_eq_zero_iff.mp hsq_zero
  have h0_mem_cl : (0 : ℝ) ∈ closure (Set.Ioo 0 μ) := by
    rw [closure_Ioo hμ.ne]
    exact Set.left_mem_Icc.mpr hμ.le
  haveI : (𝓝[Set.Ioo 0 μ] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_mem_cl
  have htend_F : Tendsto F (𝓝[Set.Ioo 0 μ] 0) (𝓝 (F 0)) :=
    hF_smooth.continuous.continuousAt.continuousWithinAt
  have htend_zero : Tendsto F (𝓝[Set.Ioo 0 μ] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hF_zero_Ioo t ht).symm)
  have hF0 : F 0 = 0 := tendsto_nhds_unique htend_F htend_zero
  have hF0_one : F 0 = 1 := hypersphericalBesselSq_zero (m + 1)
  linarith

/--
Non-simultaneous vanishing of `hypersphericalBesselSq d μ` and `hypersphericalBesselSq (d + 2) μ`
for every `d ≥ 1` and every `μ > 0`.
-/
theorem hypersphericalBesselSq_ne_zero_of_add_two_zero {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (hzero : hypersphericalBesselSq (d + 2) μ = 0) :
    hypersphericalBesselSq d μ ≠ 0 := by
  refine hypersphericalBesselSq_ne_zero_of_deriv_zero hd hμ ?_
  rw [(hasDerivAt_hypersphericalBesselSq hd μ).deriv, hzero, mul_zero]

end NonSimultaneousVanishing

/-! ## Section 5: Unconditional All-Dimensional Unit-Ball Schiffer & Non-Pompeiu Theorems -/

section AllDimUnitBallWitness

/--
**Smooth All-Dimensional Unit-Ball Schiffer Witness (`∀ d ≥ 1`)**:
For every dimension `d ≥ 1`, there exist a globally smooth (`ContDiff ℝ ⊤`) radial hyperspherical-Bessel
eigenfunction `u : Euc d → ℝ` and eigenvalue `μ > 0` solving `IsSchifferOverdetermined (Metric.ball 0 1) u μ`.
-/
theorem unitBall_allDim_isSchifferOverdetermined_smooth {d : ℕ} (hd : 1 ≤ d) :
    ∃ (u : Euc d → ℝ) (μ : ℝ),
      ContDiff ℝ ⊤ u ∧ IsSchifferOverdetermined (Metric.ball (0 : Euc d) 1) u μ := by
  rcases exists_pos_mu_zero_hypersphericalBesselSq_add_two d hd with ⟨μ, hμ_pos, hμ_zero⟩
  have hF_ne : hypersphericalBesselSq d μ ≠ 0 :=
    hypersphericalBesselSq_ne_zero_of_add_two_zero hd hμ_pos hμ_zero
  let c : ℝ := (hypersphericalBesselSq d μ)⁻¹
  let g : ℝ → ℝ := fun t => c * hypersphericalBesselSq d t
  let u : Euc d → ℝ := fun x => g (μ * ‖x‖ ^ 2)
  have hu_smooth : ContDiff ℝ ⊤ u :=
    contDiff_const.mul (contDiff_hypersphericalBesselSq_radial hd μ)
  have hg_c2 : ContDiff ℝ 2 g :=
    (contDiff_const.mul (contDiff_hypersphericalBesselSq hd)).of_le le_top
  refine ⟨u, μ, hu_smooth, hμ_pos, hu_smooth.contDiffOn.of_le le_top, ?_, ?_, ?_⟩
  · intro x _
    change laplacian (fun y : Euc d => g (μ * ‖y‖ ^ 2)) x + μ * g (μ * ‖x‖ ^ 2) = 0
    rw [laplacian_radial_mul_norm_sq hg_c2 μ x]
    have hd1 : deriv g = fun t => c * deriv (hypersphericalBesselSq d) t := by
      ext t
      exact (((contDiff_hypersphericalBesselSq hd).differentiable le_top t).hasDerivAt.const_mul c).deriv
    have hd2 : ∀ t : ℝ, deriv (deriv g) t = c * deriv (deriv (hypersphericalBesselSq d)) t := by
      intro t
      rw [hd1]
      have hF'_diff : Differentiable ℝ (deriv (hypersphericalBesselSq d)) := by
        have hc2 : ContDiff ℝ ((1 : ℕ) + 1) (hypersphericalBesselSq d) :=
          (contDiff_hypersphericalBesselSq hd).of_le le_top
        exact (contDiff_succ_iff_deriv.mp hc2).2.2.differentiable (by norm_num)
      exact ((hF'_diff t).hasDerivAt.const_mul c).deriv
    set t : ℝ := μ * ‖x‖ ^ 2
    rw [hd2 t, hd1]
    dsimp only [g]
    have hode := hypersphericalBesselSq_ode hd t
    linear_combination (μ * c) * hode
  · intro x hx
    rw [frontier_ball (0 : Euc d) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    dsimp only [u, g, c]
    rw [hx, one_pow, mul_one, inv_mul_cancel₀ hF_ne]
  · intro x hx
    rw [frontier_ball (0 : Euc d) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    have hfd :
        HasFDerivAt u
          (c • fderiv ℝ (fun y : Euc d => hypersphericalBesselSq d (μ * ‖y‖ ^ 2)) x) x := by
      have h1 :
          HasFDerivAt (fun y : Euc d => hypersphericalBesselSq d (μ * ‖y‖ ^ 2))
            (fderiv ℝ (fun y : Euc d => hypersphericalBesselSq d (μ * ‖y‖ ^ 2)) x) x :=
        ((contDiff_hypersphericalBesselSq_radial hd μ).differentiable le_top x).hasFDerivAt
      simpa [u, g, smul_eq_mul] using h1.const_smul c
    rw [fderiv_hypersphericalBesselSq_radial_eq_zero hd hμ_zero hx, smul_zero] at hfd
    exact hfd.hasFDerivWithinAt

/--
**Unconditional All-Dimensional Unit-Ball Schiffer Witness (`∀ d ≥ 1`)**:
For every dimension `d ≥ 1`, the Euclidean unit ball `Metric.ball (0 : Euc d) 1` admits a solution
`(u, μ)` to the Schiffer overdetermined Neumann eigenvalue problem.
-/
theorem unitBall_allDim_isSchifferOverdetermined {d : ℕ} (hd : 1 ≤ d) :
    ∃ (u : Euc d → ℝ) (μ : ℝ),
      IsSchifferOverdetermined (Metric.ball (0 : Euc d) 1) u μ := by
  rcases unitBall_allDim_isSchifferOverdetermined_smooth hd with ⟨u, μ, _, hsch⟩
  exact ⟨u, μ, hsch⟩

/--
**Unconditional All-Dimensional Unit-Ball Non-Pompeiu Theorem (`∀ d ≥ 1`)**:
For every dimension `d ≥ 1`, the Euclidean unit ball `Metric.ball (0 : Euc d) 1` fails the
Pompeiu property (`¬ HasPompeiuProperty (Metric.ball (0 : Euc d) 1)`).
-/
theorem unitBall_allDim_not_pompeiu {d : ℕ} (hd : 1 ≤ d) :
    ¬ HasPompeiuProperty (Metric.ball (0 : Euc d) 1) :=
  target5_forward_all_open_bounded hd Metric.isOpen_ball Metric.isBounded_ball
    (unitBall_allDim_isSchifferOverdetermined hd)

/--
**Unconditional All-Dimensional (`∀ d ≥ 2`) Unit-Ball Schiffer & Non-Pompeiu Theorem**:
For every Euclidean dimension `d ≥ 2`, the open unit ball `Metric.ball (0 : Euc d) 1`:
1. is a genuine `C²` bounded domain with connected exterior (`IsC2Domain`),
2. admits a smooth Schiffer overdetermined Neumann eigenfunction `(u, μ)`, and
3. fails the Pompeiu property (`¬ HasPompeiuProperty`).
-/
theorem unitBall_allDim_schiffer_and_not_pompeiu {d : ℕ} (hd : 2 ≤ d) :
    IsC2Domain (Metric.ball (0 : Euc d) 1) ∧
    (∃ (u : Euc d → ℝ) (μ : ℝ),
      IsSchifferOverdetermined (Metric.ball (0 : Euc d) 1) u μ) ∧
    ¬ HasPompeiuProperty (Metric.ball (0 : Euc d) 1) :=
  ⟨unitBall_isC2Domain hd,
    unitBall_allDim_isSchifferOverdetermined (by omega),
    unitBall_allDim_not_pompeiu (by omega)⟩

/--
**Unconditional All-Dimensional (`∀ d ≥ 2`) Unit-Ball Fourier-Sphere Vanishing**:
For every dimension `d ≥ 2`, there exists `μ > 0` such that the Fourier transform of the
characteristic function of the unit ball vanishes identically on the frequency sphere `‖ξ‖^2 = μ`.
-/
theorem unitBall_allDim_fourierChar_sphere_zero {d : ℕ} (hd : 2 ≤ d) :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ ξ : Euc d, ‖ξ‖ ^ 2 = μ → fourierChar (Metric.ball (0 : Euc d) 1) ξ = 0 := by
  rcases unitBall_allDim_isSchifferOverdetermined (by omega : 1 ≤ d) with ⟨u, μ, hsch⟩
  exact ⟨μ, hsch.1,
    open_bounded_schiffer_implies_fourierChar_sphere_zero Metric.isOpen_ball Metric.isBounded_ball
      hsch⟩

/--
**Unconditional Target 5 Equivalence on the Unit Ball in Every Dimension `d ≥ 2`**:
For every `d ≥ 2`, the biconditional
`¬ HasPompeiuProperty (Metric.ball 0 1) ↔ ∃ u μ, IsSchifferOverdetermined (Metric.ball 0 1) u μ`
holds unconditionally.
-/
theorem unitBall_allDim_target5_both_sides {d : ℕ} (hd : 2 ≤ d) :
    ¬ HasPompeiuProperty (Metric.ball (0 : Euc d) 1) ↔
      ∃ (u : Euc d → ℝ) (μ : ℝ),
        IsSchifferOverdetermined (Metric.ball (0 : Euc d) 1) u μ :=
  ⟨fun _ => unitBall_allDim_isSchifferOverdetermined (by omega),
    target5_forward_all_open_bounded (by omega) Metric.isOpen_ball Metric.isBounded_ball⟩

end AllDimUnitBallWitness

end PompeiuMathlib
