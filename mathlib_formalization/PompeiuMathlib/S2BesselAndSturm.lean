import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# S2 Module 1: Bessel Functions, Certified First Zeros & Sturm Comparison Theorem

This module builds genuine Mathlib 4 analysis theorems over `ℝ` for the radial Bessel
eigenfunctions and ODE oscillation theory underlying the Pompeiu–Schiffer problem:

1. **Real Bessel Series `besselJ n x` & Absolute Convergence**:
   Defines `besselJ n x = ∑' m, (-1)^m / (m! (n+m)!) * (x/2)^(n + 2m)` and proves
   absolute summability (`summable_norm_besselTerm`, `summable_besselTerm`), origin values
   (`besselJ_zero_zero`, `besselJ_succ_zero`), and global continuity (`continuous_besselJ`)
   via the Weierstrass M-test on compact balls.
2. **Rigorous Tail Error Bound (`besselJ_partial_sum_err`)**:
   Proves the geometric tail domination bound
   `|J_n(x) - ∑_{m < N} besselTerm n m x| ≤ |besselTerm n N x| / (1 - r)` whenever
   `(x / 2)^2 / ((N + 1) * (n + N + 1)) ≤ r < 1`.
3. **Certified Existence of First Positive Zeros `j_{0,1}` and `j_{1,1}`**:
   Certifies `0 < J_0(2.40)`, `J_0(2.41) < 0`, `0 < J_1(3.83)`, `J_1(3.84) < 0`, and deduces
   `∃ z ∈ (2.40, 2.41), J_0(z) = 0` and `∃ z ∈ (3.83, 3.84), J_1(z) = 0` via Mathlib's
   Intermediate Value Theorem.
4. **Classical Sturm Comparison Theorem (`sturm_comparison_zero`)**:
   Proves that if `u'' + q₁ u = 0` has consecutive zeros `a < b` with `u > 0` on `(a, b)`,
   `u'(a) > 0`, `u'(b) < 0`, and `q₁ ≤ q₂` on `[a, b]` with strict inequality at some
   `t₀ ∈ (a, b)`, then every solution `v` of `v'' + q₂ v = 0` has a zero in `(a, b)`.

## References
- G. N. Watson, *A Treatise on the Theory of Bessel Functions* (2nd ed., Cambridge Univ. Press,
  1944), Ch. II (§2.1) & Ch. XV (§15.2–15.3).
- C. Sturm, *Mémoire sur les équations différentielles linéaires du second ordre*,
  J. Math. Pures Appl. 1 (1836), 106–186.
- M. Abramowitz & I. A. Stegun, *Handbook of Mathematical Functions* (NBS, 1964), §9.1 & §9.5.

## Honest Scope Note (Open S2 PDE Work)
This module establishes genuine 1D Bessel series, certified real zeros, and the 1D Sturm
comparison theorem. Full multi-dimensional spherical harmonic / radial Bessel separation of
variables on `B(0, R) ⊂ ℝ^d`, uniqueness/simplicity of all positive zeros `j_{ν,k}` for real
orders `ν`, and multi-dimensional PDE spectral theory remain open S2 formalization work.

All theorems in this file are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Topology
open scoped BigOperators

/-! ## 1. Real Bessel Series Definition, Convergence & Continuity -/

/-- The `m`-th term of the power series for the Bessel function of the first kind `J_n(x)`. -/
noncomputable def besselTerm (n m : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))) * (x / 2) ^ (n + 2 * m)

/-- Bessel function of the first kind `J_n(x)` of integer order `n : ℕ` on `ℝ`. -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, besselTerm n m x

/-- Pointwise norm upper bound comparing `‖besselTerm n m x‖` against an exponential series term. -/
theorem norm_besselTerm_le_exp_term (n m : ℕ) {x R : ℝ} (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖besselTerm n m x‖ ≤ (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
  have hx2 : |x / 2| ≤ R / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.norm_eq_abs] at hx
    linarith
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnm_ge : (1 : ℝ) ≤ ((n + m).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (n + m))
  have hnm_pos : (0 : ℝ) < ((n + m).factorial : ℝ) := lt_of_lt_of_le zero_lt_one hnm_ge
  have hnorm : ‖besselTerm n m x‖ =
      |x / 2| ^ (n + 2 * m) / ((m.factorial : ℝ) * ((n + m).factorial : ℝ)) := by
    unfold besselTerm
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (mul_pos hm_pos hnm_pos), abs_pow, one_div, mul_comm, ← div_eq_mul_inv]
  rw [hnorm]
  have hpow : |x / 2| ^ (n + 2 * m) ≤ (R / 2) ^ n * ((R / 2) ^ 2) ^ m := by
    rw [pow_add, pow_mul]
    have h1 : |x / 2| ^ n ≤ (R / 2) ^ n := pow_le_pow_left₀ (abs_nonneg _) hx2 n
    have h2 : (|x / 2| ^ 2) ^ m ≤ ((R / 2) ^ 2) ^ m :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hx2 2) m
    exact mul_le_mul h1 h2 (pow_nonneg (sq_nonneg _) m) (pow_nonneg (by linarith) n)
  have hden : (m.factorial : ℝ) ≤ (m.factorial : ℝ) * ((n + m).factorial : ℝ) :=
    le_mul_of_one_le_right hm_pos.le hnm_ge
  calc
    |x / 2| ^ (n + 2 * m) / ((m.factorial : ℝ) * ((n + m).factorial : ℝ))
        ≤ |x / 2| ^ (n + 2 * m) / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) hm_pos hden
    _ ≤ ((R / 2) ^ n * ((R / 2) ^ 2) ^ m) / (m.factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow hm_pos.le
    _ = (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by ring

/-- The Bessel power series is absolutely summable for every order `n : ℕ` and every `x : ℝ`. -/
theorem summable_norm_besselTerm (n : ℕ) (x : ℝ) :
    Summable (fun m : ℕ => ‖besselTerm n m x‖) := by
  have hdom : Summable (fun m : ℕ =>
      (‖x‖ / 2) ^ n * (((‖x‖ / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((‖x‖ / 2) ^ 2)).mul_left ((‖x‖ / 2) ^ n)
  exact Summable.of_nonneg_of_le (fun m => norm_nonneg _)
    (fun m => norm_besselTerm_le_exp_term n m (norm_nonneg x) le_rfl) hdom

/-- The Bessel power series is summable for every order `n : ℕ` and every `x : ℝ`. -/
theorem summable_besselTerm (n : ℕ) (x : ℝ) :
    Summable (fun m : ℕ => besselTerm n m x) :=
  (summable_norm_besselTerm n x).of_norm

/-- Value at the origin for order `0`: `J_0(0) = 1`. -/
theorem besselJ_zero_zero : besselJ 0 0 = 1 := by
  unfold besselJ
  rw [tsum_eq_single 0]
  · simp [besselTerm]
  · intro m hm
    unfold besselTerm
    have hpos : 0 + 2 * m ≠ 0 := by omega
    rw [zero_div, zero_pow hpos, mul_zero]

/-- Value at the origin for positive orders `n + 1`: `J_{n+1}(0) = 0`. -/
theorem besselJ_succ_zero (n : ℕ) : besselJ (n + 1) 0 = 0 := by
  unfold besselJ
  have hzero : ∀ m : ℕ, besselTerm (n + 1) m 0 = 0 := by
    intro m
    unfold besselTerm
    have hpos : n + 1 + 2 * m ≠ 0 := by omega
    simp [zero_div, zero_pow hpos]
  simp [hzero]

/-- Global continuity of `J_n : ℝ → ℝ` proved via the Weierstrass M-test on compact balls. -/
theorem continuous_besselJ (n : ℕ) : Continuous (besselJ n) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set R : ℝ := ‖x₀‖ + 1
  have hR : 0 ≤ R := by positivity
  have hsum : Summable (fun m : ℕ =>
      (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left ((R / 2) ^ n)
  have hcont_term : ∀ m : ℕ, ContinuousOn (fun x : ℝ => besselTerm n m x) (Metric.closedBall 0 R) := by
    intro m
    unfold besselTerm
    exact ((continuous_const.mul ((continuous_id.div_const 2).pow (n + 2 * m)))).continuousOn
  have hbound : ∀ (m : ℕ) (x : ℝ), x ∈ Metric.closedBall (0 : ℝ) R →
      ‖besselTerm n m x‖ ≤ (R / 2) ^ n * (((R / 2) ^ 2) ^ m / (m.factorial : ℝ)) := by
    intro m x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact norm_besselTerm_le_exp_term n m hR hx
  have hcontOn : ContinuousOn (besselJ n) (Metric.closedBall (0 : ℝ) R) :=
    continuousOn_tsum hcont_term hsum hbound
  have hmem : Metric.closedBall (0 : ℝ) R ∈ 𝓝 x₀ := by
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (x := x₀) ?_) Metric.ball_subset_closedBall
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [R]
    linarith
  exact hcontOn.continuousAt hmem

/-! ## 2. Rigorous Geometric Tail Error Bound for `besselJ` -/

/-- Exact ratio identity between consecutive terms of the Bessel series. -/
theorem abs_besselTerm_succ (n m : ℕ) (x : ℝ) :
    |besselTerm n (m + 1) x| =
      |besselTerm n m x| *
        ((x / 2) ^ 2 / (((m + 1 : ℕ) : ℝ) * ((n + m + 1 : ℕ) : ℝ))) := by
  unfold besselTerm
  have h1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have h2 : (n + (m + 1)).factorial = (n + m + 1) * (n + m).factorial := by
    rw [← Nat.add_assoc]
    exact Nat.factorial_succ (n + m)
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hnm_pos : (0 : ℝ) < ((n + m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + m))
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hnm1_pos : (0 : ℝ) < (n : ℝ) + (m : ℝ) + 1 := by positivity
  have hpow : (x / 2) ^ (n + 2 * (m + 1)) = (x / 2) ^ (n + 2 * m) * (x / 2) ^ 2 := by
    rw [← pow_add]
    have hexp : n + 2 * (m + 1) = n + 2 * m + 2 := by omega
    rw [hexp]
  rw [h1, h2, hpow]
  push_cast
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  rw [abs_of_pos hm_pos, abs_of_pos hnm_pos, abs_of_pos hm1_pos, abs_of_pos hnm1_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : (|x| / 2) ^ 2 = (x / 2) ^ 2 := by rw [div_pow, sq_abs, ← div_pow]
  rw [hsq]
  field_simp
  left
  ring

/-- Inductive geometric decay bound for the tail terms `besselTerm n (N + k) x`. -/
theorem abs_besselTerm_add_le {n N : ℕ} {x r : ℝ}
    (hbound : (x / 2) ^ 2 / (((N + 1 : ℕ) : ℝ) * ((n + N + 1 : ℕ) : ℝ)) ≤ r) :
    ∀ k : ℕ, |besselTerm n (N + k) x| ≤ |besselTerm n N x| * r ^ k := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : |besselTerm n (N + k + 1) x| ≤ |besselTerm n (N + k) x| * r := by
      rw [abs_besselTerm_succ]
      have hden_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) * ((n + N + 1 : ℕ) : ℝ) := by positivity
      have hden_le :
          ((N + 1 : ℕ) : ℝ) * ((n + N + 1 : ℕ) : ℝ) ≤
            ((N + k + 1 : ℕ) : ℝ) * ((n + (N + k) + 1 : ℕ) : ℝ) := by
        apply mul_le_mul
        · exact_mod_cast (by omega : N + 1 ≤ N + k + 1)
        · exact_mod_cast (by omega : n + N + 1 ≤ n + (N + k) + 1)
        · positivity
        · positivity
      have hratio :
          (x / 2) ^ 2 / (((N + k + 1 : ℕ) : ℝ) * ((n + (N + k) + 1 : ℕ) : ℝ)) ≤ r :=
        le_trans (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le) hbound
      exact mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
    have hr0 : 0 ≤ r := le_trans (div_nonneg (sq_nonneg _) (by positivity)) hbound
    calc
      |besselTerm n (N + (k + 1)) x|
          = |besselTerm n (N + k + 1) x| := by rw [Nat.add_assoc]
      _ ≤ |besselTerm n (N + k) x| * r := hstep
      _ ≤ (|besselTerm n N x| * r ^ k) * r := mul_le_mul_of_nonneg_right ih hr0
      _ = |besselTerm n N x| * r ^ (k + 1) := by rw [pow_succ, mul_assoc]

/--
**Rigorous Tail Error Bound for `besselJ`**:
If `(x / 2)^2 / ((N + 1) * (n + N + 1)) ≤ r` with `0 ≤ r < 1`, then the truncation error of the
`N`-term partial sum of `J_n(x)` is bounded by `|besselTerm n N x| / (1 - r)`.
-/
theorem besselJ_partial_sum_err {n N : ℕ} {x r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : (x / 2) ^ 2 / (((N + 1 : ℕ) : ℝ) * ((n + N + 1 : ℕ) : ℝ)) ≤ r) :
    |besselJ n x - ∑ m ∈ Finset.range N, besselTerm n m x| ≤
      |besselTerm n N x| / (1 - r) := by
  have hsplit := sum_add_tsum_nat_add N (summable_besselTerm n x)
  have hdiff :
      besselJ n x - ∑ m ∈ Finset.range N, besselTerm n m x =
        ∑' k : ℕ, besselTerm n (k + N) x := by
    unfold besselJ
    linarith
  rw [hdiff]
  have hsum_norm_shift : Summable (fun k : ℕ => ‖besselTerm n (k + N) x‖) :=
    (summable_norm_besselTerm n x).comp_injective (add_left_injective N)
  have hsum_geom : Summable (fun k : ℕ => |besselTerm n N x| * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left |besselTerm n N x|
  calc
    |∑' k : ℕ, besselTerm n (k + N) x|
        = ‖∑' k : ℕ, besselTerm n (k + N) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖besselTerm n (k + N) x‖ := norm_tsum_le_tsum_norm hsum_norm_shift
    _ ≤ ∑' k : ℕ, |besselTerm n N x| * r ^ k := by
          refine tsum_le_tsum (fun k => ?_) hsum_norm_shift hsum_geom
          rw [Real.norm_eq_abs, Nat.add_comm]
          exact abs_besselTerm_add_le hbound k
    _ = |besselTerm n N x| * ∑' k : ℕ, r ^ k := tsum_mul_left
    _ = |besselTerm n N x| * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
    _ = |besselTerm n N x| / (1 - r) := by rw [div_eq_mul_inv]

/-! ## 3. Certified Existence of First Positive Zeros `j_{0,1}` and `j_{1,1}` -/

/-- Certified lower bound `J_0(2.40) > 0` via 6-term truncation and geometric tail bound (`r = 1/4`). -/
theorem besselJ_zero_pos_at_240 : 0 < besselJ 0 (240 / 100 : ℝ) := by
  have herr := besselJ_partial_sum_err (n := 0) (N := 6) (x := (240 / 100 : ℝ)) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hlow : (0 : ℝ) <
      (∑ m ∈ Finset.range 6, besselTerm 0 m (240 / 100 : ℝ)) -
        |besselTerm 0 6 (240 / 100 : ℝ)| / (1 - (1 / 4 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
      Nat.factorial]
    norm_num
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h1 := (abs_sub_le_iff.mp herr).2
  linarith

/-- Certified upper bound `J_0(2.41) < 0` via 6-term truncation and geometric tail bound (`r = 1/4`). -/
theorem besselJ_zero_neg_at_241 : besselJ 0 (241 / 100 : ℝ) < 0 := by
  have herr := besselJ_partial_sum_err (n := 0) (N := 6) (x := (241 / 100 : ℝ)) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hhigh :
      (∑ m ∈ Finset.range 6, besselTerm 0 m (241 / 100 : ℝ)) +
        |besselTerm 0 6 (241 / 100 : ℝ)| / (1 - (1 / 4 : ℝ)) < 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
      Nat.factorial]
    norm_num
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h1 := (abs_sub_le_iff.mp herr).1
  linarith

/-- Certified existence of the first positive zero `j_{0,1} ∈ (2.40, 2.41)` of `J_0` over `ℝ`. -/
theorem exists_besselJ0_first_zero :
    ∃ z ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100 : ℝ), besselJ 0 z = 0 := by
  have hab : (240 / 100 : ℝ) ≤ 241 / 100 := by norm_num
  have hpos := besselJ_zero_pos_at_240
  have hneg := besselJ_zero_neg_at_241
  have hmem : (0 : ℝ) ∈ Set.Icc (besselJ 0 (241 / 100 : ℝ)) (besselJ 0 (240 / 100 : ℝ)) :=
    ⟨hneg.le, hpos.le⟩
  rcases intermediate_value_Icc' hab (continuous_besselJ 0).continuousOn hmem with ⟨z, hz, hfz⟩
  refine ⟨z, ⟨?_, ?_⟩, hfz⟩
  · refine lt_of_le_of_ne hz.1 ?_
    intro heq
    rw [heq, hfz] at hpos
    exact lt_irrefl 0 hpos
  · refine lt_of_le_of_ne hz.2 ?_
    intro heq
    rw [← heq, hfz] at hneg
    exact lt_irrefl 0 hneg

/-- Certified lower bound `J_1(3.83) > 0` via 8-term truncation and geometric tail bound (`r = 1/4`). -/
theorem besselJ_one_pos_at_383 : 0 < besselJ 1 (383 / 100 : ℝ) := by
  have herr := besselJ_partial_sum_err (n := 1) (N := 8) (x := (383 / 100 : ℝ)) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hlow : (0 : ℝ) <
      (∑ m ∈ Finset.range 8, besselTerm 1 m (383 / 100 : ℝ)) -
        |besselTerm 1 8 (383 / 100 : ℝ)| / (1 - (1 / 4 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
      Nat.factorial]
    norm_num
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h1 := (abs_sub_le_iff.mp herr).2
  linarith

/-- Certified upper bound `J_1(3.84) < 0` via 8-term truncation and geometric tail bound (`r = 1/4`). -/
theorem besselJ_one_neg_at_384 : besselJ 1 (384 / 100 : ℝ) < 0 := by
  have herr := besselJ_partial_sum_err (n := 1) (N := 8) (x := (384 / 100 : ℝ)) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hhigh :
      (∑ m ∈ Finset.range 8, besselTerm 1 m (384 / 100 : ℝ)) +
        |besselTerm 1 8 (384 / 100 : ℝ)| / (1 - (1 / 4 : ℝ)) < 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
      Nat.factorial]
    norm_num
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h1 := (abs_sub_le_iff.mp herr).1
  linarith

/-- Certified existence of the first positive zero `j_{1,1} ∈ (3.83, 3.84)` of `J_1` over `ℝ`. -/
theorem exists_besselJ1_first_zero :
    ∃ z ∈ Set.Ioo (383 / 100 : ℝ) (384 / 100 : ℝ), besselJ 1 z = 0 := by
  have hab : (383 / 100 : ℝ) ≤ 384 / 100 := by norm_num
  have hpos := besselJ_one_pos_at_383
  have hneg := besselJ_one_neg_at_384
  have hmem : (0 : ℝ) ∈ Set.Icc (besselJ 1 (384 / 100 : ℝ)) (besselJ 1 (383 / 100 : ℝ)) :=
    ⟨hneg.le, hpos.le⟩
  rcases intermediate_value_Icc' hab (continuous_besselJ 1).continuousOn hmem with ⟨z, hz, hfz⟩
  refine ⟨z, ⟨?_, ?_⟩, hfz⟩
  · refine lt_of_le_of_ne hz.1 ?_
    intro heq
    rw [heq, hfz] at hpos
    exact lt_irrefl 0 hpos
  · refine lt_of_le_of_ne hz.2 ?_
    intro heq
    rw [← heq, hfz] at hneg
    exact lt_irrefl 0 hneg

/-! ## 4. Classical Sturm Comparison Theorem (`sturm_comparison_zero`) -/

private lemma sturm_comparison_pos_contradiction
    {a b : ℝ} (hab : a < b)
    {u u' v v' q₁ q₂ : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc a b, HasDerivAt u' (-q₁ t * u t) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Set.Icc a b, HasDerivAt v' (-q₂ t * v t) t)
    (hua : u a = 0) (hub : u b = 0)
    (hu_pos : ∀ t ∈ Set.Ioo a b, 0 < u t)
    (hu'a : 0 < u' a) (hu'b : u' b < 0)
    (hq_le : ∀ t ∈ Set.Icc a b, q₁ t ≤ q₂ t)
    (hq_lt : ∃ t₀ ∈ Set.Ioo a b, q₁ t₀ < q₂ t₀)
    (hv_pos : ∀ t ∈ Set.Ioo a b, 0 < v t) :
    False := by
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    fun t ht => (hv t ht).continuousAt.continuousWithinAt
  -- By continuity of v on [a, b] and v > 0 on (a, b), we have v(a) ≥ 0 and v(b) ≥ 0.
  have hva : 0 ≤ v a := by
    have hcl : a ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact Set.left_mem_Icc.mpr hab.le
    haveI : (𝓝[Set.Ioo a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htend : Tendsto v (𝓝[Set.Ioo a b] a) (𝓝 (v a)) :=
      (hv_cont a (Set.left_mem_Icc.mpr hab.le)).mono_left
        (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => (hv_pos t ht).le)
  have hvb : 0 ≤ v b := by
    have hcl : b ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact Set.right_mem_Icc.mpr hab.le
    haveI : (𝓝[Set.Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have htend : Tendsto v (𝓝[Set.Ioo a b] b) (𝓝 (v b)) :=
      (hv_cont b (Set.right_mem_Icc.mpr hab.le)).mono_left
        (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun t ht => (hv_pos t ht).le)
  -- Define the Wronskian W(t) = u'(t) v(t) - u(t) v'(t).
  let W : ℝ → ℝ := fun t => u' t * v t - u t * v' t
  have hW_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt W ((q₂ t - q₁ t) * u t * v t) t := by
    intro t ht
    have h1 := ((hu' t ht).mul (hv t ht)).sub ((hu t ht).mul (hv' t ht))
    convert h1 using 1
    ring
  have hW_cont : ContinuousOn W (Set.Icc a b) :=
    fun t ht => (hW_deriv t ht).continuousAt.continuousWithinAt
  have hW_diff : DifferentiableOn ℝ W (interior (Set.Icc a b)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact (hW_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  have hW_mono : MonotoneOn W (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hW_cont hW_diff ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hW_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
    have hq : 0 ≤ q₂ t - q₁ t := sub_nonneg.mpr (hq_le t (Set.Ioo_subset_Icc_self ht))
    exact mul_nonneg (mul_nonneg hq (hu_pos t ht).le) (hv_pos t ht).le
  -- Strictly positive derivative at t₀ ∈ (a, b) yields t₁ ∈ (t₀, b) with W(t₀) < W(t₁).
  rcases hq_lt with ⟨t₀, ht₀, hq₀⟩
  have hd_pos : 0 < (q₂ t₀ - q₁ t₀) * u t₀ * v t₀ :=
    mul_pos (mul_pos (sub_pos.mpr hq₀) (hu_pos t₀ ht₀)) (hv_pos t₀ ht₀)
  have htend_slope :
      Tendsto (fun t => (t - t₀)⁻¹ * (W t - W t₀)) (𝓝[>] t₀)
        (𝓝 ((q₂ t₀ - q₁ t₀) * u t₀ * v t₀)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (hW_deriv t₀ (Set.Ioo_subset_Icc_self ht₀))).mono_left
      (nhdsWithin_mono t₀ (fun t (ht : t₀ < t) => ne_of_gt ht))
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using h
  have hEv1 : ∀ᶠ t in 𝓝[>] t₀, 0 < (t - t₀)⁻¹ * (W t - W t₀) :=
    htend_slope.eventually (Ioi_mem_nhds hd_pos)
  have hEv2 : ∀ᶠ t in 𝓝[>] t₀, t ∈ Set.Ioo t₀ b := by
    have hopen : IsOpen (Set.Iio b) := isOpen_Iio
    have hmem : Set.Iio b ∈ 𝓝 t₀ := hopen.mem_nhds ht₀.2
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht2
    exact ⟨ht2, ht1⟩
  rcases (hEv1.and hEv2).exists with ⟨t₁, hslope_pos, ht₁⟩
  have hW_lt : W t₀ < W t₁ := by
    have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht₁.1
    have hmul : 0 < (t₁ - t₀) * ((t₁ - t₀)⁻¹ * (W t₁ - W t₀)) := mul_pos hdt hslope_pos
    rw [← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul] at hmul
    linarith
  have hW_ab : W a < W b :=
    lt_of_le_of_lt
      (hW_mono (Set.left_mem_Icc.mpr hab.le) (Set.Ioo_subset_Icc_self ht₀) ht₀.1.le)
      (lt_of_lt_of_le hW_lt
        (hW_mono ⟨ht₀.1.le.trans ht₁.1.le, ht₁.2.le⟩ (Set.right_mem_Icc.mpr hab.le) ht₁.2.le))
  have hWa_nonneg : 0 ≤ W a := by
    simp only [W, hua, zero_mul, sub_zero]
    exact mul_nonneg hu'a.le hva
  have hWb_nonpos : W b ≤ 0 := by
    simp only [W, hub, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hu'b.le hvb
  linarith

/--
**Classical Sturm Comparison Theorem (`sturm_comparison_zero`)**:
If `u` solves `u'' + q₁ u = 0` on `[a, b]` (`a < b`) with `u(a) = u(b) = 0`, `u > 0` on `(a, b)`,
`u'(a) > 0`, `u'(b) < 0`, and `v` solves `v'' + q₂ v = 0` on `[a, b]` with `q₁ ≤ q₂` on `[a, b]`
and `q₁(t₀) < q₂(t₀)` for some `t₀ ∈ (a, b)`, then `v` vanishes at some interior point
`c ∈ (a, b)`.
-/
theorem sturm_comparison_zero
    {a b : ℝ} (hab : a < b)
    {u u' v v' q₁ q₂ : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Icc a b, HasDerivAt u' (-q₁ t * u t) t)
    (hv : ∀ t ∈ Set.Icc a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Set.Icc a b, HasDerivAt v' (-q₂ t * v t) t)
    (hua : u a = 0) (hub : u b = 0)
    (hu_pos : ∀ t ∈ Set.Ioo a b, 0 < u t)
    (hu'a : 0 < u' a) (hu'b : u' b < 0)
    (hq_le : ∀ t ∈ Set.Icc a b, q₁ t ≤ q₂ t)
    (hq_lt : ∃ t₀ ∈ Set.Ioo a b, q₁ t₀ < q₂ t₀) :
    ∃ c ∈ Set.Ioo a b, v c = 0 := by
  by_contra hno
  push_neg at hno
  have hv_cont : ContinuousOn v (Set.Ioo a b) :=
    fun t ht => (hv t (Set.Ioo_subset_Icc_self ht)).continuousAt.continuousWithinAt
  -- Since (a, b) is nonempty and connected, a nonvanishing continuous function has constant sign.
  rcases hq_lt with ⟨t₀, ht₀, hq₀⟩
  have hconst_sign : (∀ t ∈ Set.Ioo a b, 0 < v t) ∨ (∀ t ∈ Set.Ioo a b, v t < 0) := by
    rcases lt_or_gt_of_ne (hno t₀ ht₀) with hneg0 | hpos0
    · right
      intro t ht
      rcases lt_or_gt_of_ne (hno t ht) with hneg | hpos
      · exact hneg
      · exfalso
        have hzero : ∃ c ∈ Set.Ioo a b, v c = 0 := by
          rcases le_total t₀ t with hle | hle
          · have hsub : Set.Icc t₀ t ⊆ Set.Ioo a b := fun s hs =>
              ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
            rcases intermediate_value_Icc hle (hv_cont.mono hsub) ⟨hneg0.le, hpos.le⟩ with
              ⟨c, hc, hvc⟩
            exact ⟨c, hsub hc, hvc⟩
          · have hsub : Set.Icc t t₀ ⊆ Set.Ioo a b := fun s hs =>
              ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩
            rcases intermediate_value_Icc' hle (hv_cont.mono hsub) ⟨hneg0.le, hpos.le⟩ with
              ⟨c, hc, hvc⟩
            exact ⟨c, hsub hc, hvc⟩
        rcases hzero with ⟨c, hc, hvc⟩
        exact hno c hc hvc
    · left
      intro t ht
      rcases lt_or_gt_of_ne (hno t ht) with hneg | hpos
      · exfalso
        have hzero : ∃ c ∈ Set.Ioo a b, v c = 0 := by
          rcases le_total t₀ t with hle | hle
          · have hsub : Set.Icc t₀ t ⊆ Set.Ioo a b := fun s hs =>
              ⟨lt_of_lt_of_le ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩
            rcases intermediate_value_Icc' hle (hv_cont.mono hsub) ⟨hneg.le, hpos0.le⟩ with
              ⟨c, hc, hvc⟩
            exact ⟨c, hsub hc, hvc⟩
          · have hsub : Set.Icc t t₀ ⊆ Set.Ioo a b := fun s hs =>
              ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀.2⟩
            rcases intermediate_value_Icc hle (hv_cont.mono hsub) ⟨hneg.le, hpos0.le⟩ with
              ⟨c, hc, hvc⟩
            exact ⟨c, hsub hc, hvc⟩
        rcases hzero with ⟨c, hc, hvc⟩
        exact hno c hc hvc
      · exact hpos
  rcases hconst_sign with hv_pos | hv_neg
  · exact sturm_comparison_pos_contradiction hab hu hu' hv hv' hua hub hu_pos hu'a hu'b
      hq_le ⟨t₀, ht₀, hq₀⟩ hv_pos
  · refine sturm_comparison_pos_contradiction hab hu hu'
      (v := fun t => -v t) (v' := fun t => -v' t)
      (fun t ht => (hv t ht).neg)
      (fun t ht => by
        simpa [mul_neg, neg_neg] using (hv' t ht).neg)
      hua hub hu_pos hu'a hu'b hq_le ⟨t₀, ht₀, hq₀⟩
      (fun t ht => neg_pos.mpr (hv_neg t ht))

end PompeiuMathlib
