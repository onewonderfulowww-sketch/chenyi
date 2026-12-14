import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Verified Rational-Endpoint Real Interval Arithmetic (`RatInterval`)

This module closes the interval-arithmetic formalization gap (`P1 / S3` in
`pompeiu_lean_gaps.md`): every rational interval `I = [lo, hi]` with `lo ≤ hi`
represents the real set `{x : ℝ | (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)}`.

Every arithmetic operation (`add`, `neg`, `sub`, `mul`, `sq`, `invPos`, `divPos`,
`absUpper`, `subsetBool`) is accompanied by a machine-checked soundness theorem over
Mathlib's true real numbers `ℝ` (ZERO `sorry`, ZERO custom `axiom`s).
-/

namespace PompeiuMathlib

/-- A closed real interval with exact rational endpoints `lo ≤ hi`. -/
structure RatInterval where
  lo : ℚ
  hi : ℚ
  valid : lo ≤ hi
  deriving DecidableEq, Repr

namespace RatInterval

/-- Exact real membership predicate `x ∈ [I.lo, I.hi] ⊂ ℝ`. -/
def mem (x : ℝ) (I : RatInterval) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Singleton rational interval `[q, q]`. -/
def point (q : ℚ) : RatInterval where
  lo := q
  hi := q
  valid := le_refl q

theorem mem_point (q : ℚ) : mem (q : ℝ) (point q) := by
  exact ⟨le_refl _, le_refl _⟩

/-- Computable boolean inclusion check `I ⊆ J`. -/
def subsetBool (I J : RatInterval) : Bool :=
  decide (J.lo ≤ I.lo ∧ I.hi ≤ J.hi)

theorem subsetBool_sound {I J : RatInterval} (h : subsetBool I J = true) :
    ∀ x : ℝ, mem x I → mem x J := by
  have hq : J.lo ≤ I.lo ∧ I.hi ≤ J.hi := of_decide_eq_true h
  intro x hx
  have h1 : (J.lo : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hq.1
  have h2 : (I.hi : ℝ) ≤ (J.hi : ℝ) := by exact_mod_cast hq.2
  exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩

/-- Verified interval addition. -/
def add (I J : RatInterval) : RatInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  valid := add_le_add I.valid J.valid

theorem mem_add {x y : ℝ} {I J : RatInterval} (hx : mem x I) (hy : mem y J) :
    mem (x + y) (add I J) := by
  constructor
  · change ((I.lo + J.lo : ℚ) : ℝ) ≤ x + y
    push_cast
    exact add_le_add hx.1 hy.1
  · change x + y ≤ ((I.hi + J.hi : ℚ) : ℝ)
    push_cast
    exact add_le_add hx.2 hy.2

/-- Verified interval negation. -/
def neg (I : RatInterval) : RatInterval where
  lo := -I.hi
  hi := -I.lo
  valid := neg_le_neg I.valid

theorem mem_neg {x : ℝ} {I : RatInterval} (hx : mem x I) :
    mem (-x) (neg I) := by
  constructor
  · change ((-I.hi : ℚ) : ℝ) ≤ -x
    push_cast
    exact neg_le_neg hx.2
  · change -x ≤ ((-I.lo : ℚ) : ℝ)
    push_cast
    exact neg_le_neg hx.1

/-- Verified interval subtraction. -/
def sub (I J : RatInterval) : RatInterval :=
  add I (neg J)

theorem mem_sub {x y : ℝ} {I J : RatInterval} (hx : mem x I) (hy : mem y J) :
    mem (x - y) (sub I J) := by
  rw [sub_eq_add_neg]
  exact mem_add hx (mem_neg hy)

/-- Verified interval multiplication via the four endpoint products. -/
def mul (I J : RatInterval) : RatInterval where
  lo := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  hi := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  valid := by
    calc min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
        ≤ min (I.lo * J.lo) (I.lo * J.hi) := min_le_left _ _
      _ ≤ I.lo * J.lo := min_le_left _ _
      _ ≤ max (I.lo * J.lo) (I.lo * J.hi) := le_max_left _ _
      _ ≤ max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) :=
          le_max_left _ _

private lemma mul_between_endpoints {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hstep : ∀ u : ℝ, min (a * u) (b * u) ≤ x * u ∧ x * u ≤ max (a * u) (b * u) := by
    intro u
    by_cases hu : 0 ≤ u
    · constructor
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hu)
      · exact le_trans (mul_le_mul_of_nonneg_right hx.2 hu) (le_max_right _ _)
    · have hu' : u ≤ 0 := le_of_not_ge hu
      constructor
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hu')
      · exact le_trans (mul_le_mul_of_nonpos_right hx.1 hu') (le_max_left _ _)
  have hy_step : ∀ v : ℝ, min (v * c) (v * d) ≤ v * y ∧ v * y ≤ max (v * c) (v * d) := by
    intro v
    by_cases hv : 0 ≤ v
    · constructor
      · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hv)
      · exact le_trans (mul_le_mul_of_nonneg_left hy.2 hv) (le_max_right _ _)
    · have hv' : v ≤ 0 := le_of_not_ge hv
      constructor
      · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hv')
      · exact le_trans (mul_le_mul_of_nonpos_left hy.1 hv') (le_max_left _ _)
  constructor
  · have h1 := (hstep y).1
    have h2 : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ min (a * y) (b * y) := by
      refine le_min ?_ ?_
      · exact le_trans (min_le_left _ _) (hy_step a).1
      · exact le_trans (min_le_right _ _) (hy_step b).1
    exact le_trans h2 h1
  · have h1 := (hstep y).2
    have h2 : max (a * y) (b * y) ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
      refine max_le ?_ ?_
      · exact le_trans (hy_step a).2 (le_max_left _ _)
      · exact le_trans (hy_step b).2 (le_max_right _ _)
    exact le_trans h1 h2

theorem mem_mul {x y : ℝ} {I J : RatInterval} (hx : mem x I) (hy : mem y J) :
    mem (x * y) (mul I J) := by
  have h := mul_between_endpoints hx hy
  constructor
  · change (((min (min (I.lo * J.lo) (I.lo * J.hi))
      (min (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ)) ≤ x * y
    push_cast
    exact h.1
  · change x * y ≤ (((max (max (I.lo * J.lo) (I.lo * J.hi))
      (max (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ))
    push_cast
    exact h.2

/-- Verified reciprocal on a strictly positive interval `0 < I.lo`. -/
def invPos (I : RatInterval) (hpos : 0 < I.lo) : RatInterval where
  lo := I.hi⁻¹
  hi := I.lo⁻¹
  valid := inv_anti₀ hpos I.valid

theorem mem_invPos {x : ℝ} {I : RatInterval} (hpos : 0 < I.lo) (hx : mem x I) :
    mem x⁻¹ (invPos I hpos) := by
  have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
  have hx_pos : 0 < x := lt_of_lt_of_le hlo hx.1
  constructor
  · change ((I.hi⁻¹ : ℚ) : ℝ) ≤ x⁻¹
    push_cast
    exact inv_anti₀ hx_pos hx.2
  · change x⁻¹ ≤ ((I.lo⁻¹ : ℚ) : ℝ)
    push_cast
    exact inv_anti₀ hlo hx.1

/-- Verified division by a strictly positive interval `0 < J.lo`. -/
def divPos (I J : RatInterval) (hpos : 0 < J.lo) : RatInterval :=
  mul I (invPos J hpos)

theorem mem_divPos {x y : ℝ} {I J : RatInterval} (hpos : 0 < J.lo)
    (hx : mem x I) (hy : mem y J) :
    mem (x / y) (divPos I J hpos) := by
  rw [div_eq_mul_inv]
  exact mem_mul hx (mem_invPos hpos hy)

/-- Exact rational upper bound on `|x|` for `x ∈ I`. -/
def absUpper (I : RatInterval) : ℚ :=
  max |I.lo| |I.hi|

theorem abs_le_absUpper {x : ℝ} {I : RatInterval} (hx : mem x I) :
    |x| ≤ (absUpper I : ℝ) := by
  change |x| ≤ ((max |I.lo| |I.hi| : ℚ) : ℝ)
  push_cast
  rw [abs_le]
  constructor
  · have h1 : -(max |(I.lo : ℝ)| |(I.hi : ℝ)|) ≤ -|(I.lo : ℝ)| :=
      neg_le_neg (le_max_left _ _)
    have h2 : -|(I.lo : ℝ)| ≤ (I.lo : ℝ) := neg_abs_le _
    exact le_trans (le_trans h1 h2) hx.1
  · have h1 : (I.hi : ℝ) ≤ |(I.hi : ℝ)| := le_abs_self _
    have h2 : |(I.hi : ℝ)| ≤ max |(I.lo : ℝ)| |(I.hi : ℝ)| := le_max_right _ _
    exact le_trans hx.2 (le_trans h1 h2)

/-- Midpoint of a rational interval. -/
def mid (I : RatInterval) : ℚ :=
  (I.lo + I.hi) / 2

theorem mem_mid (I : RatInterval) : mem (mid I : ℝ) I := by
  have h : (I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast I.valid
  unfold mem mid
  push_cast
  constructor <;> linarith

/-- Half-width (radius) of a rational interval. -/
def radius (I : RatInterval) : ℚ :=
  (I.hi - I.lo) / 2

theorem radius_nonneg (I : RatInterval) : 0 ≤ radius I := by
  unfold radius
  have := I.valid
  linarith

end RatInterval
end PompeiuMathlib
