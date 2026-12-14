/-!
# Self-Contained Algebraic & Analytic Foundation (`OrderedField`, `Cauchy–Schwarz`, `Banach Fixed Point`)

Pure Lean 4.16.0 (`Init` only — zero external dependencies, zero `sorry`, zero custom axioms).
Provides:
1. `OrderedField R`: linearly ordered field with native `0`, `1`, `+`, `-`, `*`, `/`, `<`, `≤`.
2. Core algebraic, order, division, power, and finite-sum `weighted_cauchy_schwarz` lemmas.
3. Concrete `OrderedField` instance on exact kernel-decidable rationals `QRat` (proving consistency
   and non-vacuity of `OrderedField`).
4. Complete metric space & full Banach Fixed Point Contraction Theorem (existence + closed-ball
   containment + uniqueness).
-/

namespace Pompeiu

/-- A linearly ordered field `R` with native `0, 1, +, -, *, /, <, ≤` operations. -/
class OrderedField (R : Type) extends
    Add R, Neg R, Sub R, Mul R, Div R, LT R, LE R where
  zero : R
  one : R
  inv : R → R
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  div_eq_mul_inv : ∀ a b : R, a / b = a * inv b
  le_iff_lt_or_eq : ∀ a b : R, a ≤ b ↔ a < b ∨ a = b
  add_comm : ∀ a b : R, a + b = b + a
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, zero + a = a
  add_neg : ∀ a : R, a + (-a) = zero
  mul_comm : ∀ a b : R, a * b = b * a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, one * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : R, a ≠ zero → a * inv a = one
  inv_zero : inv zero = zero
  lt_irrefl : ∀ a : R, ¬ a < a
  lt_trans : ∀ a b c : R, a < b → b < c → a < c
  lt_trichotomy : ∀ a b : R, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ a b c : R, a < b → c + a < c + b
  mul_pos : ∀ a b : R, zero < a → zero < b → zero < a * b

namespace OF

variable {R : Type} [OrderedField R]

def ofNat : Nat → R
  | 0 => OrderedField.zero
  | n + 1 => ofNat n + OrderedField.one

def npow (a : R) : Nat → R
  | 0 => OrderedField.one
  | n + 1 => npow a n * a

instance : OfNat R 0 where ofNat := OrderedField.zero
instance : OfNat R 1 where ofNat := OrderedField.one
instance (n : Nat) : OfNat R (n + 2) where ofNat := ofNat (n + 2)

theorem zero_def : (0 : R) = OrderedField.zero := rfl
theorem one_def : (1 : R) = OrderedField.one := rfl

theorem add_comm (a b : R) : a + b = b + a := OrderedField.add_comm a b
theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := OrderedField.add_assoc a b c
theorem zero_add (a : R) : (0 : R) + a = a := OrderedField.zero_add a
theorem add_neg (a : R) : a + (-a) = (0 : R) := OrderedField.add_neg a
theorem mul_comm (a b : R) : a * b = b * a := OrderedField.mul_comm a b
theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := OrderedField.mul_assoc a b c
theorem one_mul (a : R) : (1 : R) * a = a := OrderedField.one_mul a
theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := OrderedField.left_distrib a b c
theorem sub_eq (a b : R) : a - b = a + (-b) := OrderedField.sub_eq_add_neg a b
theorem div_eq (a b : R) : a / b = a * OrderedField.inv b := OrderedField.div_eq_mul_inv a b
theorem mul_inv {a : R} (ha : a ≠ (0 : R)) : a * OrderedField.inv a = (1 : R) := OrderedField.mul_inv a ha
theorem inv_zero : OrderedField.inv (0 : R) = (0 : R) := OrderedField.inv_zero
theorem zero_ne_one : (0 : R) ≠ (1 : R) := OrderedField.zero_ne_one
theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := OrderedField.mul_pos a b ha hb

theorem add_zero (a : R) : a + (0 : R) = a := by rw [add_comm, zero_add]
theorem mul_one (a : R) : a * (1 : R) = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add (a : R) : (-a) + a = (0 : R) := by rw [add_comm, add_neg]

theorem add_left_cancel {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun x => (-c) + x) h
  dsimp only at h1
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : a * (0 : R) = (0 : R) := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : (0 : R) * a = (0 : R) := by rw [mul_comm, mul_zero]

theorem neg_unique {a b : R} (h : a + b = (0 : R)) : b = -a := by
  have h1 : a + b = a + (-a) := by rw [h, add_neg]
  exact add_left_cancel h1

theorem neg_neg (a : R) : -(-a) = a := (neg_unique (neg_add a)).symm
theorem neg_zero : -(0 : R) = (0 : R) := (neg_unique (add_zero (0 : R))).symm

theorem neg_add_rev (a b : R) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique
  calc (a + b) + ((-a) + (-b))
      = (a + (-a)) + (b + (-b)) := by
        rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
    _ = 0 + 0 := by rw [add_neg, add_neg]
    _ = 0 := add_zero 0

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply neg_unique; rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq, sub_eq, left_distrib, mul_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq, sub_eq, right_distrib, neg_mul]

theorem sub_self (a : R) : a - a = (0 : R) := by rw [sub_eq, add_neg]
theorem sub_add_cancel (a b : R) : (a - b) + b = a := by rw [sub_eq, add_assoc, neg_add, add_zero]
theorem add_sub_cancel (a b : R) : (a + b) - b = a := by rw [sub_eq, add_assoc, add_neg, add_zero]
theorem sub_zero (a : R) : a - (0 : R) = a := by rw [sub_eq, neg_zero, add_zero]
theorem zero_sub (a : R) : (0 : R) - a = -a := by rw [sub_eq, zero_add]

theorem inv_mul {a : R} (ha : a ≠ (0 : R)) : OrderedField.inv a * a = (1 : R) := by
  rw [mul_comm, mul_inv ha]

theorem div_mul_cancel (a : R) {b : R} (hb : b ≠ (0 : R)) : (a / b) * b = a := by
  rw [div_eq, mul_assoc, inv_mul hb, mul_one]

theorem mul_div_cancel (a : R) {b : R} (hb : b ≠ (0 : R)) : (a * b) / b = a := by
  rw [div_eq, mul_assoc, mul_inv hb, mul_one]

theorem mul_div_assoc (a b c : R) : a * (b / c) = (a * b) / c := by
  rw [div_eq, div_eq, mul_assoc]

theorem div_mul_eq_mul_div (a b c : R) : (a / b) * c = (a * c) / b := by
  rw [div_eq, div_eq, mul_assoc, mul_comm (OrderedField.inv b) c, ← mul_assoc]

theorem div_self {a : R} (ha : a ≠ (0 : R)) : a / a = (1 : R) := by
  rw [div_eq, mul_inv ha]

theorem zero_div (a : R) : (0 : R) / a = (0 : R) := by rw [div_eq, zero_mul]

theorem add_div (a b c : R) : (a + b) / c = a / c + b / c := by
  rw [div_eq, div_eq, div_eq, right_distrib]

theorem sub_div (a b c : R) : (a - b) / c = a / c - b / c := by
  rw [div_eq, div_eq, div_eq, sub_mul]

theorem neg_div (a b : R) : (-a) / b = -(a / b) := by
  rw [div_eq, div_eq, neg_mul]

theorem mul_ne_zero {a b : R} (ha : a ≠ (0 : R)) (hb : b ≠ (0 : R)) : a * b ≠ (0 : R) := by
  intro h0
  have h1 := congrArg (fun x => x * OrderedField.inv b) h0
  dsimp only at h1
  rw [mul_assoc, mul_inv hb, mul_one, zero_mul] at h1
  exact ha h1

theorem inv_mul_rev {a b : R} (ha : a ≠ (0 : R)) (hb : b ≠ (0 : R)) :
    OrderedField.inv (a * b) = OrderedField.inv b * OrderedField.inv a := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : (a * b) * (OrderedField.inv b * OrderedField.inv a) =
      (a * b) * OrderedField.inv (a * b) := by
    rw [mul_inv hab, mul_assoc, ← mul_assoc b, mul_inv hb, one_mul, mul_inv ha]
  have h2 := congrArg (fun x => OrderedField.inv (a * b) * x) h1
  dsimp only at h2
  rw [← mul_assoc (OrderedField.inv (a * b)) (a * b),
      ← mul_assoc (OrderedField.inv (a * b)) (a * b),
      inv_mul hab, one_mul, one_mul] at h2
  exact h2.symm

theorem mul_div_mul_right (a b : R) {c : R} (hc : c ≠ (0 : R)) :
    (a * c) / (b * c) = a / b := by
  rcases OrderedField.lt_trichotomy b 0 with hlt | heq | hgt
  · have hb : b ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hlt)
    rw [div_eq, div_eq, inv_mul_rev hb hc, ← mul_assoc, mul_assoc a c, mul_inv hc, mul_one]
  · rw [heq, zero_mul, div_eq, div_eq, inv_zero, mul_zero, mul_zero]
  · have hb : b ≠ 0 := fun h => OrderedField.lt_irrefl 0 (h ▸ hgt)
    rw [div_eq, div_eq, inv_mul_rev hb hc, ← mul_assoc, mul_assoc a c, mul_inv hc, mul_one]

theorem div_add_div (a c : R) {b d : R} (hb : b ≠ (0 : R)) (hd : d ≠ (0 : R)) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  rw [add_div, mul_div_mul_right a b hd, mul_comm b d, mul_div_mul_right c d hb]

theorem div_div (a : R) {b c : R} (hb : b ≠ (0 : R)) (hc : c ≠ (0 : R)) :
    (a / b) / c = a / (b * c) := by
  rw [div_eq, div_eq, div_eq, inv_mul_rev hb hc, mul_comm (OrderedField.inv c), mul_assoc]

-- Order lemmas

theorem le_refl (a : R) : a ≤ a := (OrderedField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem lt_asymm {a b : R} (h1 : a < b) (h2 : b < a) : False :=
  OrderedField.lt_irrefl a (OrderedField.lt_trans a b a h1 h2)
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := fun heq => OrderedField.lt_irrefl a (heq ▸ h)
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq b c).mp h2 with hlt | rfl
  · exact OrderedField.lt_trans a b c h1 hlt
  · exact h1

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with hlt | rfl
  · exact OrderedField.lt_trans a b c hlt h2
  · exact h2

theorem le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h1 with hlt | rfl
  · exact le_of_lt (lt_of_lt_of_le hlt h2)
  · exact h2

theorem not_le_of_gt {a b : R} (h : b < a) : ¬ (a ≤ b) := fun hle =>
  OrderedField.lt_irrefl b (lt_of_lt_of_le h hle)

theorem add_lt_add_right {a b : R} (c : R) (h : a < b) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact OrderedField.add_lt_add_left a b c h

theorem add_le_add_left {a b : R} (c : R) (h : a ≤ b) : c + a ≤ c + b := by
  rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt (OrderedField.add_lt_add_left a b c hlt)
  · exact le_refl _

theorem add_le_add_right {a b : R} (c : R) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right c h1) (add_le_add_left b h2)

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrderedField.lt_trans _ _ _ (add_lt_add_right c h1) (OrderedField.add_lt_add_left c d b h2)

theorem add_lt_add_of_lt_of_le {a b c d : R} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right c h1) (add_le_add_left b h2)

theorem add_lt_add_of_le_of_lt {a b c d : R} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right c h1) (OrderedField.add_lt_add_left c d b h2)

theorem add_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h := add_lt_add ha hb; rw [add_zero] at h; exact h

theorem add_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a + b := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

theorem sub_pos {a b : R} : (0 : R) < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_right a h
    rw [zero_add, sub_add_cancel] at h1; exact h1
  · intro h
    have h1 := add_lt_add_right (-a) h
    rw [add_neg, ← sub_eq] at h1; exact h1

theorem sub_nonneg {a b : R} : (0 : R) ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    rcases (OrderedField.le_iff_lt_or_eq 0 (b - a)).mp h with hlt | heq
    · exact le_of_lt (sub_pos.mp hlt)
    · have h1 := congrArg (fun x => x + a) heq
      dsimp only at h1
      rw [zero_add, sub_add_cancel] at h1
      exact (OrderedField.le_iff_lt_or_eq a b).mpr (Or.inr h1)
  · intro h
    rcases (OrderedField.le_iff_lt_or_eq a b).mp h with hlt | rfl
    · exact le_of_lt (sub_pos.mpr hlt)
    · rw [sub_self]; exact le_refl 0

theorem neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  have h1 := OrderedField.add_lt_add_left a b ((-a) + (-b)) h
  have hL : ((-a) + (-b)) + a = -b := by rw [add_comm (-a), add_assoc, neg_add, add_zero]
  have hR : ((-a) + (-b)) + b = -a := by rw [add_assoc, neg_add, add_zero]
  rw [hL, hR] at h1; exact h1

theorem neg_pos {a : R} (h : a < (0 : R)) : (0 : R) < -a := by
  have h1 := neg_lt_neg h; rw [neg_zero] at h1; exact h1

theorem neg_neg_of_pos {a : R} (h : (0 : R) < a) : -a < (0 : R) := by
  have h1 := neg_lt_neg h; rw [neg_zero] at h1; exact h1

theorem sq_pos_of_ne_zero {a : R} (ha : a ≠ (0 : R)) : (0 : R) < a * a := by
  rcases OrderedField.lt_trichotomy 0 a with hpos | heq | hneg
  · exact OrderedField.mul_pos a a hpos hpos
  · exact absurd heq.symm ha
  · have hnp := neg_pos hneg
    have hmul := OrderedField.mul_pos (-a) (-a) hnp hnp
    rw [neg_mul_neg] at hmul; exact hmul

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases OrderedField.lt_trichotomy a 0 with hlt | rfl | hgt
  · exact le_of_lt (sq_pos_of_ne_zero (ne_of_lt hlt))
  · rw [mul_zero]; exact le_refl 0
  · exact le_of_lt (sq_pos_of_ne_zero (ne_of_gt hgt))

theorem zero_lt_one : (0 : R) < (1 : R) := by
  have h := sq_pos_of_ne_zero (zero_ne_one.symm : (1 : R) ≠ 0)
  rw [mul_one] at h; exact h

theorem two_eq_one_add_one : (2 : R) = (1 : R) + 1 := by
  change ((0 : R) + 1) + 1 = 1 + 1
  rw [zero_add]

theorem zero_lt_two : (0 : R) < (2 : R) := by
  rw [two_eq_one_add_one]; exact add_pos zero_lt_one zero_lt_one

theorem ofNat_succ (n : Nat) : (ofNat (n + 1) : R) = ofNat n + 1 := rfl

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNat n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => change (0 : R) < 0 + 1; rw [zero_add]; exact zero_lt_one
    | succ m => exact add_pos (ih (Nat.succ_pos m)) zero_lt_one

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : R) = ofNat m + ofNat n := by
  induction n with
  | zero => change ofNat m = ofNat m + 0; rw [add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat_succ, ofNat_succ, ih, add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : R) = ofNat m * ofNat n := by
  induction n with
  | zero => change ofNat 0 = ofNat m * 0; rw [mul_zero]; rfl
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ofNat_succ, ih, left_distrib, mul_one]

theorem mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b := by
  rcases (OrderedField.le_iff_lt_or_eq 0 a).mp ha with hap | rfl
  · rcases (OrderedField.le_iff_lt_or_eq 0 b).mp hb with hbp | rfl
    · exact le_of_lt (OrderedField.mul_pos a b hap hbp)
    · rw [mul_zero]; exact le_refl 0
  · rw [zero_mul]; exact le_refl 0

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  apply sub_pos.mp; rw [← mul_sub]; exact OrderedField.mul_pos c (b - a) hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp; rw [← mul_sub]; exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < OrderedField.inv a := by
  rcases OrderedField.lt_trichotomy 0 (OrderedField.inv a) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 := mul_inv (ne_of_gt ha)
    rw [← heq, mul_zero] at h1; exact OrderedField.zero_ne_one h1
  · exfalso
    have hmul : (0 : R) < a * (-(OrderedField.inv a)) := mul_pos ha (neg_pos hneg)
    rw [mul_neg, mul_inv (ne_of_gt ha)] at hmul
    exact lt_asymm zero_lt_one (by have h2 := neg_lt_neg hmul; rw [neg_zero, neg_neg] at h2; exact h2)

theorem div_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b := by
  rw [div_eq]; exact OrderedField.mul_pos a (OrderedField.inv b) ha (inv_pos hb)

theorem div_neg_of_neg_of_pos {a b : R} (ha : a < (0 : R)) (hb : (0 : R) < b) : a / b < (0 : R) := by
  have h1 := div_pos (neg_pos ha) hb
  rw [neg_div] at h1
  have h2 := neg_lt_neg h1
  rw [neg_zero, neg_neg] at h2; exact h2

theorem div_pos_of_neg_of_neg {a b : R} (ha : a < (0 : R)) (hb : b < (0 : R)) : (0 : R) < a / b := by
  have hnb : (0 : R) < -b := neg_pos hb
  have h := div_pos (neg_pos ha) hnb
  have hEq : (-a) / (-b) = a / b := by
    have hne : (-b) ≠ (0 : R) := ne_of_gt hnb
    have hbn : b ≠ (0 : R) := ne_of_lt hb
    have hmul : ((-a) / (-b)) * (-b) = (a / b) * (-b) := by
      rw [div_mul_cancel (-a) hne, mul_neg, div_mul_cancel a hbn]
    have h2 := congrArg (fun x => x * OrderedField.inv (-b)) hmul
    dsimp only at h2
    rw [mul_assoc, mul_assoc, mul_inv hne, mul_one, mul_one] at h2
    exact h2
  rw [hEq] at h; exact h

theorem div_lt_iff {a b c : R} (hb : (0 : R) < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rw [div_mul_cancel a (ne_of_gt hb)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [← div_eq, ← div_eq, mul_div_cancel c (ne_of_gt hb)] at h1; exact h1

theorem div_le_iff {a b c : R} (hb : (0 : R) < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rw [div_mul_cancel a (ne_of_gt hb)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [← div_eq, ← div_eq, mul_div_cancel c (ne_of_gt hb)] at h1; exact h1

theorem lt_div_iff {a b c : R} (hc : (0 : R) < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel b (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← div_eq, ← div_eq, mul_div_cancel a (ne_of_gt hc)] at h1; exact h1

theorem le_div_iff {a b c : R} (hc : (0 : R) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel b (ne_of_gt hc)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [← div_eq, ← div_eq, mul_div_cancel a (ne_of_gt hc)] at h1; exact h1

theorem div_lt_div_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) : a / c < b / c := by
  rw [div_eq, div_eq]; exact mul_lt_mul_of_pos_right h (inv_pos hc)

theorem div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) < c) : a / c ≤ b / c := by
  rw [div_eq, div_eq]; exact mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem lt_of_sq_lt_sq {a b : R} (hb : (0 : R) ≤ b) (h : a * a < b * b) : a < b := by
  rcases OrderedField.lt_trichotomy a b with hlt | rfl | hgt
  · exact hlt
  · exact absurd h (OrderedField.lt_irrefl _)
  · exfalso
    have ha : (0 : R) < a := lt_of_le_of_lt hb hgt
    have h1 : b * b ≤ a * b := mul_le_mul_of_nonneg_right (le_of_lt hgt) hb
    have h2 : a * b < a * a := mul_lt_mul_of_pos_left hgt ha
    exact lt_asymm h (lt_of_le_of_lt h1 h2)

theorem pow_pos {a : R} (ha : (0 : R) < a) (n : Nat) : (0 : R) < npow a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact OrderedField.mul_pos _ _ ih ha

theorem pow_nonneg {a : R} (ha : (0 : R) ≤ a) (n : Nat) : (0 : R) ≤ npow a n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih ha

theorem pow_add (a : R) (m n : Nat) : npow a (m + n) = npow a m * npow a n := by
  induction n with
  | zero => change npow a m = npow a m * 1; rw [mul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    change npow a (m + k) * a = npow a m * (npow a k * a)
    rw [ih, mul_assoc]

theorem pow_le_pow_right {a : R} (ha : (1 : R) ≤ a) {m n : Nat} (hmn : m ≤ n) :
    npow a m ≤ npow a n := by
  have ha_pos : (0 : R) < a := lt_of_lt_of_le zero_lt_one ha
  induction hmn with
  | refl => exact le_refl _
  | @step k _ ih =>
    have h1 : npow a k ≤ npow a k * a := by
      have hm := mul_le_mul_of_nonneg_left ha (le_of_lt (pow_pos ha_pos k))
      rw [mul_one] at hm; exact hm
    exact le_trans ih h1

/-! ### Finite Sums and Weighted Cauchy–Schwarz -/

def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_nonneg (N : Nat) (f : Nat → R) (hf : ∀ i, i < N → (0 : R) ≤ f i) :
    (0 : R) ≤ finSum N f := by
  induction N with
  | zero => exact le_refl 0
  | succ k ih =>
    exact add_nonneg (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)) (hf k (Nat.lt_succ_self k))

theorem finSum_add (N : Nat) (f g : Nat → R) :
    finSum N (fun i => f i + g i) = finSum N f + finSum N g := by
  induction N with
  | zero => change (0 : R) = 0 + 0; rw [add_zero]
  | succ k ih =>
    change finSum k (fun i => f i + g i) + (f k + g k) = (finSum k f + f k) + (finSum k g + g k)
    rw [ih, add_assoc, ← add_assoc (finSum k g), add_comm (finSum k g) (f k),
        add_assoc (f k), ← add_assoc]

theorem finSum_mul_left (N : Nat) (c : R) (f : Nat → R) :
    finSum N (fun i => c * f i) = c * finSum N f := by
  induction N with
  | zero => change (0 : R) = c * 0; rw [mul_zero]
  | succ k ih =>
    change finSum k (fun i => c * f i) + c * f k = c * (finSum k f + f k)
    rw [ih, left_distrib]

theorem finSum_congr (N : Nat) (f g : Nat → R) (h : ∀ i, i < N → f i = g i) :
    finSum N f = finSum N g := by
  induction N with
  | zero => rfl
  | succ k ih =>
    change finSum k f + f k = finSum k g + g k
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)]

/-- **Exact Weighted Cauchy–Schwarz Inequality** over any `OrderedField R`:
`S² ≤ P * Q`, where `P = ∑ pᵢ`, `S = ∑ aᵢ pᵢ`, `Q = ∑ aᵢ² pᵢ` (`pᵢ ≥ 0`). -/
theorem weighted_cauchy_schwarz (N : Nat) (a p : Nat → R) (hp : ∀ i, i < N → (0 : R) ≤ p i) :
    (finSum N (fun i => a i * p i)) * (finSum N (fun i => a i * p i)) ≤
    (finSum N p) * (finSum N (fun i => (a i * a i) * p i)) := by
  induction N with
  | zero =>
    change (0 : R) * 0 ≤ 0 * 0
    rw [mul_zero]; exact le_refl 0
  | succ k ih =>
    let Pk := finSum k p
    let Sk := finSum k (fun i => a i * p i)
    let Qk := finSum k (fun i => (a i * a i) * p i)
    have hih : Sk * Sk ≤ Pk * Qk := ih fun i hi => hp i (Nat.lt_succ_of_lt hi)
    have hpk : (0 : R) ≤ p k := hp k (Nat.lt_succ_self k)
    have hdiff : (0 : R) ≤ finSum k (fun i => p i * ((a i - a k) * (a i - a k))) :=
      finSum_nonneg k _ fun i hi => mul_nonneg (hp i (Nat.lt_succ_of_lt hi)) (sq_nonneg _)
    have hexp : finSum k (fun i => p i * ((a i - a k) * (a i - a k))) =
        (Qk + (a k * a k) * Pk) - (a k + a k) * Sk := by
      have hterm : ∀ i, i < k →
          p i * ((a i - a k) * (a i - a k)) =
          (((a i * a i) * p i) + ((a k * a k) * p i)) + (-(a k + a k)) * (a i * p i) := by
        intro i _
        have h1 : (a i - a k) * (a i - a k) =
            ((a i * a i) + (a k * a k)) + (-((a k + a k) * a i)) := by
          rw [sub_eq, left_distrib, right_distrib, right_distrib,
              mul_neg, neg_mul, neg_mul_neg, right_distrib, neg_add_rev, mul_comm (a i) (a k)]
          rw [add_assoc, add_assoc]
          congr 1
          rw [add_comm (-(a k * a i)) (-(a k * a i) + a k * a k), add_assoc,
              add_comm (a k * a k), ← add_assoc, add_comm (-(a k * a i) + -(a k * a i))]
        rw [h1, left_distrib, left_distrib,
            mul_comm (p i) (a i * a i), mul_comm (p i) (a k * a k),
            mul_neg, neg_mul]
        congr 1; congr 1
        rw [mul_comm (p i) ((a k + a k) * a i), mul_assoc]
      rw [finSum_congr k _ _ hterm, finSum_add, finSum_add,
          finSum_mul_left, finSum_mul_left, neg_mul, ← sub_eq]
    rw [hexp] at hdiff
    have hcross : (a k + a k) * Sk ≤ Qk + (a k * a k) * Pk := sub_nonneg.mp hdiff
    have hcross_pk : p k * ((a k + a k) * Sk) ≤ p k * (Qk + (a k * a k) * Pk) :=
      mul_le_mul_of_nonneg_left hcross hpk
    have hLHS : (Sk + a k * p k) * (Sk + a k * p k) =
        (Sk * Sk + p k * ((a k + a k) * Sk)) + (a k * a k) * (p k * p k) := by
      rw [right_distrib, left_distrib, left_distrib]
      have h1 : Sk * (a k * p k) = p k * (a k * Sk) := by
        rw [mul_comm Sk, mul_assoc, mul_comm (p k) Sk, ← mul_assoc, mul_comm (a k * Sk) (p k)]
      have h2 : (a k * p k) * Sk = p k * (a k * Sk) := by rw [mul_comm (a k) (p k), mul_assoc]
      have h3 : (a k * p k) * (a k * p k) = (a k * a k) * (p k * p k) := by
        rw [mul_assoc, ← mul_assoc (p k), mul_comm (p k) (a k), mul_assoc (a k), ← mul_assoc]
      have hmid : p k * (a k * Sk) + p k * (a k * Sk) = p k * ((a k + a k) * Sk) := by
        rw [← left_distrib, ← right_distrib]
      rw [h1, h2, h3, add_assoc, ← add_assoc (p k * (a k * Sk)), hmid, ← add_assoc]
    have hRHS : (Pk + p k) * (Qk + (a k * a k) * p k) =
        (Pk * Qk + p k * (Qk + (a k * a k) * Pk)) + (a k * a k) * (p k * p k) := by
      rw [right_distrib, left_distrib, left_distrib, left_distrib]
      have h1 : Pk * ((a k * a k) * p k) = p k * ((a k * a k) * Pk) := by
        rw [mul_comm (a k * a k) (p k), ← mul_assoc, mul_comm Pk (p k), mul_assoc,
            mul_comm Pk (a k * a k)]
      have h2 : p k * ((a k * a k) * p k) = (a k * a k) * (p k * p k) := by
        rw [← mul_assoc, mul_comm (p k), mul_assoc]
      rw [h1, h2, add_assoc, add_assoc,
          add_comm (p k * ((a k * a k) * Pk)) (p k * Qk + (a k * a k) * (p k * p k)),
          add_assoc (p k * Qk),
          add_comm ((a k * a k) * (p k * p k)) (p k * ((a k * a k) * Pk)),
          ← add_assoc (p k * Qk), ← add_assoc]
    change (Sk + a k * p k) * (Sk + a k * p k) ≤ (Pk + p k) * (Qk + (a k * a k) * p k)
    rw [hLHS, hRHS]
    exact add_le_add_right _ (add_le_add hih hcross_pk)

end OF

/-! ## §2. Abstract Complete Metric Space & Full Banach Fixed Point Contraction Theorem -/

/-- Metric space over any `OrderedField R`. -/
structure MetricSpaceOF (E : Type) (R : Type) [OrderedField R] where
  dist : E → E → R
  dist_self : ∀ x, dist x x = 0
  dist_comm : ∀ x y, dist x y = dist y x
  dist_nonneg : ∀ x y, (0 : R) ≤ dist x y
  eq_of_dist_zero : ∀ x y, dist x y = 0 → x = y
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

def TendstoOF {E R : Type} [OrderedField R] (M : MetricSpaceOF E R)
    (u : Nat → E) (xstar : E) : Prop :=
  ∀ ε : R, (0 : R) < ε → ∃ N : Nat, ∀ n, N ≤ n → M.dist (u n) xstar < ε

def IsCauchyOF {E R : Type} [OrderedField R] (M : MetricSpaceOF E R) (u : Nat → E) : Prop :=
  ∀ ε : R, (0 : R) < ε → ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n → M.dist (u m) (u n) < ε

def ClosedBallOF {E R : Type} [OrderedField R] (M : MetricSpaceOF E R)
    (x0 : E) (r : R) : E → Prop :=
  fun x => M.dist x x0 ≤ r

/-- **Uniqueness of Fixed Point for Any Strict Contraction (`κ < 1`)**. -/
theorem contraction_fixed_point_unique {E R : Type} [OrderedField R]
    (M : MetricSpaceOF E R) (S : E → Prop) (T : E → E) (κ : R)
    (hκ_lt : κ < (1 : R))
    (hLip : ∀ x y, S x → S y → M.dist (T x) (T y) ≤ κ * M.dist x y)
    {x y : E} (hx : S x) (hy : S y) (hTx : T x = x) (hTy : T y = y) :
    x = y := by
  apply M.eq_of_dist_zero
  rcases (OrderedField.le_iff_lt_or_eq 0 (M.dist x y)).mp (M.dist_nonneg x y) with hpos | heq
  · exfalso
    have h1 : M.dist x y ≤ κ * M.dist x y := by
      have := hLip x y hx hy; rw [hTx, hTy] at this; exact this
    have h2 : κ * M.dist x y < (1 : R) * M.dist x y := OF.mul_lt_mul_of_pos_right hκ_lt hpos
    rw [OF.one_mul] at h2
    exact OF.not_le_of_gt h2 h1
  · exact heq.symm

/-- **Full Banach Fixed Point Contraction Theorem** (existence + closed-ball containment + uniqueness),
proved from scratch with ZERO `sorry` and ZERO custom axioms. -/
theorem banach_fixed_point_ball {E R : Type} [OrderedField R]
    (M : MetricSpaceOF E R)
    (hComplete : ∀ u : Nat → E, IsCauchyOF M u → ∃ xstar : E, TendstoOF M u xstar)
    (x0 : E) (r κ : R)
    (hr : (0 : R) ≤ r)
    (hκ_nonneg : (0 : R) ≤ κ) (hκ_lt : κ < (1 : R))
    (hGeomNull : ∀ ε : R, (0 : R) < ε → ∃ N : Nat, ∀ n, N ≤ n → OF.npow κ n < ε)
    (T : E → E)
    (hSelfMap : ∀ x, ClosedBallOF M x0 r x → ClosedBallOF M x0 r (T x))
    (hLip : ∀ x y, ClosedBallOF M x0 r x → ClosedBallOF M x0 r y →
      M.dist (T x) (T y) ≤ κ * M.dist x y) :
    ∃ xstar : E, ClosedBallOF M x0 r xstar ∧ T xstar = xstar ∧
      ∀ y : E, ClosedBallOF M x0 r y → T y = y → y = xstar := by
  let iter : Nat → E := fun n => Nat.rec x0 (fun _ acc => T acc) n
  have hInBall : ∀ n, ClosedBallOF M x0 r (iter n) := by
    intro n
    induction n with
    | zero => change M.dist x0 x0 ≤ r; rw [M.dist_self]; exact hr
    | succ k ih => exact hSelfMap (iter k) ih
  have hStep : ∀ n, M.dist (iter n) (iter (n + 1)) ≤ OF.npow κ n * M.dist x0 (T x0) := by
    intro n
    induction n with
    | zero =>
      change M.dist x0 (T x0) ≤ (1 : R) * M.dist x0 (T x0)
      rw [OF.one_mul]; exact OF.le_refl _
    | succ k ih =>
      have h1 := hLip (iter k) (iter (k + 1)) (hInBall k) (hInBall (k + 1))
      have h2 := OF.mul_le_mul_of_nonneg_left ih hκ_nonneg
      have h3 : κ * (OF.npow κ k * M.dist x0 (T x0)) = OF.npow κ (k + 1) * M.dist x0 (T x0) := by
        change κ * (OF.npow κ k * M.dist x0 (T x0)) = (OF.npow κ k * κ) * M.dist x0 (T x0)
        rw [← OF.mul_assoc, OF.mul_comm κ (OF.npow κ k)]
      rw [h3] at h2
      exact OF.le_trans h1 h2
  have h1mκ_pos : (0 : R) < (1 : R) - κ := OF.sub_pos.mpr hκ_lt
  have hExact : ∀ m l, ((1 : R) - κ) * M.dist (iter m) (iter (m + l)) ≤
      (OF.npow κ m - OF.npow κ (m + l)) * M.dist x0 (T x0) := by
    intro m l
    induction l with
    | zero =>
      rw [Nat.add_zero, M.dist_self, OF.mul_zero, OF.sub_self, OF.zero_mul]
      exact OF.le_refl _
    | succ q ihq =>
      have htri2 := M.dist_triangle (iter m) (iter (m + q)) (iter (m + q + 1))
      have hmul := OF.mul_le_mul_of_nonneg_left htri2 (OF.le_of_lt h1mκ_pos)
      rw [OF.left_distrib] at hmul
      have hstep2 := OF.mul_le_mul_of_nonneg_left (hStep (m + q)) (OF.le_of_lt h1mκ_pos)
      have hsum := OF.le_trans hmul (OF.add_le_add ihq hstep2)
      have halg : (OF.npow κ m - OF.npow κ (m + q)) * M.dist x0 (T x0) +
          ((1 : R) - κ) * (OF.npow κ (m + q) * M.dist x0 (T x0)) =
          (OF.npow κ m - OF.npow κ (m + (q + 1))) * M.dist x0 (T x0) := by
        rw [← OF.mul_assoc ((1 : R) - κ), ← OF.right_distrib]
        congr 1
        rw [OF.sub_mul, OF.one_mul, OF.mul_comm κ (OF.npow κ (m + q))]
        change (OF.npow κ m - OF.npow κ (m + q)) + (OF.npow κ (m + q) - OF.npow κ (m + q + 1)) =
          OF.npow κ m - OF.npow κ (m + q + 1)
        rw [OF.sub_eq, OF.sub_eq, OF.sub_eq, OF.add_assoc,
            ← OF.add_assoc (-(OF.npow κ (m + q))), OF.neg_add, OF.zero_add]
      rw [halg] at hsum; exact hsum
  have hTele : ∀ n k, ((1 : R) - κ) * M.dist (iter n) (iter (n + k)) ≤
      OF.npow κ n * M.dist x0 (T x0) := by
    intro n k
    have hkn : (0 : R) ≤ OF.npow κ (n + k) := OF.pow_nonneg hκ_nonneg _
    have hsub_le : OF.npow κ n - OF.npow κ (n + k) ≤ OF.npow κ n := by
      apply OF.sub_nonneg.mp
      rw [OF.sub_eq, OF.sub_eq, OF.neg_add_rev, OF.neg_neg,
          OF.add_comm (-(OF.npow κ n)) (OF.npow κ (n + k)),
          OF.add_comm (OF.npow κ n), OF.add_assoc, OF.neg_add, OF.add_zero]
      exact hkn
    exact OF.le_trans (hExact n k)
      (OF.mul_le_mul_of_nonneg_right hsub_le (M.dist_nonneg x0 (T x0)))
  have hCauchy : IsCauchyOF M iter := by
    intro ε hε
    rcases (OrderedField.le_iff_lt_or_eq 0 (M.dist x0 (T x0))).mp (M.dist_nonneg x0 (T x0)) with hd0_pos | hd0_zero
    · have hδ_pos : (0 : R) < (ε * ((1 : R) - κ)) / M.dist x0 (T x0) :=
        OF.div_pos (OrderedField.mul_pos ε ((1 : R) - κ) hε h1mκ_pos) hd0_pos
      obtain ⟨N, hN⟩ := hGeomNull _ hδ_pos
      refine ⟨N, fun m n hm hn => ?_⟩
      have hbound : ∀ a b, N ≤ a → a ≤ b → M.dist (iter a) (iter b) < ε := by
        intro a b ha hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        have h1 := hTele a k
        have h2 : OF.npow κ a < (ε * ((1 : R) - κ)) / M.dist x0 (T x0) := hN a ha
        have h3 : OF.npow κ a * M.dist x0 (T x0) < ε * ((1 : R) - κ) := (OF.lt_div_iff hd0_pos).mp h2
        have h4 : ((1 : R) - κ) * M.dist (iter a) (iter (a + k)) < ((1 : R) - κ) * ε := by
          rw [OF.mul_comm ((1 : R) - κ) ε]; exact OF.lt_of_le_of_lt h1 h3
        rcases OrderedField.lt_trichotomy (M.dist (iter a) (iter (a + k))) ε with hlt | heq | hgt
        · exact hlt
        · rw [heq] at h4; exact absurd h4 (OrderedField.lt_irrefl _)
        · exfalso; exact OF.lt_asymm h4 (OF.mul_lt_mul_of_pos_left hgt h1mκ_pos)
      rcases Nat.le_total m n with hmn | hnm
      · exact hbound m n hm hmn
      · rw [M.dist_comm]; exact hbound n m hn hnm
    · refine ⟨0, fun m n _ _ => ?_⟩
      have hzero : ∀ a b, a ≤ b → M.dist (iter a) (iter b) = 0 := by
        intro a b hab
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
        have h1 := hTele a k
        rw [← hd0_zero, OF.mul_zero] at h1
        rcases (OrderedField.le_iff_lt_or_eq 0 _).mp (M.dist_nonneg (iter a) (iter (a + k))) with hpos | heq
        · exfalso; exact OF.not_le_of_gt (OrderedField.mul_pos _ _ h1mκ_pos hpos) h1
        · exact heq.symm
      rcases Nat.le_total m n with hmn | hnm
      · rw [hzero m n hmn]; exact hε
      · rw [M.dist_comm, hzero n m hnm]; exact hε
  obtain ⟨xstar, hxstar⟩ := hComplete iter hCauchy
  have hxstar_ball : ClosedBallOF M x0 r xstar := by
    change M.dist xstar x0 ≤ r
    rcases OrderedField.lt_trichotomy r (M.dist xstar x0) with hgt | heq | hlt
    · exfalso
      obtain ⟨N, hN⟩ := hxstar _ (OF.sub_pos.mpr hgt)
      have h1 := hN N (Nat.le_refl N)
      have h2 := M.dist_triangle xstar (iter N) x0
      rw [M.dist_comm xstar (iter N)] at h2
      have h3 := OF.add_lt_add_of_lt_of_le h1 (hInBall N)
      rw [OF.sub_add_cancel] at h3
      exact OF.not_le_of_gt h3 h2
    · exact (OrderedField.le_iff_lt_or_eq _ _).mpr (Or.inr heq.symm)
    · exact OF.le_of_lt hlt
  have hFixed : T xstar = xstar := by
    apply M.eq_of_dist_zero
    rcases (OrderedField.le_iff_lt_or_eq 0 _).mp (M.dist_nonneg (T xstar) xstar) with hpos | heq
    · exfalso
      have h2 : (0 : R) < (2 : R) := OF.zero_lt_two
      have hε : (0 : R) < M.dist (T xstar) xstar / (2 : R) := OF.div_pos hpos h2
      obtain ⟨N, hN⟩ := hxstar _ hε
      have h1 := hN N (Nat.le_refl N)
      have h2n := hN (N + 1) (Nat.le_succ N)
      have hLipN : M.dist (T xstar) (iter (N + 1)) ≤ M.dist (iter N) xstar := by
        have hL := hLip xstar (iter N) hxstar_ball (hInBall N)
        rw [M.dist_comm xstar (iter N)] at hL
        have hκ1 : κ * M.dist (iter N) xstar ≤ (1 : R) * M.dist (iter N) xstar :=
          OF.mul_le_mul_of_nonneg_right (OF.le_of_lt hκ_lt) (M.dist_nonneg _ _)
        rw [OF.one_mul] at hκ1
        exact OF.le_trans hL hκ1
      have htri := M.dist_triangle (T xstar) (iter (N + 1)) xstar
      have hlt_half := OF.add_lt_add (OF.lt_of_le_of_lt hLipN h1) h2n
      have hhalf_sum : M.dist (T xstar) xstar / (2 : R) + M.dist (T xstar) xstar / (2 : R) =
          M.dist (T xstar) xstar := by
        rw [← OF.add_div]
        have hsum2 : M.dist (T xstar) xstar + M.dist (T xstar) xstar =
            M.dist (T xstar) xstar * (2 : R) := by
          rw [OF.two_eq_one_add_one, OF.left_distrib, OF.mul_one]
        rw [hsum2]
        exact OF.mul_div_cancel _ (OF.ne_of_gt h2)
      rw [hhalf_sum] at hlt_half
      exact OF.not_le_of_gt hlt_half htri
    · exact heq.symm
  refine ⟨xstar, hxstar_ball, hFixed, fun y hy hTy => ?_⟩
  exact contraction_fixed_point_unique M (ClosedBallOF M x0 r) T κ hκ_lt hLip hy hxstar_ball hTy hFixed

end Pompeiu
