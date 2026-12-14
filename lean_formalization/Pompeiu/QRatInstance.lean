import Pompeiu.OrderedField

/-!
# Consistency & Non-Vacuity Proof: Concrete `OrderedField QRat` Instance

Constructs the exact mathematical rational field `QRat = (Int × {d : Nat // 0 < d}) / ~`
purely in Lean 4 `Init` and proves `instance : OrderedField QRat` with ZERO `sorry` and ZERO
custom axioms — formally guaranteeing that our `OrderedField` typeclass is 100% consistent
and inhabited, so no theorem proved over `[OrderedField R]` can ever be vacuous!
-/

namespace Pompeiu.QRatConsistency

open Pompeiu

structure RawRat where
  num : Int
  den : Nat
  hden : 0 < den

def RawRat.equiv (a b : RawRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem RawRat.den_pos_int (a : RawRat) : (0 : Int) < (a.den : Int) := by
  have := a.hden; omega

theorem RawRat.den_ne_zero (a : RawRat) : (a.den : Int) ≠ 0 := by
  have := a.hden; omega

theorem RawRat.equiv_refl (a : RawRat) : RawRat.equiv a a := rfl
theorem RawRat.equiv_symm {a b : RawRat} (h : RawRat.equiv a b) : RawRat.equiv b a := h.symm

theorem RawRat.equiv_trans {a b c : RawRat}
    (h1 : RawRat.equiv a b) (h2 : RawRat.equiv b c) : RawRat.equiv a c := by
  unfold RawRat.equiv at *
  have hb : (b.den : Int) ≠ 0 := b.den_ne_zero
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance rawRatSetoid : Setoid RawRat where
  r := RawRat.equiv
  iseqv := ⟨RawRat.equiv_refl, RawRat.equiv_symm, RawRat.equiv_trans⟩

def QRat : Type := Quotient rawRatSetoid

def RawRat.rZero : RawRat := ⟨0, 1, by omega⟩
def RawRat.rOne : RawRat := ⟨1, 1, by omega⟩
def RawRat.rAdd (a b : RawRat) : RawRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩
def RawRat.rNeg (a : RawRat) : RawRat := ⟨-a.num, a.den, a.hden⟩
def RawRat.rMul (a b : RawRat) : RawRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩
def RawRat.rInv (a : RawRat) : RawRat :=
  if h : a.num = 0 then RawRat.rZero
  else if hpos : 0 < a.num then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨-(a.den : Int), a.num.natAbs, by omega⟩
def RawRat.rLt (a b : RawRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem int_mul4_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b, ← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc c b d, ← Int.mul_assoc]

theorem RawRat.rAdd_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (rAdd a1 b1) (rAdd a2 b2) := by
  unfold RawRat.equiv rAdd at *
  dsimp only
  simp only [Int.ofNat_mul, Int.add_mul]
  congr 1
  · calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  · calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

theorem RawRat.rNeg_resp {a1 a2 : RawRat} (ha : RawRat.equiv a1 a2) :
    RawRat.equiv (rNeg a1) (rNeg a2) := by
  unfold RawRat.equiv rNeg at *
  dsimp only; rw [Int.neg_mul, Int.neg_mul, ha]

theorem RawRat.rMul_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.equiv (rMul a1 b1) (rMul a2 b2) := by
  unfold RawRat.equiv rMul at *
  dsimp only
  simp only [Int.ofNat_mul]
  rw [int_mul4_swap, ha, hb, ← int_mul4_swap]

theorem RawRat.rInv_resp {a1 a2 : RawRat} (ha : RawRat.equiv a1 a2) :
    RawRat.equiv (rInv a1) (rInv a2) := by
  unfold RawRat.equiv rInv at *
  have hd1 := a1.hden; have hd2 := a2.hden
  by_cases h1 : a1.num = 0
  · have h2 : a2.num = 0 := by
      rw [h1, Int.zero_mul] at ha
      have hmul0 : a2.num * (a1.den : Int) = 0 := ha.symm
      rcases Int.mul_eq_zero.mp hmul0 with h | h
      · exact h
      · omega
    simp [h1, h2]
  · have h2 : a2.num ≠ 0 := by
      intro h2z; rw [h2z, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h | h
      · exact h1 h
      · omega
    by_cases hp1 : 0 < a1.num
    · have hp2 : 0 < a2.num := by
        have hpos : 0 < a1.num * (a2.den : Int) := Int.mul_pos hp1 (by omega)
        rw [ha] at hpos
        by_cases hle : a2.num ≤ 0
        · have : a2.num * (a1.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
          omega
        · omega
      simp only [h1, h2, hp1, hp2, ↓reduceDIte]
      have ha1_abs : (a1.num.natAbs : Int) = a1.num := by omega
      have ha2_abs : (a2.num.natAbs : Int) = a2.num := by omega
      rw [ha1_abs, ha2_abs, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]
    · have hn1 : a1.num < 0 := by omega
      have hn2 : ¬ (0 < a2.num) := by
        intro hp2
        have hpos : 0 < a2.num * (a1.den : Int) := Int.mul_pos hp2 (by omega)
        rw [← ha] at hpos
        have hneg : a1.num * (a2.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
        omega
      simp only [h1, h2, hp1, hn2, ↓reduceDIte]
      have ha1_abs : (a1.num.natAbs : Int) = -a1.num := by omega
      have ha2_abs : (a2.num.natAbs : Int) = -a2.num := by omega
      rw [ha1_abs, ha2_abs, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
          Int.neg_neg, Int.neg_neg, Int.mul_comm (a1.den : Int), Int.mul_comm (a2.den : Int), ha]

theorem RawRat.rLt_resp {a1 a2 b1 b2 : RawRat}
    (ha : RawRat.equiv a1 a2) (hb : RawRat.equiv b1 b2) :
    RawRat.rLt a1 b1 = RawRat.rLt a2 b2 := by
  apply propext
  unfold rLt RawRat.equiv at *
  have hpos1 : (0 : Int) < (a2.den : Int) * (b2.den : Int) :=
    Int.mul_pos a2.den_pos_int b2.den_pos_int
  have hpos2 : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos a1.den_pos_int b1.den_pos_int
  have hId1 : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
      (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have hId2 : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
      (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  constructor
  · intro h
    have hmul := Int.mul_lt_mul_of_pos_right h hpos1
    rw [hId1, hId2] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hpos2)
  · intro h
    have hmul := Int.mul_lt_mul_of_pos_right h hpos2
    rw [← hId1, ← hId2] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hpos1)

def QRat.zero : QRat := Quotient.mk _ RawRat.rZero
def QRat.one : QRat := Quotient.mk _ RawRat.rOne
def QRat.add : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (RawRat.rAdd a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.rAdd_resp ha hb))
def QRat.neg : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk _ (RawRat.rNeg a))
    (fun _ _ ha => Quotient.sound (RawRat.rNeg_resp ha))
def QRat.mul : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk _ (RawRat.rMul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RawRat.rMul_resp ha hb))
def QRat.inv : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk _ (RawRat.rInv a))
    (fun _ _ ha => Quotient.sound (RawRat.rInv_resp ha))
def QRat.lt : QRat → QRat → Prop :=
  Quotient.lift₂ RawRat.rLt (fun _ _ _ _ ha hb => RawRat.rLt_resp ha hb)

/-- **Consistency & Non-Vacuity Theorem**: Exact `QRat` forms a genuine `OrderedField`! -/
instance : OrderedField QRat where
  zero := QRat.zero
  one := QRat.one
  add := QRat.add
  neg := QRat.neg
  sub := fun a b => QRat.add a (QRat.neg b)
  mul := QRat.mul
  inv := QRat.inv
  div := fun a b => QRat.mul a (QRat.inv b)
  lt := QRat.lt
  le := fun a b => QRat.lt a b ∨ a = b
  sub_eq_add_neg := fun _ _ => rfl
  div_eq_mul_inv := fun _ _ => rfl
  le_iff_lt_or_eq := fun _ _ => Iff.rfl
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show RawRat.equiv (RawRat.rAdd x y) (RawRat.rAdd y x)
    unfold RawRat.equiv RawRat.rAdd; dsimp only
    rw [Int.add_comm, Nat.mul_comm])
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show RawRat.equiv (RawRat.rAdd (RawRat.rAdd x y) z) (RawRat.rAdd x (RawRat.rAdd y z))
    unfold RawRat.equiv RawRat.rAdd; dsimp only
    simp only [Int.ofNat_mul, Int.add_mul, Int.mul_add]
    rw [Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl)
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    show RawRat.equiv (RawRat.rAdd RawRat.rZero x) x
    unfold RawRat.equiv RawRat.rAdd RawRat.rZero; dsimp only
    simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul])
  add_neg := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    show RawRat.equiv (RawRat.rAdd x (RawRat.rNeg x)) RawRat.rZero
    unfold RawRat.equiv RawRat.rAdd RawRat.rNeg RawRat.rZero; dsimp only
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul])
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    show RawRat.equiv (RawRat.rMul x y) (RawRat.rMul y x)
    unfold RawRat.equiv RawRat.rMul; dsimp only
    rw [Int.mul_comm x.num y.num, Nat.mul_comm x.den y.den])
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show RawRat.equiv (RawRat.rMul (RawRat.rMul x y) z) (RawRat.rMul x (RawRat.rMul y z))
    unfold RawRat.equiv RawRat.rMul; dsimp only
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc x.den y.den z.den])
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    show RawRat.equiv (RawRat.rMul RawRat.rOne x) x
    unfold RawRat.equiv RawRat.rMul RawRat.rOne; dsimp only
    simp [Int.one_mul, Nat.one_mul])
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    show RawRat.equiv (RawRat.rMul x (RawRat.rAdd y z)) (RawRat.rAdd (RawRat.rMul x y) (RawRat.rMul x z))
    unfold RawRat.equiv RawRat.rMul RawRat.rAdd; dsimp only
    simp only [Int.ofNat_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl)
  zero_ne_one := by
    intro h
    have heq : RawRat.equiv RawRat.rZero RawRat.rOne := Quotient.exact h
    unfold RawRat.equiv RawRat.rZero RawRat.rOne at heq
    dsimp only at heq; omega
  mul_inv := fun a ha => Quotient.inductionOn a (fun x hx => Quotient.sound (by
    show RawRat.equiv (RawRat.rMul x (RawRat.rInv x)) RawRat.rOne
    have hxn : x.num ≠ 0 := by
      intro hz; apply hx; apply Quotient.sound
      show RawRat.equiv x RawRat.rZero
      unfold RawRat.equiv RawRat.rZero; dsimp only; rw [hz]; omega
    unfold RawRat.equiv RawRat.rMul RawRat.rInv RawRat.rOne; dsimp only
    by_cases hp : 0 < x.num
    · simp only [hxn, hp, ↓reduceDIte, Int.ofNat_mul, Int.mul_one, Int.one_mul, Int.ofNat_one]
      have habs : (x.num.natAbs : Int) = x.num := by omega
      rw [habs, Int.mul_comm]
    · simp only [hxn, hp, ↓reduceDIte, Int.ofNat_mul, Int.mul_one, Int.one_mul, Int.ofNat_one]
      have habs : (x.num.natAbs : Int) = -x.num := by omega
      rw [habs, Int.mul_neg, Int.mul_neg, Int.mul_comm])) ha
  inv_zero := rfl
  lt_irrefl := fun a => Quotient.inductionOn a fun x h => Int.lt_irrefl _ h
  lt_trans := fun a b c => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    show x.num * (z.den : Int) < z.num * (x.den : Int)
    have h1' : (x.num * (y.den : Int)) * (z.den : Int) < (y.num * (x.den : Int)) * (z.den : Int) :=
      Int.mul_lt_mul_of_pos_right h1 z.den_pos_int
    have h2' : (y.num * (z.den : Int)) * (x.den : Int) < (z.num * (y.den : Int)) * (x.den : Int) :=
      Int.mul_lt_mul_of_pos_right h2 x.den_pos_int
    have hmid : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
    rw [hmid] at h1'
    have htr := Int.lt_trans h1' h2'
    have hL : (x.num * (y.den : Int)) * (z.den : Int) = (x.num * (z.den : Int)) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    have hR : (z.num * (y.den : Int)) * (x.den : Int) = (z.num * (x.den : Int)) * (y.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    rw [hL, hR] at htr
    exact Int.lt_of_mul_lt_mul_right htr (Int.le_of_lt y.den_pos_int)
  lt_trichotomy := fun a b => Quotient.inductionOn₂ a b fun x y => by
    rcases Int.lt_trichotomy (x.num * (y.den : Int)) (y.num * (x.den : Int)) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left := fun a b c => Quotient.inductionOn₃ a b c fun x y z h => by
    show (z.num * (x.den : Int) + x.num * (z.den : Int)) * ((z.den * y.den : Nat) : Int) <
         (z.num * (y.den : Int) + y.num * (z.den : Int)) * ((z.den * x.den : Nat) : Int)
    simp only [Int.ofNat_mul, Int.add_mul]
    have hZ : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int)) =
              z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by ac_rfl
    have hX : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int)) =
              (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_comm (z.den : Int) (y.den : Int), int_mul4_swap]
    have hY : y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int)) =
              (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_comm (z.den : Int) (x.den : Int), int_mul4_swap]
    rw [hZ, hX, hY]
    have hz2 : (0 : Int) < (z.den : Int) * (z.den : Int) := Int.mul_pos z.den_pos_int z.den_pos_int
    exact Int.add_lt_add_left (Int.mul_lt_mul_of_pos_right h hz2) _
  mul_pos := fun a b => Quotient.inductionOn₂ a b fun x y hx hy => by
    show (0 : Int) * ((x.den * y.den : Nat) : Int) < (x.num * y.num) * (1 : Int)
    have hx' : (0 : Int) < x.num := by
      have : (0 : Int) * (x.den : Int) < x.num * (1 : Int) := hx; omega
    have hy' : (0 : Int) < y.num := by
      have : (0 : Int) * (y.den : Int) < y.num * (1 : Int) := hy; omega
    rw [Int.zero_mul, Int.mul_one]
    exact Int.mul_pos hx' hy'

end Pompeiu.QRatConsistency
