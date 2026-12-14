import Pompeiu.OrderedField

/-!
# Stage B2a: Weighted `L^p_α` Phase Transition, Tempered Distribution Order-1 Simplicity, Annulus Lyapunov & Generalized Koch Fractal Invariant Triangle

Pure Lean 4.16.0 formalization (ZERO `sorry`, ZERO custom axioms) of the 7 core algebraic and
analytic kernels from Subagent B2a (`b2a_function_classes_and_singular_boundaries.md`).
-/

namespace Pompeiu.StageB2a

open Pompeiu OF

private theorem mul_right_cancel {R : Type} [OrderedField R] {a b c : R}
    (hc : c ≠ (0 : R)) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (· * OrderedField.inv c) h
  dsimp only at h1
  rw [mul_assoc, mul_assoc, mul_inv hc, mul_one, mul_one] at h1
  exact h1

private theorem inv_lt_inv_pos {R : Type} [OrderedField R] {a b : R}
    (ha : (0 : R) < a) (hb : (0 : R) < b) (hab : a < b) :
    OrderedField.inv b < OrderedField.inv a := by
  have hia : (0 : R) < OrderedField.inv a := inv_pos ha
  have hib : (0 : R) < OrderedField.inv b := inv_pos hb
  have h1 := mul_lt_mul_of_pos_left hab (mul_pos hia hib)
  -- (a⁻¹ b⁻¹) a < (a⁻¹ b⁻¹) b  ==>  b⁻¹ < a⁻¹
  have hlhs : (OrderedField.inv a * OrderedField.inv b) * a = OrderedField.inv b := by
    rw [mul_comm (OrderedField.inv a), mul_assoc, inv_mul (ne_of_gt ha), mul_one]
  have hrhs : (OrderedField.inv a * OrderedField.inv b) * b = OrderedField.inv a := by
    rw [mul_assoc, inv_mul (ne_of_gt hb), mul_one]
  rw [hlhs, hrhs] at h1
  exact h1

/-! ## §1. Weighted `L^p_α` Critical Exponents & Peetre Sub-Multiplicativity -/

def alphaCrit {R : Type} [OrderedField R] (n p : R) : R :=
  p * (n - (1 : R)) / (2 : R) - n

theorem theorem_B2a_weighted_lp_exponents {R : Type} [OrderedField R] (n p α : R)
    (hn1 : n - (1 : R) ≠ (0 : R)) :
    ((n - (1 : R)) + α - p * (n - (1 : R)) / (2 : R) = α - alphaCrit n p - (1 : R)) ∧
    (alphaCrit n (2 : R) = -(1 : R)) ∧
    (alphaCrit n (1 : R) = -(n + (1 : R)) / (2 : R)) ∧
    (alphaCrit n ((2 : R) * n / (n - (1 : R))) = (0 : R)) := by
  have h2pos : (0 : R) < (2 : R) := by
    rw [two_eq_one_add_one]; exact add_pos zero_lt_one zero_lt_one
  have h2ne : (2 : R) ≠ (0 : R) := ne_of_gt h2pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold alphaCrit
    let A := p * (n - (1 : R)) / (2 : R)
    change (n - (1 : R)) + α - A = α - (A - n) - (1 : R)
    rw [sub_eq, sub_eq, sub_eq, sub_eq, sub_eq, neg_add_rev, neg_neg]
    rw [add_assoc n (-(1 : R)) α, add_comm (-(1 : R)) α, ← add_assoc n α (-(1 : R)),
        add_assoc (n + α) (-(1 : R)) (-A), add_comm (-(1 : R)) (-A), ← add_assoc (n + α) (-A),
        add_comm n α, add_assoc α n (-A), add_comm n (-A), ← add_assoc α (-A) n]
  · unfold alphaCrit
    rw [mul_comm (2 : R) (n - (1 : R)), mul_div_cancel _ h2ne, sub_eq, sub_eq,
        add_assoc n (-(1 : R)) (-n), add_comm (-(1 : R)) (-n), ← add_assoc n (-n), add_neg, zero_add]
  · unfold alphaCrit
    rw [one_mul]
    apply mul_right_cancel h2ne
    rw [sub_mul, div_mul_cancel _ h2ne, div_mul_cancel _ h2ne,
        mul_comm n (2 : R), two_eq_one_add_one, right_distrib, one_mul,
        sub_eq, sub_eq, neg_add_rev, neg_add_rev,
        add_assoc n (-(1 : R)), add_comm (-(1 : R)) (-n + -n), ← add_assoc n (-n + -n),
        ← add_assoc n (-n) (-n), add_neg, zero_add, add_comm (-n) (-(1 : R)), add_comm (-(1 : R)) (-n)]
  · unfold alphaCrit
    rw [div_mul_cancel _ hn1, mul_comm (2 : R) n, mul_div_cancel _ h2ne, sub_self]

theorem theorem_B2a_peetre_base {R : Type} [OrderedField R] (a b c : R)
    (hb : (0 : R) ≤ b) (hc : (0 : R) ≤ c) (h_tri : a ≤ b + c) :
    (1 : R) + a ≤ ((1 : R) + b) * ((1 : R) + c) := by
  have hbc : (0 : R) ≤ b * c := mul_nonneg hb hc
  have h1 : (1 : R) + a ≤ (1 : R) + (b + c) := add_le_add_left (1 : R) h_tri
  have h2 : (1 : R) + (b + c) ≤ (1 : R) + (b + c) + b * c := by
    have h := add_le_add_left ((1 : R) + (b + c)) hbc
    rw [add_zero] at h; exact h
  have hexp : ((1 : R) + b) * ((1 : R) + c) = (1 : R) + (b + c) + b * c := by
    rw [left_distrib, right_distrib, right_distrib, mul_one, mul_one, one_mul,
        ← add_assoc ((1 : R) + b) c (b * c), add_assoc (1 : R) b c]
  rw [hexp]
  exact le_trans h1 h2

/-! ## §2. Connected-Exterior Order-1 Simplicity & Single-Annulus Bessel Lyapunov -/

theorem theorem_B2a_connected_exterior_order_one {R : Type} [OrderedField R]
    (E_grad I1 I2 mu : R)
    (h_ibp : -E_grad + mu * I2 = -I1)
    (h_ortho : I1 + mu * I2 = (0 : R)) :
    E_grad = (0 : R) := by
  have hmuI2 : mu * I2 = -I1 := add_left_cancel (c := I1) (by rw [h_ortho, add_neg])
  rw [hmuI2] at h_ibp
  have hneg : -E_grad = (0 : R) := by
    apply add_right_cancel (c := -I1)
    rw [h_ibp, zero_add]
  rw [← neg_neg E_grad, hneg, neg_zero]

theorem theorem_B2a_annulus_no_double_zero_lyapunov {R : Type} [OrderedField R]
    (x1 x2 u1 u2 v1 v2 : R)
    (hx1 : (0 : R) < x1) (h12 : x1 < x2)
    (hu : u1 = u2) (hv : v1 = v2)
    (h_strict_inc : u1 * u1 + (v1 * v1) / (x1 * x1) < u2 * u2 + (v2 * v2) / (x2 * x2)) :
    False := by
  have hx2 : (0 : R) < x2 := OrderedField.lt_trans _ _ _ hx1 h12
  have hx1sq : (0 : R) < x1 * x1 := mul_pos hx1 hx1
  have hx2sq : (0 : R) < x2 * x2 := mul_pos hx2 hx2
  have hsq_lt : x1 * x1 < x2 * x2 :=
    OrderedField.lt_trans _ _ _ (mul_lt_mul_of_pos_left h12 hx1) (mul_lt_mul_of_pos_right h12 hx2)
  have hinv_lt : OrderedField.inv (x2 * x2) < OrderedField.inv (x1 * x1) :=
    inv_lt_inv_pos hx1sq hx2sq hsq_lt
  have hdiv_le : (v1 * v1) / (x2 * x2) ≤ (v1 * v1) / (x1 * x1) := by
    rw [div_eq, div_eq]
    exact mul_le_mul_of_nonneg_left (le_of_lt hinv_lt) (sq_nonneg v1)
  have hW_le : u2 * u2 + (v2 * v2) / (x2 * x2) ≤ u1 * u1 + (v1 * v1) / (x1 * x1) := by
    rw [← hu, ← hv]
    exact add_le_add_left (u1 * u1) hdiv_le
  exact OrderedField.lt_irrefl _ (lt_of_lt_of_le h_strict_inc hW_le)

/-! ## §3. Angular Separation Identity, Generalized Koch Invariant Triangle & Density-Thickness -/

theorem theorem_B2a_angular_separation_lower {R : Type} [OrderedField R]
    (r ρ s : R) (hs : s * s ≤ (1 : R)) :
    (r + ρ) * (r + ρ) * (s * s) ≤ r * r + ρ * ρ - (2 : R) * r * ρ * ((1 : R) - (2 : R) * (s * s)) := by
  have h2_id : ∀ x : R, (2 : R) * x = x + x := fun x => by
    rw [two_eq_one_add_one, right_distrib, one_mul]
  let S := s * s
  have h_id : r * r + ρ * ρ - (2 : R) * r * ρ * ((1 : R) - (2 : R) * S) =
              (r + ρ) * (r + ρ) * S + (r - ρ) * (r - ρ) * ((1 : R) - S) := by
    have hrp : (r + ρ) * (r + ρ) = (r * r + ρ * ρ) + (2 : R) * (r * ρ) := by
      rw [left_distrib, right_distrib, right_distrib, mul_comm ρ r, h2_id (r * ρ),
          add_assoc, add_assoc, add_comm (r * ρ) (r * ρ + ρ * ρ), add_assoc (r * ρ) (ρ * ρ),
          add_comm (ρ * ρ) (r * ρ), ← add_assoc (r * ρ), ← add_assoc (r * r),
          add_assoc (r * r) (r * ρ + r * ρ), add_comm (r * ρ + r * ρ) (ρ * ρ), ← add_assoc]
    have hrm : (r - ρ) * (r - ρ) = (r * r + ρ * ρ) - (2 : R) * (r * ρ) := by
      rw [sub_eq, left_distrib, right_distrib, right_distrib, mul_neg, neg_mul, neg_mul_neg,
          mul_comm ρ r, h2_id (r * ρ), sub_eq, neg_add_rev, add_assoc, add_assoc]
      congr 1
      rw [add_comm (-(r * ρ)) (-(r * ρ) + ρ * ρ), add_assoc, add_comm (ρ * ρ), ← add_assoc,
          add_comm (-(r * ρ) + -(r * ρ))]
    let A := r * r + ρ * ρ
    let B := (2 : R) * (r * ρ)
    change A - (2 : R) * r * ρ * ((1 : R) - (2 : R) * S) =
           (r + ρ) * (r + ρ) * S + (r - ρ) * (r - ρ) * ((1 : R) - S)
    rw [hrp, hrm, mul_assoc (2 : R) r ρ]
    change A - B * ((1 : R) - (2 : R) * S) = (A + B) * S + (A - B) * ((1 : R) - S)
    rw [right_distrib A B S, sub_mul A B ((1 : R) - S),
        mul_sub A (1 : R) S, mul_one, mul_sub B (1 : R) S, mul_one,
        mul_sub B (1 : R) ((2 : R) * S), mul_one, h2_id S, left_distrib B S S]
    -- Reduce both sides cleanly to A + (-B + (B*S + B*S)):
    have hL : A - (B - (B * S + B * S)) = A + (-B + (B * S + B * S)) := by
      rw [sub_eq, sub_eq, neg_add_rev, neg_neg]
    have hR : (A * S + B * S) + ((A - A * S) - (B - B * S)) = A + (-B + (B * S + B * S)) := by
      rw [sub_eq, sub_eq, sub_eq, neg_add_rev, neg_neg]
      calc (A * S + B * S) + ((A + -(A * S)) + (-B + B * S))
          = ((A * S + (A + -(A * S))) + (B * S + (-B + B * S))) := by
            rw [add_assoc (A * S) (B * S), ← add_assoc (B * S) (A + -(A * S)),
                add_comm (B * S) (A + -(A * S)), add_assoc (A + -(A * S)),
                ← add_assoc (A * S) (A + -(A * S))]
        _ = A + (-B + (B * S + B * S)) := by
            have hA : A * S + (A + -(A * S)) = A := by
              rw [add_comm A (-(A * S)), ← add_assoc, add_neg, zero_add]
            have hB : B * S + (-B + B * S) = -B + (B * S + B * S) := by
              rw [← add_assoc, add_comm (B * S) (-B), add_assoc]
            rw [hA, hB]
    rw [hL, hR]
  rw [h_id]
  have h1mS : (0 : R) ≤ (1 : R) - S := sub_nonneg.mpr hs
  have hterm : (0 : R) ≤ (r - ρ) * (r - ρ) * ((1 : R) - S) := mul_nonneg (sq_nonneg (r - ρ)) h1mS
  have h := add_le_add_left ((r + ρ) * (r + ρ) * S) hterm
  rw [add_zero] at h
  exact h

theorem theorem_B2a_generalized_koch_invariant_triangle {R : Type} [OrderedField R]
    (t : R) (ht0 : (0 : R) < t) (ht1 : t < (1 : R)) :
    let d := (1 : R) + t * t
    let r := d / (OF.ofNat 4 : R)
    let cβ := ((1 : R) - t * t) / d
    let sβ := ((2 : R) * t) / d
    let x2 := r + r * (cβ * ((1 : R) / (2 : R)) + sβ * (-(t / (2 : R))))
    let y2 := r * (-(sβ * ((1 : R) / (2 : R))) + cβ * (-(t / (2 : R))))
    x2 = ((OF.ofNat 3 : R) - t * t) / (OF.ofNat 8 : R) ∧
    y2 + t * x2 = (0 : R) ∧
    (1 : R) / (OF.ofNat 4 : R) < x2 ∧
    x2 < (OF.ofNat 3 : R) / (OF.ofNat 8 : R) := by
  have h2pos : (0 : R) < (2 : R) := by rw [two_eq_one_add_one]; exact add_pos zero_lt_one zero_lt_one
  have h4_eq : (OF.ofNat 4 : R) = (2 : R) + (2 : R) := by
    change (OF.ofNat (2 + 2) : R) = (OF.ofNat 2 : R) + (OF.ofNat 2 : R); exact ofNat_add 2 2
  have h4pos : (0 : R) < (OF.ofNat 4 : R) := by rw [h4_eq]; exact add_pos h2pos h2pos
  have h8_eq : (OF.ofNat 8 : R) = (OF.ofNat 4 : R) + (OF.ofNat 4 : R) := by
    change (OF.ofNat (4 + 4) : R) = (OF.ofNat 4 : R) + (OF.ofNat 4 : R); exact ofNat_add 4 4
  have h8pos : (0 : R) < (OF.ofNat 8 : R) := by rw [h8_eq]; exact add_pos h4pos h4pos
  have h2ne : (2 : R) ≠ (0 : R) := ne_of_gt h2pos
  have h4ne : (OF.ofNat 4 : R) ≠ (0 : R) := ne_of_gt h4pos
  have h8ne : (OF.ofNat 8 : R) ≠ (0 : R) := ne_of_gt h8pos
  have h8_42 : (OF.ofNat 8 : R) = (OF.ofNat 4 : R) * (2 : R) := by
    change (OF.ofNat (4 * 2) : R) = (OF.ofNat 4 : R) * (OF.ofNat 2 : R); exact ofNat_mul 4 2
  have h3_21 : (OF.ofNat 3 : R) = (2 : R) + (1 : R) := rfl
  have h2_id : ∀ x : R, (2 : R) * x = x + x := fun x => by
    rw [two_eq_one_add_one, right_distrib, one_mul]
  let d := (1 : R) + t * t
  have htsq_pos : (0 : R) < t * t := mul_pos ht0 ht0
  have htsq_lt1 : t * t < (1 : R) := by
    have h1 := mul_lt_mul_of_pos_left ht1 ht0
    rw [mul_one] at h1
    exact OrderedField.lt_trans _ _ _ h1 ht1
  have hd_pos : (0 : R) < d := add_pos zero_lt_one htsq_pos
  have hd_ne : d ≠ (0 : R) := ne_of_gt hd_pos
  have h_prod_div : ∀ a b : R, (a / (OF.ofNat 4 : R)) * (b / (2 : R)) = (a * b) / (OF.ofNat 8 : R) := by
    intro a b
    apply mul_right_cancel h8ne
    rw [div_mul_cancel _ h8ne, h8_42, mul_comm (OF.ofNat 4 : R) (2 : R), ← mul_assoc,
        mul_assoc (a / (OF.ofNat 4 : R)), div_mul_cancel _ h2ne, mul_assoc (a / (OF.ofNat 4 : R)),
        mul_comm b (OF.ofNat 4 : R), ← mul_assoc, div_mul_cancel _ h4ne]
  have h_r_cβ : (d / (OF.ofNat 4 : R)) * (((1 : R) - t * t) / d) = ((1 : R) - t * t) / (OF.ofNat 4 : R) := by
    apply mul_right_cancel h4ne
    rw [div_mul_cancel _ h4ne, mul_assoc, mul_comm (((1 : R) - t * t) / d), ← mul_assoc,
        div_mul_cancel _ h4ne, mul_comm d, div_mul_cancel _ hd_ne]
  have h_r_sβ : (d / (OF.ofNat 4 : R)) * (((2 : R) * t) / d) = ((2 : R) * t) / (OF.ofNat 4 : R) := by
    apply mul_right_cancel h4ne
    rw [div_mul_cancel _ h4ne, mul_assoc, mul_comm (((2 : R) * t) / d), ← mul_assoc,
        div_mul_cancel _ h4ne, mul_comm d, div_mul_cancel _ hd_ne]
  have h_r_eq : d / (OF.ofNat 4 : R) = ((2 : R) * d) / (OF.ofNat 8 : R) := by
    apply mul_right_cancel h8ne
    rw [div_mul_cancel _ h8ne, h8_42, ← mul_assoc, div_mul_cancel _ h4ne, mul_comm]
  have hx2 :
      (d / (OF.ofNat 4 : R)) +
      (d / (OF.ofNat 4 : R)) *
        ((((1 : R) - t * t) / d) * ((1 : R) / (2 : R)) + (((2 : R) * t) / d) * (-(t / (2 : R)))) =
      ((OF.ofNat 3 : R) - t * t) / (OF.ofNat 8 : R) := by
    rw [left_distrib, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h_r_cβ, h_r_sβ,
        h_prod_div, h_prod_div, mul_one, h_r_eq, ← neg_div, ← add_div, ← add_div]
    congr 1
    let T := t * t
    change (2 : R) * ((1 : R) + T) + (((1 : R) - T) + -(((2 : R) * t) * t)) = (OF.ofNat 3 : R) - T
    rw [mul_assoc (2 : R) t t]
    change (2 : R) * ((1 : R) + T) + (((1 : R) - T) + -((2 : R) * T)) = (OF.ofNat 3 : R) - T
    rw [left_distrib, mul_one, h2_id T, neg_add_rev, sub_eq, sub_eq, h3_21]
    calc (2 : R) + (T + T) + ((1 : R) + -T + (-T + -T))
        = ((2 : R) + (1 : R)) + ((T + T) + ((-T + -T) + -T)) := by
          rw [add_assoc (1 : R) (-T) (-T + -T), add_comm (-T) (-T + -T),
              add_assoc (2 : R) (T + T), ← add_assoc (T + T) (1 : R),
              add_comm (T + T) (1 : R), add_assoc (1 : R) (T + T), ← add_assoc (2 : R) (1 : R)]
      _ = (2 : R) + (1 : R) + -T := by
          have hcancel : (T + T) + ((-T + -T) + -T) = -T := by
            rw [← add_assoc (T + T) (-T + -T) (-T), ← neg_add_rev T T, add_neg, zero_add]
          rw [hcancel]
  have hy2 :
      (d / (OF.ofNat 4 : R)) *
        (-((((2 : R) * t) / d) * ((1 : R) / (2 : R))) + (((1 : R) - t * t) / d) * (-(t / (2 : R)))) =
      -(t * (((OF.ofNat 3 : R) - t * t) / (OF.ofNat 8 : R))) := by
    rw [left_distrib, mul_neg, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, h_r_sβ, h_r_cβ,
        h_prod_div, h_prod_div, mul_one, ← neg_div, ← neg_div, ← add_div,
        mul_div_assoc, ← neg_div]
    congr 1
    rw [← neg_add_rev]
    congr 1
    rw [mul_comm t ((OF.ofNat 3 : R) - t * t), sub_mul, sub_mul, one_mul, h3_21,
        right_distrib, one_mul, sub_eq, sub_eq, add_assoc]
  refine ⟨hx2, ?_, ?_, ?_⟩
  · change (d / (OF.ofNat 4 : R)) *
        (-((((2 : R) * t) / d) * ((1 : R) / (2 : R))) + (((1 : R) - t * t) / d) * (-(t / (2 : R)))) +
      t * ((d / (OF.ofNat 4 : R)) +
        (d / (OF.ofNat 4 : R)) *
          ((((1 : R) - t * t) / d) * ((1 : R) / (2 : R)) + (((2 : R) * t) / d) * (-(t / (2 : R))))) = (0 : R)
    rw [hx2, hy2, neg_add]
  · change (1 : R) / (OF.ofNat 4 : R) <
      (d / (OF.ofNat 4 : R)) +
      (d / (OF.ofNat 4 : R)) *
        ((((1 : R) - t * t) / d) * ((1 : R) / (2 : R)) + (((2 : R) * t) / d) * (-(t / (2 : R))))
    rw [hx2]
    have h14 : (1 : R) / (OF.ofNat 4 : R) = (2 : R) / (OF.ofNat 8 : R) := by
      apply mul_right_cancel h8ne
      rw [div_mul_cancel _ h8ne, h8_42, ← mul_assoc, div_mul_cancel _ h4ne, one_mul]
    rw [h14, div_eq, div_eq]
    have hnum : (2 : R) < (OF.ofNat 3 : R) - t * t := by
      rw [h3_21, sub_eq, add_assoc]
      have hpos : (0 : R) < (1 : R) + -(t * t) := by
        rw [← sub_eq]; exact sub_pos.mpr htsq_lt1
      have h := OrderedField.add_lt_add_left (0 : R) ((1 : R) + -(t * t)) (2 : R) hpos
      rw [add_zero] at h; exact h
    exact mul_lt_mul_of_pos_right hnum (inv_pos h8pos)
  · change (d / (OF.ofNat 4 : R)) +
      (d / (OF.ofNat 4 : R)) *
        ((((1 : R) - t * t) / d) * ((1 : R) / (2 : R)) + (((2 : R) * t) / d) * (-(t / (2 : R)))) <
      (OF.ofNat 3 : R) / (OF.ofNat 8 : R)
    rw [hx2, div_eq, div_eq]
    have hnum : (OF.ofNat 3 : R) - t * t < (OF.ofNat 3 : R) := by
      have h := OrderedField.add_lt_add_left (0 : R) (t * t) ((OF.ofNat 3 : R) - t * t) htsq_pos
      rw [add_zero, sub_add_cancel] at h; exact h
    exact mul_lt_mul_of_pos_right hnum (inv_pos h8pos)

theorem theorem_B2a_density_to_minimal_diameter {R : Type} [OrderedField R]
    (V d r r_pow vn vnm1 : R)
    (hr : (0 : R) < r) (hrp : (0 : R) < r_pow)
    (hvn : (0 : R) < vn) (hvnm1 : (0 : R) < vnm1)
    (h_slab : V ≤ d * (vnm1 * r_pow)) :
    (vn / vnm1) * (V / (vn * (r_pow * r))) ≤ d / r := by
  have hden_pos : (0 : R) < vnm1 * (r_pow * r) := mul_pos hvnm1 (mul_pos hrp hr)
  have hvnm1_ne : vnm1 ≠ (0 : R) := ne_of_gt hvnm1
  have hr_ne : r ≠ (0 : R) := ne_of_gt hr
  have hden_ne : vnm1 * (r_pow * r) ≠ (0 : R) := ne_of_gt hden_pos
  have h_lhs : (vn / vnm1) * (V / (vn * (r_pow * r))) = V / (vnm1 * (r_pow * r)) := by
    apply mul_right_cancel hden_ne
    rw [div_mul_cancel _ hden_ne]
    rw [mul_assoc (vn / vnm1), mul_comm (V / (vn * (r_pow * r))),
        ← mul_assoc (vn / vnm1) (vnm1 * (r_pow * r)),
        ← mul_assoc (vn / vnm1) vnm1 (r_pow * r), div_mul_cancel _ hvnm1_ne,
        mul_comm (vn * (r_pow * r)), div_mul_cancel _ (ne_of_gt (mul_pos hvn (mul_pos hrp hr)))]
  have h_rhs : d / r = (d * (vnm1 * r_pow)) / (vnm1 * (r_pow * r)) := by
    apply mul_right_cancel hden_ne
    rw [div_mul_cancel _ hden_ne, mul_comm r_pow r, ← mul_assoc vnm1 r r_pow,
        mul_comm vnm1 r, mul_assoc r vnm1 r_pow, ← mul_assoc (d / r) r, div_mul_cancel _ hr_ne]
  rw [h_lhs, h_rhs, div_eq, div_eq]
  exact mul_le_mul_of_nonneg_right h_slab (le_of_lt (inv_pos hden_pos))

end Pompeiu.StageB2a
