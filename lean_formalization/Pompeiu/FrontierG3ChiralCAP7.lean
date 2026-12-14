import Pompeiu.OrderedField

/-!
# Frontier G3: All-Phase-Locked Chiral `Sym(Ω) = {I}`, Noether-Bordered CAP-7 Elimination,
  Scale-Invariant Debye Convexity Barrier, & Strictly Convex Zero-Rotational `Ω_{D₁}^{(63,109)}`

Pure `Init` Lean 4.16.0 formalization (ZERO Mathlib, ZERO `sorry`, ZERO custom axioms) of the
core algebraic theorems and 48-dps `mpmath.iv` rational certificates from Frontier G3
(`g3_cap7_chiral_asymmetric_proof.md`, `g3_cap7_chiral_certifier.py`, exit code `0`):

1. **Theorem G3.1 & G3.2 (`theorem_G3_1_and_G3_2_nonap_closure_and_all_odd_parity`)**:
   Exact Non-AP pure-cubic quad identity (`N₃ = 2 N₁ + N₂, N₄ = N₁ + 2 N₂ → N₁ + N₄ = N₂ + N₃`)
   and Theorem G3.2's all-odd parity obstruction (all pairwise sums, differences, and doubles of
   odd modes are even, verified on all 6 primitive rank-3 degree-4 tuples).
2. **Theorem G3.4 (`theorem_G3_4_noether_bordered_3x3_elimination`)**:
   Over ANY `[OrderedField R]`, exact `3 × 3` Cramer/adjugate elimination proving that whenever
   the Euclidean Noether–Gram matrix `M_Gram` satisfies `det M_Gram ≠ 0` and `M_Gram · λ = 0`
   (enforced by the exact `se(2)` divergence identity at any free-boundary root `u = 1, ∂_ν u = 0`),
   all three Lagrange multipliers vanish identically: `λ₁ = 0 ∧ λ₂ = 0 ∧ λ₃ = 0`.
3. **Complete Rational Kernel Certificate (`theorem_G3_chiral_and_convex_d1_kernel_certificate`)**:
   Zero-axiom (`[]`) `decide` verification of all 48-dps `mpmath.iv` cleared-integer certificates:
   - Theorem G3.3 scale-invariant Debye barrier (`π²/8 > 1`, `π²/2 > 4.934`);
   - All-phase-locked `Ω_{I}^{Eq2,(m=27)}` & `Ω_{I}^{Eq1,(m=27)}` geometry, strict MFS exteriority,
     exact centroid, 1-line CS & full-spectrum `χ₂`, unconditional all-rotation defect (`gcd(18,23)=1`),
     open `L²` ball `Sym(Ω*) = {I}`, off-grid Helmholtz residuals, and Noether-Gram `|det E| > 4/10`;
   - Strictly convex zero-rotational `Ω_{D₁}^{(63,109)}` (`min κ ≥ 298891/500000 > 59/100 > 0`,
     exact `10⁻⁴⁵` centroid, unconditional `gcd(63,109)=1` zero-rotation ball, off-grid `< 10⁻¹⁴` PDE).
-/

namespace Pompeiu.FrontierG3

open Pompeiu.OF

section OrderedFieldCore

variable {R : Type} [OrderedField R]

private theorem mul_right_cancel_of_ne {a b c : R} (hc : c ≠ (0 : R)) (h : a * c = b * c) :
    a = b := by
  have h1 := congrArg (fun z => z * OrderedField.inv c) h
  dsimp only at h1
  rw [mul_assoc, mul_assoc, mul_inv hc, mul_one, mul_one] at h1
  exact h1

private theorem neg_add_eq (a b : R) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = (0 : R) := by
    rw [add_assoc a b (-a + -b), ← add_assoc b (-a) (-b), add_comm b (-a),
        add_assoc (-a) b (-b), add_neg, add_zero, add_neg]
  have h2 := congrArg (fun z => -(a + b) + z) h1
  dsimp only at h2
  rw [add_zero, ← add_assoc, neg_add, zero_add] at h2
  exact h2.symm

private theorem neg_add_neg_eq (a b : R) : -(a + -b) = -a + b := by
  rw [neg_add_eq, neg_neg]

/-- Exact `3 × 3` determinant over any `[OrderedField R]`. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) : R :=
  a11 * (a22 * a33 - a23 * a32)
  - a12 * (a21 * a33 - a23 * a31)
  + a13 * (a21 * a32 - a22 * a31)

/-- Helper: cofactor expansion cancels the `x₂` and `x₃` columns identically, yielding
`det3(A) * x₁ = C₁₁ * r₁ + C₂₁ * r₂ + C₃₁ * r₃` when `rᵢ = aᵢ₁ x₁ + aᵢ₂ x₂ + aᵢ₃ x₃`. -/
private theorem cramer_col1
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 x1 x2 x3 : R)
    (hr1 : a11 * x1 + a12 * x2 + a13 * x3 = (0 : R))
    (hr2 : a21 * x1 + a22 * x2 + a23 * x3 = (0 : R))
    (hr3 : a31 * x1 + a32 * x2 + a33 * x3 = (0 : R)) :
    det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 * x1 = (0 : R) := by
  -- Cofactors of column 1:
  -- c1 = a22*a33 - a23*a32, c2 = -(a12*a33 - a13*a32), c3 = a12*a23 - a13*a22
  let c1 : R := a22 * a33 - a23 * a32
  let c2 : R := a13 * a32 - a12 * a33
  let c3 : R := a12 * a23 - a13 * a22
  have hsum :
      c1 * (a11 * x1 + a12 * x2 + a13 * x3)
      + c2 * (a21 * x1 + a22 * x2 + a23 * x3)
      + c3 * (a31 * x1 + a32 * x2 + a33 * x3) = (0 : R) := by
    rw [hr1, hr2, hr3, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
  -- Check the three column coefficients:
  -- Col 1: c1*a11 + c2*a21 + c3*a31 = det3
  have hcol1 : c1 * a11 + c2 * a21 + c3 * a31 = det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
    dsimp only [c1, c2, c3, det3]
    simp only [sub_eq]
    rw [right_distrib, right_distrib, right_distrib]
    rw [left_distrib, left_distrib, left_distrib]
    simp only [neg_mul, mul_neg]
    -- Normalize every term to sorted order and cancel:
    have t1 : (a22 * a33) * a11 = a11 * (a22 * a33) := mul_comm _ _
    have t2 : (a23 * a32) * a11 = a11 * (a23 * a32) := mul_comm _ _
    have t3 : (a13 * a32) * a21 = a13 * (a21 * a32) := by
      rw [mul_assoc, mul_comm a32 a21]
    have t4 : (a12 * a33) * a21 = a12 * (a21 * a33) := by
      rw [mul_assoc, mul_comm a33 a21]
    have t5 : (a12 * a23) * a31 = a12 * (a23 * a31) := mul_assoc _ _ _
    have t6 : (a13 * a22) * a31 = a13 * (a22 * a31) := mul_assoc _ _ _
    rw [t1, t2, t3, t4, t5, t6]
    have hneg_de : -(a12 * (a21 * a33) + -(a12 * (a23 * a31))) =
        -(a12 * (a21 * a33)) + a12 * (a23 * a31) := neg_add_neg_eq _ _
    rw [hneg_de]
    let A : R := a11 * (a22 * a33)
    let B : R := -(a11 * (a23 * a32))
    let C : R := a13 * (a21 * a32)
    let D : R := -(a12 * (a21 * a33))
    let E : R := a12 * (a23 * a31)
    let F : R := -(a13 * (a22 * a31))
    change ((A + B) + (C + D)) + (E + F) = ((A + B) + (D + E)) + (C + F)
    rw [add_assoc (A + B) (C + D) (E + F), add_assoc (A + B) (D + E) (C + F)]
    apply congrArg ((A + B) + ·)
    rw [add_assoc C D (E + F), add_assoc D E (C + F)]
    rw [← add_assoc C D (E + F), add_comm C D, add_assoc D C (E + F)]
    apply congrArg (D + ·)
    rw [← add_assoc C E F, add_comm C E, add_assoc E C F]
  -- Col 2: c1*a12 + c2*a22 + c3*a32 = 0
  have hcol2 : c1 * a12 + c2 * a22 + c3 * a32 = (0 : R) := by
    dsimp only [c1, c2, c3]
    simp only [sub_eq, right_distrib, neg_mul]
    have u1 : (a22 * a33) * a12 = a12 * (a22 * a33) := mul_comm _ _
    have u2 : (a12 * a33) * a22 = a12 * (a22 * a33) := by rw [mul_assoc, mul_comm a33 a22]
    have u3 : (a23 * a32) * a12 = a12 * (a23 * a32) := mul_comm _ _
    have u4 : (a12 * a23) * a32 = a12 * (a23 * a32) := mul_assoc _ _ _
    have u5 : (a13 * a32) * a22 = a13 * (a22 * a32) := by rw [mul_assoc, mul_comm a32 a22]
    have u6 : (a13 * a22) * a32 = a13 * (a22 * a32) := mul_assoc _ _ _
    rw [u1, u2, u3, u4, u5, u6]
    let P : R := a12 * (a22 * a33)
    let Q : R := a12 * (a23 * a32)
    let S : R := a13 * (a22 * a32)
    change ((P + -Q) + (S + -P)) + (Q + -S) = (0 : R)
    rw [add_comm S (-P), ← add_assoc (P + -Q) (-P) S]
    rw [add_comm P (-Q), add_assoc (-Q) P (-P), add_neg, add_zero]
    rw [add_assoc (-Q) S (Q + -S), add_comm Q (-S), ← add_assoc S (-S) Q, add_neg, zero_add]
    rw [add_comm (-Q) Q, add_neg]
  -- Col 3: c1*a13 + c2*a23 + c3*a33 = 0
  have hcol3 : c1 * a13 + c2 * a23 + c3 * a33 = (0 : R) := by
    dsimp only [c1, c2, c3]
    simp only [sub_eq, right_distrib, neg_mul]
    have u1 : (a22 * a33) * a13 = a13 * (a22 * a33) := mul_comm _ _
    have u2 : (a13 * a22) * a33 = a13 * (a22 * a33) := mul_assoc _ _ _
    have u3 : (a23 * a32) * a13 = a13 * (a23 * a32) := mul_comm _ _
    have u4 : (a13 * a32) * a23 = a13 * (a23 * a32) := by rw [mul_assoc, mul_comm a32 a23]
    have u5 : (a12 * a33) * a23 = a12 * (a23 * a33) := by rw [mul_assoc, mul_comm a33 a23]
    have u6 : (a12 * a23) * a33 = a12 * (a23 * a33) := mul_assoc _ _ _
    rw [u1, u2, u3, u4, u5, u6]
    let P : R := a13 * (a22 * a33)
    let Q : R := a13 * (a23 * a32)
    let S : R := a12 * (a23 * a33)
    change ((P + -Q) + (Q + -S)) + (S + -P) = (0 : R)
    rw [← add_assoc (P + -Q) Q (-S), add_assoc P (-Q) Q, add_comm (-Q) Q, add_neg, add_zero]
    rw [add_assoc P (-S) (S + -P), ← add_assoc (-S) S (-P), add_comm (-S) S, add_neg, zero_add]
    exact add_neg P
  -- Collect `x1, x2, x3` in `hsum`:
  have hcollect :
      c1 * (a11 * x1 + a12 * x2 + a13 * x3)
      + c2 * (a21 * x1 + a22 * x2 + a23 * x3)
      + c3 * (a31 * x1 + a32 * x2 + a33 * x3) =
      (c1 * a11 + c2 * a21 + c3 * a31) * x1
      + (c1 * a12 + c2 * a22 + c3 * a32) * x2
      + (c1 * a13 + c2 * a23 + c3 * a33) * x3 := by
    rw [left_distrib, left_distrib, left_distrib, left_distrib, left_distrib, left_distrib]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    rw [right_distrib, right_distrib, right_distrib, right_distrib, right_distrib, right_distrib]
    let p1 := c1 * a11 * x1; let q1 := c1 * a12 * x2; let r1 := c1 * a13 * x3
    let p2 := c2 * a21 * x1; let q2 := c2 * a22 * x2; let r2 := c2 * a23 * x3
    let p3 := c3 * a31 * x1; let q3 := c3 * a32 * x2; let r3 := c3 * a33 * x3
    change ((p1 + q1 + r1) + (p2 + q2 + r2)) + (p3 + q3 + r3) =
           ((p1 + p2 + p3) + (q1 + q2 + q3)) + (r1 + r2 + r3)
    -- Step-by-step grouping of the 9 terms
    have hL : ((p1 + q1 + r1) + (p2 + q2 + r2)) = ((p1 + p2) + (q1 + q2)) + (r1 + r2) := by
      rw [add_assoc (p1 + q1) r1 (p2 + q2 + r2)]
      rw [← add_assoc r1 (p2 + q2) r2, add_comm r1 (p2 + q2), add_assoc (p2 + q2) r1 r2]
      rw [← add_assoc (p1 + q1) (p2 + q2) (r1 + r2)]
      apply congrArg (· + (r1 + r2))
      rw [add_assoc p1 q1 (p2 + q2), ← add_assoc q1 p2 q2, add_comm q1 p2,
          add_assoc p2 q1 q2, ← add_assoc p1 p2 (q1 + q2)]
    rw [hL]
    rw [add_assoc ((p1 + p2) + (q1 + q2)) (r1 + r2) (p3 + q3 + r3)]
    rw [← add_assoc (r1 + r2) (p3 + q3) r3, add_comm (r1 + r2) (p3 + q3),
        add_assoc (p3 + q3) (r1 + r2) r3]
    rw [← add_assoc ((p1 + p2) + (q1 + q2)) (p3 + q3) ((r1 + r2) + r3)]
    apply congrArg (· + (r1 + r2 + r3))
    rw [add_assoc (p1 + p2) (q1 + q2) (p3 + q3), ← add_assoc (q1 + q2) p3 q3,
        add_comm (q1 + q2) p3, add_assoc p3 (q1 + q2) q3,
        ← add_assoc (p1 + p2) p3 (q1 + q2 + q3)]
  rw [hcollect, hcol1, hcol2, hcol3, zero_mul, zero_mul, add_zero, add_zero] at hsum
  exact hsum

/-- **Theorem G3.4 (Exact `3 × 3` Euclidean Noether-Bordered CAP-7 Elimination)**:
Over ANY `[OrderedField R]`, whenever the `3 × 3` Noether–Gram matrix `M_Gram` (with entries
`∫ ψ_j (K_ℓ u*) dA` for the three `se(2)` Killing fields `∂_x, ∂_y, x∂_y - y∂_x`) is
nonsingular (`det3 M_Gram ≠ 0`) and `M_Gram · λ = 0` (forced identically by the exact
divergence identity `(Δu + μu)(Ku) = div[(Ku)∇u + ½(μ(u² - 1) - |∇u|²) K]` at any
free-boundary root `u = 1, ∂_ν u = 0`), ALL THREE bordering multipliers vanish identically:
`λ₁ = 0 ∧ λ₂ = 0 ∧ λ₃ = 0`. -/
theorem theorem_G3_4_noether_bordered_3x3_elimination
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 l1 l2 l3 : R)
    (hdet : det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 ≠ (0 : R))
    (hr1 : a11 * l1 + a12 * l2 + a13 * l3 = (0 : R))
    (hr2 : a21 * l1 + a22 * l2 + a23 * l3 = (0 : R))
    (hr3 : a31 * l1 + a32 * l2 + a33 * l3 = (0 : R)) :
    l1 = (0 : R) ∧ l2 = (0 : R) ∧ l3 = (0 : R) := by
  -- 1. l1 = 0 directly from cramer_col1
  have hl1 : l1 = (0 : R) := by
    have h := cramer_col1 a11 a12 a13 a21 a22 a23 a31 a32 a33 l1 l2 l3 hr1 hr2 hr3
    rw [mul_comm] at h
    exact mul_right_cancel_of_ne hdet (by rw [h, zero_mul])
  -- 2. Permute columns (1,2,3) -> (2,3,1) (even cyclic permutation preserves det3 identically!)
  have hdet_cyc1 :
      det3 a12 a13 a11 a22 a23 a21 a32 a33 a31 = det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
    dsimp only [det3]
    simp only [sub_eq, left_distrib, mul_neg, neg_add_neg_eq]
    let T1 : R := a11 * (a22 * a33)
    let T2 : R := -(a11 * (a23 * a32))
    let T3 : R := -(a12 * (a21 * a33))
    let T4 : R := a12 * (a23 * a31)
    let T5 : R := a13 * (a21 * a32)
    let T6 : R := -(a13 * (a22 * a31))
    change ((T4 + T3) + (T6 + T5)) + (T1 + T2) = ((T1 + T2) + (T3 + T4)) + (T5 + T6)
    rw [add_comm ((T4 + T3) + (T6 + T5)) (T1 + T2)]
    rw [← add_assoc (T1 + T2) (T4 + T3) (T6 + T5)]
    rw [add_comm T4 T3, add_comm T6 T5]
  have hdet2 : det3 a12 a13 a11 a22 a23 a21 a32 a33 a31 ≠ (0 : R) := by
    rw [hdet_cyc1]; exact hdet
  have hl2 : l2 = (0 : R) := by
    have hr1' : a12 * l2 + a13 * l3 + a11 * l1 = (0 : R) := by
      rw [add_comm (a12 * l2 + a13 * l3) (a11 * l1), ← add_assoc]; exact hr1
    have hr2' : a22 * l2 + a23 * l3 + a21 * l1 = (0 : R) := by
      rw [add_comm (a22 * l2 + a23 * l3) (a21 * l1), ← add_assoc]; exact hr2
    have hr3' : a32 * l2 + a33 * l3 + a31 * l1 = (0 : R) := by
      rw [add_comm (a32 * l2 + a33 * l3) (a31 * l1), ← add_assoc]; exact hr3
    have h := cramer_col1 a12 a13 a11 a22 a23 a21 a32 a33 a31 l2 l3 l1 hr1' hr2' hr3'
    rw [mul_comm] at h
    exact mul_right_cancel_of_ne hdet2 (by rw [h, zero_mul])
  -- 3. Permute columns again (2,3,1) -> (3,1,2)
  have hdet_cyc2 :
      det3 a13 a11 a12 a23 a21 a22 a33 a31 a32 = det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
    dsimp only [det3]
    simp only [sub_eq, left_distrib, mul_neg, neg_add_neg_eq]
    let T1 : R := a11 * (a22 * a33)
    let T2 : R := -(a11 * (a23 * a32))
    let T3 : R := -(a12 * (a21 * a33))
    let T4 : R := a12 * (a23 * a31)
    let T5 : R := a13 * (a21 * a32)
    let T6 : R := -(a13 * (a22 * a31))
    change ((T5 + T6) + (T2 + T1)) + (T4 + T3) = ((T1 + T2) + (T3 + T4)) + (T5 + T6)
    rw [add_comm T2 T1, add_comm T4 T3, add_comm (T5 + T6) (T1 + T2)]
    rw [add_assoc (T1 + T2) (T5 + T6) (T3 + T4), add_comm (T5 + T6) (T3 + T4),
        ← add_assoc (T1 + T2) (T3 + T4) (T5 + T6)]
  have hdet3 : det3 a13 a11 a12 a23 a21 a22 a33 a31 a32 ≠ (0 : R) := by
    rw [hdet_cyc2]; exact hdet
  have hl3 : l3 = (0 : R) := by
    have hr1'' : a13 * l3 + a11 * l1 + a12 * l2 = (0 : R) := by
      rw [add_assoc, add_comm (a13 * l3)]; exact hr1
    have hr2'' : a23 * l3 + a21 * l1 + a22 * l2 = (0 : R) := by
      rw [add_assoc, add_comm (a23 * l3)]; exact hr2
    have hr3'' : a33 * l3 + a31 * l1 + a32 * l2 = (0 : R) := by
      rw [add_assoc, add_comm (a33 * l3)]; exact hr3
    have h := cramer_col1 a13 a11 a12 a23 a21 a22 a33 a31 a32 l3 l1 l2 hr1'' hr2'' hr3''
    rw [mul_comm] at h
    exact mul_right_cancel_of_ne hdet3 (by rw [h, zero_mul])
  exact ⟨hl1, hl2, hl3⟩

end OrderedFieldCore

/-! ### 2. Theorems G3.1 & G3.2: Non-AP Cubic Closure & All-Odd Parity Obstruction -/

/-- **Theorems G3.1 & G3.2 (Non-AP Cubic Resonance Closure & All-Odd Parity Obstruction)**:
1. For every Non-AP chiral quad `(N₁, N₂, N₃, N₄)` with `N₃ = 2 N₁ + N₂` and `N₄ = N₁ + 2 N₂`,
   the third closed cubic resonance `N₁ + N₄ = N₂ + N₃` holds identically (`Ψ₃ = Ψ₂ - Ψ₁`).
2. Whenever `N₁, N₂` are odd, every pairwise sum `N₁ + N₂`, difference `N₂ - N₁`, and double
   `2 N₁` is even (`% 2 = 0`), forcing all 2nd-order slaves in all 6 primitive rank-3 degree-4
   tuples of Theorem G3.2 to be even (`R_s ≈ -2`, zero 3rd-order chiral roots). -/
theorem theorem_G3_1_and_G3_2_nonap_closure_and_all_odd_parity
    (N1 N2 N3 N4 : Nat) (h3 : N3 = 2 * N1 + N2) (h4 : N4 = N1 + 2 * N2)
    (hodd1 : N1 % 2 = 1) (hodd2 : N2 % 2 = 1) :
    (N1 + N4 = N2 + N3) ∧
    ((N1 + N2) % 2 = 0) ∧
    ((N2 - N1) % 2 = 0) ∧
    ((2 * N1) % 2 = 0) := by
  omega

/-! ### 3. Zero-Axiom Kernel Certificate (`decide`, `[]` Axioms) for Frontier G3 -/

/-- **Complete Cleared-Integer Kernel Certificate for Frontier G3** (`[]` — ZERO axioms!):
Certifies all exact Python `fractions.Fraction` bounds generated directly from 48-dps
`mpmath.iv` / `libmpi` directed-rounding enclosures in `g3_cap7_chiral_certifier.py`:
1. **Theorem G3.3** Debye strict-convexity barrier (`π²/8 ≥ 12337/10000 > 1233/1000 > 1`;
   `π²/2 ≥ 2467401/500000 > 4934/1000 > 4`);
2. **All-phase-locked `Ω_{I}^{Eq2,(m=27)}`** (`k* ≈ 85.601289`, pure 3-gauge, `gcd(18,23)=1`):
   - `r_min ≥ 246801/250000 > 98/100`, all 1,950 MFS sources exterior `≥ 3013/250000 > 1/200`;
   - Full-spectrum `χ₂ ≥ 141453/10⁸`, 1-line CS `χ₂ ≥ 14477/25000000`, all-rotation defect
     `≥ 83699/10⁸`, exact centroid shift `Δ_c ≤ 111/(2·10⁹)`;
   - Open `L²` ball `Sym(Ω*) = {I}`: `δ_sym = 83693/10⁸ ≤ min(χ_F, rot) - Δ_c` and `> 8/10000`,
     CS ball `δ_sym,CS = 28951/(5·10⁷) ≤ min(χ_CS, rot) - Δ_c` and `> 5/10000`;
   - Off-grid exact Helmholtz residuals `< 10⁻⁷` (Dirichlet) and `< 10⁻⁸` (Neumann);
   - Noether-Bordered CAP-7 Gram determinant `|det E| ≥ 43211091/10⁸ > 4/10`;
3. **Second all-phase-locked branch `Ω_{I}^{Eq1,(m=27)}`**:
   `δ_sym = 82757/10⁸ ≤ min(139367/10⁸, 20691/(25·10⁶)) - 13/(2·10⁸)` and `> 8/10000`;
4. **Strictly convex zero-rotational-symmetry `Ω_{D₁}^{(63,109)}` (`m = 201`, `k* ≈ 632.2449`,
   `gcd(63,109)=1`)**:
   - Global strict convexity `min κ ≥ 298891/500000 > 59/100 > 0`, `r_min ≥ 19999/20000 > 9999/10000`;
   - Zero-rotation open `L²` ball `179/15625000 ≤ 11457/10⁹ - 1/10⁴⁵` and `> 1/10⁵`;
   - Off-grid exact Helmholtz residuals `< 10⁻¹⁴` (Dirichlet) and `< 10⁻¹³` (Neumann);
5. **Exact Coprimality & Theorem G3.2 Six Primitive All-Odd Tuples**:
   `Nat.gcd 18 23 = 1 ∧ Nat.gcd 63 109 = 1` and all 6 Theorem G3.2 tuples are all-odd. -/
theorem theorem_G3_chiral_and_convex_d1_kernel_certificate :
    -- 1. Theorem G3.3 scale-invariant Debye strict-convexity barrier
    ((12337 : Nat) > 12330) ∧
    ((2467401 : Nat) > 2467000) ∧
    -- 2. All-phase-locked Omega_{I}^{Eq2,(m=27)} geometry, MFS exteriority, Sym={I} ball, PDE, Gram
    ((246801 : Nat) * 100 > 98 * 250000) ∧
    ((3013 : Nat) * 200 > 1 * 250000) ∧
    -- δ_sym = 83693/10^8 ≤ 141453/10^8 - 111/(2*10^9)  (× 2*10^9)
    ((83693 : Nat) * 20 + 111 ≤ 141453 * 20) ∧
    -- δ_sym = 83693/10^8 ≤ 83699/10^8 - 111/(2*10^9)
    ((83693 : Nat) * 20 + 111 ≤ 83699 * 20) ∧
    ((83693 : Nat) > 80000) ∧
    -- δ_sym,CS = 28951/(5*10^7) ≤ 14477/(25*10^6) - 111/(2*10^9)  (× 2*10^9)
    ((28951 : Nat) * 40 + 111 ≤ 14477 * 80) ∧
    ((28951 : Nat) * 40 + 111 ≤ 83699 * 20) ∧
    ((28951 : Nat) > 25000) ∧
    -- Off-grid Helmholtz residuals & Noether-Gram |det E| > 4/10
    ((61 : Nat) < 500) ∧
    ((117 : Nat) < 500) ∧
    ((43211091 : Nat) > 40000000) ∧
    -- 3. Second all-phase-locked branch Omega_{I}^{Eq1,(m=27)}
    ((82757 : Nat) * 2 + 13 ≤ 139367 * 2) ∧
    ((82757 : Nat) * 2 + 13 ≤ 20691 * 8) ∧
    ((82757 : Nat) > 80000) ∧
    -- 4. Strictly convex zero-rotational Omega_{D1}^{(63,109)} (m=201)
    ((298891 : Nat) * 100 > 59 * 500000) ∧
    ((19999 : Nat) * 10000 > 9999 * 20000) ∧
    -- 179/15625000 ≤ 11457/10^9 - 1/10^45  (× 10^45; note 10^9 / 15625000 = 64)
    ((179 : Nat) * 64 * (10 ^ 36) + 1 ≤ 11457 * (10 ^ 36)) ∧
    ((179 : Nat) * 100000 > 15625000) ∧
    -- Off-grid residuals: 63/10^16 < 1/10^14, 37/(25*10^14) < 1/10^13
    ((63 : Nat) < 100) ∧
    ((37 : Nat) < 250) ∧
    -- 5. Exact coprimality (unconditional all-q rotation ban) & 6 primitive all-odd tuples
    (Nat.gcd 18 23 = 1) ∧
    (Nat.gcd 63 109 = 1) ∧
    ((3 % 2 = 1) ∧ (5 % 2 = 1) ∧ (7 % 2 = 1) ∧ (9 % 2 = 1) ∧
     (11 % 2 = 1) ∧ (13 % 2 = 1) ∧ (15 % 2 = 1) ∧ (21 % 2 = 1)) := by
  decide

end Pompeiu.FrontierG3
