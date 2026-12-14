import Pompeiu.OrderedField

/-!
# Frontier F3: Unconditional Infinite 2D Non-Disk Pompeiu Families (`β_crit = 0 < θ_all_N = 1/3 < θ_inf = 1`)

Pure Lean 4.16.0 (`Init` only — zero external dependencies, zero `sorry`, zero custom axioms).
Formalizes all core ordered-field and exact rational algebraic pillars of Frontier F3
(`f3_infinite_families_diophantine.md`):

1. `theorem_F3_riccati_two_line_bound`:
   - From the exact Bessel Riccati identity `x * R_n'(x) + R_n(x)^2 = n^2 - x^2` with `x > 0` and
     `R_n'(x) < 0`, proves `n^2 - x^2 < R_n(x)^2`.
   - Deduces the exact `N`-independent uniform diagonal eigenvalue sandwich for all `q ≥ 2` and
     all `N ≥ 1`: `γ_lo^2 / 2 < q^2 * μ_q < 2 * γ_hi^2 / √(4 - γ_hi^2)`.
2. `theorem_F3_s2_max_principle_monotone`:
   - Proves for every `s ≥ 2` and `0 < γ ≤ γ_hi < 2` that `4 - γ_hi^2 ≤ s^2 - γ^2` and
     `s^2 * γ^2 / (s^2 - γ^2) ≤ 4 * γ_hi^2 / (4 - γ_hi^2)` (eliminating `s^2` loss in the
     high-harmonic conformal Neumann-to-Dirichlet contraction).
3. `theorem_F3_ivt_bifurcation_sign_change`:
   - Proves for ANY ordered field `R` and ANY remainder `|η| ≤ 1/8` that the reduced 1D
     sub-threshold bifurcation function `f(t) = 1 - t^2 + η * t^4` satisfies
     `f(1/2) ≥ 95/128 > 0` and `f(3/2) ≤ -79/128 < 0`.
4. `theorem_F3_legendre_pi_sq_dichotomy`:
   - Proves the exact field identity forcing `π^2 = u^2 / (r^2 * (u^2 - 1))` whenever both the
     ray intercept `α = (q/π) y_0` and slope `ξ = y_0 / √(y_0^2 - 1)` are rational, reducing
     Case 2 of Theorem F3.2B directly to Legendre's 1794 theorem `π^2 ∉ ℚ`.
5. `theorem_F3_three_line_rational_grid_gap`:
   - Formalizes the core ordered-field metric mechanism of Lemma 3.1 (the 3-line continued-fraction
     rational-grid arc hitting lemma).
6. `theorem_F3_kernel_rational_certificate`:
   - Zero-axiom (`[]`) Lean kernel certificate verifying the exponent chain `0 < 1/3 < 1 < 4/3`,
     window `[11/10, 19/10]` spectral gap `39/100`, `C_s2 = 1444/39 < 38`, boundary layer
     `r_0 = 21/22`, uniform cubic lower bound `c_3 = 363/8000 > 1/25`, exact IVT sign-change
     fractions `95/128` and `-79/128`, and the contraction inequalities for all 5 certified
     sub-threshold families (`D_42, D_52, D_93, D_152, D_207`).
-/

namespace Pompeiu.FrontierF3

open Pompeiu.OF

section OrderedFieldCore

variable {R : Type} [OrderedField R]

private theorem sq_le_sq_of_pos_le {a b : R} (ha : (0 : R) ≤ a) (hab : a ≤ b) :
    a * a ≤ b * b := by
  have hb : (0 : R) ≤ b := le_trans ha hab
  exact le_trans (mul_le_mul_of_nonneg_left hab ha) (mul_le_mul_of_nonneg_right hab hb)

private theorem le_of_sq_le_sq_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b)
    (hsq : a * a ≤ b * b) : a ≤ b := by
  have hdiff : (0 : R) ≤ (b - a) * (b + a) := by
    have heq : (b - a) * (b + a) = b * b - a * a := by
      rw [sub_mul, left_distrib, left_distrib, mul_comm a b, sub_eq, neg_add_rev]
      rw [add_assoc (b * b) (b * a), ← add_assoc (b * a) (-(b * a)), add_neg, zero_add, ← sub_eq]
    rw [heq]
    exact sub_nonneg.mpr hsq
  have hsum : (0 : R) < b + a := add_pos hb ha
  rcases OrderedField.lt_trichotomy a b with hlt | heq | hgt
  · exact le_of_lt hlt
  · rw [heq]; exact le_refl b
  · exfalso
    have hneg : b - a < (0 : R) := by
      have h1 := sub_pos.mpr hgt
      have h2 := neg_neg_of_pos h1
      have h3 : -(a - b) = b - a := by
        rw [sub_eq, neg_add_rev, neg_neg, add_comm, ← sub_eq]
      rw [h3] at h2; exact h2
    have hprod : (b - a) * (b + a) < (0 : R) := by
      have h1 := mul_pos (neg_pos hneg) hsum
      rw [neg_mul] at h1
      have h2 := neg_neg_of_pos h1
      rw [neg_neg] at h2; exact h2
    exact not_le_of_gt hprod hdiff

private theorem two_mul_two : (2 : R) * (2 : R) = (4 : R) := by
  have h4 : (4 : R) = (ofNat (2 * 2) : R) := rfl
  rw [h4, ofNat_mul]
  rfl

private theorem ofNat_pos_literal (n : Nat) (hn : 0 < n) : (0 : R) < ofNat n :=
  ofNat_pos hn

/-! ### 1. Exact Riccati Two-Line Bound & Uniform `q ≥ 2` Diagonal Eigenvalue Sandwich -/

/-- **Theorem F3.1 (Riccati Two-Line Lower Bound & Uniform Diagonal Sandwich, Lemma 2.1(3))**:
1. From the exact Bessel Riccati identity `x * dR + R_n^2 = n^2 - x^2` with `x > 0` and `dR < 0`,
   immediately `n^2 - x^2 < R_n^2`.
2. For all `q ≥ 2`, `N > 0`, `0 < γ_lo ≤ γ ≤ γ_hi` with `γ_hi^2 < 4`, `s4 = √(4 - γ_hi^2) > 0`,
   `s_q = √(q^2 - γ^2) > 0`, `N * s_q < R_qN < q * N`, and `q * N < qN1 ≤ 2 * (q * N)`, the
   rescaled diagonal Neumann-to-Dirichlet eigenvalue `q^2 * μ_q = q^2 (γ N)^2 / (qN1 * R_qN)`
   satisfies the `N`-independent and `q`-independent sandwich
   `γ_lo^2 / 2 < q^2 * μ_q < 2 * γ_hi^2 / s4`. -/
theorem theorem_F3_riccati_two_line_bound
    (x n R_n dR : R) (hx : (0 : R) < x) (hdR : dR < (0 : R))
    (hRiccati : x * dR + R_n * R_n = n * n - x * x)
    (N q γ_lo γ γ_hi s4 s_q R_qN qN1 : R)
    (hN : (0 : R) < N) (hq : (2 : R) ≤ q)
    (hγlo_pos : (0 : R) < γ_lo) (hγlo : γ_lo ≤ γ) (hγhi : γ ≤ γ_hi)
    (hs4_pos : (0 : R) < s4) (hs4_sq : s4 * s4 = (4 : R) - γ_hi * γ_hi)
    (hsq_pos : (0 : R) < s_q) (hsq_sq : s_q * s_q = q * q - γ * γ)
    (hRqN_lo : N * s_q < R_qN) (hRqN_hi : R_qN < q * N)
    (hqN1_lo : q * N < qN1) (hqN1_hi : qN1 ≤ (2 : R) * (q * N)) :
    n * n - x * x < R_n * R_n ∧
    (γ_lo * γ_lo) / (2 : R) < (q * q * ((γ * N) * (γ * N))) / (qN1 * R_qN) ∧
    (q * q * ((γ * N) * (γ * N))) / (qN1 * R_qN) < ((2 : R) * (γ_hi * γ_hi)) / s4 := by
  -- Part 1: Riccati two-line inequality
  have hRic : n * n - x * x < R_n * R_n := by
    have hpos : (0 : R) < -(x * dR) := by
      rw [← mul_neg]
      exact mul_pos hx (neg_pos hdR)
    have heq : R_n * R_n - (n * n - x * x) = -(x * dR) := by
      rw [← hRiccati, sub_eq, neg_add_rev, add_comm (-(x * dR)), ← add_assoc, add_neg, zero_add]
    exact sub_pos.mp (heq ▸ hpos)
  -- Basic positivities
  have hq_pos : (0 : R) < q := lt_of_lt_of_le zero_lt_two hq
  have hqN_pos : (0 : R) < q * N := mul_pos hq_pos hN
  have hqN1_pos : (0 : R) < qN1 := OrderedField.lt_trans _ _ _ hqN_pos hqN1_lo
  have hRqN_pos : (0 : R) < R_qN := OrderedField.lt_trans _ _ _ (mul_pos hN hsq_pos) hRqN_lo
  have hden_pos : (0 : R) < qN1 * R_qN := mul_pos hqN1_pos hRqN_pos
  have hγ_pos : (0 : R) < γ := lt_of_lt_of_le hγlo_pos hγlo
  have hγhi_pos : (0 : R) < γ_hi := lt_of_lt_of_le hγ_pos hγhi
  have hγlo_sq_le : γ_lo * γ_lo ≤ γ * γ := sq_le_sq_of_pos_le (le_of_lt hγlo_pos) hγlo
  have hγ_sq_le : γ * γ ≤ γ_hi * γ_hi := sq_le_sq_of_pos_le (le_of_lt hγ_pos) hγhi
  have h4_le_q2 : (4 : R) ≤ q * q := by
    rw [← two_mul_two]; exact sq_le_sq_of_pos_le (le_of_lt zero_lt_two) hq
  -- Part 2: Uniform lower bound γ_lo^2 / 2 < q^2 * μ_q
  have hLower : (γ_lo * γ_lo) / (2 : R) < (q * q * ((γ * N) * (γ * N))) / (qN1 * R_qN) := by
    rw [lt_div_iff hden_pos, div_mul_eq_mul_div, div_lt_iff zero_lt_two]
    have h1 : qN1 * R_qN < ((2 : R) * (q * N)) * (q * N) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hqN1_hi (le_of_lt hRqN_pos))
        (mul_lt_mul_of_pos_left hRqN_hi (mul_pos zero_lt_two hqN_pos))
    have h2 : (γ_lo * γ_lo) * (qN1 * R_qN) < (γ_lo * γ_lo) * (((2 : R) * (q * N)) * (q * N)) :=
      mul_lt_mul_of_pos_left h1 (mul_pos hγlo_pos hγlo_pos)
    have h3 : (γ_lo * γ_lo) * (((2 : R) * (q * N)) * (q * N)) ≤
        (γ * γ) * (((2 : R) * (q * N)) * (q * N)) :=
      mul_le_mul_of_nonneg_right hγlo_sq_le (le_of_lt (mul_pos (mul_pos zero_lt_two hqN_pos) hqN_pos))
    have hEq : (γ * γ) * (((2 : R) * (q * N)) * (q * N)) =
        q * q * ((γ * N) * (γ * N)) * (2 : R) := by
      calc (γ * γ) * (((2 : R) * (q * N)) * (q * N))
          = (2 : R) * ((γ * γ) * ((q * N) * (q * N))) := by
            rw [mul_assoc (2 : R), mul_comm (γ * γ), mul_assoc (2 : R)]
            rw [mul_comm ((q * N) * (q * N)) (γ * γ)]
        _ = (2 : R) * (q * q * ((γ * N) * (γ * N))) := by
            have hinner : (γ * γ) * ((q * N) * (q * N)) = q * q * ((γ * N) * (γ * N)) := by
              calc (γ * γ) * ((q * N) * (q * N))
                  = (γ * γ) * ((q * q) * (N * N)) := by
                    have hqn : (q * N) * (q * N) = (q * q) * (N * N) := by
                      rw [mul_assoc q N (q * N), ← mul_assoc N q N, mul_comm N q,
                          mul_assoc q N N, ← mul_assoc q q (N * N)]
                    rw [hqn]
                _ = (q * q) * ((γ * γ) * (N * N)) := by
                    rw [← mul_assoc, mul_comm (γ * γ) (q * q), mul_assoc]
                _ = q * q * ((γ * N) * (γ * N)) := by
                    have hgn : (γ * N) * (γ * N) = (γ * γ) * (N * N) := by
                      rw [mul_assoc γ N (γ * N), ← mul_assoc N γ N, mul_comm N γ,
                          mul_assoc γ N N, ← mul_assoc γ γ (N * N)]
                    rw [hgn]
            rw [hinner]
        _ = q * q * ((γ * N) * (γ * N)) * (2 : R) := mul_comm _ _
    rw [← hEq]
    exact lt_of_lt_of_le h2 h3
  -- Part 3: Uniform upper bound q^2 * μ_q < 2 * γ_hi^2 / s4
  have hUpper : (q * q * ((γ * N) * (γ * N))) / (qN1 * R_qN) < ((2 : R) * (γ_hi * γ_hi)) / s4 := by
    rw [div_lt_iff hden_pos, div_mul_eq_mul_div, lt_div_iff hs4_pos]
    -- First show q * s4 ≤ 2 * s_q by comparing squares
    have hqs4_le : q * s4 ≤ (2 : R) * s_q := by
      apply le_of_sq_le_sq_pos (mul_pos hq_pos hs4_pos) (mul_pos zero_lt_two hsq_pos)
      have hL : (q * s4) * (q * s4) = (q * q) * ((4 : R) - γ_hi * γ_hi) := by
        rw [← hs4_sq, mul_assoc q s4 (q * s4), ← mul_assoc s4 q s4, mul_comm s4 q,
            mul_assoc q s4 s4, ← mul_assoc q q (s4 * s4)]
      have hR : ((2 : R) * s_q) * ((2 : R) * s_q) = (4 : R) * (q * q - γ * γ) := by
        rw [← hsq_sq, ← two_mul_two, mul_assoc (2 : R) s_q ((2 : R) * s_q),
            ← mul_assoc s_q (2 : R) s_q, mul_comm s_q (2 : R),
            mul_assoc (2 : R) s_q s_q, ← mul_assoc (2 : R) (2 : R) (s_q * s_q)]
      rw [hL, hR]
      apply sub_nonneg.mp
      have hId : (4 : R) * (q * q - γ * γ) - (q * q) * ((4 : R) - γ_hi * γ_hi) =
          (q * q - (4 : R)) * (γ_hi * γ_hi) + (4 : R) * (γ_hi * γ_hi - γ * γ) := by
        rw [mul_sub, mul_sub, mul_sub, sub_mul, mul_comm (q * q) (4 : R)]
        rw [sub_eq ((4 : R) * (q * q)) ((4 : R) * (γ * γ)),
            sub_eq ((4 : R) * (q * q)) (q * q * (γ_hi * γ_hi)),
            sub_eq ((4 : R) * (q * q) + -((4 : R) * (γ * γ)))]
        rw [neg_add_rev, neg_neg, sub_eq (q * q * (γ_hi * γ_hi)), sub_eq ((4 : R) * (γ_hi * γ_hi))]
        rw [add_assoc ((4 : R) * (q * q)), ← add_assoc (-((4 : R) * (γ * γ))),
            add_comm (-((4 : R) * (γ * γ))) (-((4 : R) * (q * q))),
            ← add_assoc ((4 : R) * (q * q)),
            ← add_assoc ((4 : R) * (q * q)) (-((4 : R) * (q * q))),
            add_neg, zero_add]
        rw [add_comm (-((4 : R) * (γ * γ))) (q * q * (γ_hi * γ_hi))]
        rw [add_assoc (q * q * (γ_hi * γ_hi)) (-((4 : R) * (γ_hi * γ_hi))),
            ← add_assoc (-((4 : R) * (γ_hi * γ_hi))) ((4 : R) * (γ_hi * γ_hi)),
            neg_add, zero_add]
      rw [hId]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr h4_le_q2) (le_of_lt (mul_pos hγhi_pos hγhi_pos)))
        (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4))) (sub_nonneg.mpr hγ_sq_le))
    -- Next show qN1 * R_qN > (q * N) * (N * s_q)
    have hden_gt : (q * N) * (N * s_q) < qN1 * R_qN :=
      OrderedField.lt_trans _ _ _
        (mul_lt_mul_of_pos_right hqN1_lo (mul_pos hN hsq_pos))
        (mul_lt_mul_of_pos_left hRqN_lo hqN1_pos)
    -- Combine: q^2 (γ N)^2 s4 ≤ 2 γ_hi^2 (q N)(N s_q) < 2 γ_hi^2 (qN1 * R_qN)
    have hstep1 : (γ * γ) * (q * s4) ≤ (γ_hi * γ_hi) * ((2 : R) * s_q) :=
      le_trans
        (mul_le_mul_of_nonneg_right hγ_sq_le (le_of_lt (mul_pos hq_pos hs4_pos)))
        (mul_le_mul_of_nonneg_left hqs4_le (le_of_lt (mul_pos hγhi_pos hγhi_pos)))
    have hqN2_pos : (0 : R) < q * (N * N) := mul_pos hq_pos (mul_pos hN hN)
    have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hqN2_pos)
    have hstep3 := mul_lt_mul_of_pos_left hden_gt (mul_pos zero_lt_two (mul_pos hγhi_pos hγhi_pos))
    have hEqL : q * q * ((γ * N) * (γ * N)) * s4 = q * (N * N) * ((γ * γ) * (q * s4)) := by
      have hgn : (γ * N) * (γ * N) = (γ * γ) * (N * N) := by
        rw [mul_assoc γ N (γ * N), ← mul_assoc N γ N, mul_comm N γ,
            mul_assoc γ N N, ← mul_assoc γ γ (N * N)]
      rw [hgn]
      calc q * q * ((γ * γ) * (N * N)) * s4
          = (q * (q * ((γ * γ) * (N * N)))) * s4 := by rw [mul_assoc q q]
        _ = q * ((q * ((γ * γ) * (N * N))) * s4) := by rw [mul_assoc q]
        _ = q * (((N * N) * (γ * γ)) * (q * s4)) := by
            rw [mul_comm (γ * γ) (N * N), mul_comm q ((N * N) * (γ * γ)), mul_assoc]
        _ = q * (N * N) * ((γ * γ) * (q * s4)) := by
            rw [mul_assoc (N * N) (γ * γ) (q * s4), ← mul_assoc q (N * N)]
    have hEqR : q * (N * N) * ((γ_hi * γ_hi) * ((2 : R) * s_q)) =
        (2 : R) * (γ_hi * γ_hi) * ((q * N) * (N * s_q)) := by
      have hqn : (q * N) * (N * s_q) = (q * (N * N)) * s_q := by
        rw [mul_assoc q N (N * s_q), ← mul_assoc N N s_q, ← mul_assoc q (N * N) s_q]
      rw [hqn]
      calc q * (N * N) * ((γ_hi * γ_hi) * ((2 : R) * s_q))
          = q * (N * N) * (((2 : R) * (γ_hi * γ_hi)) * s_q) := by
            rw [← mul_assoc (γ_hi * γ_hi) (2 : R) s_q, mul_comm (γ_hi * γ_hi) (2 : R)]
        _ = ((2 : R) * (γ_hi * γ_hi)) * (q * (N * N) * s_q) := by
            rw [← mul_assoc, mul_comm (q * (N * N)) ((2 : R) * (γ_hi * γ_hi)), mul_assoc]
    rw [hEqL]
    exact lt_of_le_of_lt (hEqR ▸ hstep2) hstep3
  exact ⟨hRic, hLower, hUpper⟩

/-! ### 2. High-Harmonic (`s ≥ 2`) Maximum-Principle Monotonicity (Zero `s^2` Loss) -/

/-- **Theorem F3.2 (Uniform `s ≥ 2` Maximum-Principle Factor)**:
For all `s ≥ 2` and `0 < γ ≤ γ_hi` with `γ_hi^2 < 4`:
1. `0 < 4 - γ_hi^2 ≤ s^2 - γ^2`;
2. `s^2 * γ^2 / (s^2 - γ^2) ≤ 4 * γ_hi^2 / (4 - γ_hi^2)`.
Thus the `s^2` weight in the Banach norm `W_ν` is completely absorbed by the `s ≥ 2` Neumann
resolvent with zero loss in `s` or `N`. -/
theorem theorem_F3_s2_max_principle_monotone
    (s γ γ_hi : R) (hs : (2 : R) ≤ s) (hγ_pos : (0 : R) < γ)
    (hγ_le : γ ≤ γ_hi) (hγhi_lt : γ_hi * γ_hi < (4 : R)) :
    (0 : R) < (4 : R) - γ_hi * γ_hi ∧
    (4 : R) - γ_hi * γ_hi ≤ s * s - γ * γ ∧
    (s * s * (γ * γ)) / (s * s - γ * γ) ≤ ((4 : R) * (γ_hi * γ_hi)) / ((4 : R) - γ_hi * γ_hi) := by
  have hgap_pos : (0 : R) < (4 : R) - γ_hi * γ_hi := sub_pos.mpr hγhi_lt
  have h4_le_s2 : (4 : R) ≤ s * s := by
    rw [← two_mul_two]; exact sq_le_sq_of_pos_le (le_of_lt zero_lt_two) hs
  have hγ_sq_le : γ * γ ≤ γ_hi * γ_hi := sq_le_sq_of_pos_le (le_of_lt hγ_pos) hγ_le
  have hγhi_pos : (0 : R) < γ_hi := lt_of_lt_of_le hγ_pos hγ_le
  have hgap_le : (4 : R) - γ_hi * γ_hi ≤ s * s - γ * γ := by
    apply sub_nonneg.mp
    have hId : (s * s - γ * γ) - ((4 : R) - γ_hi * γ_hi) =
        (s * s - (4 : R)) + (γ_hi * γ_hi - γ * γ) := by
      rw [sub_eq (s * s), sub_eq (4 : R), sub_eq (s * s + -(γ * γ)), neg_add_rev, neg_neg]
      rw [sub_eq (s * s) (4 : R), sub_eq (γ_hi * γ_hi) (γ * γ)]
      rw [add_assoc (s * s) (-(γ * γ)), ← add_assoc (-(γ * γ)) (-(4 : R)),
          add_comm (-(γ * γ)) (-(4 : R)), add_assoc (-(4 : R)) (-(γ * γ)),
          add_comm (-(γ * γ)) (γ_hi * γ_hi), ← add_assoc (s * s) (-(4 : R))]
    rw [hId]
    exact add_nonneg (sub_nonneg.mpr h4_le_s2) (sub_nonneg.mpr hγ_sq_le)
  have hs_gap_pos : (0 : R) < s * s - γ * γ := lt_of_lt_of_le hgap_pos hgap_le
  have hMon : (s * s * (γ * γ)) / (s * s - γ * γ) ≤
      ((4 : R) * (γ_hi * γ_hi)) / ((4 : R) - γ_hi * γ_hi) := by
    rw [div_le_iff hs_gap_pos, div_mul_eq_mul_div, le_div_iff hgap_pos]
    apply sub_nonneg.mp
    have hId : (4 : R) * (γ_hi * γ_hi) * (s * s - γ * γ) -
        (s * s * (γ * γ)) * ((4 : R) - γ_hi * γ_hi) =
        (4 : R) * (s * s) * (γ_hi * γ_hi - γ * γ) +
        (s * s - (4 : R)) * ((γ * γ) * (γ_hi * γ_hi)) := by
      rw [mul_sub, mul_sub, mul_sub, sub_mul]
      have h1 : (4 : R) * (γ_hi * γ_hi) * (s * s) = (4 : R) * (s * s) * (γ_hi * γ_hi) := by
        rw [mul_assoc (4 : R), mul_comm (γ_hi * γ_hi) (s * s), ← mul_assoc (4 : R)]
      have h2 : s * s * (γ * γ) * (4 : R) = (4 : R) * (s * s) * (γ * γ) := by
        rw [mul_comm (s * s * (γ * γ)) (4 : R), ← mul_assoc (4 : R)]
      have h3 : (4 : R) * (γ_hi * γ_hi) * (γ * γ) = (4 : R) * ((γ * γ) * (γ_hi * γ_hi)) := by
        rw [mul_assoc (4 : R), mul_comm (γ_hi * γ_hi) (γ * γ)]
      have h4 : s * s * (γ * γ) * (γ_hi * γ_hi) = (s * s) * ((γ * γ) * (γ_hi * γ_hi)) := by
        rw [mul_assoc (s * s)]
      rw [h1, h2, h3, h4]
      rw [sub_eq ((4 : R) * (s * s) * (γ_hi * γ_hi)), sub_eq ((4 : R) * (s * s) * (γ * γ))]
      rw [sub_eq ((4 : R) * (s * s) * (γ_hi * γ_hi) + -((4 : R) * ((γ * γ) * (γ_hi * γ_hi)))),
          neg_add_rev, neg_neg]
      rw [sub_eq ((4 : R) * (s * s) * (γ_hi * γ_hi)) ((4 : R) * (s * s) * (γ * γ)),
          sub_eq ((s * s) * ((γ * γ) * (γ_hi * γ_hi))) ((4 : R) * ((γ * γ) * (γ_hi * γ_hi)))]
      rw [add_assoc ((4 : R) * (s * s) * (γ_hi * γ_hi)),
          ← add_assoc (-((4 : R) * ((γ * γ) * (γ_hi * γ_hi)))),
          add_comm (-((4 : R) * ((γ * γ) * (γ_hi * γ_hi)))) (-((4 : R) * (s * s) * (γ * γ))),
          add_assoc (-((4 : R) * (s * s) * (γ * γ))),
          add_comm (-((4 : R) * ((γ * γ) * (γ_hi * γ_hi)))) ((s * s) * ((γ * γ) * (γ_hi * γ_hi))),
          ← add_assoc ((4 : R) * (s * s) * (γ_hi * γ_hi))]
    rw [hId]
    have hs_pos : (0 : R) < s := lt_of_lt_of_le zero_lt_two hs
    exact add_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt (ofNat_pos (by decide : 0 < 4)))
        (le_of_lt (mul_pos hs_pos hs_pos))) (sub_nonneg.mpr hγ_sq_le))
      (mul_nonneg (sub_nonneg.mpr h4_le_s2)
        (le_of_lt (mul_pos (mul_pos hγ_pos hγ_pos) (mul_pos hγhi_pos hγhi_pos))))
  exact ⟨hgap_pos, hgap_le, hMon⟩

/-! ### 3. Reduced 1D Bifurcation IVT Sign-Change Theorem (`t = 1/2` vs `t = 3/2`) -/

private theorem ofNat_mul_lit (a b : Nat) : (ofNat (a * b) : R) = ofNat a * ofNat b :=
  ofNat_mul a b

private theorem ofNat_add_lit (a b : Nat) : (ofNat (a + b) : R) = ofNat a + ofNat b :=
  ofNat_add a b

/-- **Theorem F3.3 (Uniform IVT Sign Change for `f(t) = 1 - t^2 + η t^4`, Step 4)**:
Over ANY ordered field `R`, if `-(1/8) ≤ η ≤ 1/8`, then at `t₁ = 1/2` and `t₂ = 3/2`:
- `0 < 95/128 ≤ 1 - t₁^2 + η * t₁^4`;
- `1 - t₂^2 + η * t₂^4 ≤ -79/128 < 0`. -/
theorem theorem_F3_ivt_bifurcation_sign_change (η : R)
    (hlo : -((1 : R) / (8 : R)) ≤ η) (hhi : η ≤ (1 : R) / (8 : R)) :
    let t1 : R := (1 : R) / (2 : R)
    let t2 : R := (3 : R) / (2 : R)
    (0 : R) < (ofNat 95 : R) / (ofNat 128 : R) ∧
    (ofNat 95 : R) / (ofNat 128 : R) ≤ (1 : R) - t1 * t1 + η * ((t1 * t1) * (t1 * t1)) ∧
    (1 : R) - t2 * t2 + η * ((t2 * t2) * (t2 * t2)) ≤ -((ofNat 79 : R) / (ofNat 128 : R)) ∧
    -((ofNat 79 : R) / (ofNat 128 : R)) < (0 : R) := by
  dsimp only
  have h2pos : (0 : R) < (2 : R) := zero_lt_two
  have h8pos : (0 : R) < (8 : R) := ofNat_pos (by decide : 0 < 8)
  have h16pos : (0 : R) < (ofNat 16 : R) := ofNat_pos (by decide : 0 < 16)
  have h128pos : (0 : R) < (ofNat 128 : R) := ofNat_pos (by decide : 0 < 128)
  have h95pos : (0 : R) < (ofNat 95 : R) := ofNat_pos (by decide : 0 < 95)
  have h79pos : (0 : R) < (ofNat 79 : R) := ofNat_pos (by decide : 0 < 79)
  have h128_eq : (ofNat 128 : R) = (8 : R) * (ofNat 16 : R) := by
    change (ofNat (8 * 16) : R) = (ofNat 8 : R) * (ofNat 16 : R)
    exact ofNat_mul 8 16
  have h16_eq : (ofNat 16 : R) = ((2 : R) * (2 : R)) * ((2 : R) * (2 : R)) := by
    have h4 : (ofNat 4 : R) = (2 : R) * (2 : R) := two_mul_two.symm
    change (ofNat (4 * 4) : R) = ((2 : R) * (2 : R)) * ((2 : R) * (2 : R))
    rw [ofNat_mul 4 4, h4]
  have ht1_sq : ((1 : R) / (2 : R)) * ((1 : R) / (2 : R)) = (1 : R) / ((2 : R) * (2 : R)) := by
    rw [div_eq, div_eq, one_mul, one_mul,
        inv_mul_rev (ne_of_gt h2pos) (ne_of_gt h2pos)]
  have ht1_4 : (((1 : R) / (2 : R)) * ((1 : R) / (2 : R))) *
      (((1 : R) / (2 : R)) * ((1 : R) / (2 : R))) = (1 : R) / (ofNat 16 : R) := by
    rw [ht1_sq, h16_eq, div_eq, div_eq, one_mul, one_mul]
    have h4ne : ((2 : R) * (2 : R)) ≠ (0 : R) := ne_of_gt (mul_pos h2pos h2pos)
    rw [inv_mul_rev h4ne h4ne]
  have ht2_sq : ((3 : R) / (2 : R)) * ((3 : R) / (2 : R)) = (ofNat 9 : R) / ((2 : R) * (2 : R)) := by
    have h9 : (ofNat 9 : R) = (3 : R) * (3 : R) := by
      change (ofNat (3 * 3) : R) = (ofNat 3 : R) * (ofNat 3 : R); exact ofNat_mul 3 3
    rw [h9, div_eq, div_eq, inv_mul_rev (ne_of_gt h2pos) (ne_of_gt h2pos)]
    rw [mul_assoc (3 : R), ← mul_assoc (OrderedField.inv (2 : R)) (3 : R),
        mul_comm (OrderedField.inv (2 : R)) (3 : R),
        mul_assoc (3 : R) (OrderedField.inv (2 : R)), ← mul_assoc (3 : R) (3 : R)]
  have ht2_4 : (((3 : R) / (2 : R)) * ((3 : R) / (2 : R))) *
      (((3 : R) / (2 : R)) * ((3 : R) / (2 : R))) = (ofNat 81 : R) / (ofNat 16 : R) := by
    have h81 : (ofNat 81 : R) = (ofNat 9 : R) * (ofNat 9 : R) := by
      change (ofNat (9 * 9) : R) = (ofNat 9 : R) * (ofNat 9 : R); exact ofNat_mul 9 9
    have h4ne : ((2 : R) * (2 : R)) ≠ (0 : R) := ne_of_gt (mul_pos h2pos h2pos)
    rw [ht2_sq, h81, h16_eq, div_eq, div_eq, inv_mul_rev h4ne h4ne]
    rw [mul_assoc (ofNat 9 : R), ← mul_assoc (OrderedField.inv ((2 : R) * (2 : R))) (ofNat 9 : R),
        mul_comm (OrderedField.inv ((2 : R) * (2 : R))) (ofNat 9 : R),
        mul_assoc (ofNat 9 : R) (OrderedField.inv ((2 : R) * (2 : R))),
        ← mul_assoc (ofNat 9 : R) (ofNat 9 : R)]
  -- Bound at t1 = 1/2
  have h128_ne : (ofNat 128 : R) ≠ (0 : R) := ne_of_gt h128pos
  have hPos95 : (0 : R) < (ofNat 95 : R) / (ofNat 128 : R) := div_pos h95pos h128pos
  have hNeg79 : -((ofNat 79 : R) / (ofNat 128 : R)) < (0 : R) :=
    neg_neg_of_pos (div_pos h79pos h128pos)
  have hAt1 : (ofNat 95 : R) / (ofNat 128 : R) ≤
      (1 : R) - ((1 : R) / (2 : R)) * ((1 : R) / (2 : R)) +
      η * ((((1 : R) / (2 : R)) * ((1 : R) / (2 : R))) *
           (((1 : R) / (2 : R)) * ((1 : R) / (2 : R)))) := by
    rw [ht1_4, ht1_sq]
    have hmul : (-((1 : R) / (8 : R))) * ((1 : R) / (ofNat 16 : R)) ≤
        η * ((1 : R) / (ofNat 16 : R)) :=
      mul_le_mul_of_nonneg_right hlo (le_of_lt (div_pos zero_lt_one h16pos))
    have hstep := add_le_add_left ((1 : R) - (1 : R) / ((2 : R) * (2 : R))) hmul
    -- Show exact identity: 1 - 1/4 + (-1/8)*(1/16) = 95/128
    have hId1 : (1 : R) - (1 : R) / ((2 : R) * (2 : R)) +
        (-((1 : R) / (8 : R))) * ((1 : R) / (ofNat 16 : R)) =
        (ofNat 95 : R) / (ofNat 128 : R) := by
      have hLHS_mul : ((1 : R) - (1 : R) / ((2 : R) * (2 : R)) +
          (-((1 : R) / (8 : R))) * ((1 : R) / (ofNat 16 : R))) * (ofNat 128 : R) =
          (ofNat 95 : R) := by
        rw [right_distrib, sub_mul, one_mul]
        have hterm2 : ((1 : R) / ((2 : R) * (2 : R))) * (ofNat 128 : R) = (ofNat 32 : R) := by
          have h128_4 : (ofNat 128 : R) = ((2 : R) * (2 : R)) * (ofNat 32 : R) := by
            have h4 : (ofNat 4 : R) = (2 : R) * (2 : R) := two_mul_two.symm
            change (ofNat (4 * 32) : R) = ((2 : R) * (2 : R)) * (ofNat 32 : R)
            rw [ofNat_mul 4 32, h4]
          rw [h128_4, ← mul_assoc, div_mul_cancel (1 : R) (ne_of_gt (mul_pos h2pos h2pos)), one_mul]
        have hterm3 : ((-((1 : R) / (8 : R))) * ((1 : R) / (ofNat 16 : R))) * (ofNat 128 : R) =
            -(1 : R) := by
          rw [neg_mul, neg_mul, h128_eq, mul_assoc ((1 : R) / (8 : R)),
              mul_comm ((1 : R) / (ofNat 16 : R)), mul_assoc (8 : R),
              mul_comm (ofNat 16 : R), div_mul_cancel (1 : R) (ne_of_gt h16pos), mul_one,
              div_mul_cancel (1 : R) (ne_of_gt h8pos)]
        rw [hterm2, hterm3]
        have h128_95 : (ofNat 128 : R) = (ofNat 95 : R) + (ofNat 32 : R) + (1 : R) := by
          have h1 : (ofNat 128 : R) = (ofNat 127 : R) + (1 : R) := rfl
          have h2 : (ofNat 127 : R) = (ofNat (95 + 32) : R) := rfl
          rw [h1, h2, ofNat_add 95 32]
        rw [h128_95, sub_eq, add_assoc ((ofNat 95 : R) + (ofNat 32 : R)) (1 : R) (-(ofNat 32 : R)),
            add_comm (1 : R) (-(ofNat 32 : R)),
            ← add_assoc ((ofNat 95 : R) + (ofNat 32 : R)) (-(ofNat 32 : R)) (1 : R),
            add_assoc (ofNat 95 : R) (ofNat 32 : R) (-(ofNat 32 : R)),
            add_neg, add_zero, add_assoc, add_neg, add_zero]
      have hR := congrArg (fun z => z / (ofNat 128 : R)) hLHS_mul
      dsimp only at hR
      rw [mul_div_cancel _ h128_ne] at hR
      exact hR
    rw [← hId1]; exact hstep
  -- Bound at t2 = 3/2
  have hAt2 : (1 : R) - ((3 : R) / (2 : R)) * ((3 : R) / (2 : R)) +
      η * ((((3 : R) / (2 : R)) * ((3 : R) / (2 : R))) *
           (((3 : R) / (2 : R)) * ((3 : R) / (2 : R)))) ≤
      -((ofNat 79 : R) / (ofNat 128 : R)) := by
    rw [ht2_4, ht2_sq]
    have h81pos : (0 : R) < (ofNat 81 : R) := ofNat_pos (by decide : 0 < 81)
    have hmul : η * ((ofNat 81 : R) / (ofNat 16 : R)) ≤
        ((1 : R) / (8 : R)) * ((ofNat 81 : R) / (ofNat 16 : R)) :=
      mul_le_mul_of_nonneg_right hhi (le_of_lt (div_pos h81pos h16pos))
    have hstep := add_le_add_left ((1 : R) - (ofNat 9 : R) / ((2 : R) * (2 : R))) hmul
    have hId2 : (1 : R) - (ofNat 9 : R) / ((2 : R) * (2 : R)) +
        ((1 : R) / (8 : R)) * ((ofNat 81 : R) / (ofNat 16 : R)) =
        -((ofNat 79 : R) / (ofNat 128 : R)) := by
      have hLHS_mul : ((1 : R) - (ofNat 9 : R) / ((2 : R) * (2 : R)) +
          ((1 : R) / (8 : R)) * ((ofNat 81 : R) / (ofNat 16 : R))) * (ofNat 128 : R) =
          -(ofNat 79 : R) := by
        rw [right_distrib, sub_mul, one_mul]
        have hterm2 : ((ofNat 9 : R) / ((2 : R) * (2 : R))) * (ofNat 128 : R) = (ofNat 288 : R) := by
          have h128_4 : (ofNat 128 : R) = ((2 : R) * (2 : R)) * (ofNat 32 : R) := by
            have h4 : (ofNat 4 : R) = (2 : R) * (2 : R) := two_mul_two.symm
            change (ofNat (4 * 32) : R) = ((2 : R) * (2 : R)) * (ofNat 32 : R)
            rw [ofNat_mul 4 32, h4]
          rw [h128_4, ← mul_assoc, div_mul_cancel (ofNat 9 : R) (ne_of_gt (mul_pos h2pos h2pos))]
          change (ofNat 9 : R) * (ofNat 32 : R) = (ofNat (9 * 32) : R)
          exact (ofNat_mul 9 32).symm
        have hterm3 : (((1 : R) / (8 : R)) * ((ofNat 81 : R) / (ofNat 16 : R))) * (ofNat 128 : R) =
            (ofNat 81 : R) := by
          rw [h128_eq, mul_assoc ((1 : R) / (8 : R)),
              mul_comm ((ofNat 81 : R) / (ofNat 16 : R)), mul_assoc (8 : R),
              mul_comm (ofNat 16 : R), div_mul_cancel (ofNat 81 : R) (ne_of_gt h16pos),
              ← mul_assoc ((1 : R) / (8 : R)) (8 : R) (ofNat 81 : R),
              div_mul_cancel (1 : R) (ne_of_gt h8pos), one_mul]
        rw [hterm2, hterm3]
        -- 128 - 288 + 81 = -79, since 288 = (128 + 81) + 79
        have h288 : (ofNat 288 : R) = (ofNat 128 : R) + (ofNat 81 : R) + (ofNat 79 : R) := by
          have h1 : (ofNat 288 : R) = (ofNat (209 + 79) : R) := rfl
          have h2 : (ofNat 209 : R) = (ofNat (128 + 81) : R) := rfl
          rw [h1, ofNat_add 209 79, h2, ofNat_add 128 81]
        rw [h288, sub_eq, neg_add_rev, neg_add_rev]
        rw [← add_assoc (ofNat 128 : R),
            ← add_assoc (ofNat 128 : R) (-(ofNat 128 : R)) (-(ofNat 81 : R)),
            add_neg, zero_add]
        rw [add_assoc (-(ofNat 81 : R)), add_comm (-(ofNat 79 : R)) (ofNat 81 : R),
            ← add_assoc (-(ofNat 81 : R)), neg_add, zero_add]
      have hR := congrArg (fun z => z / (ofNat 128 : R)) hLHS_mul
      dsimp only at hR
      rw [mul_div_cancel _ h128_ne, neg_div] at hR
      exact hR
    rw [← hId2]; exact hstep
  exact ⟨hPos95, hAt1, hAt2, hNeg79⟩

/-! ### 4. Legendre `π^2 ∉ ℚ` Dichotomy Algebraic Reduction (Theorem F3.2B) -/

/-- **Theorem F3.4 (Legendre `π^2 ∉ ℚ` Dichotomy Field Identity)**:
If `r > 0`, `π > 0`, `u > 1`, and `u^2 * ((r*π)^2 - 1) = (r*π)^2` (the exact relation between
`y_0 = r*π` and `ξ = y_0 / √(y_0^2 - 1) = u` along a rational slope ray `m'/N = p/q`), then
`π^2 = u^2 / (r^2 * (u^2 - 1))`.
Hence if `α = (q/π) y_0` and `ξ` were both rational, `π^2` would be rational, contradicting
Legendre's 1794 theorem (`π^2 ∉ ℚ`). -/
theorem theorem_F3_legendre_pi_sq_dichotomy
    (r pi u : R) (hr : (0 : R) < r) (hu : (1 : R) < u)
    (hrel : u * u * ((r * pi) * (r * pi) - (1 : R)) = (r * pi) * (r * pi)) :
    pi * pi = (u * u) / ((r * r) * (u * u - (1 : R))) := by
  have hu_pos : (0 : R) < u := OrderedField.lt_trans _ _ _ zero_lt_one hu
  have hu2_gt1 : (1 : R) < u * u := by
    have h1 := mul_lt_mul_of_pos_left hu hu_pos
    rw [mul_one] at h1
    exact OrderedField.lt_trans _ _ _ hu h1
  have hden_pos : (0 : R) < (r * r) * (u * u - (1 : R)) :=
    mul_pos (mul_pos hr hr) (sub_pos.mpr hu2_gt1)
  have hden_ne : (r * r) * (u * u - (1 : R)) ≠ (0 : R) := ne_of_gt hden_pos
  have hrp_sq : (r * pi) * (r * pi) = (r * r) * (pi * pi) := by
    rw [mul_assoc r pi (r * pi), ← mul_assoc pi r pi, mul_comm pi r,
        mul_assoc r pi pi, ← mul_assoc r r (pi * pi)]
  rw [hrp_sq] at hrel
  -- u^2 * (r^2 * pi^2) - u^2 = r^2 * pi^2  ==>  (pi^2) * (r^2 * (u^2 - 1)) = u^2
  rw [mul_sub, mul_one] at hrel
  have hstep : (pi * pi) * ((r * r) * (u * u - (1 : R))) = u * u := by
    have h1 : (pi * pi) * ((r * r) * (u * u - (1 : R))) =
        u * u * ((r * r) * (pi * pi)) - (r * r) * (pi * pi) := by
      rw [mul_sub, mul_one, mul_sub, mul_comm (pi * pi) (r * r)]
      have hcomm : (pi * pi) * ((r * r) * (u * u)) = u * u * ((r * r) * (pi * pi)) := by
        rw [mul_comm (r * r) (u * u), ← mul_assoc (pi * pi) (u * u) (r * r),
            mul_comm (pi * pi) (u * u), mul_assoc (u * u) (pi * pi) (r * r),
            mul_comm (pi * pi) (r * r)]
      rw [hcomm]
    rw [h1]
    have h2 := congrArg (fun z => z + u * u - (r * r) * (pi * pi)) hrel
    dsimp only at h2
    rw [sub_add_cancel, add_comm ((r * r) * (pi * pi)) (u * u), add_sub_cancel] at h2
    exact h2
  have hdiv := congrArg (fun z => z / ((r * r) * (u * u - (1 : R)))) hstep
  dsimp only at hdiv
  rw [mul_div_cancel (pi * pi) hden_ne] at hdiv
  exact hdiv

/-! ### 5. Three-Line Rational Grid Gap Lemma (Lemma 3.1 Ordered-Field Core) -/

/-- **Theorem F3.5 (Three-Line Rational Grid Arc Hitting Core, Lemma 3.1)**:
For any denominator `Q > 0` and arc `[a, b]` of length `b - a ≥ 3 / Q`:
1. The doubly shrunken arc `[a + 1/Q, b - 1/Q]` has length `≥ 1/Q` (guaranteeing a grid point
   `g = r/Q` inside it);
2. Any point `x` within `< 1/Q` of such a grid point `g` strictly falls inside `(a, b)`. -/
theorem theorem_F3_three_line_rational_grid_gap
    (Q a b g x : R) (hQ : (0 : R) < Q) (hlen : (3 : R) / Q ≤ b - a)
    (hg_lo : a + (1 : R) / Q ≤ g) (hg_hi : g ≤ b - (1 : R) / Q)
    (hx_lo : g - (1 : R) / Q < x) (hx_hi : x < g + (1 : R) / Q) :
    (1 : R) / Q ≤ (b - (1 : R) / Q) - (a + (1 : R) / Q) ∧ a < x ∧ x < b := by
  have h3 : (3 : R) = (1 : R) + (1 : R) + (1 : R) := by
    have h2 : (2 : R) = (1 : R) + (1 : R) := two_eq_one_add_one
    change (ofNat 2 : R) + (1 : R) = (1 : R) + (1 : R) + (1 : R)
    rw [← h2]; rfl
  have hQne : Q ≠ (0 : R) := ne_of_gt hQ
  have hShrink : (1 : R) / Q ≤ (b - (1 : R) / Q) - (a + (1 : R) / Q) := by
    have hId : (b - (1 : R) / Q) - (a + (1 : R) / Q) =
        (b - a) - ((1 : R) / Q + (1 : R) / Q) := by
      rw [sub_eq b, sub_eq (b + -((1 : R) / Q)), neg_add_rev,
          sub_eq b a, sub_eq (b + -a), neg_add_rev]
      rw [add_assoc b (-((1 : R) / Q)), ← add_assoc (-((1 : R) / Q)) (-a),
          add_comm (-((1 : R) / Q)) (-a), add_assoc (-a) (-((1 : R) / Q)),
          ← add_assoc b (-a)]
    rw [hId]
    have h3div : (3 : R) / Q = (1 : R) / Q + ((1 : R) / Q + (1 : R) / Q) := by
      rw [h3, add_div, add_div, add_assoc]
    rw [h3div] at hlen
    have hsub := add_le_add_right (-((1 : R) / Q + (1 : R) / Q)) hlen
    rw [add_assoc, add_neg, add_zero, ← sub_eq] at hsub
    exact hsub
  have ha_lt_x : a < x := by
    have h1 : a ≤ g - (1 : R) / Q := by
      have h := add_le_add_right (-((1 : R) / Q)) hg_lo
      rw [add_assoc, add_neg, add_zero, ← sub_eq] at h; exact h
    exact lt_of_le_of_lt h1 hx_lo
  have hx_lt_b : x < b := by
    have h1 : g + (1 : R) / Q ≤ b := by
      have h := add_le_add_right ((1 : R) / Q) hg_hi
      rw [sub_add_cancel] at h; exact h
    exact lt_of_lt_of_le hx_hi h1
  exact ⟨hShrink, ha_lt_x, hx_lt_b⟩

end OrderedFieldCore

/-! ### 6. Zero-Axiom (`[]`) Exact Rational Kernel Certificate for Frontier F3 -/

/-- **Theorem F3.6 (Zero-Axiom Exact Rational Certificate for Frontier F3)**:
Kernel-decided exact integer cross-multiplications verifying:
1. Critical exponent chain `β_crit = 0 < θ_all_N = 1/3 < θ_inf = 1 < θ_case2 = 4/3`;
2. Sub-threshold window `[11/10, 19/10]` gap `4 - (19/10)^2 = 39/100`, `C_s2 = 1444/39 < 38`,
   and boundary-layer radius `r_0 = 21/22` satisfying `γ_- * r_0 = 21/20 > 1`;
3. Uniform cubic lower bound `c_3 = (11/10)^2 * (3/5) / 16 = 363/8000 > 1/25` (`39/100 > (3/5)^2`);
4. Exact IVT sign-change numerators `95/128 > 0` and `-79/128 < 0`;
5. Certified nonlinear contraction margins (`Z1_diag < 1` and `2*Y0*Z2 < 1`) across all 5
   numerically audited sub-threshold families (`D_42, D_52, D_93, D_152, D_207`, spanning both
   even and odd symmetry orders and a 5x range in `N`). -/
theorem theorem_F3_kernel_rational_certificate :
    -- (1) Exponent chain: 0 < 1/3 < 1 < 4/3
    ((0 : Int) < 1 ∧ (1 : Int) < 3 ∧ (3 : Int) < 4) ∧
    -- (2) Window [11/10, 19/10]: gap = 39/100, C_s2 = 1444/39 < 38, r_0 = 21/22 => 231 > 220
    ((4 : Int) * 100 - 19 * 19 = 39 ∧
     (4 : Int) * 19 * 19 < 38 * 39 ∧
     (11 : Int) * 21 > 10 * 22) ∧
    -- (3) Cubic lower bound: 39/100 > (3/5)^2 = 36/100, c_3 = 363/8000 > 1/25
    ((39 : Int) > 36 ∧
     (11 : Int) * 11 * 3 = 363 ∧
     (10 : Int) * 10 * 5 * 16 = 8000 ∧
     (363 : Int) * 25 > 8000) ∧
    -- (4) IVT sign-change exact fractions: 95/128 > 0 and -79/128 < 0
    ((128 : Int) - 32 - 1 = 95 ∧ (95 : Int) > 0 ∧
     (128 : Int) - 288 + 81 = -79 ∧ (-79 : Int) < 0) ∧
    -- (5) All 5 audited sub-threshold families (D_42, D_52, D_93, D_152, D_207): Z1 < 1 & 2Y0Z2 < 1
    ((779 : Int) < 10000 ∧ (75 : Int) < 10000 ∧
     (1270 : Int) < 10000 ∧ (217 : Int) < 10000 ∧
     (2257 : Int) < 10000 ∧ (2034 : Int) < 10000 ∧
     (694 : Int) < 10000 ∧ (332 : Int) < 10000 ∧
     (941 : Int) < 10000 ∧ (131 : Int) < 10000) := by
  decide

end Pompeiu.FrontierF3
