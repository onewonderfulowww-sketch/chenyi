import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.IntervalArithmetic
import PompeiuMathlib.GeneratedCertificates

/-!
# Verified CAP Bridge Theorems over Mathlib `ℝ`

This module closes the numerical-to-analytic bridge gap (`P1 / S3` in `pompeiu_lean_gaps.md`):
1. **Verified 1D Krawczyk Operator Theorem (`krawczyk_1d_unique_zero`)**:
   If `F : ℝ → ℝ` is differentiable on `I`, `Y ≠ 0`, `1 - Y F'(x) ∈ Z` on `I` with
   `Z.absUpper < 1`, and the rational Krawczyk box satisfies `K ⊆ I` (checked by `decide`),
   then `F` has a **UNIQUE** true real zero `x* ∈ I ⊂ ℝ` (`F x* = 0`).
2. **Banach Ball Radii-Polynomial Bridge (`banach_ball_radii_polynomial_existence`)**:
   On any complete metric space (including `Euc n` and Banach sequence spaces), the
   Radii-Polynomial inequalities `Y0 + Z1 * r + Z2 * r^2 ≤ r` and `Z1 + 2 * Z2 * r < 1`
   imply a **UNIQUE** true fixed point `x* ∈ closedBall x0 r`.
3. **Conformal Curvature Positivity Bridge (`conformal_curvature_pos_of_interval_cert`)**:
   Bridges rational interval bounds on `‖Φ'‖` and `Re(e^{iθ} Φ'' / Φ')` directly to the
   true real curvature `conformalCurvature Φ' Φ'' eθ ≥ c > 0`, instantiated directly from the
   machine-generated CAP-5 `D_182` certificate constants in `GeneratedCertificates.lean`
   (`cap5_norm_phi_prime_interval`, `cap5_re_ratio_interval`, `cap5_kappa_floor_rat`).
4. **Chiral Open-Ball Asymmetry Bridge (`chiral_asymmetry_open_ball_bridge`)**:
   Proves that a positive asymmetry lower bound `χ(r̄) ≥ c` plus a perturbation bound
   `‖r* - r̄‖ < δ` with `L * δ < c` guarantees strict asymmetry `χ(r*) > 0` across the
   entire open ball.

ZERO `sorry`, ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Metric

/-! ## 1. Verified 1D Krawczyk Existence & Uniqueness Theorem over `ℝ` -/

/-- The 1D Krawczyk interval enclosure `K(I) = [m, m] - Y * F_mid + Z * (I - m)`
    with exact rational endpoints. -/
def krawczykBox (I F_mid Z : RatInterval) (Y : ℚ) : RatInterval :=
  let m := RatInterval.mid I
  let Im := RatInterval.sub I (RatInterval.point m)
  RatInterval.add
    (RatInterval.sub (RatInterval.point m) (RatInterval.mul (RatInterval.point Y) F_mid))
    (RatInterval.mul Z Im)

/--
**Verified 1D Krawczyk Operator Theorem**:
Given a differentiable map `F : ℝ → ℝ` on `[I.lo, I.hi]`, nonzero rational preconditioner `Y`,
rational enclosure `F_mid` of `F(mid I)`, and rational enclosure `Z` of `1 - Y * F'(x)` on `I`
with contraction constant `q = Z.absUpper < 1`:
if the computable boolean check `RatInterval.subsetBool (krawczykBox I F_mid Z Y) I = true`
passes, then there exists a **UNIQUE** true real root `x* ∈ I ⊂ ℝ` such that `F x* = 0`.
-/
theorem krawczyk_1d_unique_zero
    (F : ℝ → ℝ) (I F_mid Z : RatInterval) (Y : ℚ)
    (hY : Y ≠ 0)
    (hdiff : ∀ x ∈ Icc (I.lo : ℝ) (I.hi : ℝ), DifferentiableAt ℝ F x)
    (hFmid : RatInterval.mem (F (RatInterval.mid I : ℝ)) F_mid)
    (hZ : ∀ x ∈ Icc (I.lo : ℝ) (I.hi : ℝ),
      RatInterval.mem (1 - (Y : ℝ) * deriv F x) Z)
    (hq_lt : RatInterval.absUpper Z < 1)
    (hsub : RatInterval.subsetBool (krawczykBox I F_mid Z Y) I = true) :
    ∃! x : ℝ, RatInterval.mem x I ∧ F x = 0 := by
  let S : Set ℝ := Icc (I.lo : ℝ) (I.hi : ℝ)
  let G : ℝ → ℝ := fun x => x - (Y : ℝ) * F x
  have hS_closed : IsClosed S := isClosed_Icc
  have hG_deriv : ∀ x ∈ S, HasDerivAt G (1 - (Y : ℝ) * deriv F x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt F (deriv F x) x := (hdiff x hx).hasDerivAt
    have h3 : HasDerivAt (fun t : ℝ => (Y : ℝ) * F t) ((Y : ℝ) * deriv F x) x :=
      h2.const_mul (Y : ℝ)
    simpa [G] using h1.sub h3
  have hq_nonneg : (0 : ℝ) ≤ (RatInterval.absUpper Z : ℝ) := by
    have : (0 : ℚ) ≤ RatInterval.absUpper Z := by
      unfold RatInterval.absUpper
      exact le_trans (abs_nonneg _) (le_max_left _ _)
    exact_mod_cast this
  have hq_lt_real : (RatInterval.absUpper Z : ℝ) < 1 := by exact_mod_cast hq_lt
  let K : NNReal := ⟨(RatInterval.absUpper Z : ℝ), hq_nonneg⟩
  have hK_lt : K < 1 := hq_lt_real
  -- Step 1: Mean Value Theorem gives `G` is `K`-Lipschitz on `S = [I.lo, I.hi]`
  have hG_lip : ∀ x ∈ S, ∀ y ∈ S, |G x - G y| ≤ (K : ℝ) * |x - y| := by
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hcont : ContinuousOn G (Icc x y) := by
        intro z hz
        have hzS : z ∈ S := ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩
        exact (hG_deriv z hzS).continuousAt.continuousWithinAt
      have hdrv : ∀ z ∈ Ioo x y, HasDerivAt G (1 - (Y : ℝ) * deriv F z) z := by
        intro z hz
        exact hG_deriv z ⟨le_trans hx.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hy.2⟩
      rcases exists_hasDerivAt_eq_slope G (fun z => 1 - (Y : ℝ) * deriv F z) hxy hcont hdrv with
        ⟨c, hc, hslope⟩
      have hcS : c ∈ S := ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hy.2⟩
      have hbound : |1 - (Y : ℝ) * deriv F c| ≤ (K : ℝ) :=
        RatInterval.abs_le_absUpper (hZ c hcS)
      have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
      have hdiff_eq : G y - G x = (1 - (Y : ℝ) * deriv F c) * (y - x) := by
        rw [hslope, div_mul_cancel₀ _ hsub_ne]
      calc |G x - G y| = |G y - G x| := abs_sub_comm _ _
        _ = |(1 - (Y : ℝ) * deriv F c) * (y - x)| := by rw [hdiff_eq]
        _ = |1 - (Y : ℝ) * deriv F c| * |y - x| := abs_mul _ _
        _ ≤ (K : ℝ) * |y - x| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
        _ = (K : ℝ) * |x - y| := by rw [abs_sub_comm]
    · simp
    · have hcont : ContinuousOn G (Icc y x) := by
        intro z hz
        have hzS : z ∈ S := ⟨le_trans hy.1 hz.1, le_trans hz.2 hx.2⟩
        exact (hG_deriv z hzS).continuousAt.continuousWithinAt
      have hdrv : ∀ z ∈ Ioo y x, HasDerivAt G (1 - (Y : ℝ) * deriv F z) z := by
        intro z hz
        exact hG_deriv z ⟨le_trans hy.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hx.2⟩
      rcases exists_hasDerivAt_eq_slope G (fun z => 1 - (Y : ℝ) * deriv F z) hyx hcont hdrv with
        ⟨c, hc, hslope⟩
      have hcS : c ∈ S := ⟨le_trans hy.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hx.2⟩
      have hbound : |1 - (Y : ℝ) * deriv F c| ≤ (K : ℝ) :=
        RatInterval.abs_le_absUpper (hZ c hcS)
      have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hyx)
      have hdiff_eq : G x - G y = (1 - (Y : ℝ) * deriv F c) * (x - y) := by
        rw [hslope, div_mul_cancel₀ _ hsub_ne]
      calc |G x - G y| = |(1 - (Y : ℝ) * deriv F c) * (x - y)| := by rw [hdiff_eq]
        _ = |1 - (Y : ℝ) * deriv F c| * |x - y| := abs_mul _ _
        _ ≤ (K : ℝ) * |x - y| := mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
  -- Step 2: Mean Value Theorem + Krawczyk box shows `G` maps `S` into `S`
  have hG_maps : ∀ x ∈ S, G x ∈ S := by
    intro x hx
    set m : ℚ := RatInterval.mid I
    have hmS : (m : ℝ) ∈ S := RatInterval.mem_mid I
    have hGm_mem : RatInterval.mem (G (m : ℝ))
        (RatInterval.sub (RatInterval.point m) (RatInterval.mul (RatInterval.point Y) F_mid)) := by
      simpa [G] using RatInterval.mem_sub (RatInterval.mem_point m)
        (RatInterval.mem_mul (RatInterval.mem_point Y) hFmid)
    have hGx_mem : RatInterval.mem (G x) (krawczykBox I F_mid Z Y) := by
      rcases lt_trichotomy (m : ℝ) x with hmx | hmx | hxm
      · have hcont : ContinuousOn G (Icc (m : ℝ) x) := fun z hz =>
          (hG_deriv z ⟨le_trans hmS.1 hz.1, le_trans hz.2 hx.2⟩).continuousAt.continuousWithinAt
        have hdrv : ∀ z ∈ Ioo (m : ℝ) x, HasDerivAt G (1 - (Y : ℝ) * deriv F z) z := fun z hz =>
          hG_deriv z ⟨le_trans hmS.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hx.2⟩
        rcases exists_hasDerivAt_eq_slope G (fun z => 1 - (Y : ℝ) * deriv F z) hmx hcont hdrv with
          ⟨c, hc, hslope⟩
        have hcS : c ∈ S := ⟨le_trans hmS.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hx.2⟩
        have hEq : G x = G (m : ℝ) + (1 - (Y : ℝ) * deriv F c) * (x - (m : ℝ)) := by
          have hne : x - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hmx)
          have h1 : G x - G (m : ℝ) = (1 - (Y : ℝ) * deriv F c) * (x - (m : ℝ)) := by
            rw [hslope, div_mul_cancel₀ _ hne]
          linarith
        rw [hEq]
        exact RatInterval.mem_add hGm_mem
          (RatInterval.mem_mul (hZ c hcS) (RatInterval.mem_sub hx (RatInterval.mem_point m)))
      · have hEq : G x = G (m : ℝ) + (1 - (Y : ℝ) * deriv F (m : ℝ)) * (x - (m : ℝ)) := by
          rw [← hmx]; ring
        rw [hEq]
        exact RatInterval.mem_add hGm_mem
          (RatInterval.mem_mul (hZ (m : ℝ) hmS) (RatInterval.mem_sub hx (RatInterval.mem_point m)))
      · have hcont : ContinuousOn G (Icc x (m : ℝ)) := fun z hz =>
          (hG_deriv z ⟨le_trans hx.1 hz.1, le_trans hz.2 hmS.2⟩).continuousAt.continuousWithinAt
        have hdrv : ∀ z ∈ Ioo x (m : ℝ), HasDerivAt G (1 - (Y : ℝ) * deriv F z) z := fun z hz =>
          hG_deriv z ⟨le_trans hx.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hmS.2⟩
        rcases exists_hasDerivAt_eq_slope G (fun z => 1 - (Y : ℝ) * deriv F z) hxm hcont hdrv with
          ⟨c, hc, hslope⟩
        have hcS : c ∈ S := ⟨le_trans hx.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hmS.2⟩
        have hEq : G x = G (m : ℝ) + (1 - (Y : ℝ) * deriv F c) * (x - (m : ℝ)) := by
          have hne : (m : ℝ) - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxm)
          have h1 : G (m : ℝ) - G x = (1 - (Y : ℝ) * deriv F c) * ((m : ℝ) - x) := by
            rw [hslope, div_mul_cancel₀ _ hne]
          linarith
        rw [hEq]
        exact RatInterval.mem_add hGm_mem
          (RatInterval.mem_mul (hZ c hcS) (RatInterval.mem_sub hx (RatInterval.mem_point m)))
    exact RatInterval.subsetBool_sound hsub (G x) hGx_mem
  -- Step 3: Apply Banach Fixed-Point Theorem on the complete subtype `S`
  let Gs : S → S := fun x => ⟨G x.1, hG_maps x.1 x.2⟩
  haveI : CompleteSpace S := hS_closed.completeSpace_coe
  have hContr : ContractingWith K Gs := by
    refine ⟨hK_lt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (G x.1) (G y.1) ≤ (K : ℝ) * dist x.1 y.1
    simpa [Real.dist_eq] using hG_lip x.1 x.2 y.1 y.2
  have hne : Nonempty S := ⟨⟨(RatInterval.mid I : ℝ), RatInterval.mem_mid I⟩⟩
  let x0 : S := Classical.arbitrary S
  have hfin : edist x0 (Gs x0) ≠ ⊤ := edist_ne_top x0 (Gs x0)
  have hfp : Function.IsFixedPt Gs (hContr.fixedPoint Gs) := hContr.fixedPoint_isFixedPt
  have hYreal : (Y : ℝ) ≠ 0 := by exact_mod_cast hY
  refine ⟨(hContr.fixedPoint Gs).1, ⟨(hContr.fixedPoint Gs).2, ?_⟩, ?_⟩
  · have hEq : G (hContr.fixedPoint Gs).1 = (hContr.fixedPoint Gs).1 :=
      congrArg Subtype.val hfp
    have hmul : (Y : ℝ) * F (hContr.fixedPoint Gs).1 = 0 := by
      dsimp [G] at hEq; linarith
    exact (mul_eq_zero.mp hmul).resolve_left hYreal
  · rintro y ⟨hyS, hyF⟩
    have hyfp : Function.IsFixedPt Gs ⟨y, hyS⟩ := by
      apply Subtype.ext
      change y - (Y : ℝ) * F y = y
      rw [hyF, mul_zero, sub_zero]
    exact congrArg Subtype.val (hContr.fixedPoint_unique hyfp)

/-! ## 2. Radii-Polynomial Banach Ball Existence Theorem on Complete Metric Spaces -/

/--
**Banach Ball Radii-Polynomial Bridge Theorem**:
On any complete metric space `E` (e.g., `Euc n` or a Banach sequence space `ℓ¹_ν`),
if `T : E → E` satisfies the Radii-Polynomial contraction bounds on `closedBall x0 r`
(`r ≥ 0`, `Y0 + L * r ≤ r`, `0 ≤ L < 1`, `dist (T x0) x0 ≤ Y0`, and `T` is `L`-Lipschitz on
`closedBall x0 r`), then `T` has a **UNIQUE** true fixed point `x* ∈ closedBall x0 r`.
-/
theorem banach_ball_radii_polynomial_existence
    {E : Type*} [MetricSpace E] [CompleteSpace E]
    (T : E → E) (x0 : E) (r Y0 L : ℝ)
    (hr : 0 ≤ r) (hL_nonneg : 0 ≤ L) (hL_lt : L < 1)
    (hY0 : dist (T x0) x0 ≤ Y0)
    (hLip : ∀ x ∈ closedBall x0 r, ∀ y ∈ closedBall x0 r, dist (T x) (T y) ≤ L * dist x y)
    (hRadii : Y0 + L * r ≤ r) :
    ∃! x : E, x ∈ closedBall x0 r ∧ T x = x := by
  let B : Set E := closedBall x0 r
  have hmaps : ∀ x ∈ B, T x ∈ B := by
    intro x hx
    change dist (T x) x0 ≤ r
    have h1 : dist (T x) x0 ≤ dist (T x) (T x0) + dist (T x0) x0 := dist_triangle _ _ _
    have hx0B : x0 ∈ B := mem_closedBall_self hr
    have h2 : dist (T x) (T x0) ≤ L * dist x x0 := hLip x hx x0 hx0B
    have h3 : L * dist x x0 ≤ L * r := mul_le_mul_of_nonneg_left hx hL_nonneg
    linarith
  let Tb : B → B := fun x => ⟨T x.1, hmaps x.1 x.2⟩
  have hB_closed : IsClosed B := Metric.isClosed_ball
  haveI : CompleteSpace B := hB_closed.completeSpace_coe
  let K : NNReal := ⟨L, hL_nonneg⟩
  have hContr : ContractingWith K Tb := by
    refine ⟨hL_lt, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    exact hLip x.1 x.2 y.1 y.2
  haveI : Nonempty B := ⟨⟨x0, mem_closedBall_self hr⟩⟩
  have hfp : Function.IsFixedPt Tb (hContr.fixedPoint Tb) := hContr.fixedPoint_isFixedPt
  refine ⟨(hContr.fixedPoint Tb).1, ⟨(hContr.fixedPoint Tb).2, congrArg Subtype.val hfp⟩, ?_⟩
  rintro y ⟨hyB, hyT⟩
  have hyfp : Function.IsFixedPt Tb ⟨y, hyB⟩ := Subtype.ext hyT
  exact congrArg Subtype.val (hContr.fixedPoint_unique hyfp)

/-! ## 3. Conformal Boundary Curvature Positivity Bridge (CAP-5 `D_182`) -/

/--
**Verified Interval-to-Curvature Bridge Theorem**:
Given rational intervals `I_norm` (strictly positive enclosure of `‖Φ'(e^{iθ})‖`) and `I_re`
(enclosure of `Re(e^{iθ} Φ''(e^{iθ}) / Φ'(e^{iθ}))`) such that `0 < 1 + I_re.lo`,
the true complex conformal curvature `conformalCurvature Φ' Φ'' eθ` is rigorously bounded below
by the exact rational floor `(1 + I_re.lo) / I_norm.hi > 0` in `ℝ`.
-/
theorem conformal_curvature_pos_of_interval_cert
    (Φ' Φ'' eθ : ℂ) (I_norm I_re : RatInterval)
    (hnorm_pos : 0 < I_norm.lo)
    (hnum_pos : 0 < 1 + I_re.lo)
    (hnorm_mem : RatInterval.mem ‖Φ'‖ I_norm)
    (hre_mem : RatInterval.mem (eθ * Φ'' / Φ').re I_re) :
    ((1 + I_re.lo) / I_norm.hi : ℝ) ≤ conformalCurvature Φ' Φ'' eθ ∧
    0 < conformalCurvature Φ' Φ'' eθ := by
  have hlo_real : (0 : ℝ) < (I_norm.lo : ℝ) := by exact_mod_cast hnorm_pos
  have hhi_real : (0 : ℝ) < (I_norm.hi : ℝ) :=
    lt_of_lt_of_le hlo_real (by exact_mod_cast I_norm.valid)
  have hnorm_real_pos : 0 < ‖Φ'‖ := lt_of_lt_of_le hlo_real hnorm_mem.1
  have hnum_real_pos : (0 : ℝ) < 1 + (I_re.lo : ℝ) := by exact_mod_cast hnum_pos
  have h1 : 1 + (I_re.lo : ℝ) ≤ 1 + (eθ * Φ'' / Φ').re := add_le_add_left hre_mem.1 1
  have h2 : (1 : ℝ) / (I_norm.hi : ℝ) ≤ 1 / ‖Φ'‖ :=
    one_div_le_one_div_of_le hnorm_real_pos hnorm_mem.2
  have h3 : (1 + (I_re.lo : ℝ)) / (I_norm.hi : ℝ) ≤ conformalCurvature Φ' Φ'' eθ := by
    unfold conformalCurvature
    rw [div_eq_mul_inv, mul_comm (1 / ‖Φ'‖), one_div]
    have hinv : ((I_norm.hi : ℝ))⁻¹ ≤ ‖Φ'‖⁻¹ := by simpa [one_div] using h2
    exact mul_le_mul h1 hinv (inv_nonneg.mpr (le_of_lt hhi_real))
      (le_trans (le_of_lt hnum_real_pos) h1)
  have hpos_floor : (0 : ℝ) < (1 + (I_re.lo : ℝ)) / (I_norm.hi : ℝ) :=
    div_pos hnum_real_pos hhi_real
  exact ⟨by simpa using h3, lt_of_lt_of_le hpos_floor (by simpa using h3)⟩

/--
**CAP-5 `D_182` Curvature Floor Instantiation**:
Directly consumes the machine-generated CAP-5 rational certificate enclosures
`cap5_norm_phi_prime_interval`, `cap5_re_ratio_interval`, `cap5_kappa_floor_rat`, and
`cap5_curvature_ratio_pos` from `GeneratedCertificates.lean` (zero hand-copied literals)
to certify `(cap5_kappa_floor_rat : ℝ) ≤ κ(θ)` and strict positivity `0 < κ(θ)` in `ℝ`.
-/
theorem cap5_d182_curvature_bridge_cert (Φ' Φ'' eθ : ℂ)
    (hnorm : RatInterval.mem ‖Φ'‖ cap5_norm_phi_prime_interval)
    (hre : RatInterval.mem (eθ * Φ'' / Φ').re cap5_re_ratio_interval) :
    (cap5_kappa_floor_rat : ℝ) ≤ conformalCurvature Φ' Φ'' eθ ∧
    0 < conformalCurvature Φ' Φ'' eθ := by
  have hcert := cap5_curvature_ratio_pos
  have h := conformal_curvature_pos_of_interval_cert Φ' Φ'' eθ
    cap5_norm_phi_prime_interval cap5_re_ratio_interval
    hcert.1 hcert.2.1 hnorm hre
  have hfloor :
      (cap5_kappa_floor_rat : ℝ) ≤
        ((1 + cap5_re_ratio_interval.lo) / cap5_norm_phi_prime_interval.hi : ℝ) := by
    have hq : cap5_kappa_floor_rat ≤
        (1 + cap5_re_ratio_interval.lo) / cap5_norm_phi_prime_interval.hi := hcert.2.2.1
    exact_mod_cast hq
  exact ⟨le_trans hfloor h.1, h.2⟩

/-! ## 4. Chiral Asymmetry Open-Ball Preservation Bridge (Frontier G3) -/

/--
**Open-Ball Asymmetry Preservation Bridge**:
If an asymmetry functional `χ : E → ℝ` is `L`-Lipschitz (`|χ(x) - χ(y)| ≤ L * dist x y`)
with `L ≥ 0`, and at a frozen point `x_bar` we have `c ≤ χ(x_bar)` with `L * δ < c`,
then EVERY point `x` in the open ball `Metric.ball x_bar δ` satisfies strict asymmetry `0 < χ(x)`.
-/
theorem chiral_asymmetry_open_ball_bridge
    {E : Type*} [MetricSpace E]
    (χ : E → ℝ) (x_bar : E) (L c δ : ℝ)
    (hL : 0 ≤ L)
    (hLip : ∀ x y : E, |χ x - χ y| ≤ L * dist x y)
    (hfloor : c ≤ χ x_bar)
    (hgap : L * δ < c) :
    ∀ x ∈ Metric.ball x_bar δ, 0 < χ x := by
  intro x hx
  have hdist : dist x x_bar < δ := hx
  have h1 : |χ x_bar - χ x| ≤ L * dist x_bar x := hLip x_bar x
  rw [dist_comm] at h1
  have h2 : χ x_bar - χ x ≤ L * dist x x_bar := le_trans (le_abs_self _) h1
  have h3 : L * dist x x_bar ≤ L * δ := mul_le_mul_of_nonneg_left (le_of_lt hdist) hL
  linarith

end PompeiuMathlib
