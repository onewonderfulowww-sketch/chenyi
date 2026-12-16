import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.IntervalArithmetic
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S4ConformalGeometryAndGreen
import PompeiuMathlib.S4WeightedBanachAndDiskWitness
import PompeiuMathlib.S4DiskPolynomialInverseLaplacian
import PompeiuMathlib.S4Target123RadiiPolynomialPipeline
import PompeiuMathlib.S4DiskHarmonicProjectionAndOperator
import PompeiuMathlib.ChallengeSpecs

/-!
# S4 Module: Exact Disk-Mode Product Algebra, Conformal Jacobian Expansion,
# Genuine Cubic Schiffer Operator `DF` & `Z₂` Bound, and Coefficient-Space Master Reduction

This module establishes four unconditional analytic pillars linking the exact radial-angular
disk-polynomial algebra (`diskModeRe`), the real-coefficient conformal Jacobian expansion `|Φ'|²`,
the genuine Banach-algebra cubic Schiffer nonlinearity on `WeightedL1 ν × WeightedL1 ν × ℝ` with
its exact Fréchet derivative `DF` and explicit `Z₂(r)` Lipschitz bound, and the coefficient-space
master reduction to all three planar Part I targets in `ChallengeSpecs`:

1. **Exact Disk-Mode Real Product Algebra (`diskModeRe_mul_diskModeRe`, `diskModeRe_bound`,
   `diskModeRe_eq_zero_iff_coeff_zero_radial`)**:
   - Proves the exact algebraic product rule for `diskModeRe m k x = ‖x‖ ^ (2 * k) * Re(z ^ m)`:
     `diskModeRe m₁ k₁ x * diskModeRe m₂ k₂ x =`
     `  (1 / 2) * (diskModeRe (m₁ + m₂) (k₁ + k₂) x + diskModeRe |m₁ - m₂| (k₁ + k₂ + min m₁ m₂) x)`.
   - Proves the pointwise norm bound `|diskModeRe m k x| ≤ ‖x‖ ^ (m + 2 * k)` and radial
     uniqueness on the open unit disk `diskModeRe_eq_zero_iff_coeff_zero_radial`.

2. **Exact Real-Coefficient Conformal Jacobian Expansion in `diskModeRe`
   (`norm_sq_realPoly_eq_diskMode_sum`, `conformalJacobianSq_polyToWeightedL1_eq_diskMode_sum`,
   `conformalJacobianSq_eq_tsum_diskMode_prod`, `conformalJacobianSq_eq_tsum_tsum_diskMode`,
   `conformalJacobianSq_polyToWeightedL1_mul_diskModeRe`)**:
   - Expands `‖∑ j, p_j z^j‖²` and `conformalJacobianSq (polyToWeightedL1 hν (K + 1) c) x` into
     exact finite linear combinations of `diskModeRe |i - j| (min i j) x`.
   - Extends the exact mode expansion to ANY real-coefficient analytic conformal map
     `a : WeightedL1 ν` (`1 < ν`, `∀ n, (a.coeff n).im = 0`) across `Metric.closedBall 0 1` via
     `derivWeightedCLM` and absolutely convergent product/iterated `tsum`s.

3. **Exact Fréchet Derivative & Explicit Cubic `Z₂(r)` Lipschitz Bound of the Genuine Schiffer
   Cubic Nonlinearity (`CubicState`, `schifferCubicMap`, `schifferCubicDF`,
   `hasFDerivAt_schifferCubicMap`, `cubicZ2Bound`, `opNorm_schifferCubicDF_sub_le`)**:
   - Models the Colbrook–Stepaniants cubic Schiffer term `μ |Φ'|² U` on the Banach product space
     `CubicState ν := WeightedL1 ν × WeightedL1 ν × ℝ` via
     `schifferCubicMap (b, u, μ) := μ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u`.
   - Proves its exact global Fréchet derivative `HasFDerivAt schifferCubicMap (schifferCubicDF x) x`
     for every `x : CubicState ν`.
   - Proves the sharp explicit closed-form Lipschitz bound `cubicZ2Bound` on `Metric.closedBall x₀ r`:
     `‖schifferCubicDF x - schifferCubicDF x₀‖ ≤ cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r * ‖x - x₀‖`.

4. **Coefficient-Space Master Reduction for Part I Targets 1, 2, 3 & In-Kernel Verified Concrete
   Cubic Schiffer Contraction (`diskAnsatzPDEResidual_eq_zero_of_mode_series_zero`,
   `targets_1_2_3_of_mode_series_zero`, `targets_1_2_3_of_mode_series_zero_antipodal`,
   `coupledCubicOp`, `coupledCubicDF`, `schifferCubic_banach_radii_polynomial_unique_zero`,
   `verified_concrete_cubic_schiffer_contraction`)**:
   - Proves that term-by-term vanishing of the assembled `diskModeRe` mode expansion of the
     weighted Helmholtz PDE residual implies `IsDiskWeightedSchiffer` unconditionally and discharges
     `Target_StrictlyConvex2DCounterexample ∧ Target_MainSchifferOverdetermined2D ∧
      Target_MainPompeiuCounterexample2D` directly from a Banach Radii-Polynomial certificate.
   - Applies `banach_radii_polynomial_unique_zero` with the exact `hasFDerivAt_schifferCubicMap`
     and `cubicZ2Bound` to general coupled cubic operators `F(x) = L x + K (schifferCubicMap x) - f₀`.
   - Certifies unconditionally (ZERO hypotheses, ZERO `sorry`, ZERO `native_decide`) a concrete
     coupled cubic Schiffer fixed-point contraction on
     `WeightedL1 (11 / 10) × WeightedL1 (11 / 10) × ℝ` using genuine `schifferCubicMap` and `k0CLM`.

## References

- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu and
  Schiffer conjectures*, `arXiv:2608.01579` (Aug 2026) / `MColbrook/Pompeiu_Schiffer`.
- C. F. Dunkl & Y. Xu, *Orthogonal Polynomials of Several Variables* (2nd ed., Cambridge Univ.
  Press, 2014), Ch. 2 (disk / Zernike polynomials on the unit disk `𝔻`).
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

/-! ## 1. Exact Disk-Mode Real Product Algebra (`diskModeRe_mul_diskModeRe`) -/

section DiskModeProductAlgebra

private lemma re_mul_re_eq_half_add_conj (u v : ℂ) :
    u.re * v.re = (1 / 2 : ℝ) * ((u * v).re + (u * starRingEnd ℂ v).re) := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma mul_conj_eq_norm_sq_ofReal (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma re_pow_mul_conj_pow_of_le {m₁ m₂ : ℕ} (hle : m₂ ≤ m₁) (z : ℂ) :
    (z ^ m₁ * starRingEnd ℂ (z ^ m₂)).re = ‖z‖ ^ (2 * m₂) * (z ^ (m₁ - m₂)).re := by
  have hsplit : m₁ = (m₁ - m₂) + m₂ := (Nat.sub_add_cancel hle).symm
  have hpow : z ^ m₁ * starRingEnd ℂ (z ^ m₂) =
      (((‖z‖ ^ 2 : ℝ) ^ m₂ : ℝ) : ℂ) * z ^ (m₁ - m₂) := by
    conv_lhs => rw [hsplit]
    rw [pow_add, map_pow, mul_assoc, ← mul_pow, mul_conj_eq_norm_sq_ofReal,
      ← Complex.ofReal_pow, mul_comm]
  rw [hpow, Complex.re_ofReal_mul, ← pow_mul]

/--
Exact Hermitian monomial real-part identity for complex powers:
`Re(z^m₁ * conj(z^m₂)) = ‖z‖ ^ (2 * min m₁ m₂) * Re(z ^ |m₁ - m₂|)`.
-/
theorem re_pow_mul_conj_pow (m₁ m₂ : ℕ) (z : ℂ) :
    (z ^ m₁ * starRingEnd ℂ (z ^ m₂)).re =
      ‖z‖ ^ (2 * min m₁ m₂) * (z ^ Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))).re := by
  rcases le_total m₂ m₁ with hle | hle
  · have hmin : min m₁ m₂ = m₂ := min_eq_right hle
    have habs : Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) = m₁ - m₂ := by omega
    rw [hmin, habs]
    exact re_pow_mul_conj_pow_of_le hle z
  · have hmin : min m₁ m₂ = m₁ := min_eq_left hle
    have habs : Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ)) = m₂ - m₁ := by omega
    have hconj :
        (z ^ m₁ * starRingEnd ℂ (z ^ m₂)).re = (z ^ m₂ * starRingEnd ℂ (z ^ m₁)).re := by
      rw [← Complex.conj_re (z ^ m₁ * starRingEnd ℂ (z ^ m₂)), map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      simp [mul_comm]
    rw [hconj, hmin, habs]
    exact re_pow_mul_conj_pow_of_le hle z

/--
**Exact Disk-Mode Real Product Algebra (`diskModeRe_mul_diskModeRe`)**:
For every `m₁, m₂, k₁, k₂ : ℕ` and every `x : Euc 2`:
`diskModeRe m₁ k₁ x * diskModeRe m₂ k₂ x =`
`  (1 / 2) * (diskModeRe (m₁ + m₂) (k₁ + k₂) x +`
`    diskModeRe (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))) (k₁ + k₂ + min m₁ m₂) x)`.
-/
theorem diskModeRe_mul_diskModeRe (m₁ m₂ k₁ k₂ : ℕ) (x : Euc 2) :
    diskModeRe m₁ k₁ x * diskModeRe m₂ k₂ x =
      (1 / 2 : ℝ) * (diskModeRe (m₁ + m₂) (k₁ + k₂) x +
        diskModeRe (Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))) (k₁ + k₂ + min m₁ m₂) x) := by
  set z : ℂ := complexToEuc2.symm x
  have hznorm : ‖z‖ = ‖x‖ := complexToEuc2.symm.norm_map x
  unfold diskModeRe diskHarmonicRe
  change (‖x‖ ^ (2 * k₁) * (z ^ m₁).re) * (‖x‖ ^ (2 * k₂) * (z ^ m₂).re) =
    (1 / 2 : ℝ) *
      (‖x‖ ^ (2 * (k₁ + k₂)) * (z ^ (m₁ + m₂)).re +
       ‖x‖ ^ (2 * (k₁ + k₂ + min m₁ m₂)) * (z ^ Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))).re)
  have hre : (z ^ m₁).re * (z ^ m₂).re =
      (1 / 2 : ℝ) *
        ((z ^ (m₁ + m₂)).re + ‖x‖ ^ (2 * min m₁ m₂) * (z ^ Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))).re) := by
    rw [re_mul_re_eq_half_add_conj, ← pow_add, re_pow_mul_conj_pow, hznorm]
  have hpow1 : ‖x‖ ^ (2 * k₁) * ‖x‖ ^ (2 * k₂) = ‖x‖ ^ (2 * (k₁ + k₂)) := by
    rw [← pow_add]
    congr 1
    ring
  have hpow2 : ‖x‖ ^ (2 * (k₁ + k₂)) * ‖x‖ ^ (2 * min m₁ m₂) =
      ‖x‖ ^ (2 * (k₁ + k₂ + min m₁ m₂)) := by
    rw [← pow_add]
    congr 1
    ring
  calc
    (‖x‖ ^ (2 * k₁) * (z ^ m₁).re) * (‖x‖ ^ (2 * k₂) * (z ^ m₂).re)
        = (‖x‖ ^ (2 * k₁) * ‖x‖ ^ (2 * k₂)) * ((z ^ m₁).re * (z ^ m₂).re) := by ring
    _ = ‖x‖ ^ (2 * (k₁ + k₂)) *
          ((1 / 2 : ℝ) *
            ((z ^ (m₁ + m₂)).re +
              ‖x‖ ^ (2 * min m₁ m₂) * (z ^ Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))).re)) := by
          rw [hpow1, hre]
    _ = (1 / 2 : ℝ) *
          (‖x‖ ^ (2 * (k₁ + k₂)) * (z ^ (m₁ + m₂)).re +
            (‖x‖ ^ (2 * (k₁ + k₂)) * ‖x‖ ^ (2 * min m₁ m₂)) *
              (z ^ Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))).re) := by ring
    _ = (1 / 2 : ℝ) *
          (‖x‖ ^ (2 * (k₁ + k₂)) * (z ^ (m₁ + m₂)).re +
            ‖x‖ ^ (2 * (k₁ + k₂ + min m₁ m₂)) *
              (z ^ Int.natAbs ((m₁ : ℤ) - (m₂ : ℤ))).re) := by rw [hpow2]

private lemma abs_re_le_norm_complex (w : ℂ) : |w.re| ≤ ‖w‖ := by
  rw [Complex.norm_eq_abs]
  exact Complex.abs_re_le_abs w

/--
Pointwise upper bound for `diskModeRe`:
`|diskModeRe m k x| ≤ ‖x‖ ^ (m + 2 * k)` for all `m, k : ℕ` and `x : Euc 2`.
-/
theorem diskModeRe_bound (m k : ℕ) (x : Euc 2) :
    |diskModeRe m k x| ≤ ‖x‖ ^ (m + 2 * k) := by
  unfold diskModeRe diskHarmonicRe
  rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) _)]
  have hre : |((complexToEuc2.symm x) ^ m).re| ≤ ‖x‖ ^ m := by
    calc
      |((complexToEuc2.symm x) ^ m).re|
          ≤ ‖(complexToEuc2.symm x) ^ m‖ := abs_re_le_norm_complex _
      _ = ‖complexToEuc2.symm x‖ ^ m := norm_pow _ m
      _ = ‖x‖ ^ m := by rw [complexToEuc2.symm.norm_map]
  calc
    ‖x‖ ^ (2 * k) * |((complexToEuc2.symm x) ^ m).re|
        ≤ ‖x‖ ^ (2 * k) * ‖x‖ ^ m :=
          mul_le_mul_of_nonneg_left hre (pow_nonneg (norm_nonneg x) _)
    _ = ‖x‖ ^ (m + 2 * k) := by rw [← pow_add, add_comm]

/-- Helper: a finite real polynomial vanishing on `(0, 1)` has all coefficients zero. -/
private lemma real_poly_coeff_zero_of_eq_zero_Ioo :
    ∀ (N : ℕ) (c : ℕ → ℝ),
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ k ∈ Finset.range N, c k * t ^ k = 0) →
      ∀ k < N, c k = 0
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | N + 1, c, hzero, k, hk => by
    have hc0 : c 0 = 0 := by
      let seq : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
      have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ioo (0 : ℝ) 1 := by
        intro n
        refine ⟨by dsimp only [seq]; positivity, ?_⟩
        dsimp only [seq]
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : 1 < n + 2)
      have hseq_zero : Tendsto seq atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.comp (tendsto_add_atTop_nat 1)
        refine h2.congr fun n => ?_
        dsimp only [Function.comp_apply, seq]
        congr 1
        push_cast
        ring
      have hcont : Continuous (fun t : ℝ => ∑ j ∈ Finset.range (N + 1), c j * t ^ j) :=
        continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_pow j)
      have htend_val :
          Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (N + 1), c j * (seq n) ^ j) atTop (𝓝 (c 0)) := by
        have hlim := (hcont.continuousAt (x := 0)).tendsto.comp hseq_zero
        have heval0 : (∑ j ∈ Finset.range (N + 1), c j * (0 : ℝ) ^ j) = c 0 := by
          rw [Finset.sum_range_succ']
          simp
        simpa [Function.comp_apply, heval0] using hlim
      have htend_0 :
          Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (N + 1), c j * (seq n) ^ j) atTop (𝓝 (0 : ℝ)) := by
        have heq : (fun n : ℕ => ∑ j ∈ Finset.range (N + 1), c j * (seq n) ^ j) = fun _ => 0 := by
          funext n
          exact hzero (seq n) (hseq_mem n)
        rw [heq]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique htend_val htend_0
    have hshift : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑ j ∈ Finset.range N, c (j + 1) * t ^ j = 0 := by
      intro t ht
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hsum := hzero t ht
      rw [Finset.sum_range_succ', pow_zero, mul_one, hc0, add_zero] at hsum
      have hfac : (∑ j ∈ Finset.range N, c (j + 1) * t ^ (j + 1)) =
          t * ∑ j ∈ Finset.range N, c (j + 1) * t ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_succ]
        ring
      rw [hfac] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left ht_ne
    cases k with
    | zero => exact hc0
    | succ j =>
      exact real_poly_coeff_zero_of_eq_zero_Ioo N (fun i => c (i + 1)) hshift j (Nat.lt_of_succ_lt_succ hk)

/--
**Radial Mode Uniqueness on the Unit Disk (`diskModeRe_eq_zero_iff_coeff_zero_radial`)**:
For any angular frequency `m : ℕ`, radial degree bound `N : ℕ`, and real radial coefficients
`c : ℕ → ℝ`, the finite radial disk-mode sum `polySourceRe m N c` vanishes identically on
`Metric.ball (0 : Euc 2) 1` if and only if every coefficient `c k` (`k < N`) is zero.
-/
theorem diskModeRe_eq_zero_iff_coeff_zero_radial (m N : ℕ) (c : ℕ → ℝ) :
    (∀ x ∈ Metric.ball (0 : Euc 2) 1, polySourceRe m N c x = 0) ↔
      (∀ k < N, c k = 0) := by
  constructor
  · intro hzero
    refine real_poly_coeff_zero_of_eq_zero_Ioo N c fun t ht => ?_
    set r : ℝ := Real.sqrt t
    have hr_pos : 0 < r := Real.sqrt_pos.mpr ht.1
    have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.1.le
    have hr_lt_one : r < 1 := by
      have : Real.sqrt t < Real.sqrt 1 := Real.sqrt_lt_sqrt ht.1.le ht.2
      simpa [r] using this
    let x : Euc 2 := complexToEuc2 (r : ℂ)
    have hx_norm : ‖x‖ = r := by
      dsimp only [x]
      rw [norm_complexToEuc2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hx_mem : x ∈ Metric.ball (0 : Euc 2) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hx_norm]
      exact hr_lt_one
    have hval := hzero x hx_mem
    have hmode : ∀ k : ℕ, diskModeRe m k x = t ^ k * r ^ m := by
      intro k
      unfold diskModeRe diskHarmonicRe
      have hsym : complexToEuc2.symm x = (r : ℂ) := complexToEuc2.symm_apply_apply (r : ℂ)
      rw [hx_norm, hsym, ← Complex.ofReal_pow, Complex.ofReal_re, pow_mul, hr_sq]
    unfold polySourceRe at hval
    have hfac : (∑ k ∈ Finset.range N, c k * diskModeRe m k x) =
        (∑ k ∈ Finset.range N, c k * t ^ k) * r ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmode k]
      ring
    rw [hfac] at hval
    exact (mul_eq_zero.mp hval).resolve_right (pow_pos hr_pos m).ne'
  · intro hc x _
    unfold polySourceRe
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hc k (Finset.mem_range.mp hk), zero_mul]

end DiskModeProductAlgebra

/-! ## 2. Exact Real-Coefficient Conformal Jacobian Expansion in `diskModeRe` -/

section ConformalJacobianDiskModeExpansion

/-- General `Fin N` real-coefficient polynomial squared-norm expansion in `diskModeRe`. -/
theorem norm_sq_realPoly_fin_eq_diskMode_sum {N : ℕ} (p : Fin N → ℝ) (x : Euc 2) :
    ‖∑ j : Fin N, (p j : ℂ) * (complexToEuc2.symm x) ^ j.1‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N,
        p i * p j * diskModeRe (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) (min i.1 j.1) x := by
  set z : ℂ := complexToEuc2.symm x
  set S : ℂ := ∑ j : Fin N, (p j : ℂ) * z ^ j.1
  have hznorm : ‖z‖ = ‖x‖ := complexToEuc2.symm.norm_map x
  have hnorm_eq : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [mul_conj_eq_norm_sq_ofReal, Complex.ofReal_re]
  have hconjS : starRingEnd ℂ S = ∑ j : Fin N, (p j : ℂ) * starRingEnd ℂ (z ^ j.1) := by
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]
  have hprod :
      S * starRingEnd ℂ S =
        ∑ i : Fin N, ∑ j : Fin N,
          ((p i * p j : ℝ) : ℂ) * (z ^ i.1 * starRingEnd ℂ (z ^ j.1)) := by
    rw [hconjS]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hnorm_eq, hprod, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_ofReal_mul, re_pow_mul_conj_pow, hznorm]
  rfl

/--
**Exact Squared-Norm Expansion of a Real-Coefficient Polynomial in `diskModeRe`
(`norm_sq_realPoly_eq_diskMode_sum`)**:
For any `K : ℕ`, `p : Fin (K + 1) → ℝ`, and `x : Euc 2`:
`‖∑ j : Fin (K + 1), (p j : ℂ) * (complexToEuc2.symm x) ^ j.1‖ ^ 2 =`
`  ∑ i : Fin (K + 1), ∑ j : Fin (K + 1), p i * p j * diskModeRe |i - j| (min i j) x`.
-/
theorem norm_sq_realPoly_eq_diskMode_sum {K : ℕ} (p : Fin (K + 1) → ℝ) (x : Euc 2) :
    ‖∑ j : Fin (K + 1), (p j : ℂ) * (complexToEuc2.symm x) ^ j.1‖ ^ 2 =
      ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        p i * p j * diskModeRe (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) (min i.1 j.1) x :=
  norm_sq_realPoly_fin_eq_diskMode_sum p x

/-- Exact derivative of `WeightedL1.evalSeries (polyToWeightedL1 hν (K + 1) c)` at any `z : ℂ`. -/
theorem deriv_evalSeries_polyToWeightedL1 {ν : ℝ} (hν : 0 < ν) (K : ℕ) (c : ℕ → ℝ) (z : ℂ) :
    deriv (WeightedL1.evalSeries (polyToWeightedL1 hν (K + 1) c)) z =
      ∑ j : Fin K, ((((j.1 + 1 : ℕ) : ℝ) * c (j.1 + 1) : ℝ) : ℂ) * z ^ j.1 := by
  have heq :
      WeightedL1.evalSeries (polyToWeightedL1 hν (K + 1) c) =
        fun w : ℂ => ∑ k ∈ Finset.range (K + 1), (c k : ℂ) * w ^ k := by
    ext w
    unfold WeightedL1.evalSeries
    rw [tsum_eq_sum (s := Finset.range (K + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < K + 1 := Finset.mem_range.mp hk
      simp [hk']
    · intro k hk
      have hge : ¬ k < K + 1 := by simpa [Finset.mem_range] using hk
      simp [hge]
  rw [heq]
  have hderiv :
      HasDerivAt (fun w : ℂ => ∑ k ∈ Finset.range (K + 1), (c k : ℂ) * w ^ k)
        (∑ k ∈ Finset.range (K + 1), (c k : ℂ) * ((k : ℂ) * z ^ (k - 1))) z :=
    HasDerivAt.sum fun k _ => (hasDerivAt_pow k z).const_mul (c k : ℂ)
  rw [hderiv.deriv, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/--
**Exact Conformal Jacobian Expansion for Real Polynomial Conformal Maps
(`conformalJacobianSq_polyToWeightedL1_eq_diskMode_sum`)**:
When `a = polyToWeightedL1 hν (K + 1) c` represents the real conformal polynomial
`Φ(z) = ∑_{j=0}^K c_j z^j`, its conformal Jacobian weight `conformalJacobianSq a x = |Φ'(z)|²`
equals the exact finite linear combination of `diskModeRe` modes for every `x : Euc 2`.
-/
theorem conformalJacobianSq_polyToWeightedL1_eq_diskMode_sum {ν : ℝ} (hν : 0 < ν)
    (K : ℕ) (c : ℕ → ℝ) (x : Euc 2) :
    conformalJacobianSq (polyToWeightedL1 hν (K + 1) c) x =
      ∑ i : Fin K, ∑ j : Fin K,
        ((((i.1 + 1 : ℕ) : ℝ) * c (i.1 + 1)) * (((j.1 + 1 : ℕ) : ℝ) * c (j.1 + 1))) *
          diskModeRe (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) (min i.1 j.1) x := by
  unfold conformalJacobianSq
  rw [deriv_evalSeries_polyToWeightedL1 hν K c (complexToEuc2.symm x)]
  exact norm_sq_realPoly_fin_eq_diskMode_sum
    (fun j : Fin K => ((j.1 + 1 : ℕ) : ℝ) * c (j.1 + 1)) x

/--
Exact algebraic product of a polynomial conformal Jacobian `|Φ'(z)|²` with a single disk mode
`diskModeRe m k x`, expressed purely in `diskModeRe` via `diskModeRe_mul_diskModeRe`.
-/
theorem conformalJacobianSq_polyToWeightedL1_mul_diskModeRe {ν : ℝ} (hν : 0 < ν)
    (K : ℕ) (c : ℕ → ℝ) (m k : ℕ) (x : Euc 2) :
    conformalJacobianSq (polyToWeightedL1 hν (K + 1) c) x * diskModeRe m k x =
      ∑ i : Fin K, ∑ j : Fin K,
        ((((i.1 + 1 : ℕ) : ℝ) * c (i.1 + 1)) * (((j.1 + 1 : ℕ) : ℝ) * c (j.1 + 1)) * (1 / 2 : ℝ)) *
          (diskModeRe (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) + m) (min i.1 j.1 + k) x +
           diskModeRe
             (Int.natAbs (((Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) : ℕ) : ℤ) - (m : ℤ)))
             (min i.1 j.1 + k + min (Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ))) m) x) := by
  rw [conformalJacobianSq_polyToWeightedL1_eq_diskMode_sum hν K c x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, diskModeRe_mul_diskModeRe]
  ring

private lemma complex_eq_ofReal_re_of_im_zero {w : ℂ} (hw : w.im = 0) :
    w = (w.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using hw

private lemma natAbs_sub_add_two_mul_min (p q : ℕ) :
    Int.natAbs ((p : ℤ) - (q : ℤ)) + 2 * min p q = p + q := by
  rcases le_total p q with h | h
  · rw [min_eq_left h]
    have : Int.natAbs ((p : ℤ) - (q : ℤ)) = q - p := by omega
    omega
  · rw [min_eq_right h]
    have : Int.natAbs ((p : ℤ) - (q : ℤ)) = p - q := by omega
    omega

private lemma summable_diskMode_prod_of_bound {ν' : ℝ} (hν' : 0 < ν')
    (b : WeightedL1 ν') (f : ℕ → ℝ) (hf : ∀ n : ℕ, |f n| ≤ ‖b.coeff n‖)
    {x : Euc 2} (hx : ‖x‖ ≤ ν') :
    Summable (fun pq : ℕ × ℕ =>
      (f pq.1 * f pq.2) *
        diskModeRe (Int.natAbs ((pq.1 : ℤ) - (pq.2 : ℤ))) (min pq.1 pq.2) x) := by
  have hznorm : ‖complexToEuc2.symm x‖ = ‖x‖ := complexToEuc2.symm.norm_map x
  have hz : ‖complexToEuc2.symm x‖ ≤ ν' := hznorm.symm ▸ hx
  have hsum_b : Summable (fun p : ℕ => ‖b.coeff p * (complexToEuc2.symm x) ^ p‖) :=
    WeightedL1.evalSeries_summable_norm hν' b hz
  have hprod :=
    hsum_b.mul_of_nonneg hsum_b (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hnorm_sum : Summable (fun pq : ℕ × ℕ =>
      ‖(f pq.1 * f pq.2) *
        diskModeRe (Int.natAbs ((pq.1 : ℤ) - (pq.2 : ℤ))) (min pq.1 pq.2) x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pq => ?_) hprod
    have hdm :
        |diskModeRe (Int.natAbs ((pq.1 : ℤ) - (pq.2 : ℤ))) (min pq.1 pq.2) x| ≤
          ‖x‖ ^ (pq.1 + pq.2) := by
      rw [← natAbs_sub_add_two_mul_min pq.1 pq.2]
      exact diskModeRe_bound _ _ x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc
      |f pq.1| * |f pq.2| *
          |diskModeRe (Int.natAbs ((pq.1 : ℤ) - (pq.2 : ℤ))) (min pq.1 pq.2) x|
          ≤ ‖b.coeff pq.1‖ * ‖b.coeff pq.2‖ * ‖x‖ ^ (pq.1 + pq.2) :=
            mul_le_mul (mul_le_mul (hf pq.1) (hf pq.2) (abs_nonneg _) (norm_nonneg _))
              hdm (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖b.coeff pq.1 * (complexToEuc2.symm x) ^ pq.1‖ *
            ‖b.coeff pq.2 * (complexToEuc2.symm x) ^ pq.2‖ := by
            rw [norm_mul, norm_mul, norm_pow, norm_pow, hznorm, pow_add]
            ring
  exact hnorm_sum.of_norm

/--
Absolute summability of the full `ℕ × ℕ` disk-mode expansion of `|Φ'(z)|²` for any
real-coefficient `a : WeightedL1 ν` (`0 < ν' < ν`) at every `‖x‖ ≤ ν'`.
-/
theorem summable_conformalJacobianSq_diskMode_prod {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) {x : Euc 2} (hx : ‖x‖ ≤ ν') :
    Summable (fun pq : ℕ × ℕ =>
      ((((pq.1 + 1 : ℕ) : ℝ) * (a.coeff (pq.1 + 1)).re) *
        (((pq.2 + 1 : ℕ) : ℝ) * (a.coeff (pq.2 + 1)).re)) *
        diskModeRe (Int.natAbs ((pq.1 : ℤ) - (pq.2 : ℤ))) (min pq.1 pq.2) x) := by
  refine summable_diskMode_prod_of_bound hν' (derivWeightedCLM hν' hlt a)
    (fun n => ((n + 1 : ℕ) : ℝ) * (a.coeff (n + 1)).re) (fun n => ?_) hx
  rw [coeff_derivWeightedCLM, norm_mul, ← Complex.ofReal_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_re_le_norm_complex _) (abs_nonneg _)

/--
Exact `tsum` expansion over `ℕ × ℕ` of `conformalJacobianSq a x` in `diskModeRe` via
`derivWeightedCLM` for any real-coefficient `a : WeightedL1 ν` (`0 < ν' < ν`) and `‖x‖ ≤ ν'`.
-/
theorem conformalJacobianSq_eq_tsum_diskMode_prod_of_lt {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) (hreal : ∀ n : ℕ, (a.coeff n).im = 0)
    {x : Euc 2} (hx : ‖x‖ ≤ ν') :
    conformalJacobianSq a x =
      ∑' pq : ℕ × ℕ,
        ((((pq.1 + 1 : ℕ) : ℝ) * (a.coeff (pq.1 + 1)).re) *
          (((pq.2 + 1 : ℕ) : ℝ) * (a.coeff (pq.2 + 1)).re)) *
          diskModeRe (Int.natAbs ((pq.1 : ℤ) - (pq.2 : ℤ))) (min pq.1 pq.2) x := by
  let b : WeightedL1 ν' := derivWeightedCLM hν' hlt a
  let z : ℂ := complexToEuc2.symm x
  have hznorm : ‖z‖ = ‖x‖ := complexToEuc2.symm.norm_map x
  have hz : ‖z‖ ≤ ν' := hznorm.symm ▸ hx
  rw [conformalJacobianSq_eq_evalSeries_derivWeightedCLM hν' hlt a hx]
  change ‖WeightedL1.evalSeries b z‖ ^ 2 = _
  rw [← Complex.ofReal_re (‖WeightedL1.evalSeries b z‖ ^ 2), ← mul_conj_eq_norm_sq_ofReal]
  have hsum_norm : Summable (fun p : ℕ => ‖b.coeff p * z ^ p‖) :=
    WeightedL1.evalSeries_summable_norm hν' b hz
  have hsum_f : Summable (fun p : ℕ => b.coeff p * z ^ p) := hsum_norm.of_norm
  have hsum_g_norm : Summable (fun q : ℕ => ‖starRingEnd ℂ (b.coeff q * z ^ q)‖) := by
    refine hsum_norm.congr fun q => ?_
    rw [RCLike.norm_conj]
  have hsum_g : Summable (fun q : ℕ => starRingEnd ℂ (b.coeff q * z ^ q)) := hsum_g_norm.of_norm
  have hprod_norm :
      Summable (fun pq : ℕ × ℕ => ‖(b.coeff pq.1 * z ^ pq.1) * starRingEnd ℂ (b.coeff pq.2 * z ^ pq.2)‖) := by
    refine (hsum_norm.mul_of_nonneg hsum_g_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun pq => ?_
    exact (norm_mul (b.coeff pq.1 * z ^ pq.1) (starRingEnd ℂ (b.coeff pq.2 * z ^ pq.2))).symm
  have hprod :
      Summable (fun pq : ℕ × ℕ => (b.coeff pq.1 * z ^ pq.1) * starRingEnd ℂ (b.coeff pq.2 * z ^ pq.2)) :=
    hprod_norm.of_norm
  have hconj_eval :
      starRingEnd ℂ (WeightedL1.evalSeries b z) =
        ∑' q : ℕ, starRingEnd ℂ (b.coeff q * z ^ q) := by
    unfold WeightedL1.evalSeries
    exact Complex.conjCLE.toContinuousLinearMap.map_tsum hsum_f
  have hmul :
      WeightedL1.evalSeries b z * starRingEnd ℂ (WeightedL1.evalSeries b z) =
        ∑' pq : ℕ × ℕ, (b.coeff pq.1 * z ^ pq.1) * starRingEnd ℂ (b.coeff pq.2 * z ^ pq.2) := by
    rw [hconj_eval]
    unfold WeightedL1.evalSeries
    exact tsum_mul_tsum hsum_f hsum_g hprod
  rw [hmul]
  change Complex.reCLM (∑' pq : ℕ × ℕ, (b.coeff pq.1 * z ^ pq.1) * starRingEnd ℂ (b.coeff pq.2 * z ^ pq.2)) = _
  rw [Complex.reCLM.map_tsum hprod]
  refine tsum_congr fun pq => ?_
  have hb_real : ∀ n : ℕ, b.coeff n = ((((n + 1 : ℕ) : ℝ) * (a.coeff (n + 1)).re : ℝ) : ℂ) := by
    intro n
    dsimp only [b]
    rw [coeff_derivWeightedCLM, complex_eq_ofReal_re_of_im_zero (hreal (n + 1))]
    push_cast
    rfl
  simp only [Complex.reCLM_apply, hb_real, map_mul, Complex.conj_ofReal]
  have hrew :
      (((((pq.1 + 1 : ℕ) : ℝ) * (a.coeff (pq.1 + 1)).re : ℝ) : ℂ) * z ^ pq.1) *
        (((((pq.2 + 1 : ℕ) : ℝ) * (a.coeff (pq.2 + 1)).re : ℝ) : ℂ) * starRingEnd ℂ (z ^ pq.2)) =
      ((((((pq.1 + 1 : ℕ) : ℝ) * (a.coeff (pq.1 + 1)).re) *
          (((pq.2 + 1 : ℕ) : ℝ) * (a.coeff (pq.2 + 1)).re)) : ℝ) : ℂ) *
        (z ^ pq.1 * starRingEnd ℂ (z ^ pq.2)) := by
    push_cast
    ring
  rw [hrew, Complex.re_ofReal_mul, re_pow_mul_conj_pow, hznorm]
  rfl

/--
**Exact Product-`tsum` Conformal Jacobian Expansion on `Metric.closedBall 0 1`
(`conformalJacobianSq_eq_tsum_diskMode_prod`)**:
For ANY `a : WeightedL1 ν` (`1 < ν`) with real coefficients (`∀ n, (a.coeff n).im = 0`) and every
`x ∈ Metric.closedBall (0 : Euc 2) 1`,
`|Φ'(z)|² = ∑'_{pq : ℕ × ℕ} (a'_{p} * a'_{q}) * diskModeRe |p - q| (min p q) x`.
-/
theorem conformalJacobianSq_eq_tsum_diskMode_prod {ν : ℝ} (hν : 1 < ν)
    (a : WeightedL1 ν) (hreal : ∀ n : ℕ, (a.coeff n).im = 0)
    {x : Euc 2} (hx : x ∈ Metric.closedBall (0 : Euc 2) 1) :
    conformalJacobianSq a x =
      ∑' pq : ℕ × ℕ,
        ((((pq.1 + 1 : ℕ) : ℝ) * (a.coeff (pq.1 + 1)).re) *
          (((pq.2 + 1 : ℕ) : ℝ) * (a.coeff (pq.2 + 1)).re)) *
          diskModeRe (Int.natAbs ((pq.1 : ℤ) - (pq.2 : ℤ))) (min pq.1 pq.2) x := by
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  exact conformalJacobianSq_eq_tsum_diskMode_prod_of_lt zero_lt_one hν a hreal hx1

/--
**Exact Iterated-`tsum` Conformal Jacobian Expansion on `Metric.closedBall 0 1`
(`conformalJacobianSq_eq_tsum_tsum_diskMode`)**:
For ANY `a : WeightedL1 ν` (`1 < ν`) with real coefficients (`∀ n, (a.coeff n).im = 0`) and every
`x ∈ Metric.closedBall (0 : Euc 2) 1`,
`|Φ'(z)|² = ∑' p, ∑' q, (a'_p * a'_q) * diskModeRe |p - q| (min p q) x`.
-/
theorem conformalJacobianSq_eq_tsum_tsum_diskMode {ν : ℝ} (hν : 1 < ν)
    (a : WeightedL1 ν) (hreal : ∀ n : ℕ, (a.coeff n).im = 0)
    {x : Euc 2} (hx : x ∈ Metric.closedBall (0 : Euc 2) 1) :
    conformalJacobianSq a x =
      ∑' p : ℕ, ∑' q : ℕ,
        ((((p + 1 : ℕ) : ℝ) * (a.coeff (p + 1)).re) *
          (((q + 1 : ℕ) : ℝ) * (a.coeff (q + 1)).re)) *
          diskModeRe (Int.natAbs ((p : ℤ) - (q : ℤ))) (min p q) x := by
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [conformalJacobianSq_eq_tsum_diskMode_prod hν a hreal hx]
  exact tsum_prod (summable_conformalJacobianSq_diskMode_prod zero_lt_one hν a hx1)

end ConformalJacobianDiskModeExpansion

/-! ## 3. Exact Fréchet Derivative & Explicit Cubic `Z₂(r)` Bound on `WeightedL1 ν × WeightedL1 ν × ℝ` -/

section SchifferCubicOperatorAndZ2

/-- Coupled Banach state space `WeightedL1 ν × WeightedL1 ν × ℝ` for `(b, u, μ)` where `b` models
    the conformal derivative `Φ'`, `u` models the Schiffer potential, and `μ` is the eigenvalue. -/
abbrev CubicState (ν : ℝ) : Type :=
  WeightedL1 ν × WeightedL1 ν × ℝ

private lemma cauchyMul_add_right {ν : ℝ} (a b c : WeightedL1 ν) :
    WeightedL1.cauchyMul a (b + c) = WeightedL1.cauchyMul a b + WeightedL1.cauchyMul a c :=
  (cauchyMulLeftCLM a).map_add b c

private lemma cauchyMul_add_left {ν : ℝ} (a b c : WeightedL1 ν) :
    WeightedL1.cauchyMul (a + b) c = WeightedL1.cauchyMul a c + WeightedL1.cauchyMul b c := by
  rw [WeightedL1.cauchyMul_comm (a + b) c, cauchyMul_add_right,
    WeightedL1.cauchyMul_comm c a, WeightedL1.cauchyMul_comm c b]

private lemma cauchyMul_sub_right {ν : ℝ} (a b c : WeightedL1 ν) :
    WeightedL1.cauchyMul a (b - c) = WeightedL1.cauchyMul a b - WeightedL1.cauchyMul a c :=
  (cauchyMulLeftCLM a).map_sub b c

private lemma cauchyMul_sub_left {ν : ℝ} (a b c : WeightedL1 ν) :
    WeightedL1.cauchyMul (a - b) c = WeightedL1.cauchyMul a c - WeightedL1.cauchyMul b c := by
  rw [WeightedL1.cauchyMul_comm (a - b) c, cauchyMul_sub_right,
    WeightedL1.cauchyMul_comm c a, WeightedL1.cauchyMul_comm c b]

private lemma cauchyMul_smul_right {ν : ℝ} (r : ℝ) (a b : WeightedL1 ν) :
    WeightedL1.cauchyMul a (r • b) = r • WeightedL1.cauchyMul a b :=
  (cauchyMulLeftCLM a).map_smul r b

private lemma cauchyMul_smul_left {ν : ℝ} (r : ℝ) (a b : WeightedL1 ν) :
    WeightedL1.cauchyMul (r • a) b = r • WeightedL1.cauchyMul a b := by
  rw [WeightedL1.cauchyMul_comm (r • a) b, cauchyMul_smul_right, WeightedL1.cauchyMul_comm b a]

/-- Continuous `ℝ`-bilinear Cauchy multiplication map on `WeightedL1 ν` with operator norm `≤ 1`. -/
noncomputable def cauchyMulBilinCLM {ν : ℝ} :
    WeightedL1 ν →L[ℝ] WeightedL1 ν →L[ℝ] WeightedL1 ν :=
  LinearMap.mkContinuous
    { toFun := cauchyMulLeftCLM
      map_add' := fun a b => by
        ext h
        exact cauchyMul_add_left a b h
      map_smul' := fun r a => by
        ext h
        exact cauchyMul_smul_left r a h }
    1
    (fun a => by simpa [one_mul] using opNorm_cauchyMulLeftCLM_le a)

@[simp]
theorem cauchyMulBilinCLM_apply {ν : ℝ} (a b : WeightedL1 ν) :
    cauchyMulBilinCLM a b = WeightedL1.cauchyMul a b := rfl

/--
Genuine Banach-algebra cubic Schiffer nonlinearity on `WeightedL1 ν × WeightedL1 ν × ℝ`,
modeling the Colbrook–Stepaniants cubic coupling `μ |Φ'|² U` on analytic coefficient sequences:
`schifferCubicMap (b, u, μ) := μ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u`.
-/
noncomputable def schifferCubicMap {ν : ℝ} :
    (WeightedL1 ν × WeightedL1 ν × ℝ) → WeightedL1 ν :=
  fun x => x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1

/-- Norm bound for the cubic Schiffer map: `‖schifferCubicMap (b, u, μ)‖ ≤ |μ| * ‖b‖² * ‖u‖`. -/
theorem norm_schifferCubicMap_le {ν : ℝ} (x : WeightedL1 ν × WeightedL1 ν × ℝ) :
    ‖schifferCubicMap x‖ ≤ |x.2.2| * ‖x.1‖ ^ 2 * ‖x.2.1‖ := by
  unfold schifferCubicMap
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖ ≤ ‖x.1‖ ^ 2 * ‖x.2.1‖ := by
    calc
      ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖
          ≤ ‖WeightedL1.cauchyMul x.1 x.1‖ * ‖x.2.1‖ := WeightedL1.norm_cauchyMul_le _ _
      _ ≤ (‖x.1‖ * ‖x.1‖) * ‖x.2.1‖ :=
            mul_le_mul_of_nonneg_right (WeightedL1.norm_cauchyMul_le x.1 x.1) (norm_nonneg _)
      _ = ‖x.1‖ ^ 2 * ‖x.2.1‖ := by ring
  calc
    |x.2.2| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖
        ≤ |x.2.2| * (‖x.1‖ ^ 2 * ‖x.2.1‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |x.2.2| * ‖x.1‖ ^ 2 * ‖x.2.1‖ := by ring

/-- Projection onto the first factor `b : WeightedL1 ν` of `CubicState ν`. -/
noncomputable def cubicProjB {ν : ℝ} :
    (WeightedL1 ν × WeightedL1 ν × ℝ) →L[ℝ] WeightedL1 ν :=
  ContinuousLinearMap.fst ℝ (WeightedL1 ν) (WeightedL1 ν × ℝ)

/-- Projection onto the second factor `u : WeightedL1 ν` of `CubicState ν`. -/
noncomputable def cubicProjU {ν : ℝ} :
    (WeightedL1 ν × WeightedL1 ν × ℝ) →L[ℝ] WeightedL1 ν :=
  (ContinuousLinearMap.fst ℝ (WeightedL1 ν) ℝ).comp
    (ContinuousLinearMap.snd ℝ (WeightedL1 ν) (WeightedL1 ν × ℝ))

/-- Projection onto the third factor `μ : ℝ` of `CubicState ν`. -/
noncomputable def cubicProjMu {ν : ℝ} :
    (WeightedL1 ν × WeightedL1 ν × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (WeightedL1 ν) ℝ).comp
    (ContinuousLinearMap.snd ℝ (WeightedL1 ν) (WeightedL1 ν × ℝ))

/--
Exact candidate Fréchet derivative of `schifferCubicMap` at `x = (b, u, μ)`:
`h ↦ h.2.2 • cauchyMul (cauchyMul b b) u + (2 * μ) • cauchyMul (cauchyMul b u) h.1 + μ • cauchyMul (cauchyMul b b) h.2.1`.
-/
noncomputable def schifferCubicDF {ν : ℝ} (x : WeightedL1 ν × WeightedL1 ν × ℝ) :
    (WeightedL1 ν × WeightedL1 ν × ℝ) →L[ℝ] WeightedL1 ν :=
  cubicProjMu.smulRight (WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1) +
    (2 * x.2.2) • (cauchyMulLeftCLM (WeightedL1.cauchyMul x.1 x.2.1)).comp cubicProjB +
    x.2.2 • (cauchyMulLeftCLM (WeightedL1.cauchyMul x.1 x.1)).comp cubicProjU

@[simp]
theorem schifferCubicDF_apply {ν : ℝ} (x h : WeightedL1 ν × WeightedL1 ν × ℝ) :
    schifferCubicDF x h =
      h.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1 +
      (2 * x.2.2) • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1 +
      x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1 := by
  simp [schifferCubicDF, cubicProjB, cubicProjU, cubicProjMu]

/--
**Exact Fréchet Derivative of the Genuine Schiffer Cubic Map (`hasFDerivAt_schifferCubicMap`)**:
For EVERY `x : WeightedL1 ν × WeightedL1 ν × ℝ`,
`HasFDerivAt schifferCubicMap (schifferCubicDF x) x`.
-/
theorem hasFDerivAt_schifferCubicMap {ν : ℝ} (x : WeightedL1 ν × WeightedL1 ν × ℝ) :
    HasFDerivAt schifferCubicMap (schifferCubicDF x) x := by
  have hsq : HasFDerivAt (fun y : CubicState ν => WeightedL1.cauchyMul y.1 y.1)
      (((2 : ℝ) • cauchyMulLeftCLM x.1).comp cubicProjB) x :=
    (hasFDerivAt_cauchyMul_sq x.1).comp x cubicProjB.hasFDerivAt
  have hbilin : HasFDerivAt
      (fun y : CubicState ν => cauchyMulBilinCLM (WeightedL1.cauchyMul y.1 y.1))
      (cauchyMulBilinCLM.comp (((2 : ℝ) • cauchyMulLeftCLM x.1).comp cubicProjB)) x :=
    cauchyMulBilinCLM.hasFDerivAt.comp x hsq
  have hcubic_inner : HasFDerivAt
      (fun y : CubicState ν => WeightedL1.cauchyMul (WeightedL1.cauchyMul y.1 y.1) y.2.1)
      ((cauchyMulBilinCLM (WeightedL1.cauchyMul x.1 x.1)).comp cubicProjU +
        (cauchyMulBilinCLM.comp (((2 : ℝ) • cauchyMulLeftCLM x.1).comp cubicProjB)).flip x.2.1) x :=
    hbilin.clm_apply cubicProjU.hasFDerivAt
  have hfull := cubicProjMu.hasFDerivAt.smul hcubic_inner
  convert hfull using 1
  apply ContinuousLinearMap.ext
  intro h
  simp only [schifferCubicDF_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply, cauchyMulBilinCLM_apply, cauchyMulLeftCLM_apply,
    cubicProjB, cubicProjU, cubicProjMu, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_add, smul_smul]
  have hmid :
      WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 h.1) x.2.1 =
        WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1 := by
    rw [WeightedL1.cauchyMul_assoc, WeightedL1.cauchyMul_comm h.1 x.2.1,
      ← WeightedL1.cauchyMul_assoc]
  rw [cauchyMul_smul_left, smul_smul, hmid]
  have h2 : x.2.2 * 2 = 2 * x.2.2 := mul_comm _ _
  rw [h2]
  abel

private lemma norm_cubic_b_le {ν : ℝ} (h : WeightedL1 ν × WeightedL1 ν × ℝ) :
    ‖h.1‖ ≤ ‖h‖ :=
  norm_fst_le h

private lemma norm_cubic_u_le {ν : ℝ} (h : WeightedL1 ν × WeightedL1 ν × ℝ) :
    ‖h.2.1‖ ≤ ‖h‖ :=
  le_trans (norm_fst_le h.2) (norm_snd_le h)

private lemma norm_cubic_mu_le {ν : ℝ} (h : WeightedL1 ν × WeightedL1 ν × ℝ) :
    |h.2.2| ≤ ‖h‖ := by
  simpa [Real.norm_eq_abs] using le_trans (norm_snd_le h.2) (norm_snd_le h)

/-- Operator norm bound for `schifferCubicDF x` at any point `x = (b, u, μ)`. -/
theorem opNorm_schifferCubicDF_le {ν : ℝ} (x : WeightedL1 ν × WeightedL1 ν × ℝ) :
    ‖schifferCubicDF x‖ ≤
      ‖x.1‖ ^ 2 * ‖x.2.1‖ + 2 * |x.2.2| * ‖x.1‖ * ‖x.2.1‖ + |x.2.2| * ‖x.1‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [schifferCubicDF_apply]
  have h1 :
      ‖h.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖ ≤
        (‖x.1‖ ^ 2 * ‖x.2.1‖) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul : ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖ ≤ ‖x.1‖ ^ 2 * ‖x.2.1‖ := by
      calc
        ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖
            ≤ ‖WeightedL1.cauchyMul x.1 x.1‖ * ‖x.2.1‖ := WeightedL1.norm_cauchyMul_le _ _
        _ ≤ (‖x.1‖ * ‖x.1‖) * ‖x.2.1‖ :=
              mul_le_mul_of_nonneg_right (WeightedL1.norm_cauchyMul_le x.1 x.1) (norm_nonneg _)
        _ = ‖x.1‖ ^ 2 * ‖x.2.1‖ := by ring
    calc
      |h.2.2| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖
          ≤ ‖h‖ * (‖x.1‖ ^ 2 * ‖x.2.1‖) :=
            mul_le_mul (norm_cubic_mu_le h) hmul (norm_nonneg _) (norm_nonneg h)
      _ = (‖x.1‖ ^ 2 * ‖x.2.1‖) * ‖h‖ := by ring
  have h2 :
      ‖(2 * x.2.2) • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1‖ ≤
        (2 * |x.2.2| * ‖x.1‖ * ‖x.2.1‖) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1‖ ≤
        (‖x.1‖ * ‖x.2.1‖) * ‖h‖ := by
      calc
        ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1‖
            ≤ ‖WeightedL1.cauchyMul x.1 x.2.1‖ * ‖h.1‖ := WeightedL1.norm_cauchyMul_le _ _
        _ ≤ (‖x.1‖ * ‖x.2.1‖) * ‖h‖ :=
              mul_le_mul (WeightedL1.norm_cauchyMul_le x.1 x.2.1) (norm_cubic_b_le h)
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      2 * |x.2.2| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1‖
          ≤ 2 * |x.2.2| * ((‖x.1‖ * ‖x.2.1‖) * ‖h‖) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (2 * |x.2.2| * ‖x.1‖ * ‖x.2.1‖) * ‖h‖ := by ring
  have h3 :
      ‖x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1‖ ≤
        (|x.2.2| * ‖x.1‖ ^ 2) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hmul : ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1‖ ≤
        ‖x.1‖ ^ 2 * ‖h‖ := by
      calc
        ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1‖
            ≤ ‖WeightedL1.cauchyMul x.1 x.1‖ * ‖h.2.1‖ := WeightedL1.norm_cauchyMul_le _ _
        _ ≤ (‖x.1‖ * ‖x.1‖) * ‖h‖ :=
              mul_le_mul (WeightedL1.norm_cauchyMul_le x.1 x.1) (norm_cubic_u_le h)
                (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖x.1‖ ^ 2 * ‖h‖ := by ring
    calc
      |x.2.2| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1‖
          ≤ |x.2.2| * (‖x.1‖ ^ 2 * ‖h‖) := mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
      _ = (|x.2.2| * ‖x.1‖ ^ 2) * ‖h‖ := by ring
  calc
    ‖h.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1 +
        (2 * x.2.2) • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1 +
        x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1‖
        ≤ ‖h.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1 +
            (2 * x.2.2) • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1‖ +
          ‖x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1‖ := norm_add_le _ _
    _ ≤ (‖h.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1‖ +
          ‖(2 * x.2.2) • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.2.1) h.1‖) +
          ‖x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) h.2.1‖ :=
          add_le_add_right (norm_add_le _ _) _
    _ ≤ ((‖x.1‖ ^ 2 * ‖x.2.1‖) * ‖h‖ + (2 * |x.2.2| * ‖x.1‖ * ‖x.2.1‖) * ‖h‖) +
          (|x.2.2| * ‖x.1‖ ^ 2) * ‖h‖ := add_le_add (add_le_add h1 h2) h3
    _ = (‖x.1‖ ^ 2 * ‖x.2.1‖ + 2 * |x.2.2| * ‖x.1‖ * ‖x.2.1‖ + |x.2.2| * ‖x.1‖ ^ 2) * ‖h‖ := by
          ring

/--
Explicit closed-form cubic `Z₂(r)` Lipschitz constant for `schifferCubicDF` on
`Metric.closedBall (b₀, u₀, μ₀) r`, matching the exact second Fréchet derivative norms as `r → 0`.
-/
noncomputable def cubicZ2Bound {ν : ℝ} (b₀ u₀ : WeightedL1 ν) (μ₀ r : ℝ) : ℝ :=
  ((2 * ‖b₀‖ + r) * (‖u₀‖ + r) + ‖b₀‖ ^ 2) +
  (2 * (‖b₀‖ + r) * (‖u₀‖ + r) + 2 * |μ₀| * (‖b₀‖ + ‖u₀‖ + r)) +
  ((‖b₀‖ + r) ^ 2 + |μ₀| * (2 * ‖b₀‖ + r))

/-- Nonnegativity of `cubicZ2Bound` for every `0 ≤ r`. -/
theorem cubicZ2Bound_nonneg {ν : ℝ} (b₀ u₀ : WeightedL1 ν) (μ₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ cubicZ2Bound b₀ u₀ μ₀ r := by
  unfold cubicZ2Bound
  positivity

/--
**Exact Explicit Cubic `Z₂(r)` Lipschitz Bound (`opNorm_schifferCubicDF_sub_le`)**:
For every center `x₀ : WeightedL1 ν × WeightedL1 ν × ℝ`, every radius `0 ≤ r`, and every
`x ∈ Metric.closedBall x₀ r`:
`‖schifferCubicDF x - schifferCubicDF x₀‖ ≤ cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r * ‖x - x₀‖`.
-/
theorem opNorm_schifferCubicDF_sub_le {ν : ℝ}
    (x₀ : WeightedL1 ν × WeightedL1 ν × ℝ) {r : ℝ} (hr : 0 ≤ r)
    {x : WeightedL1 ν × WeightedL1 ν × ℝ} (hx : x ∈ Metric.closedBall x₀ r) :
    ‖schifferCubicDF x - schifferCubicDF x₀‖ ≤
      cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r * ‖x - x₀‖ := by
  set b₀ : WeightedL1 ν := x₀.1
  set u₀ : WeightedL1 ν := x₀.2.1
  set μ₀ : ℝ := x₀.2.2
  set b : WeightedL1 ν := x.1
  set u : WeightedL1 ν := x.2.1
  set μ : ℝ := x.2.2
  set δ : ℝ := ‖x - x₀‖
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hδ_le_r : δ ≤ r := by simpa [δ, Metric.mem_closedBall, dist_eq_norm] using hx
  have hdb : ‖b - b₀‖ ≤ δ := norm_cubic_b_le (x - x₀)
  have hdu : ‖u - u₀‖ ≤ δ := norm_cubic_u_le (x - x₀)
  have hdμ : |μ - μ₀| ≤ δ := norm_cubic_mu_le (x - x₀)
  have hb_le : ‖b‖ ≤ ‖b₀‖ + r := by
    have htri : ‖b‖ ≤ ‖b₀‖ + ‖b - b₀‖ := by
      simpa [add_sub_cancel] using norm_add_le b₀ (b - b₀)
    linarith
  have hu_le : ‖u‖ ≤ ‖u₀‖ + r := by
    have htri : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      simpa [add_sub_cancel] using norm_add_le u₀ (u - u₀)
    linarith
  -- Auxiliary algebraic difference bounds
  have hsq_diff : ‖WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀‖ ≤
      (2 * ‖b₀‖ + r) * δ := by
    have heq : WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀ =
        WeightedL1.cauchyMul (b + b₀) (b - b₀) := by
      rw [cauchyMul_add_left, cauchyMul_sub_right, cauchyMul_sub_right,
        WeightedL1.cauchyMul_comm b₀ b]
      abel
    rw [heq]
    have hsum_le : ‖b + b₀‖ ≤ 2 * ‖b₀‖ + r := by
      calc
        ‖b + b₀‖ ≤ ‖b‖ + ‖b₀‖ := norm_add_le b b₀
        _ ≤ (‖b₀‖ + r) + ‖b₀‖ := add_le_add_right hb_le ‖b₀‖
        _ = 2 * ‖b₀‖ + r := by ring
    calc
      ‖WeightedL1.cauchyMul (b + b₀) (b - b₀)‖
          ≤ ‖b + b₀‖ * ‖b - b₀‖ := WeightedL1.norm_cauchyMul_le _ _
      _ ≤ (2 * ‖b₀‖ + r) * δ := mul_le_mul hsum_le hdb (norm_nonneg _) (by positivity)
  have hbu_diff : ‖WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀‖ ≤
      (‖b₀‖ + ‖u₀‖ + r) * δ := by
    have heq : WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀ =
        WeightedL1.cauchyMul (b - b₀) u + WeightedL1.cauchyMul b₀ (u - u₀) := by
      rw [cauchyMul_sub_left, cauchyMul_sub_right]
      abel
    rw [heq]
    calc
      ‖WeightedL1.cauchyMul (b - b₀) u + WeightedL1.cauchyMul b₀ (u - u₀)‖
          ≤ ‖WeightedL1.cauchyMul (b - b₀) u‖ + ‖WeightedL1.cauchyMul b₀ (u - u₀)‖ :=
            norm_add_le _ _
      _ ≤ ‖b - b₀‖ * ‖u‖ + ‖b₀‖ * ‖u - u₀‖ :=
            add_le_add (WeightedL1.norm_cauchyMul_le _ _) (WeightedL1.norm_cauchyMul_le _ _)
      _ ≤ δ * (‖u₀‖ + r) + ‖b₀‖ * δ :=
            add_le_add
              (mul_le_mul hdb hu_le (norm_nonneg _) hδ_nn)
              (mul_le_mul_of_nonneg_left hdu (norm_nonneg _))
      _ = (‖b₀‖ + ‖u₀‖ + r) * δ := by ring
  have hb2u_diff :
      ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
          WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀‖ ≤
        ((2 * ‖b₀‖ + r) * (‖u₀‖ + r) + ‖b₀‖ ^ 2) * δ := by
    have heq :
        WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
            WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀ =
          WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) u +
            WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) (u - u₀) := by
      rw [cauchyMul_sub_left, cauchyMul_sub_right]
      abel
    rw [heq]
    have hb0sq : ‖WeightedL1.cauchyMul b₀ b₀‖ ≤ ‖b₀‖ ^ 2 := by
      simpa [sq] using WeightedL1.norm_cauchyMul_le b₀ b₀
    calc
      ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) u +
          WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) (u - u₀)‖
          ≤ ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) u‖ +
            ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) (u - u₀)‖ := norm_add_le _ _
      _ ≤ ‖WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀‖ * ‖u‖ +
            ‖WeightedL1.cauchyMul b₀ b₀‖ * ‖u - u₀‖ :=
            add_le_add (WeightedL1.norm_cauchyMul_le _ _) (WeightedL1.norm_cauchyMul_le _ _)
      _ ≤ ((2 * ‖b₀‖ + r) * δ) * (‖u₀‖ + r) + ‖b₀‖ ^ 2 * δ :=
            add_le_add
              (mul_le_mul hsq_diff hu_le (norm_nonneg _) (by positivity))
              (mul_le_mul hb0sq hdu (norm_nonneg _) (sq_nonneg _))
      _ = ((2 * ‖b₀‖ + r) * (‖u₀‖ + r) + ‖b₀‖ ^ 2) * δ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (cubicZ2Bound_nonneg b₀ u₀ μ₀ hr) hδ_nn) fun h => ?_
  have hdiff_split :
      (schifferCubicDF x - schifferCubicDF x₀) h =
        h.2.2 • (WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
            WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀) +
        ((2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1 +
          (2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1) +
        ((μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1 +
          μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1) := by
    simp only [ContinuousLinearMap.sub_apply, schifferCubicDF_apply]
    change (h.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u +
        (2 * μ) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1 +
        μ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1) -
      (h.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀ +
        (2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ u₀) h.1 +
        μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) h.2.1) = _
    rw [smul_sub, cauchyMul_sub_left, cauchyMul_sub_left, smul_sub, smul_sub,
      mul_sub, sub_smul, sub_smul]
    abel
  have hT1 :
      ‖h.2.2 • (WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
          WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀)‖ ≤
        (((2 * ‖b₀‖ + r) * (‖u₀‖ + r) + ‖b₀‖ ^ 2) * δ) * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |h.2.2| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
            WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀‖
          ≤ ‖h‖ * (((2 * ‖b₀‖ + r) * (‖u₀‖ + r) + ‖b₀‖ ^ 2) * δ) :=
            mul_le_mul (norm_cubic_mu_le h) hb2u_diff (norm_nonneg _) (norm_nonneg h)
      _ = (((2 * ‖b₀‖ + r) * (‖u₀‖ + r) + ‖b₀‖ ^ 2) * δ) * ‖h‖ := by ring
  have hT2 :
      ‖(2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1 +
          (2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1‖ ≤
        ((2 * (‖b₀‖ + r) * (‖u₀‖ + r) + 2 * |μ₀| * (‖b₀‖ + ‖u₀‖ + r)) * δ) * ‖h‖ := by
    have hA :
        ‖(2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1‖ ≤
          (2 * (‖b₀‖ + r) * (‖u₀‖ + r) * δ) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hbu_norm : ‖WeightedL1.cauchyMul b u‖ ≤ (‖b₀‖ + r) * (‖u₀‖ + r) := by
        calc
          ‖WeightedL1.cauchyMul b u‖ ≤ ‖b‖ * ‖u‖ := WeightedL1.norm_cauchyMul_le b u
          _ ≤ (‖b₀‖ + r) * (‖u₀‖ + r) := mul_le_mul hb_le hu_le (norm_nonneg _) (by positivity)
      have hmul : ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1‖ ≤
          ((‖b₀‖ + r) * (‖u₀‖ + r)) * ‖h‖ :=
        le_trans (WeightedL1.norm_cauchyMul_le _ _)
          (mul_le_mul hbu_norm (norm_cubic_b_le h) (norm_nonneg _) (by positivity))
      calc
        2 * |μ - μ₀| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1‖
            ≤ (2 * δ) * (((‖b₀‖ + r) * (‖u₀‖ + r)) * ‖h‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdμ (by norm_num)) hmul
                (norm_nonneg _) (by positivity)
        _ = (2 * (‖b₀‖ + r) * (‖u₀‖ + r) * δ) * ‖h‖ := by ring
    have hB :
        ‖(2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1‖ ≤
          (2 * |μ₀| * (‖b₀‖ + ‖u₀‖ + r) * δ) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul :
          ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1‖ ≤
            ((‖b₀‖ + ‖u₀‖ + r) * δ) * ‖h‖ :=
        le_trans (WeightedL1.norm_cauchyMul_le _ _)
          (mul_le_mul hbu_diff (norm_cubic_b_le h) (norm_nonneg _) (by positivity))
      calc
        2 * |μ₀| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1‖
            ≤ 2 * |μ₀| * (((‖b₀‖ + ‖u₀‖ + r) * δ) * ‖h‖) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (2 * |μ₀| * (‖b₀‖ + ‖u₀‖ + r) * δ) * ‖h‖ := by ring
    calc
      ‖(2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1 +
          (2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1‖
          ≤ ‖(2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1‖ +
            ‖(2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1‖ :=
            norm_add_le _ _
      _ ≤ (2 * (‖b₀‖ + r) * (‖u₀‖ + r) * δ) * ‖h‖ +
            (2 * |μ₀| * (‖b₀‖ + ‖u₀‖ + r) * δ) * ‖h‖ := add_le_add hA hB
      _ = ((2 * (‖b₀‖ + r) * (‖u₀‖ + r) + 2 * |μ₀| * (‖b₀‖ + ‖u₀‖ + r)) * δ) * ‖h‖ := by ring
  have hT3 :
      ‖(μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1 +
          μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖ ≤
        (((‖b₀‖ + r) ^ 2 + |μ₀| * (2 * ‖b₀‖ + r)) * δ) * ‖h‖ := by
    have hA :
        ‖(μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1‖ ≤
          ((‖b₀‖ + r) ^ 2 * δ) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hbb_norm : ‖WeightedL1.cauchyMul b b‖ ≤ (‖b₀‖ + r) ^ 2 := by
        calc
          ‖WeightedL1.cauchyMul b b‖ ≤ ‖b‖ * ‖b‖ := WeightedL1.norm_cauchyMul_le b b
          _ ≤ (‖b₀‖ + r) * (‖b₀‖ + r) := mul_le_mul hb_le hb_le (norm_nonneg _) (by positivity)
          _ = (‖b₀‖ + r) ^ 2 := by ring
      have hmul : ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1‖ ≤
          (‖b₀‖ + r) ^ 2 * ‖h‖ :=
        le_trans (WeightedL1.norm_cauchyMul_le _ _)
          (mul_le_mul hbb_norm (norm_cubic_u_le h) (norm_nonneg _) (by positivity))
      calc
        |μ - μ₀| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1‖
            ≤ δ * ((‖b₀‖ + r) ^ 2 * ‖h‖) :=
              mul_le_mul hdμ hmul (norm_nonneg _) hδ_nn
        _ = ((‖b₀‖ + r) ^ 2 * δ) * ‖h‖ := by ring
    have hB :
        ‖μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖ ≤
          (|μ₀| * (2 * ‖b₀‖ + r) * δ) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hmul :
          ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖ ≤
            ((2 * ‖b₀‖ + r) * δ) * ‖h‖ :=
        le_trans (WeightedL1.norm_cauchyMul_le _ _)
          (mul_le_mul hsq_diff (norm_cubic_u_le h) (norm_nonneg _) (by positivity))
      calc
        |μ₀| * ‖WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖
            ≤ |μ₀| * (((2 * ‖b₀‖ + r) * δ) * ‖h‖) :=
              mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
        _ = (|μ₀| * (2 * ‖b₀‖ + r) * δ) * ‖h‖ := by ring
    calc
      ‖(μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1 +
          μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖
          ≤ ‖(μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1‖ +
            ‖μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖ :=
            norm_add_le _ _
      _ ≤ ((‖b₀‖ + r) ^ 2 * δ) * ‖h‖ + (|μ₀| * (2 * ‖b₀‖ + r) * δ) * ‖h‖ := add_le_add hA hB
      _ = (((‖b₀‖ + r) ^ 2 + |μ₀| * (2 * ‖b₀‖ + r)) * δ) * ‖h‖ := by ring
  rw [hdiff_split]
  calc
    ‖h.2.2 • (WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
          WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀) +
        ((2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1 +
          (2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1) +
        ((μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1 +
          μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1)‖
        ≤ ‖h.2.2 • (WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
              WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀) +
            ((2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1 +
              (2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1)‖ +
          ‖(μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1 +
            μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖ :=
          norm_add_le _ _
    _ ≤ (‖h.2.2 • (WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) u -
              WeightedL1.cauchyMul (WeightedL1.cauchyMul b₀ b₀) u₀)‖ +
          ‖(2 * (μ - μ₀)) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u) h.1 +
            (2 * μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b u - WeightedL1.cauchyMul b₀ u₀) h.1‖) +
          ‖(μ - μ₀) • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b) h.2.1 +
            μ₀ • WeightedL1.cauchyMul (WeightedL1.cauchyMul b b - WeightedL1.cauchyMul b₀ b₀) h.2.1‖ :=
          add_le_add_right (norm_add_le _ _) _
    _ ≤ ((((2 * ‖b₀‖ + r) * (‖u₀‖ + r) + ‖b₀‖ ^ 2) * δ) * ‖h‖ +
          ((2 * (‖b₀‖ + r) * (‖u₀‖ + r) + 2 * |μ₀| * (‖b₀‖ + ‖u₀‖ + r)) * δ) * ‖h‖) +
          (((‖b₀‖ + r) ^ 2 + |μ₀| * (2 * ‖b₀‖ + r)) * δ) * ‖h‖ :=
          add_le_add (add_le_add hT1 hT2) hT3
    _ = cubicZ2Bound b₀ u₀ μ₀ r * δ * ‖h‖ := by
          unfold cubicZ2Bound
          ring

end SchifferCubicOperatorAndZ2

/-! ## 4. Coefficient-Space Master Reduction for Part I Targets 1, 2, 3 & Verified Cubic Contraction -/

section ModeSeriesMasterReduction

/-- Exact pointwise identification of `diskAnsatzPDEResidual` with the weighted Helmholtz PDE
    residual `laplacian (diskAnsatzFn c) x + μ * conformalJacobianSq a x * diskAnsatzFn c x`. -/
theorem diskAnsatzPDEResidual_eq_pde {ν ν' : ℝ} (hν' : 1 ≤ ν') (hlt : ν' < ν) {M : ℕ}
    {a : WeightedL1 ν} {c : Fin M → ℕ → ℝ} {μ : ℝ}
    (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k)))
    {x : Euc 2} (hx : x ∈ Metric.ball (0 : Euc 2) 1) :
    diskAnsatzPDEResidual (lt_of_lt_of_le zero_lt_one hν') hlt a c μ x =
      laplacian (diskAnsatzFn c) x + μ * conformalJacobianSq a x * diskAnsatzFn c x := by
  have hν'_pos : 0 < ν' := lt_of_lt_of_le zero_lt_one hν'
  have hν : 1 < ν := lt_of_le_of_lt hν' hlt
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx_ν : x ∈ Metric.ball (0 : Euc 2) ν := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_trans hx1 hν
  have hx_le_ν' : ‖x‖ ≤ ν' := le_trans hx1.le hν'
  rw [laplacian_diskAnsatzFn_explicit hν_pos hc hx_ν,
    conformalJacobianSq_eq_evalSeries_derivWeightedCLM hν'_pos hlt a hx_le_ν']
  rfl

/--
**Mode-by-Mode PDE Residual Vanishing Implies `IsDiskWeightedSchiffer`
(`diskAnsatzPDEResidual_eq_zero_of_mode_series_zero`)**:
If on `Metric.ball (0 : Euc 2) 1` the weighted Helmholtz PDE residual
`laplacian (diskAnsatzFn c) x + μ * conformalJacobianSq a x * diskAnsatzFn c x` equals a
radial-angular `diskModeRe` series `∑ m : Fin M_res, ∑' k : ℕ, R m k * diskModeRe m.1 k x`
whose mode coefficients vanish term-by-term (`∀ m k, R m k = 0`), then:
1. `diskAnsatzPDEResidual` vanishes everywhere on `Metric.ball (0 : Euc 2) 1`, and
2. `IsDiskWeightedSchiffer (WeightedL1.evalSeries a) (diskAnsatzFn c) μ` holds **UNCONDITIONALLY**.
-/
theorem diskAnsatzPDEResidual_eq_zero_of_mode_series_zero
    {ν ν' : ℝ} (hν' : 1 ≤ ν') (hlt : ν' < ν) {M M_res : ℕ}
    {a : WeightedL1 ν} {c : Fin M → ℕ → ℝ} {μ : ℝ}
    (hμ : 0 < μ)
    (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k)))
    (R : Fin M_res → ℕ → ℝ)
    (hmode_eq : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
      laplacian (diskAnsatzFn c) x + μ * conformalJacobianSq a x * diskAnsatzFn c x =
        ∑ m : Fin M_res, ∑' k : ℕ, R m k * diskModeRe m.1 k x)
    (hR_zero : ∀ (m : Fin M_res) (k : ℕ), R m k = 0) :
    (∀ x ∈ Metric.ball (0 : Euc 2) 1,
      diskAnsatzPDEResidual (lt_of_lt_of_le zero_lt_one hν') hlt a c μ x = 0) ∧
    IsDiskWeightedSchiffer (WeightedL1.evalSeries a) (diskAnsatzFn c) μ := by
  have hpde : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
      diskAnsatzPDEResidual (lt_of_lt_of_le zero_lt_one hν') hlt a c μ x = 0 := by
    intro x hx
    rw [diskAnsatzPDEResidual_eq_pde hν' hlt hc hx, hmode_eq x hx]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hzero : (fun k : ℕ => R m k * diskModeRe m.1 k x) = fun _ => 0 := by
      funext k
      rw [hR_zero m k, zero_mul]
    rw [hzero, tsum_zero]
  exact ⟨hpde, diskMode_ansatz_isDiskWeightedSchiffer hν' hlt hμ hc hpde⟩

/--
**Coefficient-Space Master Reduction Theorem for Part I Targets 1, 2, 3
(`targets_1_2_3_of_mode_series_zero`)**:
Combines `targets_1_2_3_of_disk_ansatz_radii_polynomial` with
`diskAnsatzPDEResidual_eq_zero_of_mode_series_zero`: any Banach Radii-Polynomial zero
`x* ∈ Metric.closedBall x₀ r` on `DiskCoupledState ν M` whose assembled `diskModeRe` PDE mode
coefficients `R x m k` vanish term-by-term discharges ALL THREE Part I open targets simultaneously:
`Target_StrictlyConvex2DCounterexample ∧ Target_MainSchifferOverdetermined2D ∧
 Target_MainPompeiuCounterexample2D`.
-/
theorem targets_1_2_3_of_mode_series_zero
    {ν ν' : ℝ} (hν' : 1 ≤ ν') (hlt : ν' < ν) {M M_res : ℕ}
    (F : DiskCoupledState ν M → DiskCoupledState ν M)
    (DF : DiskCoupledState ν M → (DiskCoupledState ν M →L[ℝ] DiskCoupledState ν M))
    (x₀ : DiskCoupledState ν M)
    (A : DiskCoupledState ν M →L[ℝ] DiskCoupledState ν M)
    (r Y₀ Z₁ Z₂ : ℝ)
    (hA_inj : Function.Injective A)
    (hr : 0 ≤ r) (hZ₂ : 0 ≤ Z₂)
    (hDF : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ : ∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ (DiskCoupledState ν M) - A.comp (DF x)‖ ≤
        Z₁ + Z₂ * ‖x - x₀‖)
    (hContr : Z₁ + Z₂ * r < 1)
    (hRadii : Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r)
    (hμ₀ : r < x₀.2.2)
    (c₀ κ_bar M₂ : ℝ)
    (hc₀_nn : 0 ≤ c₀)
    (hc_lt : c₀ + r / (ν - 1) < 1 / 4)
    (hderiv_bar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (WeightedL1.evalSeries x₀.1) z - 1‖ ≤ c₀)
    (hM₂_nn : 0 ≤ M₂)
    (hderiv2_bar : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖deriv (deriv (WeightedL1.evalSeries x₀.1)) z‖ ≤ M₂)
    (hκ_bar_pos : 0 < κ_bar)
    (hcurv_bar : ∀ θ : ℝ,
      let eθ : ℂ := Complex.exp (Complex.I * θ)
      κ_bar ≤ conformalCurvature (deriv (WeightedL1.evalSeries x₀.1) eθ)
        (deriv (deriv (WeightedL1.evalSeries x₀.1)) eθ) eθ)
    (hκ_min_pos : 0 < perturbedCurvatureFloor ν r c₀ κ_bar M₂)
    (hnonball : ∀ c : ℂ, ∃ z₁ ∈ Metric.sphere (0 : ℂ) 1, ∃ z₂ ∈ Metric.sphere (0 : ℂ) 1,
      2 * r < ‖WeightedL1.evalSeries x₀.1 z₁ - c‖ - ‖WeightedL1.evalSeries x₀.1 z₂ - c‖)
    (hzero_a0 : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 → x.1.coeff 0 = 0)
    (R : DiskCoupledState ν M → Fin M_res → ℕ → ℝ)
    (hmode_eq : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∀ y ∈ Metric.ball (0 : Euc 2) 1,
        laplacian (diskAnsatzFn (diskCoupledRealCoeffs x.2.1)) y +
          x.2.2 * conformalJacobianSq x.1 y * diskAnsatzFn (diskCoupledRealCoeffs x.2.1) y =
        ∑ m : Fin M_res, ∑' k : ℕ, R x m k * diskModeRe m.1 k y)
    (hR_zero : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∀ (m : Fin M_res) (k : ℕ), R x m k = 0) :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample ∧
    ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
    ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  have hν : 1 < ν := lt_of_le_of_lt hν' hlt
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  refine targets_1_2_3_of_disk_ansatz_radii_polynomial hν' hlt F DF x₀ A r Y₀ Z₁ Z₂
    hA_inj hr hZ₂ hDF hY₀ hZ hContr hRadii hμ₀ c₀ κ_bar M₂ hc₀_nn hc_lt
    hderiv_bar hM₂_nn hderiv2_bar hκ_bar_pos hcurv_bar hκ_min_pos hnonball hzero_a0 ?_
  intro x hx hFx
  have hdist : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hμ_pos : 0 < x.2.2 := by
    have hμ_diff : |x.2.2 - x₀.2.2| ≤ r := by
      have h1 : ‖(x - x₀).2.2‖ ≤ ‖(x - x₀).2‖ := norm_snd_le (x - x₀).2
      have h2 : ‖(x - x₀).2‖ ≤ ‖x - x₀‖ := norm_snd_le (x - x₀)
      simpa [Real.norm_eq_abs] using le_trans (le_trans h1 h2) hdist
    linarith [(abs_le.mp hμ_diff).1]
  exact (diskAnsatzPDEResidual_eq_zero_of_mode_series_zero hν' hlt hμ_pos
    (summable_diskCoupledRealCoeffs hν_pos x.2.1) (R x)
    (hmode_eq x hx hFx) (hR_zero x hx hFx)).1

/--
**Antipodal 4-Point Coefficient-Space Master Reduction Theorem
(`targets_1_2_3_of_mode_series_zero_antipodal`)**:
Specialization of `targets_1_2_3_of_mode_series_zero` for 2-fold / `D_{2k}`-symmetric frozen
conformal maps (`D₁₈₂`, `D₁₀`), using two antipodal pairs `(z₁, -z₁)` and `(z₂, -z₂)` on `∂𝔻`.
-/
theorem targets_1_2_3_of_mode_series_zero_antipodal
    {ν ν' : ℝ} (hν' : 1 ≤ ν') (hlt : ν' < ν) {M M_res : ℕ}
    (F : DiskCoupledState ν M → DiskCoupledState ν M)
    (DF : DiskCoupledState ν M → (DiskCoupledState ν M →L[ℝ] DiskCoupledState ν M))
    (x₀ : DiskCoupledState ν M)
    (A : DiskCoupledState ν M →L[ℝ] DiskCoupledState ν M)
    (r Y₀ Z₁ Z₂ : ℝ)
    (hA_inj : Function.Injective A)
    (hr : 0 ≤ r) (hZ₂ : 0 ≤ Z₂)
    (hDF : ∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x)
    (hY₀ : ‖A (F x₀)‖ ≤ Y₀)
    (hZ : ∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ (DiskCoupledState ν M) - A.comp (DF x)‖ ≤
        Z₁ + Z₂ * ‖x - x₀‖)
    (hContr : Z₁ + Z₂ * r < 1)
    (hRadii : Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r)
    (hμ₀ : r < x₀.2.2)
    (c₀ κ_bar M₂ : ℝ)
    (hc₀_nn : 0 ≤ c₀)
    (hc_lt : c₀ + r / (ν - 1) < 1 / 4)
    (hderiv_bar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (WeightedL1.evalSeries x₀.1) z - 1‖ ≤ c₀)
    (hM₂_nn : 0 ≤ M₂)
    (hderiv2_bar : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ‖deriv (deriv (WeightedL1.evalSeries x₀.1)) z‖ ≤ M₂)
    (hκ_bar_pos : 0 < κ_bar)
    (hcurv_bar : ∀ θ : ℝ,
      let eθ : ℂ := Complex.exp (Complex.I * θ)
      κ_bar ≤ conformalCurvature (deriv (WeightedL1.evalSeries x₀.1) eθ)
        (deriv (deriv (WeightedL1.evalSeries x₀.1)) eθ) eθ)
    (hκ_min_pos : 0 < perturbedCurvatureFloor ν r c₀ κ_bar M₂)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.sphere (0 : ℂ) 1) (hz₂ : z₂ ∈ Metric.sphere (0 : ℂ) 1)
    (hodd₁ : WeightedL1.evalSeries x₀.1 (-z₁) = -WeightedL1.evalSeries x₀.1 z₁)
    (hodd₂ : WeightedL1.evalSeries x₀.1 (-z₂) = -WeightedL1.evalSeries x₀.1 z₂)
    (h2r_le : 2 * r ≤ ‖WeightedL1.evalSeries x₀.1 z₁‖)
    (hgap : 8 * r < ‖WeightedL1.evalSeries x₀.1 z₁‖ ^ 2 - ‖WeightedL1.evalSeries x₀.1 z₂‖ ^ 2)
    (hzero_a0 : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 → x.1.coeff 0 = 0)
    (R : DiskCoupledState ν M → Fin M_res → ℕ → ℝ)
    (hmode_eq : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∀ y ∈ Metric.ball (0 : Euc 2) 1,
        laplacian (diskAnsatzFn (diskCoupledRealCoeffs x.2.1)) y +
          x.2.2 * conformalJacobianSq x.1 y * diskAnsatzFn (diskCoupledRealCoeffs x.2.1) y =
        ∑ m : Fin M_res, ∑' k : ℕ, R x m k * diskModeRe m.1 k y)
    (hR_zero : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∀ (m : Fin M_res) (k : ℕ), R x m k = 0) :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample ∧
    ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
    ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  have hν : 1 < ν := lt_of_le_of_lt hν' hlt
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  refine targets_1_2_3_of_disk_ansatz_antipodal_radii_polynomial hν' hlt F DF x₀ A r Y₀ Z₁ Z₂
    hA_inj hr hZ₂ hDF hY₀ hZ hContr hRadii hμ₀ c₀ κ_bar M₂ hc₀_nn hc_lt
    hderiv_bar hM₂_nn hderiv2_bar hκ_bar_pos hcurv_bar hκ_min_pos
    hz₁ hz₂ hodd₁ hodd₂ h2r_le hgap hzero_a0 ?_
  intro x hx hFx
  have hdist : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hμ_pos : 0 < x.2.2 := by
    have hμ_diff : |x.2.2 - x₀.2.2| ≤ r := by
      have h1 : ‖(x - x₀).2.2‖ ≤ ‖(x - x₀).2‖ := norm_snd_le (x - x₀).2
      have h2 : ‖(x - x₀).2‖ ≤ ‖x - x₀‖ := norm_snd_le (x - x₀)
      simpa [Real.norm_eq_abs] using le_trans (le_trans h1 h2) hdist
    linarith [(abs_le.mp hμ_diff).1]
  exact (diskAnsatzPDEResidual_eq_zero_of_mode_series_zero hν' hlt hμ_pos
    (summable_diskCoupledRealCoeffs hν_pos x.2.1) (R x)
    (hmode_eq x hx hFx) (hR_zero x hx hFx)).1

end ModeSeriesMasterReduction

section CoupledCubicBanachRadiiPolynomial

/-- General coupled nonlinear cubic Schiffer operator `F(x) = L x + K (schifferCubicMap x) - f₀`
    on `CubicState ν = WeightedL1 ν × WeightedL1 ν × ℝ`. -/
noncomputable def coupledCubicOp {ν : ℝ}
    (L : CubicState ν →L[ℝ] CubicState ν)
    (K : WeightedL1 ν →L[ℝ] CubicState ν)
    (f₀ : CubicState ν) (x : CubicState ν) : CubicState ν :=
  L x + K (schifferCubicMap x) - f₀

/-- Exact Fréchet derivative `DF(x) = L + K ∘ schifferCubicDF x` of `coupledCubicOp`. -/
noncomputable def coupledCubicDF {ν : ℝ}
    (L : CubicState ν →L[ℝ] CubicState ν)
    (K : WeightedL1 ν →L[ℝ] CubicState ν)
    (x : CubicState ν) : CubicState ν →L[ℝ] CubicState ν :=
  L + K.comp (schifferCubicDF x)

/-- Exact Fréchet differentiability of `coupledCubicOp L K f₀` everywhere on `CubicState ν`. -/
theorem hasFDerivAt_coupledCubicOp {ν : ℝ}
    (L : CubicState ν →L[ℝ] CubicState ν)
    (K : WeightedL1 ν →L[ℝ] CubicState ν)
    (f₀ x : CubicState ν) :
    HasFDerivAt (coupledCubicOp L K f₀) (coupledCubicDF L K x) x := by
  have h1 : HasFDerivAt (fun y : CubicState ν => L y + K (schifferCubicMap y))
      (L + K.comp (schifferCubicDF x)) x :=
    L.hasFDerivAt.add (K.hasFDerivAt.comp x (hasFDerivAt_schifferCubicMap x))
  simpa [coupledCubicOp, coupledCubicDF] using h1.sub (hasFDerivAt_const f₀ x)

/-- Exact operator-norm defect bound for `id - A ∘ coupledCubicDF L K x` on `closedBall x₀ r`
    using the closed-form cubic Lipschitz constant `cubicZ2Bound`. -/
theorem opNorm_id_sub_comp_coupledCubicDF_le {ν : ℝ}
    (L : CubicState ν →L[ℝ] CubicState ν)
    (K : WeightedL1 ν →L[ℝ] CubicState ν)
    (A : CubicState ν →L[ℝ] CubicState ν)
    (x₀ : CubicState ν) {r : ℝ} (hr : 0 ≤ r)
    {x : CubicState ν} (hx : x ∈ Metric.closedBall x₀ r) :
    ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x)‖ ≤
      ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ +
        (‖A.comp K‖ * cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r) * ‖x - x₀‖ := by
  have hsplit :
      ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x) =
        (ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)) -
          (A.comp K).comp (schifferCubicDF x - schifferCubicDF x₀) := by
    apply ContinuousLinearMap.ext
    intro h
    simp only [coupledCubicDF, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, map_add, map_sub]
    abel
  rw [hsplit]
  calc
    ‖(ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)) -
        (A.comp K).comp (schifferCubicDF x - schifferCubicDF x₀)‖
        ≤ ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ +
          ‖(A.comp K).comp (schifferCubicDF x - schifferCubicDF x₀)‖ := norm_sub_le _ _
    _ ≤ ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ +
          ‖A.comp K‖ * ‖schifferCubicDF x - schifferCubicDF x₀‖ :=
          add_le_add_left (ContinuousLinearMap.opNorm_comp_le _ _) _
    _ ≤ ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ +
          ‖A.comp K‖ * (cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r * ‖x - x₀‖) :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left (opNorm_schifferCubicDF_sub_le x₀ hr hx) (norm_nonneg _)) _
    _ = ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ +
          (‖A.comp K‖ * cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r) * ‖x - x₀‖ := by ring

/--
**Banach-Space Radii-Polynomial Uniqueness Theorem for Coupled Cubic Schiffer Operators
(`schifferCubic_banach_radii_polynomial_unique_zero`)**:
Directly applies `banach_radii_polynomial_unique_zero` with the EXACT `hasFDerivAt_schifferCubicMap`
and explicit `cubicZ2Bound` to any coupled nonlinear operator
`F(x) = L x + K (schifferCubicMap x) - f₀` on `WeightedL1 ν × WeightedL1 ν × ℝ`.
-/
theorem schifferCubic_banach_radii_polynomial_unique_zero {ν : ℝ}
    (L : CubicState ν →L[ℝ] CubicState ν)
    (K : WeightedL1 ν →L[ℝ] CubicState ν)
    (f₀ x₀ : CubicState ν)
    (A : CubicState ν →L[ℝ] CubicState ν)
    (r Y₀ Z₁ Z₂ : ℝ)
    (hA_inj : Function.Injective A)
    (hr : 0 ≤ r)
    (hY₀ : ‖A (coupledCubicOp L K f₀ x₀)‖ ≤ Y₀)
    (hZ₁ : ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ ≤ Z₁)
    (hZ₂ : ‖A.comp K‖ * cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r ≤ Z₂)
    (hContr : Z₁ + Z₂ * r < 1)
    (hRadii : Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r) :
    ∃! x : CubicState ν, x ∈ Metric.closedBall x₀ r ∧ coupledCubicOp L K f₀ x = 0 := by
  have hZ₂_nn : 0 ≤ Z₂ :=
    le_trans (mul_nonneg (norm_nonneg _) (cubicZ2Bound_nonneg x₀.1 x₀.2.1 x₀.2.2 hr)) hZ₂
  refine banach_radii_polynomial_unique_zero
    (coupledCubicOp L K f₀) (coupledCubicDF L K) x₀ A r Y₀ Z₁ Z₂
    hA_inj hr hZ₂_nn
    (fun x _ => hasFDerivAt_coupledCubicOp L K f₀ x) hY₀ ?_ hContr hRadii
  intro x hx
  calc
    ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x)‖
        ≤ ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ +
            (‖A.comp K‖ * cubicZ2Bound x₀.1 x₀.2.1 x₀.2.2 r) * ‖x - x₀‖ :=
          opNorm_id_sub_comp_coupledCubicDF_le L K A x₀ hr hx
    _ ≤ Z₁ + Z₂ * ‖x - x₀‖ :=
          add_le_add hZ₁ (mul_le_mul_of_nonneg_right hZ₂ (norm_nonneg _))

end CoupledCubicBanachRadiiPolynomial

/-! ## 5. Concrete Unconditional In-Kernel Verified Cubic Schiffer Contraction -/

section ConcreteVerifiedCubicContraction

/-- Bounded real-linear evaluation functional `w ↦ (w.coeff 0).re` on `WeightedL1 ν` (`0 < ν`),
    with operator norm `≤ 1`. -/
noncomputable def weightedCoeff0ReCLM {ν : ℝ} (hν : 0 < ν) : WeightedL1 ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w => (w.coeff 0).re
      map_add' := fun w₁ w₂ => by simp
      map_smul' := fun r w => by simp }
    1
    (fun w => by
      rw [one_mul, Real.norm_eq_abs]
      have h0 : ‖w.coeff 0‖ ≤ ‖w‖ := by
        simpa [pow_zero, mul_one] using WeightedL1.norm_coeff_mul_pow_le hν w 0
      exact le_trans (abs_re_le_norm_complex _) h0)

@[simp]
theorem weightedCoeff0ReCLM_apply {ν : ℝ} (hν : 0 < ν) (w : WeightedL1 ν) :
    weightedCoeff0ReCLM hν w = (w.coeff 0).re := rfl

/-- Concrete polynomial conformal-derivative center `b₀(z) = 1/2 + (1/4) z` in `WeightedL1 (11/10)`. -/
noncomputable def cubicDemoB0 : WeightedL1 (11 / 10) :=
  polyToWeightedL1 (by norm_num : (0 : ℝ) < 11 / 10) 2
    (fun j => if j = 0 then (1 / 2 : ℝ) else if j = 1 then (1 / 4 : ℝ) else 0)

/-- Concrete polynomial Schiffer-potential center `u₀(z) = 1/2 + (1/5) z` in `WeightedL1 (11/10)`. -/
noncomputable def cubicDemoU0 : WeightedL1 (11 / 10) :=
  polyToWeightedL1 (by norm_num : (0 : ℝ) < 11 / 10) 2
    (fun j => if j = 0 then (1 / 2 : ℝ) else if j = 1 then (1 / 5 : ℝ) else 0)

/-- Concrete initial coupled state `x₀ = (b₀, u₀, 1/2)` in `CubicState (11 / 10)`. -/
noncomputable def cubicDemoX0 : CubicState (11 / 10) :=
  (cubicDemoB0, cubicDemoU0, (1 / 2 : ℝ))

/-- Genuine zero-Dirichlet inverse Laplacian `k0CLM` (mode `m = 2`) on `WeightedL1 (11 / 10)`. -/
noncomputable def cubicDemoK0 : WeightedL1 (11 / 10) →L[ℝ] WeightedL1 (11 / 10) :=
  (k0CLM (by norm_num : (1 : ℝ) ≤ 11 / 10) 2).restrictScalars ℝ

/-- Concrete coupled smoothing operator `K : WeightedL1 (11/10) →L[ℝ] CubicState (11/10)` feeding
    `k0CLM` into all three state channels `(b, u, μ)`. -/
noncomputable def cubicDemoCouplingK : WeightedL1 (11 / 10) →L[ℝ] CubicState (11 / 10) :=
  ((1 / 500 : ℝ) • cubicDemoK0).prod
    (((1 / 200 : ℝ) • cubicDemoK0).prod
      ((1 / 500 : ℝ) • (weightedCoeff0ReCLM (by norm_num : (0 : ℝ) < 11 / 10)).comp cubicDemoK0))

/-- Concrete coupled nonlinear cubic Schiffer operator on `WeightedL1 (11/10) × WeightedL1 (11/10) × ℝ`:
    `F(b, u, μ) = (b, u, μ) + K(μ • (b * b * u)) - (b₀, u₀, 1/2)`. -/
noncomputable def cubicDemoOp : CubicState (11 / 10) → CubicState (11 / 10) :=
  coupledCubicOp (ContinuousLinearMap.id ℝ (CubicState (11 / 10))) cubicDemoCouplingK cubicDemoX0

private lemma norm_cubicDemoB0_eq : ‖cubicDemoB0‖ = 31 / 40 := by
  unfold cubicDemoB0
  rw [norm_polyToWeightedL1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [↓reduceIte, one_ne_zero, pow_zero, pow_one, mul_one]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num

private lemma norm_cubicDemoU0_eq : ‖cubicDemoU0‖ = 18 / 25 := by
  unfold cubicDemoU0
  rw [norm_polyToWeightedL1, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [↓reduceIte, one_ne_zero, pow_zero, pow_one, mul_one]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
  norm_num

private lemma opNorm_cubicDemoK0_le : ‖cubicDemoK0‖ ≤ 7 / 40 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have h := norm_k0Seq_le (by norm_num : (1 : ℝ) ≤ 11 / 10) 2 w
  have hconst : ((11 / 10 : ℝ) + 1) / (4 * ((2 + 1 : ℕ) : ℝ)) = 7 / 40 := by norm_num
  rw [hconst] at h
  exact h

private lemma opNorm_cubicDemoCouplingK_le : ‖cubicDemoCouplingK‖ ≤ 7 / 8000 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have hK0w : ‖cubicDemoK0 w‖ ≤ (7 / 40 : ℝ) * ‖w‖ :=
    le_trans (ContinuousLinearMap.le_opNorm cubicDemoK0 w)
      (mul_le_mul_of_nonneg_right opNorm_cubicDemoK0_le (norm_nonneg w))
  have h1 : ‖((1 / 500 : ℝ) • cubicDemoK0) w‖ ≤ (7 / 8000 : ℝ) * ‖w‖ := by
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 500)]
    nlinarith [norm_nonneg w]
  have h2 : ‖((1 / 200 : ℝ) • cubicDemoK0) w‖ ≤ (7 / 8000 : ℝ) * ‖w‖ := by
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]
    nlinarith [norm_nonneg w]
  have h3 :
      ‖((1 / 500 : ℝ) •
          (weightedCoeff0ReCLM (by norm_num : (0 : ℝ) < 11 / 10)).comp cubicDemoK0) w‖ ≤
        (7 / 8000 : ℝ) * ‖w‖ := by
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      weightedCoeff0ReCLM_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 500)]
    have hc0 : |((cubicDemoK0 w).coeff 0).re| ≤ ‖cubicDemoK0 w‖ := by
      have h0 : ‖(cubicDemoK0 w).coeff 0‖ ≤ ‖cubicDemoK0 w‖ := by
        simpa [pow_zero, mul_one] using
          WeightedL1.norm_coeff_mul_pow_le (by norm_num : (0 : ℝ) < 11 / 10) (cubicDemoK0 w) 0
      exact le_trans (abs_re_le_norm_complex _) h0
    nlinarith [norm_nonneg w]
  change max ‖((1 / 500 : ℝ) • cubicDemoK0) w‖
      (max ‖((1 / 200 : ℝ) • cubicDemoK0) w‖
        ‖((1 / 500 : ℝ) •
          (weightedCoeff0ReCLM (by norm_num : (0 : ℝ) < 11 / 10)).comp cubicDemoK0) w‖) ≤
    (7 / 8000 : ℝ) * ‖w‖
  exact max_le h1 (max_le h2 h3)

private lemma cubicDemoOp_x0_ne_zero : cubicDemoOp cubicDemoX0 ≠ 0 := by
  intro hzero
  have hcoord : ((cubicDemoOp cubicDemoX0).2.1).coeff 1 = 0 := by
    rw [hzero]
    simp
  have hval : ((cubicDemoOp cubicDemoX0).2.1).coeff 1 = (1 / 38400 : ℂ) := by
    have hsimp : (cubicDemoOp cubicDemoX0).2.1 =
        (1 / 200 : ℝ) • cubicDemoK0 (schifferCubicMap cubicDemoX0) := by
      simp [cubicDemoOp, coupledCubicOp, cubicDemoCouplingK]
    rw [hsimp, WeightedL1.coeff_smul_real]
    have hk0 : (cubicDemoK0 (schifferCubicMap cubicDemoX0)).coeff 1 =
        (schifferCubicMap cubicDemoX0).coeff 0 / ((4 * ((0 + 1 : ℕ) : ℝ) * ((0 + 2 + 1 : ℕ) : ℝ)) : ℂ) :=
      coeff_k0Seq_succ (by norm_num : (1 : ℝ) ≤ 11 / 10) 2 (schifferCubicMap cubicDemoX0) 0
    rw [hk0]
    have hcub0 : (schifferCubicMap cubicDemoX0).coeff 0 = (1 / 16 : ℂ) := by
      unfold schifferCubicMap cubicDemoX0
      rw [WeightedL1.coeff_smul_real,
        WeightedL1.coeff_cauchyMul (by norm_num : (0 : ℝ) < 11 / 10),
        Finset.sum_range_one, Nat.sub_zero,
        WeightedL1.coeff_cauchyMul (by norm_num : (0 : ℝ) < 11 / 10),
        Finset.sum_range_one, Nat.sub_zero]
      simp [cubicDemoB0, cubicDemoU0]
      norm_num
    rw [hcub0]
    norm_num
  rw [hval] at hcoord
  norm_num at hcoord

/--
**Concrete Unconditional In-Kernel Verified Cubic Schiffer Contraction
(`verified_concrete_cubic_schiffer_contraction`)**:
Certifies with ZERO hypotheses, ZERO `sorry`, and ZERO `native_decide` that the genuinely coupled
cubic Schiffer fixed-point operator
`cubicDemoOp (b, u, μ) = (b, u, μ) + K(μ • (b * b * u)) - (b₀, u₀, 1/2)` on
`WeightedL1 (11 / 10) × WeightedL1 (11 / 10) × ℝ` (using genuine `schifferCubicMap`,
`k0CLM` mode `m = 2`, exact `hasFDerivAt_schifferCubicMap`, exact `cubicZ2Bound`, and
`banach_radii_polynomial_unique_zero`) admits a **unique** nontrivial analytic fixed point
`x* = (b*, u*, μ*) ∈ Metric.closedBall cubicDemoX0 (1 / 200)` satisfying:
1. `x* ≠ cubicDemoX0` (genuinely nonlinear perturbation),
2. `b* ≠ 0`, `u* ≠ 0`, and `0 < μ*`,
3. Both `WeightedL1.evalSeries b*` and `WeightedL1.evalSeries u*` are complex-analytic across the
   entire closed unit disk `Metric.closedBall (0 : ℂ) 1`.
-/
theorem verified_concrete_cubic_schiffer_contraction :
    (∃! x_star : CubicState (11 / 10),
      x_star ∈ Metric.closedBall cubicDemoX0 (1 / 200 : ℝ) ∧ cubicDemoOp x_star = 0) ∧
    (∀ x_star : CubicState (11 / 10),
      x_star ∈ Metric.closedBall cubicDemoX0 (1 / 200 : ℝ) →
      cubicDemoOp x_star = 0 →
      x_star ≠ cubicDemoX0 ∧
      x_star.1 ≠ 0 ∧
      x_star.2.1 ≠ 0 ∧
      0 < x_star.2.2 ∧
      AnalyticOnNhd ℂ (WeightedL1.evalSeries x_star.1) (Metric.closedBall (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ (WeightedL1.evalSeries x_star.2.1) (Metric.closedBall (0 : ℂ) 1)) := by
  let idE : CubicState (11 / 10) →L[ℝ] CubicState (11 / 10) :=
    ContinuousLinearMap.id ℝ (CubicState (11 / 10))
  have hr_nn : (0 : ℝ) ≤ 1 / 200 := by norm_num
  have hY0 : ‖idE (cubicDemoOp cubicDemoX0)‖ ≤ (1 / 1000 : ℝ) := by
    have heq : idE (cubicDemoOp cubicDemoX0) = cubicDemoCouplingK (schifferCubicMap cubicDemoX0) := by
      simp [idE, cubicDemoOp, coupledCubicOp]
    rw [heq]
    have hcub : ‖schifferCubicMap cubicDemoX0‖ ≤ (1 / 2 : ℝ) * (31 / 40) ^ 2 * (18 / 25) := by
      have h := norm_schifferCubicMap_le cubicDemoX0
      change ‖schifferCubicMap cubicDemoX0‖ ≤ |(1 / 2 : ℝ)| * ‖cubicDemoB0‖ ^ 2 * ‖cubicDemoU0‖ at h
      rw [norm_cubicDemoB0_eq, norm_cubicDemoU0_eq,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
      exact h
    calc
      ‖cubicDemoCouplingK (schifferCubicMap cubicDemoX0)‖
          ≤ ‖cubicDemoCouplingK‖ * ‖schifferCubicMap cubicDemoX0‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (7 / 8000 : ℝ) * ((1 / 2 : ℝ) * (31 / 40) ^ 2 * (18 / 25)) :=
            mul_le_mul opNorm_cubicDemoCouplingK_le hcub (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  have hZ1 :
      ‖idE - idE.comp (coupledCubicDF idE cubicDemoCouplingK cubicDemoX0)‖ ≤ (1 / 100 : ℝ) := by
    have hsub : idE - idE.comp (coupledCubicDF idE cubicDemoCouplingK cubicDemoX0) =
        -(cubicDemoCouplingK.comp (schifferCubicDF cubicDemoX0)) := by
      apply ContinuousLinearMap.ext
      intro h
      simp [idE, coupledCubicDF]
    rw [hsub, norm_neg]
    have hdf0 :
        ‖schifferCubicDF cubicDemoX0‖ ≤
          (31 / 40 : ℝ) ^ 2 * (18 / 25) + 2 * (1 / 2) * (31 / 40) * (18 / 25) +
            (1 / 2) * (31 / 40) ^ 2 := by
      have h := opNorm_schifferCubicDF_le cubicDemoX0
      change ‖schifferCubicDF cubicDemoX0‖ ≤
        ‖cubicDemoB0‖ ^ 2 * ‖cubicDemoU0‖ +
        2 * |(1 / 2 : ℝ)| * ‖cubicDemoB0‖ * ‖cubicDemoU0‖ +
        |(1 / 2 : ℝ)| * ‖cubicDemoB0‖ ^ 2 at h
      rw [norm_cubicDemoB0_eq, norm_cubicDemoU0_eq,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
      exact h
    calc
      ‖cubicDemoCouplingK.comp (schifferCubicDF cubicDemoX0)‖
          ≤ ‖cubicDemoCouplingK‖ * ‖schifferCubicDF cubicDemoX0‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (7 / 8000 : ℝ) *
            ((31 / 40 : ℝ) ^ 2 * (18 / 25) + 2 * (1 / 2) * (31 / 40) * (18 / 25) +
              (1 / 2) * (31 / 40) ^ 2) :=
            mul_le_mul opNorm_cubicDemoCouplingK_le hdf0 (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have hZ2 :
      ‖idE.comp cubicDemoCouplingK‖ *
          cubicZ2Bound cubicDemoX0.1 cubicDemoX0.2.1 cubicDemoX0.2.2 (1 / 200 : ℝ) ≤
        (1 / 100 : ℝ) := by
    have hidK : idE.comp cubicDemoCouplingK = cubicDemoCouplingK := by
      apply ContinuousLinearMap.ext
      intro w
      rfl
    have hz2_eq :
        cubicZ2Bound cubicDemoX0.1 cubicDemoX0.2.1 cubicDemoX0.2.2 (1 / 200 : ℝ) =
          ((2 * (31 / 40 : ℝ) + 1 / 200) * (18 / 25 + 1 / 200) + (31 / 40) ^ 2) +
          (2 * (31 / 40 + 1 / 200) * (18 / 25 + 1 / 200) + 2 * (1 / 2) * (31 / 40 + 18 / 25 + 1 / 200)) +
          ((31 / 40 + 1 / 200) ^ 2 + (1 / 2) * (2 * (31 / 40) + 1 / 200)) := by
      unfold cubicZ2Bound cubicDemoX0
      rw [norm_cubicDemoB0_eq, norm_cubicDemoU0_eq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [hidK, hz2_eq]
    calc
      ‖cubicDemoCouplingK‖ *
          (((2 * (31 / 40 : ℝ) + 1 / 200) * (18 / 25 + 1 / 200) + (31 / 40) ^ 2) +
          (2 * (31 / 40 + 1 / 200) * (18 / 25 + 1 / 200) + 2 * (1 / 2) * (31 / 40 + 18 / 25 + 1 / 200)) +
          ((31 / 40 + 1 / 200) ^ 2 + (1 / 2) * (2 * (31 / 40) + 1 / 200)))
          ≤ (7 / 8000 : ℝ) *
              (((2 * (31 / 40 : ℝ) + 1 / 200) * (18 / 25 + 1 / 200) + (31 / 40) ^ 2) +
              (2 * (31 / 40 + 1 / 200) * (18 / 25 + 1 / 200) + 2 * (1 / 2) * (31 / 40 + 18 / 25 + 1 / 200)) +
              ((31 / 40 + 1 / 200) ^ 2 + (1 / 2) * (2 * (31 / 40) + 1 / 200))) :=
            mul_le_mul_of_nonneg_right opNorm_cubicDemoCouplingK_le (by norm_num)
      _ ≤ 1 / 100 := by norm_num
  have huniq :
      ∃! x_star : CubicState (11 / 10),
        x_star ∈ Metric.closedBall cubicDemoX0 (1 / 200 : ℝ) ∧ cubicDemoOp x_star = 0 :=
    schifferCubic_banach_radii_polynomial_unique_zero idE cubicDemoCouplingK cubicDemoX0
      cubicDemoX0 idE (1 / 200) (1 / 1000) (1 / 100) (1 / 100)
      (fun _ _ h => h) hr_nn hY0 hZ1 hZ2 (by norm_num) (by norm_num)
  refine ⟨huniq, ?_⟩
  intro x_star hx_mem hx_zero
  have hdist : ‖x_star - cubicDemoX0‖ ≤ (1 / 200 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx_mem
  have hne_x0 : x_star ≠ cubicDemoX0 := by
    intro heq
    rw [heq] at hx_zero
    exact cubicDemoOp_x0_ne_zero hx_zero
  have hb_ne : x_star.1 ≠ 0 := by
    intro hb0
    have h1 : ‖x_star.1 - cubicDemoB0‖ ≤ 1 / 200 := le_trans (norm_cubic_b_le (x_star - cubicDemoX0)) hdist
    rw [hb0, zero_sub, norm_neg, norm_cubicDemoB0_eq] at h1
    norm_num at h1
  have hu_ne : x_star.2.1 ≠ 0 := by
    intro hu0
    have h1 : ‖x_star.2.1 - cubicDemoU0‖ ≤ 1 / 200 := le_trans (norm_cubic_u_le (x_star - cubicDemoX0)) hdist
    rw [hu0, zero_sub, norm_neg, norm_cubicDemoU0_eq] at h1
    norm_num at h1
  have hμ_pos : 0 < x_star.2.2 := by
    have h1 : |x_star.2.2 - (1 / 2 : ℝ)| ≤ 1 / 200 :=
      le_trans (norm_cubic_mu_le (x_star - cubicDemoX0)) hdist
    linarith [(abs_le.mp h1).1]
  have hν_gt : (1 : ℝ) < 11 / 10 := by norm_num
  exact ⟨hne_x0, hb_ne, hu_ne, hμ_pos,
    WeightedL1.evalSeries_analyticOnNhd_closedBall hν_gt x_star.1,
    WeightedL1.evalSeries_analyticOnNhd_closedBall hν_gt x_star.2.1⟩

end ConcreteVerifiedCubicContraction

end PompeiuMathlib
