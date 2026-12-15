import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S4ConformalGeometryAndGreen
import PompeiuMathlib.S4WeightedBanachAndDiskWitness
import PompeiuMathlib.S4DiskPolynomialInverseLaplacian
import PompeiuMathlib.S4Target123RadiiPolynomialPipeline
import PompeiuMathlib.ChallengeSpecs

/-!
# S4 Module: Bounded Complex Differentiation, Disk-Mode Shifted-Laplacian Operator,
# and Zero-`hdecode` Fully Decoded Reduction for Part I Targets 1, 2, 3

This module constructs the analytic operator layer on `WeightedL1 ν` and the real radial-angular
disk-mode series space that eliminates the abstract `hdecode` predicate from the Part I Targets 1–3
Radii-Polynomial reduction pipeline (`S4Target123RadiiPolynomialPipeline.lean`):

1. **Bounded Complex Differentiation Operator on `WeightedL1` (`derivWeightedSeq`, `derivWeightedCLM`)**:
   - Proves the sharp elementary binomial weight bound
     `((n + 1 : ℕ) : ℝ) * ν' ^ n ≤ (1 / (ν - ν')) * ν ^ (n + 1)` for all `0 < ν' < ν` and `n : ℕ`.
   - Constructs the bounded `ℂ`-linear differentiation operator
     `derivWeightedCLM (hν' : 0 < ν') (hlt : ν' < ν) : WeightedL1 ν →L[ℂ] WeightedL1 ν'`
     with exact coefficient formula `(derivWeightedCLM hν' hlt a).coeff n = (n + 1) * a.coeff (n + 1)`
     and operator norm bound `‖derivWeightedCLM hν' hlt‖ ≤ 1 / (ν - ν')`.
   - Proves `evalSeries_derivWeightedCLM`: for `‖z‖ ≤ ν'`,
     `WeightedL1.evalSeries (derivWeightedCLM hν' hlt a) z = deriv (WeightedL1.evalSeries a) z`.
   - Defines the conformal Jacobian weight
     `conformalJacobianSq a x = ‖deriv (WeightedL1.evalSeries a) (complexToEuc2.symm x)‖ ^ 2`,
     proves its exact identification with `derivWeightedCLM`, and proves `ContDiffOn ℝ 2` across
     `Metric.closedBall (0 : Euc 2) 1` for every `1 < ν`.

2. **Real Disk-Mode Series Space, Shifted `(1 - ‖x‖²)²` Ansatz, & Exact Termwise Laplacian
   (`radialSeries`, `diskModeSeriesRe`, `ansatzShift`, `diskModeFamilyEval`, `schifferAnsatzEval`,
    `diskAnsatzFn`)**:
   - For any real radial coefficient sequence `c : ℕ → ℝ` with geometric decay
     `Summable (fun k => |c k| * ν ^ (2 * k))` (`1 < ν`), proves that
     `diskModeSeriesRe m c x = ∑' k, c k * diskModeRe m k x` is `ContDiffAt ℝ ⊤` on
     `Metric.ball (0 : Euc 2) ν` (hence `ContDiffOn ℝ 2` on `Metric.closedBall 0 1`) and
     satisfies the exact termwise Laplacian identity
     `Δ(diskModeSeriesRe m c) x = ∑' k, 4 * (k + 1) * (k + 1 + m) * c (k + 1) * diskModeRe m k x`.
   - Defines the exact discrete `(1 - r²)²` convolution shift `ansatzShift c`
     (`0 ↦ c 0`, `1 ↦ c 1 - 2 c 0`, `k + 2 ↦ c (k + 2) - 2 c (k + 1) + c k`), proving that
     `diskAnsatzFn c x = 1 + (1 - ‖x‖²)² * ∑ m, ∑' k, c m k * diskModeRe m k x`
     automatically satisfies `ContDiffOn ℝ 2` on `closedBall 0 1`, Dirichlet trace `= 1`, and
     vanishing intrinsic closure gradient `HasFDerivWithinAt ... 0 (closedBall 0 1)` on `sphere 0 1`,
     while its Laplacian is given explicitly with NO gradient cross-terms by:
     `Δ(diskAnsatzFn c) x = ∑ m, ∑' k, 4 * (k + 1) * (k + 1 + m) * ansatzShift (c m) (k + 1) * diskModeRe m k x`.

3. **Zero-`hdecode` Fully Decoded Master Reduction Theorems for Part I Targets 1, 2, 3
   (`diskMode_ansatz_isDiskWeightedSchiffer`, `DiskCoupledState`,
    `targets_1_2_3_of_disk_ansatz_radii_polynomial`,
    `targets_1_2_3_of_disk_ansatz_antipodal_radii_polynomial`)**:
   - Proves unconditionally that vanishing of the explicit shifted-Laplacian PDE residual
     `diskAnsatzPDEResidual` on `Metric.ball (0 : Euc 2) 1` directly yields
     `IsDiskWeightedSchiffer (WeightedL1.evalSeries a) (diskAnsatzFn c) μ`.
   - Instantiates the concrete Banach product space
     `DiskCoupledState ν M := WeightedL1 ν × (Fin M → WeightedL1 (ν ^ 2)) × ℝ`
     and proves `targets_1_2_3_of_disk_ansatz_radii_polynomial` (and its antipodal 4-point
     specialization `targets_1_2_3_of_disk_ansatz_antipodal_radii_polynomial`) discharging
     `Target_StrictlyConvex2DCounterexample ∧ Target_MainSchifferOverdetermined2D ∧
      Target_MainPompeiuCounterexample2D` directly from a Radii-Polynomial fixed point `(a*, c*, μ*)`
     with NO abstract `hdecode` or existential `U*` hypothesis.

4. **Concrete Unconditional In-Kernel Verifications
   (`concretePolyAnsatz_laplacian`, `concretePolyAnsatz_boundary`,
    `unitDisk_j0Sq_mode_helmholtz_identity`, `unitDisk_j0Sq_diskModeSeriesRe_pde`)**:
   - Explicitly instantiates `ansatzShift` + `laplacian_diskAnsatzFn_explicit` on the concrete
     polynomial ansatz `U(x) = 1 + (1 - ‖x‖²)²`, verifying `ΔU(x) = 8 * (2 * ‖x‖² - 1)` and
     automatic overdetermined boundary conditions on `∂𝔻`.
   - Verifies the exact mode-by-mode radial `m = 0` Helmholtz identity for the entire unit-disk
     Bessel eigenfunction series `j0Sq (μ * ‖x‖²)`.

## Scope Note on Computational Certification

With this module in place, the analytic decoding from Banach sequence coefficients `(a*, c*, μ*)`
to a classical conformal Schiffer/Pompeiu counterexample `(Ω*, u*, μ*, Φ*, κ_min)` is completely
formalized in Lean 4. Only the massive finite-dimensional degree-301 numeric matrix inversion and
rational interval residual certification (`111,000+` generated Lean modules / ~63 GiB RAM build
footprint in `MColbrook/Pompeiu_Schiffer`) remains outside single-machine CI bounds.

## References

- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu and
  Schiffer conjectures*, `arXiv:2608.01579` (Aug 2026) / `MColbrook/Pompeiu_Schiffer`.
- C. F. Dunkl & Y. Xu, *Orthogonal Polynomials of Several Variables* (2nd ed., Cambridge Univ.
  Press, 2014), Ch. 2.
- J. Guo, *Convex counterexamples to the Schiffer and Pompeiu conjectures in dimensions two to
  eighteen*, `arXiv:2609.35419` (Sep 2026).

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric Topology
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Bounded Complex Differentiation Operator `derivWeightedCLM` & Conformal Jacobian -/

section DerivWeightedOperator

private lemma norm_natCast_complex_w7b (n : ℕ) : ‖(n : ℂ)‖ = (n : ℝ) := by
  rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n)]

private lemma norm_ofScalars_complex_le (c : ℕ → ℂ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ c n‖ ≤ ‖c n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun m => ?_
  change ‖c n • (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ m)‖ ≤ ‖c n‖ * ∏ i : Fin n, ‖m i‖
  rw [norm_smul, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have hprod : ‖∏ i : Fin n, m i‖ = ∏ i : Fin n, ‖m i‖ := norm_prod _ _
  rw [hprod]

/-- Complex analyticity of `WeightedL1.evalSeries a` on the full open disk `Metric.ball 0 ν`
    for any `0 < ν`. -/
theorem evalSeries_analyticOnNhd_ball {ν : ℝ} (hν : 0 < ν) (a : WeightedL1 ν) :
    AnalyticOnNhd ℂ (WeightedL1.evalSeries a) (Metric.ball (0 : ℂ) ν) := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a.coeff
  let r : NNReal := ⟨ν, hν.le⟩
  have hr_sum : Summable (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg n))
      (fun n => mul_le_mul_of_nonneg_right (norm_ofScalars_complex_le a.coeff n)
        (pow_nonneg r.coe_nonneg n))
      (WeightedL1.summable_weighted hν a)
  have hr_le : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable hr_sum
  have hr_pos : (0 : ENNReal) < (r : ENNReal) := ENNReal.coe_pos.mpr hν
  have hfps : HasFPowerSeriesOnBall (WeightedL1.evalSeries a) p 0 (r : ENNReal) :=
    { r_le := hr_le
      r_pos := hr_pos
      hasSum := fun {y} hy => by
        rw [EMetric.mem_ball, edist_zero_right] at hy
        have hy_lt : ‖y‖ < ν := by
          have h1 : ‖y‖₊ < r := ENNReal.coe_lt_coe.mp hy
          exact_mod_cast h1
        have hs : HasSum (fun n : ℕ => a.coeff n * y ^ n) (WeightedL1.evalSeries a y) :=
          (WeightedL1.evalSeries_summable hν a hy_lt.le).hasSum
        rw [zero_add]
        refine hs.congr_fun fun n => ?_
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  refine hfps.analyticOnNhd.mono fun z hz => ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [EMetric.mem_ball, edist_zero_right]
  have hlt : ‖z‖₊ < r := by
    change ‖z‖ < ν
    exact hz
  exact ENNReal.coe_lt_coe.mpr hlt

/--
**Sharp Elementary Geometric Differentiation Weight Bound (`succ_mul_pow_le_inv_sub_mul_pow`)**:
For every `0 < ν' < ν` and every `n : ℕ`,
`((n + 1 : ℕ) : ℝ) * ν' ^ n ≤ (1 / (ν - ν')) * ν ^ (n + 1)`.
-/
theorem succ_mul_pow_le_inv_sub_mul_pow {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * ν' ^ n ≤ (1 / (ν - ν')) * ν ^ (n + 1) := by
  have hdiff_pos : 0 < ν - ν' := sub_pos.mpr hlt
  set q : ℝ := ν / ν'
  have hq_gt : 1 < q := (one_lt_div hν').mpr hlt
  have hbin : ((n + 1 : ℕ) : ℝ) * (q - 1) ≤ q ^ (n + 1) :=
    mul_sub_one_le_pow hq_gt (n + 1)
  have hmul := mul_le_mul_of_nonneg_right hbin (pow_nonneg hν'.le (n + 1))
  have hlhs : ((n + 1 : ℕ) : ℝ) * (q - 1) * ν' ^ (n + 1) =
      ((n + 1 : ℕ) : ℝ) * ν' ^ n * (ν - ν') := by
    dsimp only [q]
    rw [pow_succ ν' n]
    field_simp [hν'.ne']
    ring
  have hrhs : q ^ (n + 1) * ν' ^ (n + 1) = ν ^ (n + 1) := by
    dsimp only [q]
    rw [← mul_pow, div_mul_cancel₀ _ hν'.ne']
  rw [hlhs, hrhs] at hmul
  have hdiv : ((n + 1 : ℕ) : ℝ) * ν' ^ n ≤ ν ^ (n + 1) / (ν - ν') :=
    (le_div_iff₀ hdiff_pos).mpr hmul
  simpa [one_div, div_eq_inv_mul, mul_comm] using hdiv

private lemma summable_derivWeighted_coeff {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) :
    Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * a.coeff (n + 1)‖ * ν' ^ n) := by
  have hν : 0 < ν := lt_trans hν' hlt
  have hmaj : Summable (fun n : ℕ => (1 / (ν - ν')) * (‖a.coeff (n + 1)‖ * ν ^ (n + 1))) :=
    ((summable_nat_add_iff 1).mpr (WeightedL1.summable_weighted hν a)).mul_left (1 / (ν - ν'))
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hν'.le n)) (fun n => ?_) hmaj
  rw [norm_mul, norm_natCast_complex_w7b (n + 1)]
  calc
    ((n + 1 : ℕ) : ℝ) * ‖a.coeff (n + 1)‖ * ν' ^ n
        = ‖a.coeff (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * ν' ^ n) := by ring
    _ ≤ ‖a.coeff (n + 1)‖ * ((1 / (ν - ν')) * ν ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (succ_mul_pow_le_inv_sub_mul_pow hν' hlt n) (norm_nonneg _)
    _ = (1 / (ν - ν')) * (‖a.coeff (n + 1)‖ * ν ^ (n + 1)) := by ring

/--
Sequence-space complex differentiation operator `derivWeightedSeq` mapping `WeightedL1 ν` into
`WeightedL1 ν'` (`0 < ν' < ν`) with `(derivWeightedSeq hν' hlt a).coeff n = (n + 1) * a.coeff (n + 1)`.
-/
noncomputable def derivWeightedSeq {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) : WeightedL1 ν' :=
  WeightedL1.ofCoeff hν' (fun n => ((n + 1 : ℕ) : ℂ) * a.coeff (n + 1))
    (summable_derivWeighted_coeff hν' hlt a)

@[simp]
theorem coeff_derivWeightedSeq {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) (n : ℕ) :
    (derivWeightedSeq hν' hlt a).coeff n = ((n + 1 : ℕ) : ℂ) * a.coeff (n + 1) := by
  simp [derivWeightedSeq]

/-- Exact Banach-space norm bound `‖derivWeightedSeq hν' hlt a‖ ≤ (1 / (ν - ν')) * ‖a‖`. -/
theorem norm_derivWeightedSeq_le {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) :
    ‖derivWeightedSeq hν' hlt a‖ ≤ (1 / (ν - ν')) * ‖a‖ := by
  have hν : 0 < ν := lt_trans hν' hlt
  have hdiff_pos : 0 < ν - ν' := sub_pos.mpr hlt
  rw [WeightedL1.norm_eq_tsum_weighted hν' (derivWeightedSeq hν' hlt a),
    WeightedL1.norm_eq_tsum_weighted hν a]
  have hsum_lhs := WeightedL1.summable_weighted hν' (derivWeightedSeq hν' hlt a)
  have hsum_tail : Summable (fun n : ℕ => ‖a.coeff (n + 1)‖ * ν ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (WeightedL1.summable_weighted hν a)
  have hmaj : Summable (fun n : ℕ => (1 / (ν - ν')) * (‖a.coeff (n + 1)‖ * ν ^ (n + 1))) :=
    hsum_tail.mul_left (1 / (ν - ν'))
  have htail_le :
      (∑' n : ℕ, ‖a.coeff (n + 1)‖ * ν ^ (n + 1)) ≤ ∑' k : ℕ, ‖a.coeff k‖ * ν ^ k := by
    rw [tsum_eq_zero_add (WeightedL1.summable_weighted hν a)]
    have h0 : 0 ≤ ‖a.coeff 0‖ * ν ^ 0 := mul_nonneg (norm_nonneg _) (pow_nonneg hν.le 0)
    linarith
  calc
    (∑' n : ℕ, ‖(derivWeightedSeq hν' hlt a).coeff n‖ * ν' ^ n)
        ≤ ∑' n : ℕ, (1 / (ν - ν')) * (‖a.coeff (n + 1)‖ * ν ^ (n + 1)) := by
          refine tsum_le_tsum (fun n => ?_) hsum_lhs hmaj
          rw [coeff_derivWeightedSeq, norm_mul, norm_natCast_complex_w7b (n + 1)]
          calc
            ((n + 1 : ℕ) : ℝ) * ‖a.coeff (n + 1)‖ * ν' ^ n
                = ‖a.coeff (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * ν' ^ n) := by ring
            _ ≤ ‖a.coeff (n + 1)‖ * ((1 / (ν - ν')) * ν ^ (n + 1)) :=
                mul_le_mul_of_nonneg_left (succ_mul_pow_le_inv_sub_mul_pow hν' hlt n)
                  (norm_nonneg _)
            _ = (1 / (ν - ν')) * (‖a.coeff (n + 1)‖ * ν ^ (n + 1)) := by ring
    _ = (1 / (ν - ν')) * ∑' n : ℕ, ‖a.coeff (n + 1)‖ * ν ^ (n + 1) := tsum_mul_left
    _ ≤ (1 / (ν - ν')) * ∑' k : ℕ, ‖a.coeff k‖ * ν ^ k :=
        mul_le_mul_of_nonneg_left htail_le (one_div_nonneg.mpr hdiff_pos.le)

/--
Bounded `ℂ`-linear complex differentiation operator
`derivWeightedCLM hν' hlt : WeightedL1 ν →L[ℂ] WeightedL1 ν'` (`0 < ν' < ν`)
with operator norm `‖derivWeightedCLM hν' hlt‖ ≤ 1 / (ν - ν')`.
-/
noncomputable def derivWeightedCLM {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν) :
    WeightedL1 ν →L[ℂ] WeightedL1 ν' :=
  LinearMap.mkContinuous
    { toFun := derivWeightedSeq hν' hlt
      map_add' := fun a b => by
        refine WeightedL1.ext_coeff hν' fun n => ?_
        simp only [coeff_derivWeightedSeq, WeightedL1.coeff_add]
        ring
      map_smul' := fun c a => by
        refine WeightedL1.ext_coeff hν' fun n => ?_
        simp only [coeff_derivWeightedSeq, WeightedL1.coeff_smul, RingHom.id_apply]
        ring }
    (1 / (ν - ν'))
    (fun a => norm_derivWeightedSeq_le hν' hlt a)

@[simp]
theorem coeff_derivWeightedCLM {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) (n : ℕ) :
    (derivWeightedCLM hν' hlt a).coeff n = ((n + 1 : ℕ) : ℂ) * a.coeff (n + 1) :=
  coeff_derivWeightedSeq hν' hlt a n

/-- Exact operator norm bound `‖derivWeightedCLM hν' hlt‖ ≤ 1 / (ν - ν')`. -/
theorem opNorm_derivWeightedCLM_le {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν) :
    ‖derivWeightedCLM hν' hlt‖ ≤ 1 / (ν - ν') :=
  LinearMap.mkContinuous_norm_le _ (one_div_nonneg.mpr (sub_pos.mpr hlt).le) _

/--
**Exact Evaluation Agreement (`evalSeries_derivWeightedCLM`)**:
For every `0 < ν' < ν`, every `a : WeightedL1 ν`, and every `z : ℂ` with `‖z‖ ≤ ν'`:
`WeightedL1.evalSeries (derivWeightedCLM hν' hlt a) z = deriv (WeightedL1.evalSeries a) z`.
-/
theorem evalSeries_derivWeightedCLM {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν)
    (a : WeightedL1 ν) {z : ℂ} (hz : ‖z‖ ≤ ν') :
    WeightedL1.evalSeries (derivWeightedCLM hν' hlt a) z =
      deriv (WeightedL1.evalSeries a) z := by
  have hν : 0 < ν := lt_trans hν' hlt
  have hz_lt : ‖z‖ < ν := lt_of_le_of_lt hz hlt
  rw [deriv_evalSeries_eq hν a hz_lt]
  unfold WeightedL1.evalSeries
  refine tsum_congr fun k => ?_
  rw [coeff_derivWeightedCLM]

/-- Conformal Jacobian weight `‖Φ'(z)‖²` on `Euc 2` induced by `a : WeightedL1 ν`. -/
noncomputable def conformalJacobianSq {ν : ℝ} (a : WeightedL1 ν) (x : Euc 2) : ℝ :=
  ‖deriv (WeightedL1.evalSeries a) (complexToEuc2.symm x)‖ ^ 2

/-- Pointwise identification of `conformalJacobianSq a x` with `derivWeightedCLM` for `‖x‖ ≤ ν'`. -/
theorem conformalJacobianSq_eq_evalSeries_derivWeightedCLM {ν ν' : ℝ} (hν' : 0 < ν')
    (hlt : ν' < ν) (a : WeightedL1 ν) {x : Euc 2} (hx : ‖x‖ ≤ ν') :
    conformalJacobianSq a x =
      ‖WeightedL1.evalSeries (derivWeightedCLM hν' hlt a) (complexToEuc2.symm x)‖ ^ 2 := by
  have hzx : ‖complexToEuc2.symm x‖ ≤ ν' := by
    simpa [LinearIsometryEquiv.norm_map] using hx
  unfold conformalJacobianSq
  rw [evalSeries_derivWeightedCLM hν' hlt a hzx]

/--
**Smoothness of the Conformal Jacobian Weight (`contDiffOn_conformalJacobianSq`)**:
For every `1 < ν` and `a : WeightedL1 ν`, `conformalJacobianSq a` is `ContDiffOn ℝ 2` across
`Metric.closedBall (0 : Euc 2) 1`.
-/
theorem contDiffOn_conformalJacobianSq {ν : ℝ} (hν : 1 < ν) (a : WeightedL1 ν) :
    ContDiffOn ℝ 2 (conformalJacobianSq a) (Metric.closedBall (0 : Euc 2) 1) := by
  set ν' : ℝ := (1 + ν) / 2
  have hν'_gt : 1 < ν' := by dsimp only [ν']; linarith
  have hν'_pos : 0 < ν' := lt_trans zero_lt_one hν'_gt
  have hlt : ν' < ν := by dsimp only [ν']; linarith
  let b : WeightedL1 ν' := derivWeightedCLM hν'_pos hlt a
  have hb_an : AnalyticOnNhd ℂ (WeightedL1.evalSeries b) (Metric.closedBall (0 : ℂ) 1) :=
    WeightedL1.evalSeries_analyticOnNhd_closedBall hν'_gt b
  intro x hx
  have hx_le : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hzx_cl : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx_le
  have hfun_c2 : ContDiffAt ℝ 2
      (fun y : Euc 2 => ‖WeightedL1.evalSeries b (complexToEuc2.symm y)‖ ^ 2) x := by
    have hcomp_c2 : ContDiffAt ℝ 2
        (fun y : Euc 2 => WeightedL1.evalSeries b (complexToEuc2.symm y)) x :=
      ((hb_an _ hzx_cl).contDiffAt (n := 2)).restrict_scalars ℝ |>.comp x
        complexToEuc2.symm.toContinuousLinearMap.contDiff.contDiffAt
    have hre : ContDiffAt ℝ 2
        (fun y : Euc 2 => (WeightedL1.evalSeries b (complexToEuc2.symm y)).re) x :=
      Complex.reCLM.contDiff.contDiffAt.comp x hcomp_c2
    have him : ContDiffAt ℝ 2
        (fun y : Euc 2 => (WeightedL1.evalSeries b (complexToEuc2.symm y)).im) x :=
      Complex.imCLM.contDiff.contDiffAt.comp x hcomp_c2
    have hnorm_sq :
        (fun y : Euc 2 => ‖WeightedL1.evalSeries b (complexToEuc2.symm y)‖ ^ 2) =
        fun y : Euc 2 =>
          (WeightedL1.evalSeries b (complexToEuc2.symm y)).re ^ 2 +
          (WeightedL1.evalSeries b (complexToEuc2.symm y)).im ^ 2 := by
      ext y
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
      ring
    rw [hnorm_sq]
    exact (hre.pow 2).add (him.pow 2)
  have hev : conformalJacobianSq a =ᶠ[𝓝 x]
      (fun y : Euc 2 => ‖WeightedL1.evalSeries b (complexToEuc2.symm y)‖ ^ 2) := by
    have hmem : Metric.ball (0 : Euc 2) ν' ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hx_le hν'_gt)
    filter_upwards [hmem] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact conformalJacobianSq_eq_evalSeries_derivWeightedCLM hν'_pos hlt a hy.le
  exact (hfun_c2.congr_of_eventuallyEq hev).contDiffWithinAt

end DerivWeightedOperator

/-! ## 2. Real Disk-Mode Series, Shifted `(1 - ‖x‖²)²` Ansatz, & Exact Termwise Laplacian -/

section DiskAnsatzSeries

/-- Real radial power series `t ↦ ∑' k, c k * t ^ k` associated to a real coefficient sequence `c`. -/
noncomputable def radialSeries (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, c k * t ^ k

/-- Single angular cosine-mode disk series `x ↦ ∑' k, c k * diskModeRe m k x`. -/
noncomputable def diskModeSeriesRe (m : ℕ) (c : ℕ → ℝ) (x : Euc 2) : ℝ :=
  ∑' k : ℕ, c k * diskModeRe m k x

/-- Finite-angular-sector real disk-mode expansion `∑ m : Fin M, diskModeSeriesRe m.1 (c m) x`. -/
noncomputable def diskModeFamilyEval {M : ℕ} (c : Fin M → ℕ → ℝ) (x : Euc 2) : ℝ :=
  ∑ m : Fin M, diskModeSeriesRe m.1 (c m) x

/-- Explicit `(1 - ‖x‖²)²` Schiffer boundary-enforcing ansatz `1 + (1 - ‖x‖²)² * g x`. -/
noncomputable def schifferAnsatzEval (g : Euc 2 → ℝ) (x : Euc 2) : ℝ :=
  1 + (1 - ‖x‖ ^ 2) ^ 2 * g x

/-- Full Schiffer candidate function constructed directly from finite-sector radial coefficients `c`. -/
noncomputable def diskAnsatzFn {M : ℕ} (c : Fin M → ℕ → ℝ) (x : Euc 2) : ℝ :=
  schifferAnsatzEval (diskModeFamilyEval c) x

/--
Exact discrete convolution shift implementing multiplication by `(1 - ‖x‖²)² = 1 - 2 r² + r⁴`
on radial mode coefficients:
- `ansatzShift c 0 = c 0`
- `ansatzShift c 1 = c 1 - 2 * c 0`
- `ansatzShift c (k + 2) = c (k + 2) - 2 * c (k + 1) + c k`.
-/
def ansatzShift (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 0
  | 1 => c 1 - 2 * c 0
  | k + 2 => c (k + 2) - 2 * c (k + 1) + c k

/-- Embedding of a real radial sequence with `ν ^ 2`-geometric decay into `WeightedL1 (ν ^ 2)`. -/
private noncomputable def realCoeffToWeightedL1Sq {ν : ℝ} (hν : 0 < ν) (c : ℕ → ℝ)
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) : WeightedL1 (ν ^ 2) :=
  WeightedL1.ofCoeff (sq_pos_of_pos hν) (fun k => (c k : ℂ)) <| by
    refine hc.congr fun k => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, pow_mul]

private lemma radialSeries_summable_of_sq {ν : ℝ} {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t : ℝ} (ht : |t| ≤ ν ^ 2) :
    Summable (fun k : ℕ => c k * t ^ k) := by
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hc
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht k) (abs_nonneg _)

private lemma evalSeries_realCoeffToWeightedL1Sq_ofReal {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t : ℝ} (ht : |t| ≤ ν ^ 2) :
    WeightedL1.evalSeries (realCoeffToWeightedL1Sq hν c hc) (t : ℂ) =
      ((radialSeries c t : ℝ) : ℂ) := by
  unfold WeightedL1.evalSeries radialSeries
  have hsum : Summable (fun k : ℕ => c k * t ^ k) := radialSeries_summable_of_sq hc ht
  change _ = Complex.ofRealCLM (∑' k : ℕ, c k * t ^ k)
  rw [Complex.ofRealCLM.map_tsum hsum]
  refine tsum_congr fun k => ?_
  simp [realCoeffToWeightedL1Sq]

private lemma radialSeries_eq_re_evalSeries {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t : ℝ} (ht : |t| ≤ ν ^ 2) :
    radialSeries c t =
      Complex.reCLM (WeightedL1.evalSeries (realCoeffToWeightedL1Sq hν c hc) (t : ℂ)) := by
  rw [evalSeries_realCoeffToWeightedL1Sq_ofReal hν hc ht]
  simp

/-- Factorization `diskModeSeriesRe m c x = radialSeries c (‖x‖ ^ 2) * diskHarmonicRe m x`. -/
theorem diskModeSeriesRe_eq_radialSeries_mul (m : ℕ) (c : ℕ → ℝ) (x : Euc 2) :
    diskModeSeriesRe m c x = radialSeries c (‖x‖ ^ 2) * diskHarmonicRe m x := by
  unfold diskModeSeriesRe radialSeries diskModeRe
  rw [← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [pow_mul]
  ring

private lemma contDiffAt_radialSeries {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t₀ : ℝ} (ht₀ : |t₀| < ν ^ 2) :
    ContDiffAt ℝ ⊤ (radialSeries c) t₀ := by
  let b : WeightedL1 (ν ^ 2) := realCoeffToWeightedL1Sq hν c hc
  have hb_an : AnalyticOnNhd ℂ (WeightedL1.evalSeries b) (Metric.ball (0 : ℂ) (ν ^ 2)) :=
    evalSeries_analyticOnNhd_ball (sq_pos_of_pos hν) b
  have ht₀_mem : (t₀ : ℂ) ∈ Metric.ball (0 : ℂ) (ν ^ 2) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact ht₀
  have hcomp_c : ContDiffAt ℝ ⊤
      (fun t : ℝ => Complex.reCLM (WeightedL1.evalSeries b (Complex.ofRealCLM t))) t₀ := by
    have h1 : ContDiffAt ℝ ⊤ (WeightedL1.evalSeries b) (t₀ : ℂ) :=
      ((hb_an _ ht₀_mem).contDiffAt (n := ⊤)).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.contDiffAt.comp t₀
      (h1.comp t₀ Complex.ofRealCLM.contDiff.contDiffAt)
  have hev : radialSeries c =ᶠ[𝓝 t₀]
      fun t : ℝ => Complex.reCLM (WeightedL1.evalSeries b (Complex.ofRealCLM t)) := by
    have hmem : Metric.ball (0 : ℝ) (ν ^ 2) ∈ 𝓝 t₀ :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht₀)
    filter_upwards [hmem] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact radialSeries_eq_re_evalSeries hν hc ht.le
  exact hcomp_c.congr_of_eventuallyEq hev

private lemma hasDerivAt_radialSeries {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t₀ : ℝ} (ht₀ : |t₀| < ν ^ 2) :
    HasDerivAt (radialSeries c)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * c (k + 1) * t₀ ^ k) t₀ := by
  let b : WeightedL1 (ν ^ 2) := realCoeffToWeightedL1Sq hν c hc
  have ht₀_norm : ‖(t₀ : ℂ)‖ < ν ^ 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using ht₀
  have hcd := hasDerivAt_evalSeries (sq_pos_of_pos hν) b ht₀_norm
  have hreal_c : HasDerivAt (fun t : ℝ => WeightedL1.evalSeries b (t : ℂ))
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * (t₀ : ℂ) ^ k) t₀ := by
    have h1 := hcd.hasFDerivAt.restrictScalars ℝ
    have h2 := h1.comp_hasDerivAt t₀ (Complex.ofRealCLM.hasDerivAt (x := t₀))
    simpa using h2
  have hre := (Complex.reCLM.hasFDerivAt (x := WeightedL1.evalSeries b (t₀ : ℂ))).comp_hasDerivAt
    t₀ hreal_c
  have hev : radialSeries c =ᶠ[𝓝 t₀]
      fun t : ℝ => Complex.reCLM (WeightedL1.evalSeries b (t : ℂ)) := by
    have hmem : Metric.ball (0 : ℝ) (ν ^ 2) ∈ 𝓝 t₀ :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht₀)
    filter_upwards [hmem] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    exact radialSeries_eq_re_evalSeries hν hc ht.le
  have hfinal := hre.congr_of_eventuallyEq hev
  convert hfinal using 1
  set R : ℝ := (|t₀| + ν ^ 2) / 2
  have hR_gt : |t₀| < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg t₀) hR_gt
  have hR_lt : R < ν ^ 2 := by dsimp only [R]; linarith
  have hsum_c : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * (t₀ : ℂ) ^ k) := by
    refine Summable.of_norm ?_
    have hdw := summable_derivWeighted_coeff hR_pos hR_lt b
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdw
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t₀) hR_gt.le k) (norm_nonneg _)
  rw [Complex.reCLM.map_tsum hsum_c]
  refine tsum_congr fun k => ?_
  simp only [b, realCoeffToWeightedL1Sq, WeightedL1.coeff_ofCoeff, Complex.reCLM_apply,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma deriv_radialSeries_eq {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t₀ : ℝ} (ht₀ : |t₀| < ν ^ 2) :
    deriv (radialSeries c) t₀ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * c (k + 1) * t₀ ^ k :=
  (hasDerivAt_radialSeries hν hc ht₀).deriv

private lemma hasDerivAt_deriv_radialSeries {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t₀ : ℝ} (ht₀ : |t₀| < ν ^ 2) :
    HasDerivAt (deriv (radialSeries c))
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * t₀ ^ k) t₀ := by
  let b : WeightedL1 (ν ^ 2) := realCoeffToWeightedL1Sq hν c hc
  have ht₀_norm : ‖(t₀ : ℂ)‖ < ν ^ 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using ht₀
  have hcd2 := hasDerivAt_deriv_evalSeries (sq_pos_of_pos hν) b ht₀_norm
  have hreal_c : HasDerivAt (fun t : ℝ => deriv (WeightedL1.evalSeries b) (t : ℂ))
      (∑' k : ℕ, ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * (t₀ : ℂ) ^ k) t₀ := by
    have h1 := hcd2.hasFDerivAt.restrictScalars ℝ
    have h2 := h1.comp_hasDerivAt t₀ (Complex.ofRealCLM.hasDerivAt (x := t₀))
    simpa using h2
  have hre :=
    (Complex.reCLM.hasFDerivAt (x := deriv (WeightedL1.evalSeries b) (t₀ : ℂ))).comp_hasDerivAt
      t₀ hreal_c
  set R : ℝ := (|t₀| + ν ^ 2) / 2
  have hR_gt : |t₀| < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg t₀) hR_gt
  have hR_lt : R < ν ^ 2 := by dsimp only [R]; linarith
  have hev : deriv (radialSeries c) =ᶠ[𝓝 t₀]
      fun t : ℝ => Complex.reCLM (deriv (WeightedL1.evalSeries b) (t : ℂ)) := by
    have hmem : Metric.ball (0 : ℝ) R ∈ 𝓝 t₀ :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hR_gt)
    filter_upwards [hmem] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht_lt : |t| < ν ^ 2 := lt_trans ht hR_lt
    have ht_norm : ‖(t : ℂ)‖ < ν ^ 2 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using ht_lt
    rw [deriv_radialSeries_eq hν hc ht_lt, deriv_evalSeries_eq (sq_pos_of_pos hν) b ht_norm]
    have hsum_t : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) * (t : ℂ) ^ k) := by
      refine Summable.of_norm ?_
      have hdw := summable_derivWeighted_coeff hR_pos hR_lt b
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdw
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht.le k) (norm_nonneg _)
    rw [Complex.reCLM.map_tsum hsum_t]
    refine tsum_congr fun k => ?_
    simp only [b, realCoeffToWeightedL1Sq, WeightedL1.coeff_ofCoeff, Complex.reCLM_apply,
      ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hfinal := hre.congr_of_eventuallyEq hev
  convert hfinal using 1
  set R₁ : ℝ := (|t₀| + R) / 2
  have hR₁_gt : |t₀| < R₁ := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt (abs_nonneg t₀) hR₁_gt
  have hR₁_lt : R₁ < R := by dsimp only [R₁]; linarith
  let b' : WeightedL1 R := derivWeightedCLM hR_pos hR_lt b
  have hsum_c2 :
      Summable (fun k : ℕ => ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) * (t₀ : ℂ) ^ k) := by
    refine Summable.of_norm ?_
    have hdw2 := summable_derivWeighted_coeff hR₁_pos hR₁_lt b'
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdw2
    have hcoeff : ((k + 1 : ℕ) : ℂ) * b'.coeff (k + 1) =
        ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * b.coeff (k + 2) := by
      dsimp only [b']
      rw [coeff_derivWeightedCLM]
      ring
    rw [← hcoeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t₀) hR₁_gt.le k) (norm_nonneg _)
  rw [Complex.reCLM.map_tsum hsum_c2]
  refine tsum_congr fun k => ?_
  simp only [b, realCoeffToWeightedL1Sq, WeightedL1.coeff_ofCoeff, Complex.reCLM_apply,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma deriv2_radialSeries_eq {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t₀ : ℝ} (ht₀ : |t₀| < ν ^ 2) :
    deriv (deriv (radialSeries c)) t₀ =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * t₀ ^ k :=
  (hasDerivAt_deriv_radialSeries hν hc ht₀).deriv

private lemma norm_sq_euc2_w7b (x : Euc 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma contDiff_norm_sq_euc2_w7b : ContDiff ℝ ⊤ (fun x : Euc 2 => ‖x‖ ^ 2) := by
  have heq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => (x 0) ^ 2 + (x 1) ^ 2 := by
    ext x
    exact norm_sq_euc2_w7b x
  rw [heq]
  exact ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2)

private lemma inner_single_euc2_w7b (x : Euc 2) (i : Fin 2) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j _ hji
    simp [EuclideanSpace.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma hasFDerivAt_norm_sq_euc2_w7b (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have hfun : (fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => (y 0) ^ 2 + (y 1) ^ 2 := by
    ext y
    exact norm_sq_euc2_w7b y
  rw [hfun]
  have h0 : HasFDerivAt (fun y : Euc 2 => (y 0) ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
    have hp := (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt (x := x)
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    exact hsq.comp_hasFDerivAt x hp
  have h1 : HasFDerivAt (fun y : Euc 2 => (y 1) ^ 2)
      ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
    have hp := (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt (x := x)
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact hsq.comp_hasFDerivAt x hp
  have hL :
      (2 : ℝ) • innerSL ℝ x =
        (2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      innerSL_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    have hp0 : (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) v = v 0 := rfl
    have hp1 : (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) v = v 1 := rfl
    rw [hp0, hp1]
    ring
  rw [hL]
  exact h0.add h1

private lemma hasFDerivAt_radial_sq_at {f : ℝ → ℝ} {x : Euc 2}
    (hf : DifferentiableAt ℝ f (‖x‖ ^ 2)) :
    HasFDerivAt (fun y : Euc 2 => f (‖y‖ ^ 2)) ((2 * deriv f (‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have hcomp := hf.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_sq_euc2_w7b x)
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma laplacian_radial_sq_at {f : ℝ → ℝ} {x : Euc 2}
    (hf : ContDiffAt ℝ 2 f (‖x‖ ^ 2)) :
    laplacian (fun y : Euc 2 => f (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv f) (‖x‖ ^ 2) + 4 * deriv f (‖x‖ ^ 2) := by
  have hf_ev : ∀ᶠ t in 𝓝 (‖x‖ ^ 2), DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun _ ht => ht.differentiableAt (by norm_num)
  have hcont_normsq : ContinuousAt (fun y : Euc 2 => ‖y‖ ^ 2) x :=
    contDiff_norm_sq_euc2_w7b.continuous.continuousAt
  have hfy_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (‖y‖ ^ 2) :=
    hcont_normsq.eventually hf_ev
  have hf'_c1 : ContDiffAt ℝ 1 (deriv f) (‖x‖ ^ 2) := by
    have hfd1 : ContDiffAt ℝ 1 (fun t : ℝ => fderiv ℝ f t 1) (‖x‖ ^ 2) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    have heq : (fun t : ℝ => fderiv ℝ f t 1) = deriv f := by
      ext t
      exact fderiv_deriv
    rwa [heq] at hfd1
  have hf'_diff : DifferentiableAt ℝ (deriv f) (‖x‖ ^ 2) :=
    hf'_c1.differentiableAt (by norm_num)
  have hsecond : ∀ i : Fin 2,
      fderiv ℝ (fun y : Euc 2 =>
          fderiv ℝ (fun z : Euc 2 => f (‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      4 * (x i) ^ 2 * deriv (deriv f) (‖x‖ ^ 2) + 2 * deriv f (‖x‖ ^ 2) := by
    intro i
    have hfirst_ev :
        (fun y : Euc 2 =>
          fderiv ℝ (fun z : Euc 2 => f (‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
        fun y : Euc 2 => 2 * (deriv f (‖y‖ ^ 2) * y i) := by
      filter_upwards [hfy_ev] with y hy
      rw [(hasFDerivAt_radial_sq_at hy).fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, inner_single_euc2_w7b]
      ring
    rw [hfirst_ev.fderiv_eq]
    have hdg : HasFDerivAt (fun y : Euc 2 => deriv f (‖y‖ ^ 2))
        ((2 * deriv (deriv f) (‖x‖ ^ 2)) • innerSL ℝ x) x :=
      hasFDerivAt_radial_sq_at hf'_diff
    have hproj : HasFDerivAt (fun y : Euc 2 => y i)
        (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt
    have hmul := (hdg.mul hproj).const_mul (2 : ℝ)
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      innerSL_apply, inner_single_euc2_w7b]
    have hpi : (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)) i = 1
      simp [EuclideanSpace.single_apply]
    rw [hpi]
    ring
  unfold laplacian
  rw [Fin.sum_univ_two, hsecond 0, hsecond 1]
  have hsq : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := (norm_sq_euc2_w7b x).symm
  rw [← hsq]
  ring

private lemma laplacian_radial_mul_harmonic_at {f : ℝ → ℝ} {g : Euc 2 → ℝ} {m : ℕ} {x : Euc 2}
    (hf : ContDiffAt ℝ 2 f (‖x‖ ^ 2))
    (hg_c2 : ContDiff ℝ ⊤ g)
    (hg_harm : laplacian g x = 0)
    (hg_hom : ∀ (t : ℝ) (y : Euc 2), g (t • y) = t ^ m * g y) :
    laplacian (fun y : Euc 2 => f (‖y‖ ^ 2) * g y) x =
      (4 * ‖x‖ ^ 2 * deriv (deriv f) (‖x‖ ^ 2) +
        4 * ((m + 1 : ℕ) : ℝ) * deriv f (‖x‖ ^ 2)) * g x := by
  have hfr_c2 : ContDiffAt ℝ 2 (fun y : Euc 2 => f (‖y‖ ^ 2)) x :=
    hf.comp x (contDiff_norm_sq_euc2_w7b.of_le le_top).contDiffAt
  have hg_c2_at : ContDiffAt ℝ 2 g x := (hg_c2.of_le le_top).contDiffAt
  rw [laplacian_mul hfr_c2 hg_c2_at, laplacian_radial_sq_at hf, hg_harm, mul_zero, add_zero]
  have hf_diff : DifferentiableAt ℝ f (‖x‖ ^ 2) := hf.differentiableAt (by norm_num)
  have hcross :
      (∑ i : Fin 2,
          fderiv ℝ (fun y : Euc 2 => f (‖y‖ ^ 2)) x (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) =
      2 * deriv f (‖x‖ ^ 2) * ((m : ℝ) * g x) := by
    have hterm : ∀ i : Fin 2,
        fderiv ℝ (fun y : Euc 2 => f (‖y‖ ^ 2)) x (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) =
        (2 * deriv f (‖x‖ ^ 2)) * (x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) := by
      intro i
      rw [(hasFDerivAt_radial_sq_at hf_diff).fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, inner_single_euc2_w7b]
      ring
    calc
      (∑ i : Fin 2,
          fderiv ℝ (fun y : Euc 2 => f (‖y‖ ^ 2)) x (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)))
          = ∑ i : Fin 2,
              (2 * deriv f (‖x‖ ^ 2)) * (x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (2 * deriv f (‖x‖ ^ 2)) *
            ∑ i : Fin 2, x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = (2 * deriv f (‖x‖ ^ 2)) * fderiv ℝ g x x := by
            rw [sum_coord_mul_clm_single (fderiv ℝ g x) x]
      _ = 2 * deriv f (‖x‖ ^ 2) * ((m : ℝ) * g x) := by
            rw [euler_homogeneous_fderiv hg_hom (hg_c2.differentiable le_top x)]
  rw [hcross]
  push_cast
  ring

private lemma diskHarmonicRe_smul_w7b (m : ℕ) (t : ℝ) (x : Euc 2) :
    diskHarmonicRe m (t • x) = t ^ m * diskHarmonicRe m x := by
  unfold diskHarmonicRe
  rw [map_smul, Complex.real_smul, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `diskModeSeriesRe m c` at every point `x ∈ Metric.ball 0 ν`. -/
theorem contDiffAt_diskModeSeriesRe {ν : ℝ} (hν : 0 < ν) (m : ℕ) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {x : Euc 2}
    (hx : x ∈ Metric.ball (0 : Euc 2) ν) :
    ContDiffAt ℝ ⊤ (diskModeSeriesRe m c) x := by
  have hx_lt : ‖x‖ < ν := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have ht_lt : |‖x‖ ^ 2| < ν ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg ‖x‖)]
    nlinarith [norm_nonneg x]
  have hfun : diskModeSeriesRe m c = fun y : Euc 2 => radialSeries c (‖y‖ ^ 2) * diskHarmonicRe m y := by
    ext y
    exact diskModeSeriesRe_eq_radialSeries_mul m c y
  rw [hfun]
  exact ((contDiffAt_radialSeries hν hc ht_lt).comp x contDiff_norm_sq_euc2_w7b.contDiffAt).mul
    (contDiff_diskHarmonicRe m).contDiffAt

/-- `ContDiffOn ℝ 2` smoothness of `diskModeSeriesRe m c` on `Metric.closedBall (0 : Euc 2) 1`
    whenever `1 < ν`. -/
theorem contDiffOn_diskModeSeriesRe {ν : ℝ} (hν : 1 < ν) (m : ℕ) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) :
    ContDiffOn ℝ 2 (diskModeSeriesRe m c) (Metric.closedBall (0 : Euc 2) 1) := by
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  intro x hx
  have hx_lt : x ∈ Metric.ball (0 : Euc 2) ν := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hx hν
  exact ((contDiffAt_diskModeSeriesRe hν_pos m hc hx_lt).of_le le_top).contDiffWithinAt

/--
**Exact Termwise Laplacian of a Disk-Mode Series (`laplacian_diskModeSeriesRe_termwise`)**:
For every `0 < ν`, `m : ℕ`, `c : ℕ → ℝ` with `Summable (fun k => |c k| * ν ^ (2 * k))`, and
every `x ∈ Metric.ball (0 : Euc 2) ν`:
`laplacian (diskModeSeriesRe m c) x = ∑' k, 4 * (k + 1) * (k + 1 + m) * c (k + 1) * diskModeRe m k x`.
-/
theorem laplacian_diskModeSeriesRe_termwise {ν : ℝ} (hν : 0 < ν) (m : ℕ) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {x : Euc 2}
    (hx : x ∈ Metric.ball (0 : Euc 2) ν) :
    laplacian (diskModeSeriesRe m c) x =
      ∑' k : ℕ, (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ)) * c (k + 1) * diskModeRe m k x := by
  have hx_lt : ‖x‖ < ν := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have ht_lt : |‖x‖ ^ 2| < ν ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg ‖x‖)]
    nlinarith [norm_nonneg x]
  have hfun : diskModeSeriesRe m c = fun y : Euc 2 => radialSeries c (‖y‖ ^ 2) * diskHarmonicRe m y := by
    ext y
    exact diskModeSeriesRe_eq_radialSeries_mul m c y
  rw [hfun]
  have hf_c2 : ContDiffAt ℝ 2 (radialSeries c) (‖x‖ ^ 2) :=
    (contDiffAt_radialSeries hν hc ht_lt).of_le le_top
  rw [laplacian_radial_mul_harmonic_at hf_c2 (contDiff_diskHarmonicRe m)
    (laplacian_diskHarmonicRe m x) (diskHarmonicRe_smul_w7b m)]
  rw [deriv_radialSeries_eq hν hc ht_lt, deriv2_radialSeries_eq hν hc ht_lt]
  set t : ℝ := ‖x‖ ^ 2
  set R : ℝ := (|t| + ν ^ 2) / 2
  have hR_gt : |t| < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg t) hR_gt
  have hR_lt : R < ν ^ 2 := by dsimp only [R]; linarith
  set R₁ : ℝ := (|t| + R) / 2
  have hR₁_gt : |t| < R₁ := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt (abs_nonneg t) hR₁_gt
  have hR₁_lt : R₁ < R := by dsimp only [R₁]; linarith
  let b : WeightedL1 (ν ^ 2) := realCoeffToWeightedL1Sq hν c hc
  let b' : WeightedL1 R := derivWeightedCLM hR_pos hR_lt b
  have hsum_d1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * c (k + 1) * t ^ k) := by
    refine Summable.of_norm ?_
    have hdw := summable_derivWeighted_coeff hR_pos hR_lt b
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdw
    have hnorm_eq : ‖((k + 1 : ℕ) : ℂ) * b.coeff (k + 1)‖ = |((k + 1 : ℕ) : ℝ) * c (k + 1)| := by
      have hcast : ((k + 1 : ℕ) : ℂ) * b.coeff (k + 1) =
          ((((k + 1 : ℕ) : ℝ) * c (k + 1) : ℝ) : ℂ) := by
        simp [b, realCoeffToWeightedL1Sq]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hR_gt.le k) (abs_nonneg _)
  have hsum_d2 : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * t ^ k) := by
    refine Summable.of_norm ?_
    have hdw2 := summable_derivWeighted_coeff hR₁_pos hR₁_lt b'
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdw2
    have hnorm_eq :
        ‖((k + 1 : ℕ) : ℂ) * b'.coeff (k + 1)‖ =
          |((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2)| := by
      have hcast : ((k + 1 : ℕ) : ℂ) * b'.coeff (k + 1) =
          ((((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) : ℝ) : ℂ) := by
        dsimp only [b']
        rw [coeff_derivWeightedCLM]
        simp [b, realCoeffToWeightedL1Sq]
        ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hR₁_gt.le k) (abs_nonneg _)
  have hsum_shift2 : Summable (fun k : ℕ => (4 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) * c (k + 1) * t ^ k) := by
    rw [← summable_nat_add_iff 1]
    have h := hsum_d2.mul_left (4 * t)
    refine h.congr fun k => ?_
    rw [pow_succ]
    push_cast
    ring
  have hterm1 :
      4 * t * (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * c (k + 2) * t ^ k) =
        ∑' k : ℕ, (4 * (k : ℝ) * ((k + 1 : ℕ) : ℝ)) * c (k + 1) * t ^ k := by
    rw [tsum_eq_zero_add hsum_shift2]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_succ]
    push_cast
    ring
  have hsum_term2 :
      Summable (fun k : ℕ => (4 * ((m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * c (k + 1) * t ^ k) := by
    have h := hsum_d1.mul_left (4 * ((m + 1 : ℕ) : ℝ))
    refine h.congr fun k => by ring
  have hterm2 :
      4 * ((m + 1 : ℕ) : ℝ) * (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * c (k + 1) * t ^ k) =
        ∑' k : ℕ, (4 * ((m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * c (k + 1) * t ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => by ring
  rw [hterm1, hterm2, ← tsum_add hsum_shift2 hsum_term2, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  unfold diskModeRe
  have hpow : t ^ k = ‖x‖ ^ (2 * k) := by
    dsimp only [t]
    rw [← pow_mul]
  rw [hpow]
  push_cast
  ring

/-- `ContDiffOn ℝ 2` smoothness of `diskModeFamilyEval c` on `Metric.closedBall (0 : Euc 2) 1`. -/
theorem contDiffOn_diskModeFamilyEval {ν : ℝ} (hν : 1 < ν) {M : ℕ} {c : Fin M → ℕ → ℝ}
    (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k))) :
    ContDiffOn ℝ 2 (diskModeFamilyEval c) (Metric.closedBall (0 : Euc 2) 1) := by
  unfold diskModeFamilyEval
  exact ContDiffOn.sum fun m _ => contDiffOn_diskModeSeriesRe hν m.1 (hc m)

/-- Exact termwise Laplacian of a finite-angular-sector disk-mode series `diskModeFamilyEval c`. -/
theorem laplacian_diskModeFamilyEval_termwise {ν : ℝ} (hν : 0 < ν) {M : ℕ} {c : Fin M → ℕ → ℝ}
    (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k))) {x : Euc 2}
    (hx : x ∈ Metric.ball (0 : Euc 2) ν) :
    laplacian (diskModeFamilyEval c) x =
      ∑ m : Fin M, ∑' k : ℕ,
        (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + m.1 : ℕ) : ℝ)) * c m (k + 1) * diskModeRe m.1 k x := by
  unfold diskModeFamilyEval
  rw [laplacian_finset_sum Finset.univ (fun m y => diskModeSeriesRe m.1 (c m) y)
    (fun m _ => (contDiffAt_diskModeSeriesRe hν m.1 (hc m) hx).of_le le_top)]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact laplacian_diskModeSeriesRe_termwise hν m.1 (hc m) hx

/-- Geometric summability preservation under `ansatzShift`. -/
theorem summable_ansatzShift {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) :
    Summable (fun k : ℕ => |ansatzShift c k| * ν ^ (2 * k)) := by
  refine (summable_nat_add_iff (f := fun k : ℕ => |ansatzShift c k| * ν ^ (2 * k)) 2).mp ?_
  have h2 : Summable (fun k : ℕ => |c (k + 2)| * ν ^ (2 * (k + 2))) :=
    hc.comp_injective (add_left_injective 2)
  have h1 : Summable (fun k : ℕ => (2 * ν ^ 2) * (|c (k + 1)| * ν ^ (2 * (k + 1)))) :=
    (hc.comp_injective (add_left_injective 1)).mul_left (2 * ν ^ 2)
  have h0 : Summable (fun k : ℕ => ν ^ 4 * (|c k| * ν ^ (2 * k))) :=
    hc.mul_left (ν ^ 4)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hν.le _)) (fun k => ?_) ((h2.add h1).add h0)
  dsimp only [ansatzShift]
  have htri : |c (k + 2) - 2 * c (k + 1) + c k| ≤ |c (k + 2)| + 2 * |c (k + 1)| + |c k| := by
    calc
      |c (k + 2) - 2 * c (k + 1) + c k|
          ≤ |c (k + 2) - 2 * c (k + 1)| + |c k| := abs_add_le _ _
      _ ≤ (|c (k + 2)| + |2 * c (k + 1)|) + |c k| := add_le_add (abs_sub _ _) le_rfl
      _ = |c (k + 2)| + 2 * |c (k + 1)| + |c k| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpow1 : ν ^ (2 * (k + 2)) = ν ^ 2 * ν ^ (2 * (k + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow0 : ν ^ (2 * (k + 2)) = ν ^ 4 * ν ^ (2 * k) := by
    rw [← pow_add]
    congr 1
    omega
  calc
    |c (k + 2) - 2 * c (k + 1) + c k| * ν ^ (2 * (k + 2))
        ≤ (|c (k + 2)| + 2 * |c (k + 1)| + |c k|) * ν ^ (2 * (k + 2)) :=
          mul_le_mul_of_nonneg_right htri (pow_nonneg hν.le _)
    _ = |c (k + 2)| * ν ^ (2 * (k + 2)) +
        (2 * ν ^ 2) * (|c (k + 1)| * ν ^ (2 * (k + 1))) +
        ν ^ 4 * (|c k| * ν ^ (2 * k)) := by
          have hA : 2 * |c (k + 1)| * ν ^ (2 * (k + 2)) =
              (2 * ν ^ 2) * (|c (k + 1)| * ν ^ (2 * (k + 1))) := by rw [hpow1]; ring
          have hB : |c k| * ν ^ (2 * (k + 2)) = ν ^ 4 * (|c k| * ν ^ (2 * k)) := by
            rw [hpow0]; ring
          linarith

/-- Exact algebraic radial identity `(1 - t) ^ 2 * radialSeries c t = radialSeries (ansatzShift c) t`. -/
theorem one_sub_sq_mul_radialSeries {ν : ℝ} (hν : 0 < ν) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => |c k| * ν ^ (2 * k))) {t : ℝ} (ht : |t| ≤ ν ^ 2) :
    (1 - t) ^ 2 * radialSeries c t = radialSeries (ansatzShift c) t := by
  have hS : Summable (fun k : ℕ => c k * t ^ k) := radialSeries_summable_of_sq hc ht
  have hS_sh : Summable (fun k : ℕ => ansatzShift c k * t ^ k) :=
    radialSeries_summable_of_sq (summable_ansatzShift hν hc) ht
  have hS1 : Summable (fun k : ℕ => c (k + 1) * t ^ (k + 1)) :=
    hS.comp_injective (add_left_injective 1)
  have hS2 : Summable (fun k : ℕ => c (k + 2) * t ^ (k + 2)) :=
    hS.comp_injective (add_left_injective 2)
  have hS_sh1 : Summable (fun k : ℕ => ansatzShift c (k + 1) * t ^ (k + 1)) :=
    hS_sh.comp_injective (add_left_injective 1)
  unfold radialSeries
  have hsplit_S :
      (∑' k : ℕ, c k * t ^ k) =
        c 0 + c 1 * t + ∑' k : ℕ, c (k + 2) * t ^ (k + 2) := by
    rw [tsum_eq_zero_add hS, tsum_eq_zero_add hS1]
    simp only [pow_zero, mul_one, pow_one]
    have hidx : (∑' k : ℕ, c (k + 1 + 1) * t ^ (k + 1 + 1)) =
        ∑' k : ℕ, c (k + 2) * t ^ (k + 2) := rfl
    rw [hidx]
    ring
  have hsplit_tS :
      t * (∑' k : ℕ, c k * t ^ k) =
        c 0 * t + ∑' k : ℕ, c (k + 1) * t ^ (k + 2) := by
    rw [tsum_eq_zero_add hS]
    simp only [pow_zero, mul_one, mul_add]
    congr 1
    · ring
    · rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [pow_succ t (k + 1)]
      ring
  have hsplit_t2S :
      t ^ 2 * (∑' k : ℕ, c k * t ^ k) = ∑' k : ℕ, c k * t ^ (k + 2) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [pow_add]
    ring
  have hsplit_sh :
      (∑' k : ℕ, ansatzShift c k * t ^ k) =
        c 0 + (c 1 - 2 * c 0) * t +
          ∑' k : ℕ, (c (k + 2) - 2 * c (k + 1) + c k) * t ^ (k + 2) := by
    rw [tsum_eq_zero_add hS_sh, tsum_eq_zero_add hS_sh1]
    simp only [pow_zero, mul_one, zero_add, pow_one, ansatzShift]
    have hidx :
        (∑' b : ℕ, (c (b + 2) - 2 * c (b + 1) + c b) * t ^ (b + 1 + 1)) =
          ∑' k : ℕ, (c (k + 2) - 2 * c (k + 1) + c k) * t ^ (k + 2) := rfl
    rw [hidx]
    ring
  have hsum_mid : Summable (fun k : ℕ => (-2) * (c (k + 1) * t ^ (k + 2))) := by
    have h := hS1.mul_left ((-2) * t)
    refine h.congr fun k => ?_
    rw [pow_succ t (k + 1)]
    ring
  have hsum_low : Summable (fun k : ℕ => c k * t ^ (k + 2)) := by
    have h := hS.mul_left (t ^ 2)
    refine h.congr fun k => ?_
    rw [pow_add]
    ring
  have hcomb :
      (∑' k : ℕ, (c (k + 2) - 2 * c (k + 1) + c k) * t ^ (k + 2)) =
        (∑' k : ℕ, c (k + 2) * t ^ (k + 2)) -
          2 * (∑' k : ℕ, c (k + 1) * t ^ (k + 2)) +
          ∑' k : ℕ, c k * t ^ (k + 2) := by
    have h1 :
        (∑' k : ℕ, (c (k + 2) - 2 * c (k + 1) + c k) * t ^ (k + 2)) =
          ∑' k : ℕ, ((c (k + 2) * t ^ (k + 2) + (-2) * (c (k + 1) * t ^ (k + 2))) +
            c k * t ^ (k + 2)) :=
      tsum_congr fun k => by ring
    rw [h1, tsum_add (hS2.add hsum_mid) hsum_low, tsum_add hS2 hsum_mid, tsum_mul_left]
    ring
  have hexp :
      (1 - t) ^ 2 * (∑' k : ℕ, c k * t ^ k) =
        (∑' k : ℕ, c k * t ^ k) - 2 * (t * (∑' k : ℕ, c k * t ^ k)) +
          t ^ 2 * (∑' k : ℕ, c k * t ^ k) := by ring
  rw [hexp, hsplit_sh, hcomb, hsplit_tS, hsplit_t2S]
  conv_lhs => rw [hsplit_S]
  ring

/-- Pointwise shifted-series representation of `diskAnsatzFn c` on `‖x‖ ≤ ν`. -/
theorem diskAnsatzFn_eq_one_add_shifted {ν : ℝ} (hν : 0 < ν) {M : ℕ} {c : Fin M → ℕ → ℝ}
    (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k))) {x : Euc 2}
    (hx : ‖x‖ ≤ ν) :
    diskAnsatzFn c x = 1 + ∑ m : Fin M, diskModeSeriesRe m.1 (ansatzShift (c m)) x := by
  have ht : |‖x‖ ^ 2| ≤ ν ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg ‖x‖)]
    nlinarith [norm_nonneg x]
  unfold diskAnsatzFn schifferAnsatzEval diskModeFamilyEval
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [diskModeSeriesRe_eq_radialSeries_mul, diskModeSeriesRe_eq_radialSeries_mul, ← mul_assoc,
    one_sub_sq_mul_radialSeries hν (hc m) ht]

/--
**Automatic Boundary Conditions for `diskAnsatzFn` (`schifferAnsatz_auto_boundary_conditions`)**:
For `1 < ν` and any finite-angular-sector coefficient family `c : Fin M → ℕ → ℝ` with geometric
decay `Summable (fun k => |c m k| * ν ^ (2 * k))`, the candidate `U := diskAnsatzFn c`
AUTOMATICALLY satisfies:
1. `ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1)`,
2. `∀ x ∈ Metric.sphere (0 : Euc 2) 1, U x = 1`,
3. `∀ x ∈ Metric.sphere (0 : Euc 2) 1, HasFDerivWithinAt U 0 (Metric.closedBall 0 1) x`.
-/
theorem schifferAnsatz_auto_boundary_conditions {ν : ℝ} (hν : 1 < ν) {M : ℕ}
    {c : Fin M → ℕ → ℝ} (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k))) :
    ContDiffOn ℝ 2 (diskAnsatzFn c) (Metric.closedBall (0 : Euc 2) 1) ∧
    (∀ x ∈ Metric.sphere (0 : Euc 2) 1, diskAnsatzFn c x = 1) ∧
    (∀ x ∈ Metric.sphere (0 : Euc 2) 1,
      HasFDerivWithinAt (diskAnsatzFn c) (0 : Euc 2 →L[ℝ] ℝ) (Metric.closedBall (0 : Euc 2) 1) x) := by
  have hcl : closure (Metric.ball (0 : Euc 2) 1) = Metric.closedBall (0 : Euc 2) 1 :=
    closure_ball (0 : Euc 2) one_ne_zero
  have hfr : frontier (Metric.ball (0 : Euc 2) 1) = Metric.sphere (0 : Euc 2) 1 :=
    frontier_ball (0 : Euc 2) one_ne_zero
  have hbc := schiffer_ansatz_boundary_conditions (contDiffOn_diskModeFamilyEval hν hc)
  rw [hcl, hfr] at hbc
  exact hbc

/--
**Exact Shifted-Coefficient Laplacian of `diskAnsatzFn` (`laplacian_diskAnsatzFn_explicit`)**:
For `0 < ν`, `c : Fin M → ℕ → ℝ` with `Summable (fun k => |c m k| * ν ^ (2 * k))`, and every
`x ∈ Metric.ball (0 : Euc 2) ν`:
`laplacian (diskAnsatzFn c) x = ∑ m : Fin M, ∑' k, 4 * (k + 1) * (k + 1 + m.1) * ansatzShift (c m) (k + 1) * diskModeRe m.1 k x`.
-/
theorem laplacian_diskAnsatzFn_explicit {ν : ℝ} (hν : 0 < ν) {M : ℕ} {c : Fin M → ℕ → ℝ}
    (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k))) {x : Euc 2}
    (hx : x ∈ Metric.ball (0 : Euc 2) ν) :
    laplacian (diskAnsatzFn c) x =
      ∑ m : Fin M, ∑' k : ℕ,
        (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + m.1 : ℕ) : ℝ)) *
          ansatzShift (c m) (k + 1) * diskModeRe m.1 k x := by
  have hev : diskAnsatzFn c =ᶠ[𝓝 x]
      fun y : Euc 2 => (1 : ℝ) + diskModeFamilyEval (fun m => ansatzShift (c m)) y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact diskAnsatzFn_eq_one_add_shifted hν hc hy.le
  rw [laplacian_congr_of_eventuallyEq hev]
  have hc_sh : ∀ m : Fin M, Summable (fun k : ℕ => |ansatzShift (c m) k| * ν ^ (2 * k)) :=
    fun m => summable_ansatzShift hν (hc m)
  have hfam_c2 : ContDiffAt ℝ 2 (diskModeFamilyEval (fun m => ansatzShift (c m))) x :=
    ContDiffAt.sum fun m _ =>
      (contDiffAt_diskModeSeriesRe hν m.1 (hc_sh m) hx).of_le le_top
  rw [laplacian_add contDiffAt_const hfam_c2, laplacian_const (1 : ℝ) x, zero_add]
  exact laplacian_diskModeFamilyEval_termwise hν hc_sh hx

end DiskAnsatzSeries

/-! ## 3. Zero-`hdecode` Fully Decoded Master Reduction for Part I Targets 1, 2, 3 -/

section ZeroHdecodeMasterReduction

/--
Explicit shifted-Laplacian weighted-Helmholtz PDE residual on the unit disk `𝔻`, written purely
in terms of `derivWeightedCLM`, `ansatzShift`, and `diskModeRe` (no abstract `U` or `laplacian`).
-/
noncomputable def diskAnsatzPDEResidual {ν ν' : ℝ} (hν' : 0 < ν') (hlt : ν' < ν) {M : ℕ}
    (a : WeightedL1 ν) (c : Fin M → ℕ → ℝ) (μ : ℝ) (x : Euc 2) : ℝ :=
  (∑ m : Fin M, ∑' k : ℕ,
      (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + m.1 : ℕ) : ℝ)) *
        ansatzShift (c m) (k + 1) * diskModeRe m.1 k x) +
    μ * ‖WeightedL1.evalSeries (derivWeightedCLM hν' hlt a) (complexToEuc2.symm x)‖ ^ 2 *
      (1 + (1 - ‖x‖ ^ 2) ^ 2 * ∑ m : Fin M, ∑' k : ℕ, c m k * diskModeRe m.1 k x)

/--
**Unconditional Explicit Decoding to `IsDiskWeightedSchiffer`
(`diskMode_ansatz_isDiskWeightedSchiffer`)**:
If `1 ≤ ν' < ν`, `a : WeightedL1 ν`, `0 < μ`, `c : Fin M → ℕ → ℝ` has geometric decay
`Summable (fun k => |c m k| * ν ^ (2 * k))`, and the explicit shifted-Laplacian PDE residual
`diskAnsatzPDEResidual` vanishes on `Metric.ball (0 : Euc 2) 1`, then
`IsDiskWeightedSchiffer (WeightedL1.evalSeries a) (diskAnsatzFn c) μ` holds **UNCONDITIONALLY**.
-/
theorem diskMode_ansatz_isDiskWeightedSchiffer
    {ν ν' : ℝ} (hν' : 1 ≤ ν') (hlt : ν' < ν) {M : ℕ}
    {a : WeightedL1 ν} {c : Fin M → ℕ → ℝ} {μ : ℝ}
    (hμ : 0 < μ)
    (hc : ∀ m : Fin M, Summable (fun k : ℕ => |c m k| * ν ^ (2 * k)))
    (hpde : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
      diskAnsatzPDEResidual (lt_of_lt_of_le zero_lt_one hν') hlt a c μ x = 0) :
    IsDiskWeightedSchiffer (WeightedL1.evalSeries a) (diskAnsatzFn c) μ := by
  have hν'_pos : 0 < ν' := lt_of_lt_of_le zero_lt_one hν'
  have hν : 1 < ν := lt_of_le_of_lt hν' hlt
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  rcases schifferAnsatz_auto_boundary_conditions hν hc with ⟨hc2, hbd, hgrad⟩
  refine ⟨hμ, hc2, ?_, hbd, hgrad⟩
  intro x hx
  have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hx_ν : x ∈ Metric.ball (0 : Euc 2) ν := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_trans hx1 hν
  have hx_le_ν' : ‖x‖ ≤ ν' := le_trans hx1.le hν'
  rw [laplacian_diskAnsatzFn_explicit hν_pos hc hx_ν]
  have hjac : ‖deriv (WeightedL1.evalSeries a) (complexToEuc2.symm x)‖ ^ 2 =
      ‖WeightedL1.evalSeries (derivWeightedCLM hν'_pos hlt a) (complexToEuc2.symm x)‖ ^ 2 :=
    conformalJacobianSq_eq_evalSeries_derivWeightedCLM hν'_pos hlt a hx_le_ν'
  rw [hjac]
  exact hpde x hx

/--
Concrete Banach product state space
`DiskCoupledState ν M := WeightedL1 ν × (Fin M → WeightedL1 (ν ^ 2)) × ℝ`
coupling the conformal Taylor coefficients `a : WeightedL1 ν`, the `M`-sector radial disk-mode
coefficients `c : Fin M → WeightedL1 (ν ^ 2)`, and the Schiffer eigenvalue `μ : ℝ`.
-/
abbrev DiskCoupledState (ν : ℝ) (M : ℕ) : Type :=
  WeightedL1 ν × (Fin M → WeightedL1 (ν ^ 2)) × ℝ

/-- Real radial mode coefficients extracted from `c_seq : Fin M → WeightedL1 (ν ^ 2)`. -/
noncomputable def diskCoupledRealCoeffs {ν : ℝ} {M : ℕ}
    (c_seq : Fin M → WeightedL1 (ν ^ 2)) (m : Fin M) (k : ℕ) : ℝ :=
  ((c_seq m).coeff k).re

/-- Automatic geometric summability of `diskCoupledRealCoeffs c_seq m` for every `0 < ν`. -/
theorem summable_diskCoupledRealCoeffs {ν : ℝ} (hν : 0 < ν) {M : ℕ}
    (c_seq : Fin M → WeightedL1 (ν ^ 2)) (m : Fin M) :
    Summable (fun k : ℕ => |diskCoupledRealCoeffs c_seq m k| * ν ^ (2 * k)) := by
  have hsum := WeightedL1.summable_weighted (sq_pos_of_pos hν) (c_seq m)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hν.le _)) (fun k => ?_) hsum
  rw [pow_mul, Complex.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_abs _) (pow_nonneg (sq_nonneg ν) k)

/--
**Zero-`hdecode` Fully Decoded Master Reduction Theorem for Part I Targets 1, 2, 3
(`targets_1_2_3_of_disk_ansatz_radii_polynomial`)**:
Eliminates the abstract `hdecode` hypothesis of `targets_1_2_3_of_weightedL1_radii_polynomial`
completely. Given a Banach Radii-Polynomial contraction on the concrete coupled sequence space
`DiskCoupledState ν M = WeightedL1 ν × (Fin M → WeightedL1 (ν ^ 2)) × ℝ` around `x₀ = (a_bar, c_bar, μ_bar)`
with `r < μ_bar`, where zeros `F x = 0` satisfy `x.1.coeff 0 = 0` and vanishing of the explicit
shifted-Laplacian PDE residual `diskAnsatzPDEResidual`, this theorem constructs `(Ω*, u*, μ*, Φ*, κ_min)`
directly from the fixed point `(a*, c*, μ*)` and proves ALL THREE Part I open targets simultaneously:
`Target_StrictlyConvex2DCounterexample ∧ Target_MainSchifferOverdetermined2D ∧
 Target_MainPompeiuCounterexample2D`.
-/
theorem targets_1_2_3_of_disk_ansatz_radii_polynomial
    {ν ν' : ℝ} (hν' : 1 ≤ ν') (hlt : ν' < ν) {M : ℕ}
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
    (hzero_pde : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∀ y ∈ Metric.ball (0 : Euc 2) 1,
        diskAnsatzPDEResidual (lt_of_lt_of_le zero_lt_one hν') hlt
          x.1 (diskCoupledRealCoeffs x.2.1) x.2.2 y = 0) :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample ∧
    ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
    ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  have hν : 1 < ν := lt_of_le_of_lt hν' hlt
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  refine targets_1_2_3_of_weightedL1_radii_polynomial F DF x₀ A r Y₀ Z₁ Z₂
    hA_inj hr hZ₂ hDF hY₀ hZ hContr hRadii hν x₀.1 c₀ κ_bar M₂
    hc₀_nn hc_lt hderiv_bar hM₂_nn hderiv2_bar hκ_bar_pos hcurv_bar hκ_min_pos hnonball ?_
  intro x hx hFx
  have hdist : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have ha_mem : x.1 ∈ Metric.closedBall x₀.1 r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans (norm_fst_le (x - x₀)) hdist
  have hμ_pos : 0 < x.2.2 := by
    have hμ_diff : |x.2.2 - x₀.2.2| ≤ r := by
      have h1 : ‖(x - x₀).2.2‖ ≤ ‖(x - x₀).2‖ := norm_snd_le (x - x₀).2
      have h2 : ‖(x - x₀).2‖ ≤ ‖x - x₀‖ := norm_snd_le (x - x₀)
      simpa [Real.norm_eq_abs] using le_trans (le_trans h1 h2) hdist
    linarith [(abs_le.mp hμ_diff).1]
  refine ⟨x.1, diskAnsatzFn (diskCoupledRealCoeffs x.2.1), x.2.2,
    ha_mem, hzero_a0 x hx hFx, ?_⟩
  exact diskMode_ansatz_isDiskWeightedSchiffer hν' hlt hμ_pos
    (summable_diskCoupledRealCoeffs hν_pos x.2.1) (hzero_pde x hx hFx)

/--
**Zero-`hdecode` Antipodal 4-Point Master Reduction Theorem
(`targets_1_2_3_of_disk_ansatz_antipodal_radii_polynomial`)**:
Specialization of `targets_1_2_3_of_disk_ansatz_radii_polynomial` for 2-fold / `D_{2k}`-symmetric
frozen conformal maps (`D₁₈₂`, `D₁₀`), replacing the universal center check with two antipodal
pairs `(z₁, -z₁)` and `(z₂, -z₂)` on `Metric.sphere 0 1`.
-/
theorem targets_1_2_3_of_disk_ansatz_antipodal_radii_polynomial
    {ν ν' : ℝ} (hν' : 1 ≤ ν') (hlt : ν' < ν) {M : ℕ}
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
    (hzero_pde : ∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
      ∀ y ∈ Metric.ball (0 : Euc 2) 1,
        diskAnsatzPDEResidual (lt_of_lt_of_le zero_lt_one hν') hlt
          x.1 (diskCoupledRealCoeffs x.2.1) x.2.2 y = 0) :
    ChallengeSpecs.Target_StrictlyConvex2DCounterexample ∧
    ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
    ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  have hν : 1 < ν := lt_of_le_of_lt hν' hlt
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  refine target3_target2_target1_of_disk_radii_polynomial F DF x₀ A r Y₀ Z₁ Z₂
    hA_inj hr hZ₂ hDF hY₀ hZ hContr hRadii hν x₀.1 c₀ κ_bar M₂
    hc₀_nn hc_lt hderiv_bar hM₂_nn hderiv2_bar hκ_bar_pos hcurv_bar hκ_min_pos
    hz₁ hz₂ hodd₁ hodd₂ h2r_le hgap ?_
  intro x hx hFx
  have hdist : ‖x - x₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have ha_mem : x.1 ∈ Metric.closedBall x₀.1 r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans (norm_fst_le (x - x₀)) hdist
  have hμ_pos : 0 < x.2.2 := by
    have hμ_diff : |x.2.2 - x₀.2.2| ≤ r := by
      have h1 : ‖(x - x₀).2.2‖ ≤ ‖(x - x₀).2‖ := norm_snd_le (x - x₀).2
      have h2 : ‖(x - x₀).2‖ ≤ ‖x - x₀‖ := norm_snd_le (x - x₀)
      simpa [Real.norm_eq_abs] using le_trans (le_trans h1 h2) hdist
    linarith [(abs_le.mp hμ_diff).1]
  refine ⟨x.1, diskAnsatzFn (diskCoupledRealCoeffs x.2.1), x.2.2,
    ha_mem, hzero_a0 x hx hFx, ?_⟩
  exact diskMode_ansatz_isDiskWeightedSchiffer hν' hlt hμ_pos
    (summable_diskCoupledRealCoeffs hν_pos x.2.1) (hzero_pde x hx hFx)

end ZeroHdecodeMasterReduction

/-! ## 4. Concrete Unconditional In-Kernel Verifications -/

section ConcreteVerifications

/-- Concrete single-mode polynomial ansatz `c₀(0) = 1`, `c₀(k) = 0` (`k ≥ 1`), giving
    `U(x) = 1 + (1 - ‖x‖²)²`. -/
def concretePolyAnsatz : Fin 1 → ℕ → ℝ :=
  fun _ k => if k = 0 then 1 else 0

private lemma summable_concretePolyAnsatz (ν : ℝ) (m : Fin 1) :
    Summable (fun k : ℕ => |concretePolyAnsatz m k| * ν ^ (2 * k)) := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  have hk0 : k ≠ 0 := by simpa using hk
  simp [concretePolyAnsatz, hk0]

/-- Explicit evaluation of the concrete polynomial ansatz: `diskAnsatzFn concretePolyAnsatz x = 1 + (1 - ‖x‖²)²`. -/
theorem concretePolyAnsatz_eval (x : Euc 2) :
    diskAnsatzFn concretePolyAnsatz x = 1 + (1 - ‖x‖ ^ 2) ^ 2 := by
  unfold diskAnsatzFn schifferAnsatzEval diskModeFamilyEval diskModeSeriesRe
  rw [Fin.sum_univ_one]
  rw [tsum_eq_single 0]
  · simp [concretePolyAnsatz, diskModeRe, diskHarmonicRe]
  · intro k hk
    simp [concretePolyAnsatz, hk]

/--
**Concrete Shifted-Ansatz Laplacian Verification (`concretePolyAnsatz_laplacian`)**:
Instantiates `ansatzShift` + `laplacian_diskAnsatzFn_explicit` on `U(x) = 1 + (1 - ‖x‖²)²`,
verifying unconditionally for every `x : Euc 2` that `ΔU(x) = 8 * (2 * ‖x‖² - 1)`.
-/
theorem concretePolyAnsatz_laplacian (x : Euc 2) :
    laplacian (diskAnsatzFn concretePolyAnsatz) x = 8 * (2 * ‖x‖ ^ 2 - 1) := by
  set ν : ℝ := ‖x‖ + 2
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith [norm_nonneg x]
  have hx_mem : x ∈ Metric.ball (0 : Euc 2) ν := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [ν]
    linarith
  rw [laplacian_diskAnsatzFn_explicit hν_pos (summable_concretePolyAnsatz ν) hx_mem]
  rw [Fin.sum_univ_one]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Fin.val_zero, add_zero, ansatzShift, concretePolyAnsatz, ↓reduceIte,
      one_ne_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      diskModeRe, diskHarmonicRe, pow_zero, Complex.one_re, mul_one, mul_zero]
    norm_num
    ring
  · intro k hk
    have hk2 : 2 ≤ k := by simpa [Finset.mem_range] using hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk2
    have hshift : ansatzShift (concretePolyAnsatz 0) (2 + j + 1) = 0 := by
      have hidx : 2 + j + 1 = (j + 1) + 2 := by omega
      rw [hidx]
      simp [ansatzShift, concretePolyAnsatz]
    rw [hshift, mul_zero, zero_mul]

/-- Automatic overdetermined boundary conditions for `U(x) = 1 + (1 - ‖x‖²)²` via
    `schifferAnsatz_auto_boundary_conditions`. -/
theorem concretePolyAnsatz_boundary :
    ContDiffOn ℝ 2 (diskAnsatzFn concretePolyAnsatz) (Metric.closedBall (0 : Euc 2) 1) ∧
    (∀ x ∈ Metric.sphere (0 : Euc 2) 1, diskAnsatzFn concretePolyAnsatz x = 1) ∧
    (∀ x ∈ Metric.sphere (0 : Euc 2) 1,
      HasFDerivWithinAt (diskAnsatzFn concretePolyAnsatz) (0 : Euc 2 →L[ℝ] ℝ)
        (Metric.closedBall (0 : Euc 2) 1) x) :=
  schifferAnsatz_auto_boundary_conditions (ν := 2) (by norm_num) (summable_concretePolyAnsatz 2)

/-- Radial `m = 0` Bessel coefficient sequence `k ↦ j0SqCoeff k * μ ^ k` for `j0Sq (μ * ‖x‖²)`. -/
noncomputable def besselRadialCoeff (μ : ℝ) (k : ℕ) : ℝ :=
  j0SqCoeff k * μ ^ k

/-- Geometric summability of `besselRadialCoeff μ` at every radius `ν > 0`. -/
theorem summable_besselRadialCoeff (μ : ℝ) {ν : ℝ} (hν : 0 < ν) :
    Summable (fun k : ℕ => |besselRadialCoeff μ k| * ν ^ (2 * k)) := by
  have hfac := Real.summable_pow_div_factorial (|μ| * ν ^ 2)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hν.le _)) (fun k => ?_) hfac
  have hj0_le : |j0SqCoeff k| ≤ 1 / (k.factorial : ℝ) := by
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hk_ge : (1 : ℝ) ≤ (k.factorial : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
    have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hden_pos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 * (4 : ℝ) ^ k := by positivity
    rw [j0SqCoeff, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos]
    refine div_le_div_of_nonneg_left zero_le_one hk_pos ?_
    calc
      (k.factorial : ℝ) = (k.factorial : ℝ) * 1 * 1 := by ring
      _ ≤ (k.factorial : ℝ) * (k.factorial : ℝ) * (4 : ℝ) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_ge hk_pos.le) h4_ge zero_le_one (by positivity)
      _ = (k.factorial : ℝ) ^ 2 * (4 : ℝ) ^ k := by ring
  unfold besselRadialCoeff
  rw [abs_mul, abs_pow, pow_mul, mul_pow]
  calc
    |j0SqCoeff k| * |μ| ^ k * (ν ^ 2) ^ k
        = |j0SqCoeff k| * (|μ| ^ k * (ν ^ 2) ^ k) := by ring
    _ ≤ (1 / (k.factorial : ℝ)) * (|μ| ^ k * (ν ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_right hj0_le (by positivity)
    _ = |μ| ^ k * (ν ^ 2) ^ k / (k.factorial : ℝ) := by ring

/-- Exact identification `diskModeSeriesRe 0 (besselRadialCoeff μ) x = j0Sq (μ * ‖x‖²)`. -/
theorem diskModeSeriesRe_besselRadialCoeff_eq_j0Sq (μ : ℝ) (x : Euc 2) :
    diskModeSeriesRe 0 (besselRadialCoeff μ) x = j0Sq (μ * ‖x‖ ^ 2) := by
  unfold diskModeSeriesRe besselRadialCoeff j0Sq diskModeRe diskHarmonicRe
  refine tsum_congr fun k => ?_
  rw [pow_zero, Complex.one_re, mul_one, mul_pow, ← pow_mul]
  ring

/--
**Exact Mode-by-Mode Radial `m = 0` Helmholtz Identity (`unitDisk_j0Sq_mode_helmholtz_identity`)**:
For every eigenvalue `μ : ℝ` and radial index `k : ℕ`,
`4 * (k + 1) * (k + 1) * besselRadialCoeff μ (k + 1) + μ * besselRadialCoeff μ k = 0`.
-/
theorem unitDisk_j0Sq_mode_helmholtz_identity (μ : ℝ) (k : ℕ) :
    (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + 0 : ℕ) : ℝ)) * besselRadialCoeff μ (k + 1) +
      μ * besselRadialCoeff μ k = 0 := by
  unfold besselRadialCoeff j0SqCoeff
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  simp only [add_zero]
  rw [pow_succ (-1 : ℝ), pow_succ (4 : ℝ), pow_succ μ, hfac]
  field_simp [hk_pos.ne', hk1_pos.ne', h4_pos.ne']
  ring

/--
**Exact Termwise Radial `m = 0` Helmholtz PDE Verification (`unitDisk_j0Sq_diskModeSeriesRe_pde`)**:
Directly from `laplacian_diskModeSeriesRe_termwise` and `unitDisk_j0Sq_mode_helmholtz_identity`,
`Δ(diskModeSeriesRe 0 (besselRadialCoeff μ)) x + μ * diskModeSeriesRe 0 (besselRadialCoeff μ) x = 0`
for every `μ : ℝ` and every `x : Euc 2`.
-/
theorem unitDisk_j0Sq_diskModeSeriesRe_pde (μ : ℝ) (x : Euc 2) :
    laplacian (diskModeSeriesRe 0 (besselRadialCoeff μ)) x +
      μ * diskModeSeriesRe 0 (besselRadialCoeff μ) x = 0 := by
  set ν : ℝ := ‖x‖ + 2
  have hν_pos : 0 < ν := by dsimp only [ν]; linarith [norm_nonneg x]
  have hx_mem : x ∈ Metric.ball (0 : Euc 2) ν := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [ν]
    linarith
  have hc := summable_besselRadialCoeff μ hν_pos
  rw [laplacian_diskModeSeriesRe_termwise hν_pos 0 hc hx_mem]
  unfold diskModeSeriesRe
  rw [← tsum_mul_left]
  have hsum_rhs : Summable (fun k : ℕ => μ * (besselRadialCoeff μ k * diskModeRe 0 k x)) := by
    have hx_le : |‖x‖ ^ 2| ≤ ν ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg ‖x‖)]
      dsimp only [ν]
      nlinarith [norm_nonneg x]
    have h1 := (radialSeries_summable_of_sq hc hx_le).mul_left μ
    refine h1.congr fun k => ?_
    simp [diskModeRe, diskHarmonicRe, pow_mul]
  have hsum_lhs :
      Summable (fun k : ℕ =>
        (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + 0 : ℕ) : ℝ)) *
          besselRadialCoeff μ (k + 1) * diskModeRe 0 k x) := by
    refine hsum_rhs.neg.congr fun k => ?_
    have hmode := unitDisk_j0Sq_mode_helmholtz_identity μ k
    linarith [congrArg (· * diskModeRe 0 k x) hmode]
  rw [← tsum_add hsum_lhs hsum_rhs]
  have hzero : ∀ k : ℕ,
      (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + 0 : ℕ) : ℝ)) *
          besselRadialCoeff μ (k + 1) * diskModeRe 0 k x +
        μ * (besselRadialCoeff μ k * diskModeRe 0 k x) = 0 := by
    intro k
    have hmode := unitDisk_j0Sq_mode_helmholtz_identity μ k
    calc
      (4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + 0 : ℕ) : ℝ)) *
          besselRadialCoeff μ (k + 1) * diskModeRe 0 k x +
        μ * (besselRadialCoeff μ k * diskModeRe 0 k x)
          = ((4 * ((k + 1 : ℕ) : ℝ) * ((k + 1 + 0 : ℕ) : ℝ)) *
              besselRadialCoeff μ (k + 1) + μ * besselRadialCoeff μ k) * diskModeRe 0 k x := by
            ring
      _ = 0 * diskModeRe 0 k x := by rw [hmode]
      _ = 0 := zero_mul _
  rw [tsum_congr hzero, tsum_zero]

end ConcreteVerifications

end PompeiuMathlib
