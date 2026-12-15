import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S3SchurAndBanachCAP
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.Basic

/-!
# S4 Module: Weighted Banach Sequence Algebra `WeightedL1 ν` & Unconditional Unit-Disk Schiffer / Non-Pompeiu Witness

This module establishes two major formalization pillars for the Pompeiu–Schiffer program:

## Part I: Weighted Banach Sequence Algebra `WeightedL1 ν`
Implements the exponentially weighted Banach sequence algebra `ℓ¹_ν(ℕ, ℂ)` with norm
`‖a‖_ν = ∑' k, ‖a_k‖ * ν^k` (`ν ≥ 1`) via isometric scaling onto Mathlib's complete `lp (fun _ : ℕ => ℂ) 1`:
1. Full Banach space instances: `NormedAddCommGroup`, `NormedSpace ℂ`, `NormedSpace ℝ`,
   `IsScalarTower ℝ ℂ`, and `CompleteSpace (WeightedL1 ν)` (ready for direct use in
   `banach_radii_polynomial_unique_zero` from `S3SchurAndBanachCAP`).
2. Cauchy convolution product `WeightedL1.cauchyMul` with exact coefficient formula
   `(cauchyMul a b).coeff n = ∑ k ∈ Finset.range (n + 1), a.coeff k * b.coeff (n - k)` and
   Banach-algebra submultiplicativity `WeightedL1.norm_cauchyMul_le : ‖cauchyMul a b‖ ≤ ‖a‖ * ‖b‖`,
   plus commutativity, associativity, and multiplicative identity `WeightedL1.cauchyOne`.
3. Power-series analyticity bridge `evalSeries a z = ∑' k, a.coeff k * z ^ k`:
   absolute convergence for `‖z‖ ≤ ν` (`evalSeries_summable`), supremum norm bound
   `evalSeries_norm_le`, homomorphism property `evalSeries_cauchyMul`, and complex analyticity
   across the closed unit disk `evalSeries_analyticOnNhd_closedBall` for `1 < ν`.

## Part II: Unconditional Unit-Disk Schiffer & Non-Pompeiu Witness
Provides the first complete end-to-end non-vacuity witness in Mathlib 4 for the Euclidean unit
disk `Metric.ball (0 : Euc 2) 1`:
1. Entire radial Bessel power series `j0Sq t = ∑' m, (-1)^m / ((m!)^2 * 4^m) * t^m` and
   `j1DivR t = ∑' m, (-1)^m / (m! * (m+1)! * 4^m) * t^m` satisfying `j0Sq (r^2) = besselJ 0 r`,
   `(r / 2) * j1DivR (r^2) = besselJ 1 r`, `ContDiff ℝ ⊤ j0Sq`,
   `HasDerivAt j0Sq (-(1 / 4) * j1DivR t) t`, and the singularity-free radial Bessel ODE
   `4 * t * deriv (deriv j0Sq) t + 4 * deriv j0Sq t + j0Sq t = 0` for all `t : ℝ`.
2. Exact 2D Fréchet Laplacian formula `laplacian_radial_sq` for radial functions `g (k^2 * ‖x‖^2)`,
   immediately yielding `laplacian (fun x => j0Sq (k^2 * ‖x‖^2)) x + k^2 * j0Sq (k^2 * ‖x‖^2) = 0`
   everywhere on `Euc 2` (including the origin `x = 0`) and vanishing boundary gradient when
   `besselJ 1 k = 0`.
3. Certified nonvanishing `besselJ 0 j_{1,1} < 0` on `j_{1,1} ∈ (3.83, 3.84)`.
4. Unconditional proofs of:
   - `unitDisk_isC2Domain : IsC2Domain (Metric.ball (0 : Euc 2) 1)`,
   - `unitDisk_isSchifferOverdetermined : ∃ u μ, IsSchifferOverdetermined (Metric.ball (0 : Euc 2) 1) u μ`,
   - `unitDisk_green_second_id` (and `unitDisk_green_second_id_of_fderivWithin`) via Fubini and
     1D Green's second identity (`green_second_1d`),
   - `unitDisk_not_pompeiu : ¬ HasPompeiuProperty (Metric.ball (0 : Euc 2) 1)`, proved directly
     by combining `unitDisk_isSchifferOverdetermined`, `unitDisk_green_second_id_of_fderivWithin`,
     and `S2GreenAndSpectral.schiffer_implies_not_pompeiu_of_green` under the intrinsic
     `HasFDerivWithinAt u 0 (closure Ω) x` boundary-gradient formulation.

## References
- J. B. van den Berg & J.-P. Lessard, *Rigorous Numerics in Dynamics*,
  Notices of the American Mathematical Society 62(9) (2015), 1057–1061.
- F. Wang, K. Mischaikow, M. Gameiro, *A Lean 4 Framework for the Radii Polynomial Method*,
  `arXiv:2610.02335` (Oct 2026).
- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu
  and Schiffer conjectures*, `arXiv:2608.01579` (Aug 2026).
- G. N. Watson, *A Treatise on the Theory of Bessel Functions* (2nd ed., Cambridge Univ. Press,
  1944).
- D. Pompeiu, *Sur certains systèmes d'équations linéaires et sur une propriété intégrale des
  fonctions de plusieurs variables*, C. R. Acad. Sci. Paris 188 (1929), 1138–1139.
- L. Chakalov, *Sur un problème de D. Pompeiu*, Annuaire Univ. Sofia Fac. Phys.-Math. 40 (1944),
  1–14 (disk counterexample `J_1(kR) = 0`).

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Part I: Weighted Banach Sequence Algebra `WeightedL1 ν` -/

/--
Exponentially weighted complex Banach sequence space `ℓ¹_ν(ℕ, ℂ)` with weight `ν : ℝ`,
constructed isometrically via Mathlib's complete `lp (fun _ : ℕ => ℂ) 1` under the scaling
`b_k = ν^k * a_k`. For `0 < ν` (in particular `1 ≤ ν`), the norm equals `∑' k, ‖a.coeff k‖ * ν^k`.
-/
def WeightedL1 (_ν : ℝ) : Type := lp (fun _ : ℕ => ℂ) 1

namespace WeightedL1

noncomputable instance instNormedAddCommGroup (ν : ℝ) : NormedAddCommGroup (WeightedL1 ν) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℕ => ℂ) 1))

noncomputable instance instNormedSpaceComplex (ν : ℝ) : NormedSpace ℂ (WeightedL1 ν) :=
  inferInstanceAs (NormedSpace ℂ (lp (fun _ : ℕ => ℂ) 1))

noncomputable instance instNormedSpaceReal (ν : ℝ) : NormedSpace ℝ (WeightedL1 ν) :=
  inferInstanceAs (NormedSpace ℝ (lp (fun _ : ℕ => ℂ) 1))

instance instIsScalarTower (ν : ℝ) : IsScalarTower ℝ ℂ (WeightedL1 ν) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (lp (fun _ : ℕ => ℂ) 1))

instance instCompleteSpace (ν : ℝ) : CompleteSpace (WeightedL1 ν) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : ℕ => ℂ) 1))

/-- Underlying `ℓ¹(ℕ, ℂ)` element `k ↦ ν^k * a_k`. -/
def toLp {ν : ℝ} (a : WeightedL1 ν) : lp (fun _ : ℕ => ℂ) 1 := a

/-- Constructor from an `ℓ¹(ℕ, ℂ)` element. -/
def ofLp {ν : ℝ} (b : lp (fun _ : ℕ => ℂ) 1) : WeightedL1 ν := b

@[simp] lemma toLp_ofLp {ν : ℝ} (b : lp (fun _ : ℕ => ℂ) 1) : (ofLp (ν := ν) b).toLp = b := rfl
@[simp] lemma ofLp_toLp {ν : ℝ} (a : WeightedL1 ν) : ofLp a.toLp = a := rfl

lemma norm_eq_toLp_norm {ν : ℝ} (a : WeightedL1 ν) : ‖a‖ = ‖a.toLp‖ := rfl

/-- The `k`-th power-series / Fourier coefficient `a_k = ν^(-k) * b_k`. -/
noncomputable def coeff {ν : ℝ} (a : WeightedL1 ν) (k : ℕ) : ℂ :=
  ((ν : ℂ) ^ k)⁻¹ * a.toLp k

private lemma lp1_summable_norm (b : lp (fun _ : ℕ => ℂ) 1) :
    Summable (fun k : ℕ => ‖b k‖) := by
  have h := (lp.memℓp b).summable (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)
  simpa using h

private lemma lp1_norm_eq_tsum (b : lp (fun _ : ℕ => ℂ) 1) :
    ‖b‖ = ∑' k : ℕ, ‖b k‖ := by
  have h := lp.norm_eq_tsum_rpow (p := (1 : ENNReal)) (by norm_num) b
  simpa using h

private lemma memℓp_one_of_summable_norm {f : ℕ → ℂ} (hf : Summable (fun k : ℕ => ‖f k‖)) :
    Memℓp f 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simpa using hf

lemma norm_toLp_apply_eq {ν : ℝ} (hν : 0 < ν) (a : WeightedL1 ν) (k : ℕ) :
    ‖a.toLp k‖ = ‖a.coeff k‖ * ν ^ k := by
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hpow : (ν : ℂ) ^ k ≠ 0 := pow_ne_zero k hνc
  have hnorm_pow : ‖((ν : ℂ) ^ k)⁻¹‖ = (ν ^ k)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
  simp only [coeff, norm_mul, hnorm_pow]
  have hpos : (0 : ℝ) < ν ^ k := pow_pos hν k
  field_simp [hpos.ne']

/-- Every `a : WeightedL1 ν` (`0 < ν`) has summable weighted norms `∑' k, ‖a.coeff k‖ * ν^k`. -/
theorem summable_weighted {ν : ℝ} (hν : 0 < ν) (a : WeightedL1 ν) :
    Summable (fun k : ℕ => ‖a.coeff k‖ * ν ^ k) := by
  have h := lp1_summable_norm a.toLp
  refine h.congr fun k => norm_toLp_apply_eq hν a k

/-- Exact weighted `ℓ¹_ν` norm identity `‖a‖ = ∑' k, ‖a.coeff k‖ * ν^k` for `0 < ν`. -/
theorem norm_eq_tsum_weighted {ν : ℝ} (hν : 0 < ν) (a : WeightedL1 ν) :
    ‖a‖ = ∑' k : ℕ, ‖a.coeff k‖ * ν ^ k := by
  rw [norm_eq_toLp_norm, lp1_norm_eq_tsum]
  exact tsum_congr fun k => norm_toLp_apply_eq hν a k

/-- Constructor of `WeightedL1 ν` from a coefficient sequence with summable weighted `ℓ¹_ν` norm. -/
noncomputable def ofCoeff {ν : ℝ} (hν : 0 < ν) (c : ℕ → ℂ)
    (hc : Summable (fun k : ℕ => ‖c k‖ * ν ^ k)) : WeightedL1 ν :=
  ofLp ⟨fun k => (ν : ℂ) ^ k * c k, memℓp_one_of_summable_norm <| by
    refine hc.congr fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν, mul_comm]⟩

@[simp]
theorem coeff_ofCoeff {ν : ℝ} (hν : 0 < ν) (c : ℕ → ℂ)
    (hc : Summable (fun k : ℕ => ‖c k‖ * ν ^ k)) (k : ℕ) :
    (ofCoeff hν c hc).coeff k = c k := by
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hpow : (ν : ℂ) ^ k ≠ 0 := pow_ne_zero k hνc
  change ((ν : ℂ) ^ k)⁻¹ * ((ν : ℂ) ^ k * c k) = c k
  rw [← mul_assoc, inv_mul_cancel₀ hpow, one_mul]

/-- Coefficient extensionality for `WeightedL1 ν` (`0 < ν`). -/
theorem ext_coeff {ν : ℝ} (hν : 0 < ν) {a b : WeightedL1 ν}
    (h : ∀ k : ℕ, a.coeff k = b.coeff k) : a = b := by
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  apply Subtype.ext
  funext k
  have hk := h k
  simp only [coeff] at hk
  have hpow : (ν : ℂ) ^ k ≠ 0 := pow_ne_zero k hνc
  have hmul := congrArg (fun z : ℂ => (ν : ℂ) ^ k * z) hk
  simpa [← mul_assoc, mul_inv_cancel₀ hpow] using hmul

@[simp]
theorem coeff_zero {ν : ℝ} (k : ℕ) : (0 : WeightedL1 ν).coeff k = 0 := by
  change ((ν : ℂ) ^ k)⁻¹ * (0 : lp (fun _ : ℕ => ℂ) 1) k = 0
  simp

@[simp]
theorem coeff_add {ν : ℝ} (a b : WeightedL1 ν) (k : ℕ) :
    (a + b).coeff k = a.coeff k + b.coeff k := by
  change ((ν : ℂ) ^ k)⁻¹ * (a.toLp + b.toLp) k =
    ((ν : ℂ) ^ k)⁻¹ * a.toLp k + ((ν : ℂ) ^ k)⁻¹ * b.toLp k
  simp [mul_add]

@[simp]
theorem coeff_neg {ν : ℝ} (a : WeightedL1 ν) (k : ℕ) :
    (-a).coeff k = -(a.coeff k) := by
  change ((ν : ℂ) ^ k)⁻¹ * (-a.toLp) k = -(((ν : ℂ) ^ k)⁻¹ * a.toLp k)
  simp

@[simp]
theorem coeff_sub {ν : ℝ} (a b : WeightedL1 ν) (k : ℕ) :
    (a - b).coeff k = a.coeff k - b.coeff k := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

@[simp]
theorem coeff_smul {ν : ℝ} (c : ℂ) (a : WeightedL1 ν) (k : ℕ) :
    (c • a).coeff k = c * a.coeff k := by
  change ((ν : ℂ) ^ k)⁻¹ * (c • a.toLp) k = c * (((ν : ℂ) ^ k)⁻¹ * a.toLp k)
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem coeff_smul_real {ν : ℝ} (r : ℝ) (a : WeightedL1 ν) (k : ℕ) :
    (r • a).coeff k = (r : ℂ) * a.coeff k := by
  change ((ν : ℂ) ^ k)⁻¹ * (r • a.toLp) k = (r : ℂ) * (((ν : ℂ) ^ k)⁻¹ * a.toLp k)
  simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]
  ring

/-- Every weighted term is bounded by the full `WeightedL1 ν` norm. -/
theorem norm_coeff_mul_pow_le {ν : ℝ} (hν : 0 < ν) (a : WeightedL1 ν) (k : ℕ) :
    ‖a.coeff k‖ * ν ^ k ≤ ‖a‖ := by
  rw [norm_eq_tsum_weighted hν a]
  exact le_tsum (summable_weighted hν a) k fun j _ =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hν.le j)

/-! ### Cauchy Convolution Product & Banach Algebra Submultiplicativity -/

private noncomputable def cauchySeq (x y : lp (fun _ : ℕ => ℂ) 1) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), x k * y (n - k)

private lemma cauchySeq_eq_antidiagonal (x y : lp (fun _ : ℕ => ℂ) 1) (n : ℕ) :
    cauchySeq x y n = ∑ kl ∈ Finset.antidiagonal n, x kl.1 * y kl.2 := by
  unfold cauchySeq
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => x i * y j) n).symm

private lemma summable_antidiagonal_norm_mul (x y : lp (fun _ : ℕ => ℂ) 1) :
    Summable (fun n : ℕ => ∑ kl ∈ Finset.antidiagonal n, ‖x kl.1‖ * ‖y kl.2‖) := by
  have hx : Summable (fun k : ℕ => ‖x k‖) := lp1_summable_norm x
  have hy : Summable (fun k : ℕ => ‖y k‖) := lp1_summable_norm y
  have hprod : Summable (fun p : ℕ × ℕ => ‖x p.1‖ * ‖y p.2‖) :=
    hx.mul_of_nonneg hy (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hsig : Summable (fun s : Σ n : ℕ, {kl : ℕ × ℕ // kl ∈ Finset.antidiagonal n} =>
      ‖x s.2.1.1‖ * ‖y s.2.1.2‖) := by
    let e : (Σ n : ℕ, {kl : ℕ × ℕ // kl ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
      { toFun := fun s => s.2.1
        invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨n, ⟨⟨i, j⟩, hij⟩⟩ => by
          have hsum : i + j = n := Finset.mem_antidiagonal.mp hij
          subst hsum
          rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact hprod.comp_injective e.injective
  have htsum_sig : Summable (fun n : ℕ =>
      ∑' kl : {kl : ℕ × ℕ // kl ∈ Finset.antidiagonal n}, ‖x kl.1.1‖ * ‖y kl.1.2‖) :=
    hsig.sigma
  refine htsum_sig.congr fun n => ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort (Finset.antidiagonal n) (fun kl => ‖x kl.1‖ * ‖y kl.2‖)

private lemma memℓp_cauchySeq (x y : lp (fun _ : ℕ => ℂ) 1) :
    Memℓp (cauchySeq x y) 1 := by
  refine memℓp_one_of_summable_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_antidiagonal_norm_mul x y)
  rw [cauchySeq_eq_antidiagonal]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun kl _ => ?_
  rw [norm_mul]

/--
Cauchy convolution product on `WeightedL1 ν`:
for `0 < ν`, `(cauchyMul a b).coeff n = ∑ k ∈ Finset.range (n + 1), a.coeff k * b.coeff (n - k)`.
-/
noncomputable def cauchyMul {ν : ℝ} (a b : WeightedL1 ν) : WeightedL1 ν :=
  ofLp ⟨cauchySeq a.toLp b.toLp, memℓp_cauchySeq a.toLp b.toLp⟩

/-- Exact Cauchy product coefficient formula for `0 < ν`. -/
theorem coeff_cauchyMul {ν : ℝ} (hν : 0 < ν) (a b : WeightedL1 ν) (n : ℕ) :
    (cauchyMul a b).coeff n = ∑ k ∈ Finset.range (n + 1), a.coeff k * b.coeff (n - k) := by
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  change ((ν : ℂ) ^ n)⁻¹ * (∑ k ∈ Finset.range (n + 1), a.toLp k * b.toLp (n - k)) =
    ∑ k ∈ Finset.range (n + 1), (((ν : ℂ) ^ k)⁻¹ * a.toLp k) * (((ν : ℂ) ^ (n - k))⁻¹ * b.toLp (n - k))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : (ν : ℂ) ^ n = (ν : ℂ) ^ k * (ν : ℂ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hpow, mul_inv]
  ring

/--
**Banach Algebra Submultiplicativity (`norm_cauchyMul_le`)**:
`‖cauchyMul a b‖ ≤ ‖a‖ * ‖b‖` for all `a b : WeightedL1 ν`.
-/
theorem norm_cauchyMul_le {ν : ℝ} (a b : WeightedL1 ν) :
    ‖cauchyMul a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq_toLp_norm, lp1_norm_eq_tsum, norm_eq_toLp_norm, lp1_norm_eq_tsum,
    norm_eq_toLp_norm, lp1_norm_eq_tsum]
  have hx : Summable (fun k : ℕ => ‖‖a.toLp k‖‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using lp1_summable_norm a.toLp
  have hy : Summable (fun k : ℕ => ‖‖b.toLp k‖‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using lp1_summable_norm b.toLp
  have hmul :
      (∑' k : ℕ, ‖a.toLp k‖) * (∑' k : ℕ, ‖b.toLp k‖) =
        ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, ‖a.toLp kl.1‖ * ‖b.toLp kl.2‖ :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx hy
  rw [hmul]
  refine tsum_le_tsum (fun n => ?_) (lp1_summable_norm (cauchyMul a b).toLp)
    (summable_antidiagonal_norm_mul a.toLp b.toLp)
  change ‖cauchySeq a.toLp b.toLp n‖ ≤ ∑ kl ∈ Finset.antidiagonal n, ‖a.toLp kl.1‖ * ‖b.toLp kl.2‖
  rw [cauchySeq_eq_antidiagonal]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun kl _ => ?_
  rw [norm_mul]

/-- Commutativity of the Cauchy convolution product on `WeightedL1 ν`. -/
theorem cauchyMul_comm {ν : ℝ} (a b : WeightedL1 ν) :
    cauchyMul a b = cauchyMul b a := by
  apply Subtype.ext
  funext n
  change cauchySeq a.toLp b.toLp n = cauchySeq b.toLp a.toLp n
  rw [cauchySeq_eq_antidiagonal, cauchySeq_eq_antidiagonal, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun kl _ => mul_comm _ _

/-- Associativity of the Cauchy convolution product on `WeightedL1 ν`. -/
theorem cauchyMul_assoc {ν : ℝ} (a b c : WeightedL1 ν) :
    cauchyMul (cauchyMul a b) c = cauchyMul a (cauchyMul b c) := by
  apply Subtype.ext
  funext n
  change cauchySeq (cauchyMul a b).toLp c.toLp n = cauchySeq a.toLp (cauchyMul b c).toLp n
  simp only [cauchySeq_eq_antidiagonal]
  have hlhs :
      (∑ kl ∈ Finset.antidiagonal n, (∑ ij ∈ Finset.antidiagonal kl.1, a.toLp ij.1 * b.toLp ij.2) * c.toLp kl.2) =
      ∑ kl ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal kl.1, a.toLp ij.1 * b.toLp ij.2 * c.toLp kl.2 :=
    Finset.sum_congr rfl fun kl _ => Finset.sum_mul _ _ _
  have hrhs :
      (∑ kl ∈ Finset.antidiagonal n, a.toLp kl.1 * ∑ ij ∈ Finset.antidiagonal kl.2, b.toLp ij.1 * c.toLp ij.2) =
      ∑ kl ∈ Finset.antidiagonal n, ∑ ij ∈ Finset.antidiagonal kl.2, a.toLp kl.1 * (b.toLp ij.1 * c.toLp ij.2) :=
    Finset.sum_congr rfl fun kl _ => Finset.mul_sum _ _ _
  change (∑ kl ∈ Finset.antidiagonal n, cauchySeq a.toLp b.toLp kl.1 * c.toLp kl.2) =
    ∑ kl ∈ Finset.antidiagonal n, a.toLp kl.1 * cauchySeq b.toLp c.toLp kl.2
  simp only [cauchySeq_eq_antidiagonal]
  rw [hlhs, hrhs]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    rcases hx with ⟨h1, h2⟩
    exact ⟨by omega, trivial⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at heq
    rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    apply Sigma.ext
    · exact Prod.ext (by omega) h4
    · exact heq_of_eq (Prod.ext h1 h3)
  · intro y hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    refine ⟨⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · apply Sigma.ext
      · exact Prod.ext rfl hy.2
      · exact heq_of_eq rfl
  · intro x _
    exact mul_assoc _ _ _

/-- Multiplicative identity `1 = (1, 0, 0, ...)` in `WeightedL1 ν` with `‖cauchyOne‖ = 1`. -/
def cauchyOne (ν : ℝ) : WeightedL1 ν :=
  ofLp ⟨fun k => if k = 0 then (1 : ℂ) else 0, memℓp_one_of_summable_norm <| by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [hk0]⟩

@[simp]
theorem coeff_cauchyOne (ν : ℝ) (k : ℕ) :
    (cauchyOne ν).coeff k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    change ((ν : ℂ) ^ 0)⁻¹ * (if (0 : ℕ) = 0 then (1 : ℂ) else 0) = if (0 : ℕ) = 0 then 1 else 0
    simp
  · change ((ν : ℂ) ^ k)⁻¹ * (if k = 0 then (1 : ℂ) else 0) = if k = 0 then 1 else 0
    simp [hk]

@[simp]
theorem norm_cauchyOne (ν : ℝ) : ‖cauchyOne ν‖ = 1 := by
  rw [norm_eq_toLp_norm, lp1_norm_eq_tsum]
  rw [tsum_eq_single 0]
  · change ‖if (0 : ℕ) = 0 then (1 : ℂ) else 0‖ = 1
    simp
  · intro k hk
    change ‖if k = 0 then (1 : ℂ) else 0‖ = 0
    simp [hk]

theorem cauchyMul_one {ν : ℝ} (a : WeightedL1 ν) :
    cauchyMul a (cauchyOne ν) = a := by
  apply Subtype.ext
  funext n
  change ∑ k ∈ Finset.range (n + 1), a.toLp k * (if n - k = 0 then (1 : ℂ) else 0) = a.toLp n
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    have hsub : n - k ≠ 0 := by omega
    simp [hsub]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

theorem one_cauchyMul {ν : ℝ} (a : WeightedL1 ν) :
    cauchyMul (cauchyOne ν) a = a := by
  rw [cauchyMul_comm, cauchyMul_one]

/-! ### Power-Series Analyticity Bridge (`evalSeries`) -/

/-- Complex power series `z ↦ ∑' k, a.coeff k * z ^ k` associated to `a : WeightedL1 ν`. -/
noncomputable def evalSeries {ν : ℝ} (a : WeightedL1 ν) (z : ℂ) : ℂ :=
  ∑' k : ℕ, a.coeff k * z ^ k

/-- Absolute summability of `evalSeries a z` on the closed disk `‖z‖ ≤ ν`. -/
theorem evalSeries_summable_norm {ν : ℝ} (hν : 0 < ν) (a : WeightedL1 ν) {z : ℂ}
    (hz : ‖z‖ ≤ ν) :
    Summable (fun k : ℕ => ‖a.coeff k * z ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_weighted hν a)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)

/-- Summability of `evalSeries a z` on the closed disk `‖z‖ ≤ ν`. -/
theorem evalSeries_summable {ν : ℝ} (hν : 0 < ν) (a : WeightedL1 ν) {z : ℂ}
    (hz : ‖z‖ ≤ ν) :
    Summable (fun k : ℕ => a.coeff k * z ^ k) :=
  (evalSeries_summable_norm hν a hz).of_norm

/--
Supremum norm bound on the closed unit disk (`1 ≤ ν`):
`∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖evalSeries a z‖ ≤ ‖a‖`.
-/
theorem evalSeries_norm_le {ν : ℝ} (hν : 1 ≤ ν) (a : WeightedL1 ν) {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    ‖evalSeries a z‖ ≤ ‖a‖ := by
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hzν : ‖z‖ ≤ ν := le_trans hz1 hν
  rw [evalSeries, norm_eq_tsum_weighted hν_pos a]
  calc
    ‖∑' k : ℕ, a.coeff k * z ^ k‖
        ≤ ∑' k : ℕ, ‖a.coeff k * z ^ k‖ :=
          norm_tsum_le_tsum_norm (evalSeries_summable_norm hν_pos a hzν)
    _ ≤ ∑' k : ℕ, ‖a.coeff k‖ * ν ^ k := by
          refine tsum_le_tsum (fun k => ?_) (evalSeries_summable_norm hν_pos a hzν)
            (summable_weighted hν_pos a)
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzν k) (norm_nonneg _)

/-- Evaluation homomorphism: Cauchy multiplication maps to pointwise multiplication on `‖z‖ ≤ ν`. -/
theorem evalSeries_cauchyMul {ν : ℝ} (hν : 0 < ν) (a b : WeightedL1 ν) {z : ℂ}
    (hz : ‖z‖ ≤ ν) :
    evalSeries (cauchyMul a b) z = evalSeries a z * evalSeries b z := by
  unfold evalSeries
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (evalSeries_summable_norm hν a hz) (evalSeries_summable_norm hν b hz)]
  refine tsum_congr fun n => ?_
  rw [coeff_cauchyMul hν a b n, Finset.sum_mul,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.coeff i * b.coeff j * z ^ n) n]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [← hsum, pow_add]
  ring

private lemma norm_ofScalars_le {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : ℕ → 𝕜) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars 𝕜 c n‖ ≤ ‖c n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun m => ?_
  change ‖c n • (ContinuousMultilinearMap.mkPiAlgebraFin 𝕜 n 𝕜 m)‖ ≤ ‖c n‖ * ∏ i : Fin n, ‖m i‖
  rw [norm_smul, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have hprod : ‖∏ i : Fin n, m i‖ = ∏ i : Fin n, ‖m i‖ := norm_prod _ _
  rw [hprod]

/--
**Power-Series Analyticity Bridge (`evalSeries_analyticOnNhd_closedBall`)**:
For any decay weight `1 < ν` and any `a : WeightedL1 ν`, the power series `evalSeries a`
has radius of convergence at least `ν > 1` and is therefore complex analytic across the
entire closed unit disk: `AnalyticOnNhd ℂ (evalSeries a) (Metric.closedBall (0 : ℂ) 1)`.
-/
theorem evalSeries_analyticOnNhd_closedBall {ν : ℝ} (hν : 1 < ν) (a : WeightedL1 ν) :
    AnalyticOnNhd ℂ (evalSeries a) (Metric.closedBall (0 : ℂ) 1) := by
  have hν_pos : 0 < ν := lt_trans zero_lt_one hν
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a.coeff
  let r : NNReal := ⟨ν, hν_pos.le⟩
  have hr_sum : Summable (fun n : ℕ => ‖p n‖ * (r : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg n))
      (fun n => mul_le_mul_of_nonneg_right (norm_ofScalars_le a.coeff n) (pow_nonneg r.coe_nonneg n))
      (summable_weighted hν_pos a)
  have hr_le : (r : ENNReal) ≤ p.radius := p.le_radius_of_summable hr_sum
  have hr_pos : (0 : ENNReal) < (r : ENNReal) := ENNReal.coe_pos.mpr hν_pos
  have hfps : HasFPowerSeriesOnBall (evalSeries a) p 0 (r : ENNReal) :=
    { r_le := hr_le
      r_pos := hr_pos
      hasSum := fun {y} hy => by
        rw [EMetric.mem_ball, edist_zero_right] at hy
        have hy_lt : ‖y‖ < ν := by
          have h1 : ‖y‖₊ < r := ENNReal.coe_lt_coe.mp hy
          exact_mod_cast h1
        have hs : HasSum (fun n : ℕ => a.coeff n * y ^ n) (evalSeries a y) :=
          (evalSeries_summable hν_pos a hy_lt.le).hasSum
        rw [zero_add]
        refine hs.congr_fun fun n => ?_
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hanal_ball : AnalyticOnNhd ℂ (evalSeries a) (EMetric.ball (0 : ℂ) (r : ENNReal)) :=
    hfps.analyticOnNhd
  refine hanal_ball.mono fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [EMetric.mem_ball, edist_zero_right]
  have hlt : ‖z‖₊ < r := by
    change ‖z‖ < ν
    exact lt_of_le_of_lt hz hν
  exact ENNReal.coe_lt_coe.mpr hlt

end WeightedL1

/-! ## Part II: Unconditional Unit-Disk Schiffer & Non-Pompeiu Witness -/

section EntireBesselPowerSeries

private lemma norm_ofScalars_real_le (c : ℕ → ℝ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℝ c n‖ ≤ ‖c n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun m => ?_
  change ‖c n • (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ m)‖ ≤ ‖c n‖ * ∏ i : Fin n, ‖m i‖
  rw [norm_smul, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have hprod : ‖∏ i : Fin n, m i‖ = ∏ i : Fin n, ‖m i‖ := norm_prod _ _
  rw [hprod]

private lemma summable_real_power_of_dom (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m)) (t : ℝ) :
    Summable (fun m : ℕ => c m * t ^ m) := by
  refine Summable.of_norm ?_
  refine (hc ‖t‖ (norm_nonneg t)).congr fun m => ?_
  rw [norm_mul, norm_pow]

private lemma contDiff_real_power_series (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m)) :
    ContDiff ℝ ⊤ (fun t : ℝ => ∑' m : ℕ, c m * t ^ m) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    refine p.le_radius_of_summable ?_
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg m))
      (fun m => mul_le_mul_of_nonneg_right (norm_ofScalars_real_le c m) (pow_nonneg r.coe_nonneg m))
      (hc r r.coe_nonneg)
  have hfps : HasFPowerSeriesOnBall (fun t : ℝ => ∑' m : ℕ, c m * t ^ m) p 0 ⊤ :=
    { r_le := hrad.symm.le
      r_pos := ENNReal.zero_lt_top
      hasSum := fun {y} _ => by
        have hs : HasSum (fun m : ℕ => c m * y ^ m) (∑' m : ℕ, c m * y ^ m) :=
          (summable_real_power_of_dom c hc y).hasSum
        rw [zero_add]
        refine hs.congr_fun fun m => ?_
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hball_univ : EMetric.ball (0 : ℝ) ⊤ = Set.univ := by
    ext y
    simp [EMetric.mem_ball, edist_lt_top]
  have hanal : AnalyticOnNhd ℝ (fun t : ℝ => ∑' m : ℕ, c m * t ^ m) Set.univ := by
    simpa [hball_univ] using hfps.analyticOnNhd
  exact hanal.contDiff

private lemma hasDerivAt_real_power_series (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m))
    (hc' : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖((m + 1 : ℕ) : ℝ) * c (m + 1)‖ * R ^ m))
    (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∑' m : ℕ, c m * t ^ m)
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * t₀ ^ m) t₀ := by
  let s : Set ℝ := Metric.ball t₀ 1
  set R : ℝ := ‖t₀‖ + 1
  have hR : 0 ≤ R := by positivity
  let F : ℕ → ℝ → ℝ := fun N t => ∑ m ∈ Finset.range (N + 1), c m * t ^ m
  let F' : ℕ → ℝ → ℝ := fun N t => ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) * c (m + 1) * t ^ m
  let g' : ℝ → ℝ := fun t => ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * c (m + 1) * t ^ m
  have hF_deriv : ∀ N : ℕ, ∀ t : ℝ, HasDerivAt (F N) (F' N t) t := by
    intro N t
    have hsum : HasDerivAt (F N)
        (∑ m ∈ Finset.range (N + 1), c m * ((m : ℝ) * t ^ (m - 1))) t := by
      simpa [F] using HasDerivAt.sum (u := Finset.range (N + 1))
        (A := fun m x => c m * x ^ m) (A' := fun m => c m * ((m : ℝ) * t ^ (m - 1))) (x := t)
        fun m _ => (hasDerivAt_pow m t).const_mul (c m)
    convert hsum using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hF_tendsto : ∀ t ∈ s, Tendsto (fun N => F N t) atTop (𝓝 (∑' m : ℕ, c m * t ^ m)) := by
    intro t _
    have hs : HasSum (fun m : ℕ => c m * t ^ m) (∑' m : ℕ, c m * t ^ m) :=
      (summable_real_power_of_dom c hc t).hasSum
    exact hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hF'_unif : TendstoUniformlyOn F' g' atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let u : ℕ → ℝ := fun m => ‖((m + 1 : ℕ) : ℝ) * c (m + 1)‖ * R ^ m
    have hu : Summable u := hc' R hR
    have htail_zero : Tendsto (fun N : ℕ => ∑' k : ℕ, u (k + N)) atTop (𝓝 0) := by
      have hsub : (fun N : ℕ => ∑' k : ℕ, u (k + N)) =
          fun N : ℕ => (∑' m : ℕ, u m) - ∑ m ∈ Finset.range N, u m := by
        ext N
        linarith [sum_add_tsum_nat_add N hu]
      rw [hsub]
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' m : ℕ, u m)).sub hu.hasSum.tendsto_sum_nat
    have hEv : ∀ᶠ N : ℕ in atTop, ∑' k : ℕ, u (k + N) < ε :=
      htail_zero.eventually (Iio_mem_nhds hε)
    filter_upwards [hEv] with N hN t ht
    have ht_norm : ‖t‖ ≤ R := by
      rw [Metric.mem_ball, dist_eq_norm] at ht
      have h1 : ‖t‖ - ‖t₀‖ ≤ ‖t - t₀‖ := norm_sub_norm_le t t₀
      dsimp only [R]
      linarith
    have hg'_sum : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * c (m + 1) * t ^ m) :=
      summable_real_power_of_dom (fun m => ((m + 1 : ℕ) : ℝ) * c (m + 1)) hc' t
    have hdiff : g' t - F' N t = ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N) := by
      dsimp only [g', F']
      linarith [sum_add_tsum_nat_add N hg'_sum]
    rw [dist_eq_norm, hdiff]
    have hsum_shift : Summable (fun k : ℕ => ‖((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N)‖) := by
      refine (hu.comp_injective (add_left_injective N)).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun k => ?_
      dsimp only [Function.comp_apply, u]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht_norm (k + N)) (norm_nonneg _)
    calc
      ‖∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N)‖
          ≤ ∑' k : ℕ, ‖((k + N + 1 : ℕ) : ℝ) * c (k + N + 1) * t ^ (k + N)‖ :=
            norm_tsum_le_tsum_norm hsum_shift
      _ ≤ ∑' k : ℕ, u (k + N) := by
            refine tsum_le_tsum (fun k => ?_) hsum_shift (hu.comp_injective (add_left_injective N))
            dsimp only [u]
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht_norm (k + N))
              (norm_nonneg _)
      _ < ε := hN
  exact hasDerivAt_of_tendstoLocallyUniformlyOn Metric.isOpen_ball
    hF'_unif.tendstoLocallyUniformlyOn (Eventually.of_forall fun N t _ => hF_deriv N t)
    hF_tendsto (Metric.mem_ball_self zero_lt_one)

/-- Coefficient `(-1)^m / ((m!)^2 * 4^m)` of the entire radial Bessel series `j0Sq`. -/
noncomputable def j0SqCoeff (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2 * (4 : ℝ) ^ m)

/-- Entire real-analytic radial Bessel function `j0Sq t = ∑' m, (-1)^m / ((m!)^2 * 4^m) * t^m`,
    satisfying `j0Sq (r^2) = J_0(r)` everywhere without singularity at `r = 0`. -/
noncomputable def j0Sq (t : ℝ) : ℝ :=
  ∑' m : ℕ, j0SqCoeff m * t ^ m

/-- Coefficient `(-1)^m / (m! * (m+1)! * 4^m)` of `j1DivR`. -/
noncomputable def j1DivRCoeff (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ) * (4 : ℝ) ^ m)

/-- Entire real-analytic function `j1DivR t = ∑' m, (-1)^m / (m! * (m+1)! * 4^m) * t^m`,
    satisfying `(r / 2) * j1DivR (r^2) = J_1(r)` everywhere. -/
noncomputable def j1DivR (t : ℝ) : ℝ :=
  ∑' m : ℕ, j1DivRCoeff m * t ^ m

private lemma abs_j0SqCoeff_le (m : ℕ) :
    ‖j0SqCoeff m‖ ≤ 1 / (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_ge : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
  have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hden_pos : (0 : ℝ) < (m.factorial : ℝ) ^ 2 * (4 : ℝ) ^ m := by positivity
  rw [j0SqCoeff, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_left zero_le_one hm_pos ?_
  calc
    (m.factorial : ℝ) = (m.factorial : ℝ) * 1 * 1 := by ring
    _ ≤ (m.factorial : ℝ) * (m.factorial : ℝ) * (4 : ℝ) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm_ge hm_pos.le) h4_ge zero_le_one (by positivity)
    _ = (m.factorial : ℝ) ^ 2 * (4 : ℝ) ^ m := by ring

private lemma abs_j1DivRCoeff_le (m : ℕ) :
    ‖j1DivRCoeff m‖ ≤ 1 / (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm1_ge : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 1))
  have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hden_pos : (0 : ℝ) < (m.factorial : ℝ) * ((m + 1).factorial : ℝ) * (4 : ℝ) ^ m := by positivity
  rw [j1DivRCoeff, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_left zero_le_one hm_pos ?_
  calc
    (m.factorial : ℝ) = (m.factorial : ℝ) * 1 * 1 := by ring
    _ ≤ (m.factorial : ℝ) * ((m + 1).factorial : ℝ) * (4 : ℝ) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm1_ge hm_pos.le) h4_ge zero_le_one (by positivity)

private lemma j0SqCoeff_succ_mul (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * j0SqCoeff (m + 1) = -(1 / 4 : ℝ) * j1DivRCoeff m := by
  unfold j0SqCoeff j1DivRCoeff
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  rw [pow_succ (-1 : ℝ), pow_succ (4 : ℝ), hfac]
  field_simp [hm_pos.ne', hm1_pos.ne', h4_pos.ne']
  ring

private lemma summable_j0SqCoeff_dom (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => ‖j0SqCoeff m‖ * R ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR m))
    (fun m => ?_) (Real.summable_pow_div_factorial R)
  have h := mul_le_mul_of_nonneg_right (abs_j0SqCoeff_le m) (pow_nonneg hR m)
  simpa [one_div, div_eq_inv_mul] using h

private lemma summable_j1DivRCoeff_dom (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => ‖j1DivRCoeff m‖ * R ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR m))
    (fun m => ?_) (Real.summable_pow_div_factorial R)
  have h := mul_le_mul_of_nonneg_right (abs_j1DivRCoeff_le m) (pow_nonneg hR m)
  simpa [one_div, div_eq_inv_mul] using h

private lemma summable_j0SqCoeff_deriv_dom (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => ‖((m + 1 : ℕ) : ℝ) * j0SqCoeff (m + 1)‖ * R ^ m) := by
  have h := (summable_j1DivRCoeff_dom R hR).mul_left (1 / 4 : ℝ)
  refine h.congr fun m => ?_
  simp only [j0SqCoeff_succ_mul, norm_mul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), mul_assoc]

private lemma summable_j1DivRCoeff_deriv_dom (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => ‖((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1)‖ * R ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR m))
    (fun m => ?_) (Real.summable_pow_div_factorial R)
  have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2_ge : (1 : ℝ) ≤ ((m + 2).factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (m + 2))
  have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have hbound : ‖((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1)‖ ≤ 1 / (m.factorial : ℝ) := by
    unfold j1DivRCoeff
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hm1_pos, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ) * ((m + 1 + 1).factorial : ℝ) * (4 : ℝ) ^ (m + 1)),
      hfac]
    have hcancel :
        ((m + 1 : ℕ) : ℝ) * (1 / (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) * ((m + 1 + 1).factorial : ℝ) * (4 : ℝ) ^ (m + 1))) =
        1 / ((m.factorial : ℝ) * ((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 1)) := by
      have hpos2 : (0 : ℝ) < ((m + 2).factorial : ℝ) := lt_of_lt_of_le zero_lt_one hm2_ge
      have hpos4 : (0 : ℝ) < (4 : ℝ) ^ (m + 1) := by positivity
      have hidx : m + 1 + 1 = m + 2 := rfl
      rw [hidx]
      field_simp [hm_pos.ne', hm1_pos.ne', hpos2.ne', hpos4.ne']
      ring
    rw [hcancel]
    refine div_le_div_of_nonneg_left zero_le_one hm_pos ?_
    calc
      (m.factorial : ℝ) = (m.factorial : ℝ) * 1 * 1 := by ring
      _ ≤ (m.factorial : ℝ) * ((m + 2).factorial : ℝ) * (4 : ℝ) ^ (m + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm2_ge hm_pos.le) h4_ge zero_le_one (by positivity)
  have h := mul_le_mul_of_nonneg_right hbound (pow_nonneg hR m)
  simpa [one_div, div_eq_inv_mul] using h

/-- Exact evaluation identity `j0Sq (r ^ 2) = besselJ 0 r` for all `r : ℝ`. -/
theorem j0Sq_sq (r : ℝ) : j0Sq (r ^ 2) = besselJ 0 r := by
  unfold j0Sq besselJ
  refine tsum_congr fun m => ?_
  unfold j0SqCoeff besselTerm
  have h0m : (0 + m : ℕ) = m := Nat.zero_add m
  have h2m : (0 + 2 * m : ℕ) = 2 * m := Nat.zero_add (2 * m)
  rw [h0m, h2m, div_pow, pow_mul, pow_mul]
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h4]
  ring

/-- Exact evaluation identity `(r / 2) * j1DivR (r ^ 2) = besselJ 1 r` for all `r : ℝ`. -/
theorem j1DivR_sq (r : ℝ) : (r / 2) * j1DivR (r ^ 2) = besselJ 1 r := by
  unfold j1DivR besselJ
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold j1DivRCoeff besselTerm
  have h1m : (1 + m : ℕ) = m + 1 := Nat.add_comm 1 m
  rw [h1m, pow_add, pow_one, div_pow, pow_mul, pow_mul]
  have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h4]
  ring

/-- `j0Sq` is infinitely differentiable (`ContDiff ℝ ⊤`) on all of `ℝ`. -/
theorem contDiff_j0Sq : ContDiff ℝ ⊤ j0Sq :=
  contDiff_real_power_series j0SqCoeff summable_j0SqCoeff_dom

/-- `j1DivR` is infinitely differentiable (`ContDiff ℝ ⊤`) on all of `ℝ`. -/
theorem contDiff_j1DivR : ContDiff ℝ ⊤ j1DivR :=
  contDiff_real_power_series j1DivRCoeff summable_j1DivRCoeff_dom

/-- Exact first derivative `j0Sq'(t) = -(1 / 4) * j1DivR(t)` for every `t : ℝ`. -/
theorem hasDerivAt_j0Sq (t : ℝ) : HasDerivAt j0Sq (-(1 / 4 : ℝ) * j1DivR t) t := by
  have h := hasDerivAt_real_power_series j0SqCoeff summable_j0SqCoeff_dom
    summable_j0SqCoeff_deriv_dom t
  convert h using 1
  unfold j1DivR
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [j0SqCoeff_succ_mul]
  ring

/-- Exact Bessel derivative identity `(besselJ 0)'(r) = -besselJ 1 r` for every `r : ℝ`. -/
theorem hasDerivAt_besselJ0 (r : ℝ) : HasDerivAt (besselJ 0) (-besselJ 1 r) r := by
  have hfun : besselJ 0 = fun x : ℝ => j0Sq (x ^ 2) := by
    ext x
    exact (j0Sq_sq x).symm
  rw [hfun]
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hcomp := (hasDerivAt_j0Sq (r ^ 2)).comp r hsq
  convert hcomp using 1
  rw [← j1DivR_sq r]
  ring

/--
**Singularity-Free Radial Bessel ODE for `j0Sq` (`j0Sq_ode`)**:
`∀ t : ℝ, 4 * t * deriv (deriv j0Sq) t + 4 * deriv j0Sq t + j0Sq t = 0`.
Holds globally on `ℝ` including at the origin `t = 0` with no `1/r` singularity.
-/
theorem j0Sq_ode (t : ℝ) :
    4 * t * deriv (deriv j0Sq) t + 4 * deriv j0Sq t + j0Sq t = 0 := by
  have hd1 : deriv j0Sq = fun s : ℝ => -(1 / 4 : ℝ) * j1DivR s := by
    ext s
    exact (hasDerivAt_j0Sq s).deriv
  have hj1_deriv : HasDerivAt j1DivR
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1) * t ^ m) t :=
    hasDerivAt_real_power_series j1DivRCoeff summable_j1DivRCoeff_dom
      summable_j1DivRCoeff_deriv_dom t
  have hd2 : deriv (deriv j0Sq) t =
      -(1 / 4 : ℝ) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1) * t ^ m := by
    rw [hd1]
    exact (hj1_deriv.const_mul (-(1 / 4 : ℝ))).deriv
  have hsum_j0 : Summable (fun m : ℕ => j0SqCoeff m * t ^ m) :=
    summable_real_power_of_dom j0SqCoeff summable_j0SqCoeff_dom t
  have hsum_j1 : Summable (fun m : ℕ => j1DivRCoeff m * t ^ m) :=
    summable_real_power_of_dom j1DivRCoeff summable_j1DivRCoeff_dom t
  have hsum_j1' : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1) * t ^ m) :=
    summable_real_power_of_dom (fun m => ((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1))
      summable_j1DivRCoeff_deriv_dom t
  have hsum_term1 : Summable (fun m : ℕ => -((m : ℝ) * j1DivRCoeff m * t ^ m)) := by
    rw [← summable_nat_add_iff 1]
    have h := (hsum_j1'.mul_left (-t))
    refine h.congr fun m => ?_
    rw [pow_succ]
    ring
  have hterm1 :
      4 * t * deriv (deriv j0Sq) t =
        ∑' m : ℕ, -((m : ℝ) * j1DivRCoeff m * t ^ m) := by
    rw [hd2]
    have h1 :
        4 * t * (-(1 / 4 : ℝ) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1) * t ^ m) =
        ∑' m : ℕ, -(((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1) * t ^ (m + 1)) := by
      have hmul :
          4 * t * (-(1 / 4 : ℝ) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1) * t ^ m) =
          (-t) * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * j1DivRCoeff (m + 1) * t ^ m := by ring
      rw [hmul, ← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [pow_succ]
      ring
    rw [h1, tsum_eq_zero_add hsum_term1]
    simp only [Nat.cast_zero, zero_mul, neg_zero, zero_add]
  have hterm2 : 4 * deriv j0Sq t = ∑' m : ℕ, -(j1DivRCoeff m * t ^ m) := by
    rw [hd1]
    have hmul : 4 * (-(1 / 4 : ℝ) * j1DivR t) = -j1DivR t := by ring
    rw [hmul, j1DivR, ← tsum_neg]
  rw [hterm1, hterm2, j0Sq, ← tsum_add hsum_term1 hsum_j1.neg,
    ← tsum_add (hsum_term1.add hsum_j1.neg) hsum_j0]
  have hzero : ∀ m : ℕ,
      -((m : ℝ) * j1DivRCoeff m * t ^ m) + -(j1DivRCoeff m * t ^ m) + j0SqCoeff m * t ^ m = 0 := by
    intro m
    unfold j1DivRCoeff j0SqCoeff
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    rw [hfac]
    push_cast
    field_simp [hm_pos.ne', hm1_pos.ne', h4_pos.ne']
    ring
  simp [hzero]

end EntireBesselPowerSeries

section RadialLaplacian2D

private lemma norm_sq_euc2 (x : Euc 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_single_euc2 (x : Euc 2) (i : Fin 2) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j _ hji
    simp [EuclideanSpace.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma hasFDerivAt_norm_sq_euc2 (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have hfun : (fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => (y 0) ^ 2 + (y 1) ^ 2 := by
    ext y
    exact norm_sq_euc2 y
  rw [hfun]
  have h0 : HasFDerivAt (fun y : Euc 2 => (y 0) ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
    have hp : HasFDerivAt (fun y : Euc 2 => y 0) (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    exact hsq.comp_hasFDerivAt x hp
  have h1 : HasFDerivAt (fun y : Euc 2 => (y 1) ^ 2)
      ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)) x := by
    have hp : HasFDerivAt (fun y : Euc 2 => y 1) (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact hsq.comp_hasFDerivAt x hp
  have hL :
      (2 : ℝ) • innerSL ℝ x =
        (2 * x 0) • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      innerSL_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    have hp0 : (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ) v = v 0 := rfl
    have hp1 : (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ) v = v 1 := rfl
    rw [hp0, hp1]
    ring
  rw [hL]
  exact h0.add h1

private lemma hasFDerivAt_radial_sq {g : ℝ → ℝ} (hg : Differentiable ℝ g) (k : ℝ) (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 => g (k ^ 2 * ‖y‖ ^ 2))
      ((2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have harg : HasFDerivAt (fun y : Euc 2 => k ^ 2 * ‖y‖ ^ 2)
      ((2 * k ^ 2) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_norm_sq_euc2 x).const_mul (k ^ 2)
    convert h using 1
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hcomp := (hg (k ^ 2 * ‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x harg
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/--
**Exact 2D Laplacian of Radial Functions (`laplacian_radial_sq`)**:
For any `C²` profile `g : ℝ → ℝ` and any `k : ℝ`, the 2D Fréchet Laplacian of
`y ↦ g (k^2 * ‖y‖^2)` at every `x : Euc 2` (including `x = 0`) equals
`k^2 * (4 * (k^2 * ‖x‖^2) * g''(k^2 * ‖x‖^2) + 4 * g'(k^2 * ‖x‖^2))`.
-/
theorem laplacian_radial_sq {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (k : ℝ) (x : Euc 2) :
    laplacian (fun y : Euc 2 => g (k ^ 2 * ‖y‖ ^ 2)) x =
      k ^ 2 * (4 * (k ^ 2 * ‖x‖ ^ 2) * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        4 * deriv g (k ^ 2 * ‖x‖ ^ 2)) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : ContDiff ℝ ((1 : ℕ) + 1) g := hg
  have hg'_c1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg2).2.2
  have hg'_diff : Differentiable ℝ (deriv g) := hg'_c1.differentiable (by norm_num)
  have hfirst : ∀ (i : Fin 2) (y : Euc 2),
      fderiv ℝ (fun z : Euc 2 => g (k ^ 2 * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ)) =
        (2 * k ^ 2) * (deriv g (k ^ 2 * ‖y‖ ^ 2) * y i) := by
    intro i y
    rw [(hasFDerivAt_radial_sq hg_diff k y).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, inner_single_euc2]
    ring
  have hsecond : ∀ i : Fin 2,
      fderiv ℝ (fun y : Euc 2 =>
          fderiv ℝ (fun z : Euc 2 => g (k ^ 2 * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      4 * k ^ 4 * (x i) ^ 2 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2) := by
    intro i
    have hfun :
        (fun y : Euc 2 =>
          fderiv ℝ (fun z : Euc 2 => g (k ^ 2 * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) =
        fun y : Euc 2 => (2 * k ^ 2) * (deriv g (k ^ 2 * ‖y‖ ^ 2) * y i) := by
      ext y
      exact hfirst i y
    rw [hfun]
    have hdg : HasFDerivAt (fun y : Euc 2 => deriv g (k ^ 2 * ‖y‖ ^ 2))
        ((2 * k ^ 2 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2)) • innerSL ℝ x) x :=
      hasFDerivAt_radial_sq hg'_diff k x
    have hproj : HasFDerivAt (fun y : Euc 2 => y i)
        (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt
    have hprod := (hdg.mul hproj).const_mul (2 * k ^ 2)
    rw [hprod.fderiv]
    have hproj_val : (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)) i = 1
      simp [EuclideanSpace.single_apply]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      innerSL_apply, inner_single_euc2, hproj_val]
    ring
  unfold laplacian
  rw [Fin.sum_univ_two, hsecond 0, hsecond 1]
  have hsq := norm_sq_euc2 x
  have h1 :
      4 * k ^ 4 * (x 0) ^ 2 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2) +
      (4 * k ^ 4 * (x 1) ^ 2 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2)) =
      4 * k ^ 4 * ((x 0) ^ 2 + (x 1) ^ 2) * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        4 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2) := by ring
  rw [h1, ← hsq]
  ring

/-- Smoothness (`ContDiff ℝ ⊤`) of the 2D radial Bessel eigenfunction `x ↦ j0Sq (k^2 * ‖x‖^2)`. -/
theorem contDiff_j0Sq_radial (k : ℝ) :
    ContDiff ℝ ⊤ (fun x : Euc 2 => j0Sq (k ^ 2 * ‖x‖ ^ 2)) := by
  have hsq : ContDiff ℝ ⊤ (fun x : Euc 2 => ‖x‖ ^ 2) := by
    have heq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => (x 0) ^ 2 + (x 1) ^ 2 := by
      ext x
      exact norm_sq_euc2 x
    rw [heq]
    exact ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2).add
      ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2)
  exact contDiff_j0Sq.comp (contDiff_const.mul hsq)

/--
**2D Radial Bessel Helmholtz Equation (`laplacian_j0Sq_radial`)**:
For every wavenumber `k : ℝ` and every point `x : Euc 2` (including `x = 0`),
`Δ[j0Sq (k^2 * ‖·‖^2)](x) + k^2 * j0Sq (k^2 * ‖x‖^2) = 0`.
-/
theorem laplacian_j0Sq_radial (k : ℝ) (x : Euc 2) :
    laplacian (fun y : Euc 2 => j0Sq (k ^ 2 * ‖y‖ ^ 2)) x +
      k ^ 2 * j0Sq (k ^ 2 * ‖x‖ ^ 2) = 0 := by
  rw [laplacian_radial_sq (contDiff_j0Sq.of_le le_top) k x]
  have hode := j0Sq_ode (k ^ 2 * ‖x‖ ^ 2)
  have hfac :
      k ^ 2 * (4 * (k ^ 2 * ‖x‖ ^ 2) * deriv (deriv j0Sq) (k ^ 2 * ‖x‖ ^ 2) +
        4 * deriv j0Sq (k ^ 2 * ‖x‖ ^ 2)) + k ^ 2 * j0Sq (k ^ 2 * ‖x‖ ^ 2) =
      k ^ 2 * (4 * (k ^ 2 * ‖x‖ ^ 2) * deriv (deriv j0Sq) (k ^ 2 * ‖x‖ ^ 2) +
        4 * deriv j0Sq (k ^ 2 * ‖x‖ ^ 2) + j0Sq (k ^ 2 * ‖x‖ ^ 2)) := by ring
  rw [hfac, hode, mul_zero]

/-- Vanishing of the full Fréchet gradient of `y ↦ j0Sq (k^2 * ‖y‖^2)` on the unit circle `‖x‖ = 1`
    whenever `k ≠ 0` and `J_1(k) = 0`. -/
theorem fderiv_j0Sq_radial_eq_zero {k : ℝ} (hk : k ≠ 0) (hj1 : besselJ 1 k = 0)
    {x : Euc 2} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : Euc 2 => j0Sq (k ^ 2 * ‖y‖ ^ 2)) x = 0 := by
  rw [(hasFDerivAt_radial_sq (contDiff_j0Sq.differentiable le_top) k x).fderiv]
  have hmul : (k / 2) * j1DivR (k ^ 2) = 0 := by
    rw [j1DivR_sq, hj1]
  have hk2_ne : k / 2 ≠ 0 := div_ne_zero hk (by norm_num)
  have hj1_zero : j1DivR (k ^ 2) = 0 := (mul_eq_zero.mp hmul).resolve_left hk2_ne
  have hderiv_zero : deriv j0Sq (k ^ 2 * ‖x‖ ^ 2) = 0 := by
    rw [hx, one_pow, mul_one, (hasDerivAt_j0Sq (k ^ 2)).deriv, hj1_zero, mul_zero]
  rw [hderiv_zero, mul_zero, zero_smul]

end RadialLaplacian2D

section CertifiedBesselJ0Nonzero

/-- Certified upper bound `J_0(3.83) < -0.39` via 8-term truncation (`r = 1/4`). -/
theorem besselJ_zero_at_383_lt : besselJ 0 (383 / 100 : ℝ) < -(39 / 100 : ℝ) := by
  have herr := besselJ_partial_sum_err (n := 0) (N := 8) (x := (383 / 100 : ℝ)) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hhigh :
      (∑ m ∈ Finset.range 8, besselTerm 0 m (383 / 100 : ℝ)) +
        |besselTerm 0 8 (383 / 100 : ℝ)| / (1 - (1 / 4 : ℝ)) < -(39 / 100 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
      Nat.factorial]
    norm_num
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h1 := (abs_sub_le_iff.mp herr).1
  linarith

/-- Uniform certified upper bound `|J_1(x)| ≤ 10` for all `|x| ≤ 4`. -/
theorem abs_besselJ_one_le_ten {x : ℝ} (hx : |x| ≤ 4) : |besselJ 1 x| ≤ 10 := by
  have hx2 : (x / 2) ^ 2 ≤ 4 := by
    have habs : |x / 2| ≤ 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsq : |x / 2| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith
  have hratio : (x / 2) ^ 2 / (((5 + 1 : ℕ) : ℝ) * ((1 + 5 + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
    norm_num
    linarith
  have herr := besselJ_partial_sum_err (n := 1) (N := 5) (x := x) (r := 1 / 4)
    (by norm_num) (by norm_num) hratio
  have hterm_le : ∀ m : ℕ, |besselTerm 1 m x| ≤ |besselTerm 1 m 4| := by
    intro m
    unfold besselTerm
    have hden_pos : (0 : ℝ) < (m.factorial : ℝ) * ((1 + m).factorial : ℝ) := by positivity
    simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (by positivity) ?_ (1 + 2 * m)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hsum_le : |∑ m ∈ Finset.range 5, besselTerm 1 m x| ≤
      ∑ m ∈ Finset.range 5, |besselTerm 1 m 4| := by
    calc
      |∑ m ∈ Finset.range 5, besselTerm 1 m x|
          ≤ ∑ m ∈ Finset.range 5, |besselTerm 1 m x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range 5, |besselTerm 1 m 4| :=
            Finset.sum_le_sum fun m _ => hterm_le m
  have htail_le : |besselTerm 1 5 x| / (1 - (1 / 4 : ℝ)) ≤
      |besselTerm 1 5 4| / (1 - (1 / 4 : ℝ)) :=
    div_le_div_of_nonneg_right (hterm_le 5) (by norm_num)
  have htri : |besselJ 1 x| ≤
      |∑ m ∈ Finset.range 5, besselTerm 1 m x| +
        |besselJ 1 x - ∑ m ∈ Finset.range 5, besselTerm 1 m x| := by
    have h := abs_add_le (∑ m ∈ Finset.range 5, besselTerm 1 m x)
      (besselJ 1 x - ∑ m ∈ Finset.range 5, besselTerm 1 m x)
    simpa using h
  have hnum :
      (∑ m ∈ Finset.range 5, |besselTerm 1 m 4|) +
        |besselTerm 1 5 4| / (1 - (1 / 4 : ℝ)) ≤ 10 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, besselTerm,
      Nat.factorial]
    norm_num [abs_div, abs_of_nonneg]
  linarith

/-- Certified negativity `J_0(x) < 0` on the entire interval `[3.83, 3.84]`. -/
theorem besselJ_zero_neg_on_383_384 {x : ℝ}
    (hx : x ∈ Set.Icc (383 / 100 : ℝ) (384 / 100 : ℝ)) :
    besselJ 0 x < 0 := by
  have h383 := besselJ_zero_at_383_lt
  by_cases heq : x = 383 / 100
  · rw [heq]; linarith
  · have hlt : (383 / 100 : ℝ) < x := lt_of_le_of_ne hx.1 (Ne.symm heq)
    have hcont : ContinuousOn (besselJ 0) (Set.Icc (383 / 100) x) :=
      (continuous_besselJ 0).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo (383 / 100) x, HasDerivAt (besselJ 0) (-besselJ 1 t) t :=
      fun t _ => hasDerivAt_besselJ0 t
    rcases exists_hasDerivAt_eq_slope (besselJ 0) (fun t => -besselJ 1 t) hlt hcont hderiv with
      ⟨ξ, hξ, hslope⟩
    have hξ_abs : |ξ| ≤ 4 := by
      rw [abs_le]
      exact ⟨by linarith [hξ.1], by linarith [hξ.2, hx.2]⟩
    have hJ1_le : |besselJ 1 ξ| ≤ 10 := abs_besselJ_one_le_ten hξ_abs
    have hdiff : besselJ 0 x - besselJ 0 (383 / 100) = (-besselJ 1 ξ) * (x - 383 / 100) := by
      have hpos : x - 383 / 100 ≠ 0 := (sub_pos.mpr hlt).ne'
      exact (div_eq_iff hpos).mp hslope.symm
    have hdx_nn : 0 ≤ x - 383 / 100 := sub_nonneg.mpr hx.1
    have hdx_le : x - 383 / 100 ≤ 1 / 100 := by linarith [hx.2]
    have hneg_le : -besselJ 1 ξ ≤ 10 := by linarith [(abs_le.mp hJ1_le).1]
    have hprod_le : (-besselJ 1 ξ) * (x - 383 / 100) ≤ 10 * (1 / 100) := by
      calc
        (-besselJ 1 ξ) * (x - 383 / 100) ≤ 10 * (x - 383 / 100) :=
          mul_le_mul_of_nonneg_right hneg_le hdx_nn
        _ ≤ 10 * (1 / 100) := mul_le_mul_of_nonneg_left hdx_le (by norm_num)
    linarith

/-- Certified existence of `j_{1,1} ∈ (3.83, 3.84)` satisfying `J_1(j_{1,1}) = 0` and `J_0(j_{1,1}) ≠ 0`. -/
theorem exists_besselJ1_first_zero_and_J0_ne_zero :
    ∃ k ∈ Set.Ioo (383 / 100 : ℝ) (384 / 100 : ℝ), besselJ 1 k = 0 ∧ besselJ 0 k ≠ 0 := by
  rcases exists_besselJ1_first_zero with ⟨k, hk, hj1⟩
  have hj0_neg : besselJ 0 k < 0 := besselJ_zero_neg_on_383_384 ⟨hk.1.le, hk.2.le⟩
  exact ⟨k, hk, hj1, ne_of_lt hj0_neg⟩

end CertifiedBesselJ0Nonzero

/-! ### Unit-Disk Domain Regularity, Schiffer Witness, Green's Identity & Non-Pompeiu Theorem -/

section UnitDiskWitness

private lemma contDiff_norm_sq_euc2 : ContDiff ℝ ⊤ (fun x : Euc 2 => ‖x‖ ^ 2) := by
  have heq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => (x 0) ^ 2 + (x 1) ^ 2 := by
    ext x
    exact norm_sq_euc2 x
  rw [heq]
  exact ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2)

/--
**Unit Disk `C²` Domain Witness (`unitDisk_isC2Domain`)**:
The open unit disk `Metric.ball (0 : Euc 2) 1` is a bounded open connected domain with connected
exterior and `C²` boundary (defined globally by `g(x) = ‖x‖^2 - 1`).
-/
theorem unitDisk_isC2Domain : IsC2Domain (Metric.ball (0 : Euc 2) 1) := by
  have hne : (Metric.ball (0 : Euc 2) 1).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hcl : closure (Metric.ball (0 : Euc 2) 1) = Metric.closedBall (0 : Euc 2) 1 :=
    closure_ball (0 : Euc 2) one_ne_zero
  have hfr : frontier (Metric.ball (0 : Euc 2) 1) = Metric.sphere (0 : Euc 2) 1 :=
    frontier_ball (0 : Euc 2) one_ne_zero
  have hext_conn : IsConnected (closure (Metric.ball (0 : Euc 2) 1))ᶜ := by
    rw [hcl]
    let φ : ℝ × ℝ → Euc 2 := fun p =>
      complexToEuc2 ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
    let S : Set (ℝ × ℝ) := Set.Ioi (1 : ℝ) ×ˢ (Set.univ : Set ℝ)
    have hS_conn : IsConnected S := isConnected_Ioi.prod isConnected_univ
    have hφ_cont : Continuous φ :=
      complexToEuc2.continuous.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
    have himg : φ '' S = (Metric.closedBall (0 : Euc 2) 1)ᶜ := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
      constructor
      · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
        change 1 < ‖complexToEuc2 ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
        rw [norm_complexToEuc2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hr)]
        exact hr
      · intro hx
        set z : ℂ := complexToEuc2.symm x
        have hz_norm : ‖z‖ = ‖x‖ := by
          rw [← norm_complexToEuc2 z]
          simp [z]
        refine ⟨(‖z‖, z.arg), ⟨by rw [hz_norm]; exact hx, Set.mem_univ _⟩, ?_⟩
        dsimp only [φ]
        have hpolar : (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
          rw [Complex.norm_eq_abs]
          exact Complex.abs_mul_exp_arg_mul_I z
        rw [hpolar]
        exact complexToEuc2.apply_symm_apply x
    rw [← himg]
    exact hS_conn.image φ hφ_cont.continuousOn
  refine ⟨⟨Metric.isOpen_ball, hne, Metric.isBounded_ball,
      (convex_ball (0 : Euc 2) 1).isConnected hne, hext_conn⟩, ?_⟩
  intro p hp
  rw [hfr, Metric.mem_sphere, dist_zero_right] at hp
  refine ⟨Set.univ, fun x : Euc 2 => ‖x‖ ^ 2 - 1, isOpen_univ, Set.mem_univ p, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_norm_sq_euc2.sub contDiff_const).contDiffOn.of_le le_top
  · intro hzero
    have hfd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ p) p :=
      (hasFDerivAt_norm_sq_euc2 p).sub_const 1
    have hval : fderiv ℝ (fun x : Euc 2 => ‖x‖ ^ 2 - 1) p p = 2 := by
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply,
        real_inner_self_eq_norm_sq, hp, one_pow, mul_one]
    rw [hzero] at hval
    simp at hval
  · ext x
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_univ, and_true,
      Set.mem_setOf_eq, true_and, sub_neg]
    constructor
    · intro hx
      nlinarith [norm_nonneg x]
    · intro hsq
      nlinarith [norm_nonneg x]
  · ext x
    simp only [Set.mem_inter_iff, hfr, Metric.mem_sphere, dist_zero_right, Set.mem_univ, and_true,
      Set.mem_setOf_eq, true_and, sub_eq_zero]
    constructor
    · intro hx
      rw [hx, one_pow]
    · intro hsq
      nlinarith [norm_nonneg x]

/--
**Smooth Unit-Disk Schiffer Witness (`unitDisk_isSchifferOverdetermined_smooth`)**:
There exist a globally smooth (`ContDiff ℝ ⊤`) radial Bessel eigenfunction `u : Euc 2 → ℝ`
and eigenvalue `μ = j_{1,1}^2 > 0` satisfying `IsSchifferOverdetermined (Metric.ball 0 1) u μ`.
-/
theorem unitDisk_isSchifferOverdetermined_smooth :
    ∃ (u : Euc 2 → ℝ) (μ : ℝ),
      ContDiff ℝ ⊤ u ∧ IsSchifferOverdetermined (Metric.ball (0 : Euc 2) 1) u μ := by
  rcases exists_besselJ1_first_zero_and_J0_ne_zero with ⟨k, hk, hj1, hj0⟩
  have hk_pos : 0 < k := lt_trans (by norm_num) hk.1
  let c : ℝ := (besselJ 0 k)⁻¹
  let g : ℝ → ℝ := fun t => c * j0Sq t
  let u : Euc 2 → ℝ := fun x => g (k ^ 2 * ‖x‖ ^ 2)
  have hu_smooth : ContDiff ℝ ⊤ u := contDiff_const.mul (contDiff_j0Sq_radial k)
  have hg_c2 : ContDiff ℝ 2 g := (contDiff_const.mul contDiff_j0Sq).of_le le_top
  refine ⟨u, k ^ 2, hu_smooth, pow_pos hk_pos 2, hu_smooth.contDiffOn.of_le le_top, ?_, ?_, ?_⟩
  · intro x _
    change laplacian (fun y : Euc 2 => g (k ^ 2 * ‖y‖ ^ 2)) x + k ^ 2 * g (k ^ 2 * ‖x‖ ^ 2) = 0
    rw [laplacian_radial_sq hg_c2 k x]
    have hd1 : deriv g = fun t => c * deriv j0Sq t := by
      ext t
      exact ((contDiff_j0Sq.differentiable le_top t).hasDerivAt.const_mul c).deriv
    have hd2 : ∀ t : ℝ, deriv (deriv g) t = c * deriv (deriv j0Sq) t := by
      intro t
      rw [hd1]
      have hj0'_diff : Differentiable ℝ (deriv j0Sq) := by
        have hc2 : ContDiff ℝ ((1 : ℕ) + 1) j0Sq := contDiff_j0Sq.of_le le_top
        exact (contDiff_succ_iff_deriv.mp hc2).2.2.differentiable (by norm_num)
      exact ((hj0'_diff t).hasDerivAt.const_mul c).deriv
    set t : ℝ := k ^ 2 * ‖x‖ ^ 2
    rw [hd2 t, hd1]
    have hode := j0Sq_ode t
    have hfac :
        k ^ 2 * (4 * t * (c * deriv (deriv j0Sq) t) + 4 * (c * deriv j0Sq t)) +
          k ^ 2 * (c * j0Sq t) =
        k ^ 2 * c * (4 * t * deriv (deriv j0Sq) t + 4 * deriv j0Sq t + j0Sq t) := by ring
    dsimp only [g]
    rw [hfac, hode, mul_zero]
  · intro x hx
    rw [frontier_ball (0 : Euc 2) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    dsimp only [u, g, c]
    rw [hx, one_pow, mul_one, j0Sq_sq, inv_mul_cancel₀ hj0]
  · intro x hx
    rw [frontier_ball (0 : Euc 2) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    have hfd : HasFDerivAt u (c • fderiv ℝ (fun y : Euc 2 => j0Sq (k ^ 2 * ‖y‖ ^ 2)) x) x := by
      have h1 : HasFDerivAt (fun y : Euc 2 => j0Sq (k ^ 2 * ‖y‖ ^ 2))
          (fderiv ℝ (fun y : Euc 2 => j0Sq (k ^ 2 * ‖y‖ ^ 2)) x) x :=
        ((contDiff_j0Sq_radial k).differentiable le_top x).hasFDerivAt
      simpa [u, g, smul_eq_mul] using h1.const_smul c
    rw [fderiv_j0Sq_radial_eq_zero hk_pos.ne' hj1 hx, smul_zero] at hfd
    exact hfd.hasFDerivWithinAt

/--
**Unconditional Unit-Disk Schiffer Witness (`unitDisk_isSchifferOverdetermined`)**:
There exist `u : Euc 2 → ℝ` and `μ : ℝ` solving the Schiffer overdetermined Neumann eigenvalue
problem on the Euclidean unit disk `Metric.ball (0 : Euc 2) 1`.
-/
theorem unitDisk_isSchifferOverdetermined :
    ∃ (u : Euc 2 → ℝ) (μ : ℝ), IsSchifferOverdetermined (Metric.ball (0 : Euc 2) 1) u μ := by
  rcases unitDisk_isSchifferOverdetermined_smooth with ⟨u, μ, _, hsch⟩
  exact ⟨u, μ, hsch⟩

/-! ### Green's Second Identity on the Unit Disk via Fubini + 1D `green_second_1d` -/

private noncomputable def euc2ProdEquiv : Euc 2 ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euc2ProdEquiv :
    MeasurePreserving euc2ProdEquiv volume (volume.prod volume) := by
  have h1 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin 2)) volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

private lemma euc2ProdEquiv_apply (x : Euc 2) : euc2ProdEquiv x = (x 0, x 1) := rfl

private lemma euc2ProdEquiv_symm_eq_linComb (a b : ℝ) :
    euc2ProdEquiv.symm (a, b) =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i
  · change (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 = _
    simp [MeasurableEquiv.finTwoArrow, EuclideanSpace.single_apply]
  · change (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 = _
    simp [MeasurableEquiv.finTwoArrow, EuclideanSpace.single_apply]

private lemma norm_sq_euc2ProdEquiv_symm (a b : ℝ) :
    ‖euc2ProdEquiv.symm (a, b)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [euc2ProdEquiv_symm_eq_linComb, norm_sq_euc2]
  simp [EuclideanSpace.single_apply]

private lemma mem_ball_iff_euc2ProdEquiv_symm (a b : ℝ) :
    euc2ProdEquiv.symm (a, b) ∈ Metric.ball (0 : Euc 2) 1 ↔ a ^ 2 + b ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hsq := norm_sq_euc2ProdEquiv_symm a b
  constructor
  · intro h
    nlinarith [norm_nonneg (euc2ProdEquiv.symm (a, b))]
  · intro h
    nlinarith [norm_nonneg (euc2ProdEquiv.symm (a, b))]

private lemma mem_frontier_iff_euc2ProdEquiv_symm (a b : ℝ) :
    euc2ProdEquiv.symm (a, b) ∈ frontier (Metric.ball (0 : Euc 2) 1) ↔ a ^ 2 + b ^ 2 = 1 := by
  rw [frontier_ball (0 : Euc 2) one_ne_zero, Metric.mem_sphere, dist_zero_right]
  have hsq := norm_sq_euc2ProdEquiv_symm a b
  constructor
  · intro h
    rw [h, one_pow] at hsq
    exact hsq.symm
  · intro h
    nlinarith [norm_nonneg (euc2ProdEquiv.symm (a, b))]

private lemma hasDerivAt_euc2ProdEquiv_symm_fst (t y : ℝ) :
    HasDerivAt (fun s : ℝ => euc2ProdEquiv.symm (s, y))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t := by
  have hfun : (fun s : ℝ => euc2ProdEquiv.symm (s, y)) =
      fun s : ℝ => s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext s
    exact euc2ProdEquiv_symm_eq_linComb s y
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
    (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma hasDerivAt_euc2ProdEquiv_symm_snd (x t : ℝ) :
    HasDerivAt (fun s : ℝ => euc2ProdEquiv.symm (x, s))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t := by
  have hfun : (fun s : ℝ => euc2ProdEquiv.symm (x, s)) =
      fun s : ℝ => x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext s
    exact euc2ProdEquiv_symm_eq_linComb x s
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private noncomputable def partial1 (i : Fin 2) (f : Euc 2 → ℝ) (x : Euc 2) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

private noncomputable def partial2 (i : Fin 2) (f : Euc 2 → ℝ) (x : Euc 2) : ℝ :=
  fderiv ℝ (partial1 i f) x (EuclideanSpace.single i (1 : ℝ))

private lemma contDiff_partial1 {f : Euc 2 → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    ContDiff ℝ 1 (partial1 i f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd

private lemma continuous_partial2 {f : Euc 2 → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 2) :
    Continuous (partial2 i f) := by
  have h1 : ContDiff ℝ 1 (partial1 i f) := contDiff_partial1 hf i
  have hfd : Continuous (fderiv ℝ (partial1 i f)) := h1.continuous_fderiv (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp hfd

private lemma continuous_laplacian_euc2 {f : Euc 2 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) := by
  have heq : laplacian f = fun x => partial2 0 f x + partial2 1 f x := by
    ext x
    unfold laplacian partial2 partial1
    rw [Fin.sum_univ_two]
  rw [heq]
  exact (continuous_partial2 hf 0).add (continuous_partial2 hf 1)

private lemma integrableOn_unitDisk_of_continuousOn {F : Euc 2 → ℝ}
    (hF : ContinuousOn F (Metric.closedBall (0 : Euc 2) 1)) :
    IntegrableOn F (Metric.ball (0 : Euc 2) 1) volume :=
  (hF.integrableOn_compact (isCompact_closedBall (0 : Euc 2) 1)).mono_set
    Metric.ball_subset_closedBall

private lemma unitDisk_integral_eq_prod_indicator {F : Euc 2 → ℝ} :
    ∫ x in Metric.ball (0 : Euc 2) 1, F x =
      ∫ p : ℝ × ℝ,
        ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator (fun q => F (euc2ProdEquiv.symm q)) p
        ∂(volume.prod volume) := by
  let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}
  have hD_eq : euc2ProdEquiv '' Metric.ball (0 : Euc 2) 1 = D := by
    ext ⟨a, b⟩
    simp only [Set.mem_image, D, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hsymm : x = euc2ProdEquiv.symm (a, b) := by
        rw [← hxy, euc2ProdEquiv.symm_apply_apply]
      rw [hsymm] at hx
      exact (mem_ball_iff_euc2ProdEquiv_symm a b).mp hx
    · intro h
      refine ⟨euc2ProdEquiv.symm (a, b), (mem_ball_iff_euc2ProdEquiv_symm a b).mpr h,
        euc2ProdEquiv.apply_symm_apply (a, b)⟩
  have hD_meas : MeasurableSet D := by
    have hcont : Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hpull :
      ∫ p in D, F (euc2ProdEquiv.symm p) ∂(volume.prod volume) =
        ∫ x in Metric.ball (0 : Euc 2) 1, F x := by
    rw [← hD_eq]
    have h := measurePreserving_euc2ProdEquiv.setIntegral_image_emb
      euc2ProdEquiv.measurableEmbedding (fun p => F (euc2ProdEquiv.symm p))
      (Metric.ball (0 : Euc 2) 1)
    simpa [euc2ProdEquiv.symm_apply_apply] using h
  rw [← hpull, integral_indicator hD_meas]

private lemma integrable_prod_indicator_unitDisk_of_continuousOn {F : Euc 2 → ℝ}
    (hF : ContinuousOn F (Metric.closedBall (0 : Euc 2) 1)) :
    Integrable
      (({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator (fun q => F (euc2ProdEquiv.symm q)))
      (volume.prod volume) := by
  let D : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}
  have hD_meas : MeasurableSet D :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  rw [integrable_indicator_iff hD_meas]
  have hD_eq : euc2ProdEquiv '' Metric.ball (0 : Euc 2) 1 = D := by
    ext ⟨a, b⟩
    simp only [Set.mem_image, D, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hsymm : x = euc2ProdEquiv.symm (a, b) := by
        rw [← hxy, euc2ProdEquiv.symm_apply_apply]
      rw [hsymm] at hx
      exact (mem_ball_iff_euc2ProdEquiv_symm a b).mp hx
    · intro h
      refine ⟨euc2ProdEquiv.symm (a, b), (mem_ball_iff_euc2ProdEquiv_symm a b).mpr h,
        euc2ProdEquiv.apply_symm_apply (a, b)⟩
  rw [← hD_eq]
  have hmp_inv : MeasurePreserving euc2ProdEquiv.symm (volume.prod volume) volume :=
    measurePreserving_euc2ProdEquiv.symm euc2ProdEquiv
  have hpre : euc2ProdEquiv.symm ⁻¹' Metric.ball (0 : Euc 2) 1 =
      euc2ProdEquiv '' Metric.ball (0 : Euc 2) 1 := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hp
      exact ⟨euc2ProdEquiv.symm p, hp, euc2ProdEquiv.apply_symm_apply p⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [euc2ProdEquiv.symm_apply_apply] using hx
  rw [← hpre]
  exact hmp_inv.integrableOn_comp_preimage euc2ProdEquiv.symm.measurableEmbedding |>.mpr
    (integrableOn_unitDisk_of_continuousOn hF)

private lemma uniqueDiffOn_unitClosedBall :
    UniqueDiffOn ℝ (Metric.closedBall (0 : Euc 2) 1) :=
  uniqueDiffOn_convex (convex_closedBall (0 : Euc 2) 1)
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩

private lemma mem_closedBall_iff_euc2ProdEquiv_symm (a b : ℝ) :
    euc2ProdEquiv.symm (a, b) ∈ Metric.closedBall (0 : Euc 2) 1 ↔ a ^ 2 + b ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq := norm_sq_euc2ProdEquiv_symm a b
  constructor
  · intro h
    nlinarith [norm_nonneg (euc2ProdEquiv.symm (a, b))]
  · intro h
    nlinarith [norm_nonneg (euc2ProdEquiv.symm (a, b))]

/--
**Green's Second Identity on the Unit Disk (`unitDisk_green_second_id_of_fderivWithin`)**:
For any `u ∈ C²(Ω̄)` (`ContDiffOn ℝ 2 u (closure (Metric.ball 0 1))`) with constant boundary value
`u = 1` and vanishing boundary `fderivWithin ℝ u (closure (Metric.ball 0 1)) = 0` on
`frontier (Metric.ball 0 1)`, and any globally `C²` test function `w : Euc 2 → ℝ`,
`∫ x in Metric.ball (0 : Euc 2) 1, (u x * laplacian w x - w x * laplacian u x) = ∫ x in Metric.ball (0 : Euc 2) 1, laplacian w x`.
Proved unconditionally via Fubini's theorem and the 1D Fundamental Theorem of Calculus
(`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`).
-/
theorem unitDisk_green_second_id_of_fderivWithin
    (u w : Euc 2 → ℝ)
    (hu : ContDiffOn ℝ 2 u (closure (Metric.ball (0 : Euc 2) 1)))
    (hu_val : ∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), u x = 1)
    (hu_grad : ∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1),
      fderivWithin ℝ u (closure (Metric.ball (0 : Euc 2) 1)) x = 0)
    (hw : ContDiff ℝ 2 w) :
    ∫ x in Metric.ball (0 : Euc 2) 1, (u x * laplacian w x - w x * laplacian u x) =
      ∫ x in Metric.ball (0 : Euc 2) 1, laplacian w x := by
  let S : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  have hcl : closure (Metric.ball (0 : Euc 2) 1) = S := closure_ball (0 : Euc 2) one_ne_zero
  have huS : ContDiffOn ℝ 2 u S := hcl ▸ hu
  have hu_gradS : ∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), fderivWithin ℝ u S x = 0 := by
    simpa [hcl] using hu_grad
  have hS_uniq : UniqueDiffOn ℝ S := uniqueDiffOn_unitClosedBall
  let p1W : Fin 2 → Euc 2 → ℝ :=
    fun i x => fderivWithin ℝ u S x (EuclideanSpace.single i (1 : ℝ))
  let p2W : Fin 2 → Euc 2 → ℝ :=
    fun i x => fderivWithin ℝ (p1W i) S x (EuclideanSpace.single i (1 : ℝ))
  have hp1W_c1 : ∀ i : Fin 2, ContDiffOn ℝ 1 (p1W i) S := by
    intro i
    have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ u S) S :=
      huS.fderivWithin hS_uniq (m := 1) (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
      hfd
  have hp2W_cont : ∀ i : Fin 2, ContinuousOn (p2W i) S := by
    intro i
    have hfd : ContinuousOn (fderivWithin ℝ (p1W i) S) S :=
      (hp1W_c1 i).continuousOn_fderivWithin hS_uniq (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
      hfd
  have hp1W_eq_ball : ∀ i : Fin 2, ∀ x ∈ Metric.ball (0 : Euc 2) 1, p1W i x = partial1 i u x := by
    intro i x hx
    have hmem : S ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    simp only [p1W, partial1, fderivWithin_of_mem_nhds hmem]
  have hp2W_eq_ball : ∀ i : Fin 2, ∀ x ∈ Metric.ball (0 : Euc 2) 1, p2W i x = partial2 i u x := by
    intro i x hx
    have hmem : S ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    have hev : p1W i =ᶠ[𝓝 x] partial1 i u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact hp1W_eq_ball i y hy
    simp only [p2W, partial2, fderivWithin_of_mem_nhds hmem, hev.fderiv_eq]
  have hu_diff_ball : ∀ x ∈ Metric.ball (0 : Euc 2) 1, DifferentiableAt ℝ u x := by
    intro x hx
    have hmem : S ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    exact (huS.differentiableOn (by norm_num) x (Metric.ball_subset_closedBall hx)).differentiableAt hmem
  have hp1W_diff_ball : ∀ i : Fin 2, ∀ x ∈ Metric.ball (0 : Euc 2) 1, DifferentiableAt ℝ (p1W i) x := by
    intro i x hx
    have hmem : S ∈ 𝓝 x :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hx) Metric.ball_subset_closedBall
    exact ((hp1W_c1 i).differentiableOn (by norm_num) x
      (Metric.ball_subset_closedBall hx)).differentiableAt hmem
  let F₀ : Euc 2 → ℝ := fun x => (u x - 1) * partial2 0 w x - w x * p2W 0 x
  let F₁ : Euc 2 → ℝ := fun x => (u x - 1) * partial2 1 w x - w x * p2W 1 x
  have hF₀_cont : ContinuousOn F₀ S :=
    ((huS.continuousOn.sub continuousOn_const).mul (continuous_partial2 hw 0).continuousOn).sub
      (hw.continuous.continuousOn.mul (hp2W_cont 0))
  have hF₁_cont : ContinuousOn F₁ S :=
    ((huS.continuousOn.sub continuousOn_const).mul (continuous_partial2 hw 1).continuousOn).sub
      (hw.continuous.continuousOn.mul (hp2W_cont 1))
  have hint₀ : ∫ x in Metric.ball (0 : Euc 2) 1, F₀ x = 0 := by
    rw [unitDisk_integral_eq_prod_indicator]
    rw [MeasureTheory.integral_prod_symm _ (integrable_prod_indicator_unitDisk_of_continuousOn hF₀_cont)]
    have hslice : ∀ y : ℝ,
        ∫ x : ℝ,
          ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator
            (fun q => F₀ (euc2ProdEquiv.symm q)) (x, y) = 0 := by
      intro y
      by_cases hy : y ^ 2 < 1
      · set a : ℝ := Real.sqrt (1 - y ^ 2)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hy)
        have ha_sq : a ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hy.le)
        have hind :
            (fun x : ℝ => ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator
              (fun q => F₀ (euc2ProdEquiv.symm q)) (x, y)) =
            (Set.Ioo (-a) a).indicator (fun x : ℝ => F₀ (euc2ProdEquiv.symm (x, y))) := by
          ext x
          by_cases hx : x ^ 2 + y ^ 2 < 1
          · have hx_ioo : x ∈ Set.Ioo (-a) a := by
              have hlt : x ^ 2 < a ^ 2 := by linarith
              have habs : |x| < a := by
                rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ha_pos.le]
                exact Real.sqrt_lt_sqrt (sq_nonneg x) hlt
              exact abs_lt.mp habs
            simp [Set.indicator, hx, hx_ioo]
          · have hx_nioo : x ∉ Set.Ioo (-a) a := by
              intro hmem
              have hlt : x ^ 2 < a ^ 2 := by nlinarith [hmem.1, hmem.2]
              exact hx (by linarith)
            simp [Set.indicator, hx, hx_nioo]
        rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
        let line : ℝ → Euc 2 := fun t => euc2ProdEquiv.symm (t, y)
        have hcont_line : Continuous line := by
          have hfun : line = fun t : ℝ => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
            funext t; exact euc2ProdEquiv_symm_eq_linComb t y
          rw [hfun]
          exact (continuous_id.smul continuous_const).add continuous_const
        have hmaps : Set.MapsTo line (Set.Icc (-a) a) S := by
          intro t ht
          rw [mem_closedBall_iff_euc2ProdEquiv_symm]
          have hsq_le : t ^ 2 ≤ a ^ 2 := by nlinarith [ht.1, ht.2]
          linarith
        let G : ℝ → ℝ := fun t =>
          (u (line t) - 1) * partial1 0 w (line t) - w (line t) * p1W 0 (line t)
        have hG_cont : ContinuousOn G (Set.Icc (-a) a) :=
          (((huS.continuousOn.comp hcont_line.continuousOn hmaps).sub continuousOn_const).mul
            ((contDiff_partial1 hw 0).continuous.comp hcont_line).continuousOn).sub
            ((hw.continuous.comp hcont_line).continuousOn.mul
              ((hp1W_c1 0).continuousOn.comp hcont_line.continuousOn hmaps))
        have hG_deriv : ∀ t ∈ Set.Ioo (-a) a, HasDerivAt G (F₀ (line t)) t := by
          intro t ht
          have hmem_ball : line t ∈ Metric.ball (0 : Euc 2) 1 := by
            rw [mem_ball_iff_euc2ProdEquiv_symm]
            have hsq_lt : t ^ 2 < a ^ 2 := by nlinarith [ht.1, ht.2]
            linarith
          have hmem_S : S ∈ 𝓝 (line t) :=
            Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ball) Metric.ball_subset_closedBall
          have hu_d : HasDerivAt (fun s => u (line s) - 1) (p1W 0 (line t)) t := by
            have h1 := ((hu_diff_ball _ hmem_ball).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_fst t y)).sub_const 1
            simpa [hp1W_eq_ball 0 _ hmem_ball, partial1] using h1
          have hp1u_d : HasDerivAt (fun s => p1W 0 (line s)) (p2W 0 (line t)) t := by
            have h1 := (hp1W_diff_ball 0 _ hmem_ball).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_fst t y)
            simpa [p2W, fderivWithin_of_mem_nhds hmem_S] using h1
          have hw_d : HasDerivAt (fun s => w (line s)) (partial1 0 w (line t)) t :=
            (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_fst t y)
          have hp1w_d : HasDerivAt (fun s => partial1 0 w (line s)) (partial2 0 w (line t)) t :=
            ((contDiff_partial1 hw 0).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_fst t y)
          have hcomb := (hu_d.mul hp1w_d).sub (hw_d.mul hp1u_d)
          convert hcomb using 1
          dsimp only [F₀]
          ring
        have hint_1d : IntervalIntegrable (fun t => F₀ (line t)) volume (-a) a := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by linarith : -a ≤ a)]
          exact hF₀_cont.comp hcont_line.continuousOn hmaps
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (by linarith : -a ≤ a) hG_cont hG_deriv hint_1d
        have hpa : line a ∈ frontier (Metric.ball (0 : Euc 2) 1) := by
          rw [mem_frontier_iff_euc2ProdEquiv_symm]; linarith
        have hma : line (-a) ∈ frontier (Metric.ball (0 : Euc 2) 1) := by
          rw [mem_frontier_iff_euc2ProdEquiv_symm]; nlinarith
        have hGa : G a = 0 := by simp [G, p1W, hu_val _ hpa, hu_gradS _ hpa]
        have hGma : G (-a) = 0 := by simp [G, p1W, hu_val _ hma, hu_gradS _ hma]
        rw [hftc, hGa, hGma, sub_self]
      · have hzero : ∀ x : ℝ,
            ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator
              (fun q => F₀ (euc2ProdEquiv.symm q)) (x, y) = 0 := by
          intro x
          have hnot : ¬ (x ^ 2 + y ^ 2 < 1) := by nlinarith [sq_nonneg x]
          simp [Set.indicator, hnot]
        simp [hzero]
    simp [hslice]
  have hint₁ : ∫ x in Metric.ball (0 : Euc 2) 1, F₁ x = 0 := by
    rw [unitDisk_integral_eq_prod_indicator]
    rw [MeasureTheory.integral_prod _ (integrable_prod_indicator_unitDisk_of_continuousOn hF₁_cont)]
    have hslice : ∀ x : ℝ,
        ∫ y : ℝ,
          ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator
            (fun q => F₁ (euc2ProdEquiv.symm q)) (x, y) = 0 := by
      intro x
      by_cases hx : x ^ 2 < 1
      · set a : ℝ := Real.sqrt (1 - x ^ 2)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hx)
        have ha_sq : a ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx.le)
        have hind :
            (fun y : ℝ => ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator
              (fun q => F₁ (euc2ProdEquiv.symm q)) (x, y)) =
            (Set.Ioo (-a) a).indicator (fun y : ℝ => F₁ (euc2ProdEquiv.symm (x, y))) := by
          ext y
          by_cases hy : x ^ 2 + y ^ 2 < 1
          · have hy_ioo : y ∈ Set.Ioo (-a) a := by
              have hlt : y ^ 2 < a ^ 2 := by linarith
              have habs : |y| < a := by
                rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ha_pos.le]
                exact Real.sqrt_lt_sqrt (sq_nonneg y) hlt
              exact abs_lt.mp habs
            simp [Set.indicator, hy, hy_ioo]
          · have hy_nioo : y ∉ Set.Ioo (-a) a := by
              intro hmem
              have hlt : y ^ 2 < a ^ 2 := by nlinarith [hmem.1, hmem.2]
              exact hy (by linarith)
            simp [Set.indicator, hy, hy_nioo]
        rw [hind, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
        let line : ℝ → Euc 2 := fun t => euc2ProdEquiv.symm (x, t)
        have hcont_line : Continuous line := by
          have hfun : line = fun t : ℝ => x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
            funext t; exact euc2ProdEquiv_symm_eq_linComb x t
          rw [hfun]
          exact continuous_const.add (continuous_id.smul continuous_const)
        have hmaps : Set.MapsTo line (Set.Icc (-a) a) S := by
          intro t ht
          rw [mem_closedBall_iff_euc2ProdEquiv_symm]
          have hsq_le : t ^ 2 ≤ a ^ 2 := by nlinarith [ht.1, ht.2]
          linarith
        let G : ℝ → ℝ := fun t =>
          (u (line t) - 1) * partial1 1 w (line t) - w (line t) * p1W 1 (line t)
        have hG_cont : ContinuousOn G (Set.Icc (-a) a) :=
          (((huS.continuousOn.comp hcont_line.continuousOn hmaps).sub continuousOn_const).mul
            ((contDiff_partial1 hw 1).continuous.comp hcont_line).continuousOn).sub
            ((hw.continuous.comp hcont_line).continuousOn.mul
              ((hp1W_c1 1).continuousOn.comp hcont_line.continuousOn hmaps))
        have hG_deriv : ∀ t ∈ Set.Ioo (-a) a, HasDerivAt G (F₁ (line t)) t := by
          intro t ht
          have hmem_ball : line t ∈ Metric.ball (0 : Euc 2) 1 := by
            rw [mem_ball_iff_euc2ProdEquiv_symm]
            have hsq_lt : t ^ 2 < a ^ 2 := by nlinarith [ht.1, ht.2]
            linarith
          have hmem_S : S ∈ 𝓝 (line t) :=
            Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_ball) Metric.ball_subset_closedBall
          have hu_d : HasDerivAt (fun s => u (line s) - 1) (p1W 1 (line t)) t := by
            have h1 := ((hu_diff_ball _ hmem_ball).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_snd x t)).sub_const 1
            simpa [hp1W_eq_ball 1 _ hmem_ball, partial1] using h1
          have hp1u_d : HasDerivAt (fun s => p1W 1 (line s)) (p2W 1 (line t)) t := by
            have h1 := (hp1W_diff_ball 1 _ hmem_ball).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_snd x t)
            simpa [p2W, fderivWithin_of_mem_nhds hmem_S] using h1
          have hw_d : HasDerivAt (fun s => w (line s)) (partial1 1 w (line t)) t :=
            (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_snd x t)
          have hp1w_d : HasDerivAt (fun s => partial1 1 w (line s)) (partial2 1 w (line t)) t :=
            ((contDiff_partial1 hw 1).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
              (hasDerivAt_euc2ProdEquiv_symm_snd x t)
          have hcomb := (hu_d.mul hp1w_d).sub (hw_d.mul hp1u_d)
          convert hcomb using 1
          dsimp only [F₁]
          ring
        have hint_1d : IntervalIntegrable (fun t => F₁ (line t)) volume (-a) a := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by linarith : -a ≤ a)]
          exact hF₁_cont.comp hcont_line.continuousOn hmaps
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (by linarith : -a ≤ a) hG_cont hG_deriv hint_1d
        have hpa : line a ∈ frontier (Metric.ball (0 : Euc 2) 1) := by
          rw [mem_frontier_iff_euc2ProdEquiv_symm]; linarith
        have hma : line (-a) ∈ frontier (Metric.ball (0 : Euc 2) 1) := by
          rw [mem_frontier_iff_euc2ProdEquiv_symm]; nlinarith
        have hGa : G a = 0 := by simp [G, p1W, hu_val _ hpa, hu_gradS _ hpa]
        have hGma : G (-a) = 0 := by simp [G, p1W, hu_val _ hma, hu_gradS _ hma]
        rw [hftc, hGa, hGma, sub_self]
      · have hzero : ∀ y : ℝ,
            ({q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}).indicator
              (fun q => F₁ (euc2ProdEquiv.symm q)) (x, y) = 0 := by
          intro y
          have hnot : ¬ (x ^ 2 + y ^ 2 < 1) := by nlinarith [sq_nonneg y]
          simp [Set.indicator, hnot]
        simp [hzero]
    simp [hslice]
  have hsum_zero : ∫ x in Metric.ball (0 : Euc 2) 1, (F₀ x + F₁ x) = 0 := by
    rw [integral_add (integrableOn_unitDisk_of_continuousOn hF₀_cont)
      (integrableOn_unitDisk_of_continuousOn hF₁_cont), hint₀, hint₁, add_zero]
  have hcongr_sum :
      ∫ x in Metric.ball (0 : Euc 2) 1, (F₀ x + F₁ x) =
      ∫ x in Metric.ball (0 : Euc 2) 1,
        ((u x * laplacian w x - w x * laplacian u x) - laplacian w x) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hlap_u : laplacian u x = p2W 0 x + p2W 1 x := by
      rw [hp2W_eq_ball 0 x hx, hp2W_eq_ball 1 x hx]
      unfold laplacian partial2 partial1
      rw [Fin.sum_univ_two]
    have hlap_w : laplacian w x = partial2 0 w x + partial2 1 w x := by
      unfold laplacian partial2 partial1
      rw [Fin.sum_univ_two]
    dsimp only [F₀, F₁]
    rw [hlap_u, hlap_w]
    ring
  rw [hcongr_sum] at hsum_zero
  have hint_lhs : IntegrableOn (fun x : Euc 2 => u x * laplacian w x - w x * laplacian u x)
      (Metric.ball (0 : Euc 2) 1) volume := by
    have hcontW : ContinuousOn (fun x : Euc 2 => u x * laplacian w x - w x * (p2W 0 x + p2W 1 x)) S :=
      (huS.continuousOn.mul (continuous_laplacian_euc2 hw).continuousOn).sub
        (hw.continuous.continuousOn.mul ((hp2W_cont 0).add (hp2W_cont 1)))
    refine (integrableOn_unitDisk_of_continuousOn hcontW).congr_fun (fun x hx => ?_) measurableSet_ball
    have hlap_u : laplacian u x = p2W 0 x + p2W 1 x := by
      rw [hp2W_eq_ball 0 x hx, hp2W_eq_ball 1 x hx]
      unfold laplacian partial2 partial1
      rw [Fin.sum_univ_two]
    rw [hlap_u]
  have hint_rhs : IntegrableOn (fun x : Euc 2 => laplacian w x)
      (Metric.ball (0 : Euc 2) 1) volume :=
    integrableOn_unitDisk_of_continuousOn (continuous_laplacian_euc2 hw).continuousOn
  rw [integral_sub hint_lhs hint_rhs] at hsum_zero
  linarith

/--
**Green's Second Identity on the Unit Disk (`unitDisk_green_second_id`)**:
Corollary for globally `C²` functions `u w : Euc 2 → ℝ` with Schiffer boundary data `u = 1` and
`fderiv ℝ u = 0` on `frontier (Metric.ball 0 1)`.
-/
theorem unitDisk_green_second_id
    (u w : Euc 2 → ℝ)
    (hu : ContDiff ℝ 2 u)
    (hu_val : ∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), u x = 1)
    (hu_grad : ∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), fderiv ℝ u x = 0)
    (hw : ContDiff ℝ 2 w) :
    ∫ x in Metric.ball (0 : Euc 2) 1, (u x * laplacian w x - w x * laplacian u x) =
      ∫ x in Metric.ball (0 : Euc 2) 1, laplacian w x := by
  refine unitDisk_green_second_id_of_fderivWithin u w hu.contDiffOn hu_val ?_ hw
  intro x hx
  have hcl : closure (Metric.ball (0 : Euc 2) 1) = Metric.closedBall (0 : Euc 2) 1 :=
    closure_ball (0 : Euc 2) one_ne_zero
  rw [hcl]
  have hmem : x ∈ Metric.closedBall (0 : Euc 2) 1 := hcl ▸ frontier_subset_closure hx
  have hfd : HasFDerivWithinAt u (fderiv ℝ u x) (Metric.closedBall (0 : Euc 2) 1) x :=
    (hu.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
  rw [hfd.fderivWithin (uniqueDiffOn_unitClosedBall x hmem), hu_grad x hx]

/--
**Unconditional Unit-Disk Non-Pompeiu Theorem (`unitDisk_not_pompeiu`)**:
The Euclidean unit disk `Metric.ball (0 : Euc 2) 1` fails the Pompeiu property
(`¬ HasPompeiuProperty (Metric.ball (0 : Euc 2) 1)`), witnessed unconditionally by the smooth
radial Bessel Schiffer solution at `k = j_{1,1} ∈ (3.83, 3.84)` and the continuous plane wave
`f(x) = cos(j_{1,1} · x₀)` via `schiffer_implies_not_pompeiu_of_green` (Pompeiu 1929;
Chakalov 1944).
-/
theorem unitDisk_not_pompeiu : ¬ HasPompeiuProperty (Metric.ball (0 : Euc 2) 1) := by
  rcases unitDisk_isSchifferOverdetermined with ⟨u, μ, hsch⟩
  have hgreen : SatisfiesGreenSecondId (Metric.ball (0 : Euc 2) 1) := by
    intro u' w hu' hu'_val hu'_grad hw
    refine unitDisk_green_second_id_of_fderivWithin u' w hu' hu'_val ?_ hw
    intro x hx
    have hcl : closure (Metric.ball (0 : Euc 2) 1) = Metric.closedBall (0 : Euc 2) 1 :=
      closure_ball (0 : Euc 2) one_ne_zero
    have hmem : x ∈ Metric.closedBall (0 : Euc 2) 1 := hcl ▸ frontier_subset_closure hx
    have huniq : UniqueDiffWithinAt ℝ (closure (Metric.ball (0 : Euc 2) 1)) x := by
      rw [hcl]
      exact uniqueDiffOn_unitClosedBall x hmem
    exact (hu'_grad x hx).fderivWithin huniq
  exact schiffer_implies_not_pompeiu_of_green (by norm_num) hsch hgreen

end UnitDiskWitness

end PompeiuMathlib
