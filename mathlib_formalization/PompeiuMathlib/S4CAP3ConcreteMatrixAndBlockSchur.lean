import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PompeiuMathlib.IntervalArithmetic
import PompeiuMathlib.GeneratedCertificates
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S3CAP3AndCAP5Bridge
import PompeiuMathlib.S4WeightedBanachAndDiskWitness
import PompeiuMathlib.S4DiskPolynomialInverseLaplacian

/-!
# S4 CAP-3 Concrete Finite-Matrix Interval Arithmetic × Infinite `WeightedL1` Tail Block-Schur Pipeline

This module formalizes the complete **concrete finite-matrix rational-interval enclosure ×
infinite-dimensional `WeightedL1 ν` tail Schur-complement invertibility** pipeline inside
Lean 4's kernel (Action Plan §E2-1 / §E2-3 / §M3), bridging exact rational matrix arithmetic
directly to Mathlib's Banach-space continuous linear isomorphisms, Bessel power-series tail
truncation bounds, and CAP-3 Sector `0+` Weyl spectral isolation:

1. **Rational-Interval Matrix Enclosure & Certified `ℓ^∞` Operator Norm**
   (`RatMatInterval`, `MatMem`, `matMulReal`, `matMulIv`, `matIdReal`, `matIdIv`, `matSubIv`,
   `matCLM`, `opNorm_matCLM_le_rowSum`, `matMem_mul`, `matMem_sub`, `opNorm_matCLM_le_of_matMem`,
   `finite_matrix_neumann_cert`):
   - Realizes every `N × N` real matrix `M : Fin N → Fin N → ℝ` as a bounded linear operator
     `matCLM M : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)` under Mathlib's standard sup (`ℓ^∞`) norm on
     `Fin N → ℝ`.
   - Proves exact homomorphism laws (`matCLM_id`, `matCLM_comp`, `matCLM_sub`) and the exact
     max-row-sum operator norm bound `opNorm_matCLM_le_rowSum : (∀ i, ∑ j, |M i j| ≤ C) → ‖matCLM M‖ ≤ C`.
   - Defines computable rational-interval matrix multiplication `matMulIv` via `List.foldl` over
     `List.finRange N`, proves soundness (`matMem_mul`, `matMem_sub`, `opNorm_matCLM_le_of_matMem`),
     and certifies Neumann-series invertibility of `matCLM A` directly from rational interval
     row-sum bounds on `I - Y A`, `I - A Y`, and `Y` (`finite_matrix_neumann_cert`).

2. **Coupled Concrete Finite Matrix × Infinite `WeightedL1 ν` Tail Block-Schur Invertibility**
   (`blockSchurInvBoundRat`, `concrete_matrix_weightedL1_block_schur_invertible`):
   - Combines `finite_matrix_neumann_cert` with `S3SchurAndBanachCAP.block_schur_invertible_of_tail_bound`
     on the real Banach product `(Fin N → ℝ) × WeightedL1 ν`, with identity tail preconditioner
     `D₀ = ContinuousLinearEquiv.refl ℝ (WeightedL1 ν)` (`‖D₀⁻¹‖ ≤ 1`).
   - Certifies from pure rational inequalities (`qA < 1` and `bDD + bC * (yNorm / (1 - qA)) * bB < 1`)
     that the full infinite-dimensional 2×2 block operator `blockOp (matCLM A) B C D` is a
     continuous linear isomorphism with explicit rational inverse norm bound
     `C_M := blockSchurInvBoundRat qA yNorm bB bC bDD` and coercive lower bound
     `‖z‖ ≤ (C_M : ℝ) * ‖blockOp (matCLM A) B C D z‖`.

3. **Unconditional In-Kernel Verified 4×4 Real Matrix × Infinite `WeightedL1 (11/10)` (`k0CLM`)
   Block-Schur Certification**
   (`cap3ModelA`, `cap3ModelY`, `cap3ModelB`, `cap3ModelC`, `cap3ModelD`,
   `verified_concrete_4x4_plus_weightedL1_block_schur_tight`,
   `verified_concrete_4x4_plus_weightedL1_block_schur`,
   `verified_perturbed_4x4_interval_plus_weightedL1_block_schur`):
   - Constructs a concrete nontrivial symmetric tridiagonal 4×4 matrix `cap3ModelA` (diagonal
     `[2, 3, 5, 7]`, off-diagonal `1/10`), a concrete nontrivial tridiagonal rational approximate
     inverse `cap3ModelY` (defect `≤ 1/300`), concrete coupling operators `cap3ModelB`
     (evaluating `Re(a_k)` on `k = 0..3` scaled by `1/20`) and `cap3ModelC` (injecting `ℝ^4`
     into `WeightedL1 (11/10)` scaled by `1/20`), and the genuine infinite-dimensional inverse-
     Laplacian tail `cap3ModelD = id - (1/10) • (k0CLM _ 2).restrictScalars ℝ`.
   - Proves **UNCONDITIONALLY** (zero hypotheses, zero `sorry`, zero `native_decide`, pure
     `norm_num` in `ℚ`) that the full infinite-dimensional coupled operator on
     `(Fin 4 → ℝ) × WeightedL1 (11/10)` is invertible with `‖M⁻¹‖ ≤ 6 / 5 ≤ 2` — and even
     certifies the entire non-degenerate `±1/10000` interval-matrix neighborhood around
     `cap3ModelA` simultaneously.

4. **Unified CAP-3 Sector `0+` Machine-Certificate + Bessel Tail + Block-Schur + Weyl Pipeline**
   (`besselTerm_abs_recurrence`, `besselJ_tail_bound_of_cap3_k0`,
   `cap3_sector_0p_unified_block_schur_and_weyl`,
   `cap3_sector_0p_concrete_4x4_unified_witness`):
   - Proves the exact term-ratio recurrence for Mathlib's `besselTerm` from `S2BesselAndSturm`,
     feeds it into `S3SchurAndBanachCAP.bessel_power_series_tail_bound` at any wavenumber
     `k₀ ∈ cap3_k0_interval`, and unites `GeneratedCertificates` (`cap3_sector_0p_tau_lo`,
     `cap3_sector_0p_tau_hi`, `cap3_k0_interval`, `cap3_min_delta_rel_rat`),
     `S3CAP3AndCAP5Bridge.cap3_sector_0p_spectral_isolation_bridge`, and
     `concrete_matrix_weightedL1_block_schur_invertible` into one end-to-end CAP-3 theorem
     (plus an unconditional 4×4 witness showing non-vacuity).

## References
- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu and
  Schiffer conjectures*, `arXiv:2608.01579` (Aug 2026).
- F. Wang, K. Mischaikow, M. Gameiro, *A Lean 4 Framework for the Radii Polynomial Method*,
  `arXiv:2610.02335` (Oct 2026).
- Action Plan §E2-1, §E2-3, §M3 (`pompeiu_action_plan.md`).

## Honest Scope Note
This module proves the **complete finite-matrix rational-interval × infinite-`WeightedL1`-tail
Schur-complement certification pipeline** inside Lean 4's kernel (with ZERO `sorry`, ZERO
`admit`, ZERO `native_decide`, and ZERO custom `axiom`s) and executes it unconditionally on a
nontrivial 4×4 coupled Galerkin model plus the genuine infinite-dimensional `k0CLM` tail.
Evaluating the full production degree-301 `D₁₀` Galerkin matrix data (comparable to the
`111,000+` generated modules / ~63 GiB RAM verification scale reported in `arXiv:2610.02335`)
remains beyond single-machine and CI build budgets and is left to external certified rational
matrix generation pipelines feeding the theorems proved here.
-/

namespace PompeiuMathlib

open Set Metric Finset
open scoped BigOperators

/-! ## Pillar 1: Rational-Interval Matrix Enclosure & Certified `ℓ^∞` Operator Norm -/

section RatMatIntervalSection

/-- An `N × N` matrix of closed rational intervals (`Fin N → Fin N → RatInterval`). -/
abbrev RatMatInterval (N : ℕ) := Fin N → Fin N → RatInterval

/-- Entrywise enclosure predicate: every entry `M i j : ℝ` lies inside `MI i j`. -/
def MatMem {N : ℕ} (M : Fin N → Fin N → ℝ) (MI : RatMatInterval N) : Prop :=
  ∀ i j : Fin N, RatInterval.mem (M i j) (MI i j)

/-- Exact real `N × N` matrix multiplication `(A * B)_{i,j} = ∑_k A_{i,k} B_{k,j}`. -/
def matMulReal {N : ℕ} (A B : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  ∑ k : Fin N, A i k * B k j

/-- Computable rational-interval matrix multiplication via `List.foldl` over `List.finRange N`. -/
def matMulIv {N : ℕ} (AI BI : RatMatInterval N) (i j : Fin N) : RatInterval :=
  (List.finRange N).foldl
    (fun acc k => RatInterval.add acc (RatInterval.mul (AI i k) (BI k j)))
    (RatInterval.point 0)

/-- Real `N × N` identity matrix. -/
def matIdReal (N : ℕ) (i j : Fin N) : ℝ :=
  if i = j then 1 else 0

/-- Exact rational-interval `N × N` identity matrix. -/
def matIdIv (N : ℕ) (i j : Fin N) : RatInterval :=
  RatInterval.point (if i = j then 1 else 0)

/-- Entrywise rational-interval matrix subtraction `AI - BI`. -/
def matSubIv {N : ℕ} (AI BI : RatMatInterval N) (i j : Fin N) : RatInterval :=
  RatInterval.sub (AI i j) (BI i j)

/-- Entrywise enclosure of the real identity matrix in `matIdIv`. -/
theorem matMem_id (N : ℕ) : MatMem (matIdReal N) (matIdIv N) := by
  intro i j
  by_cases h : i = j
  · subst h
    simpa [matIdReal, matIdIv] using RatInterval.mem_point (1 : ℚ)
  · simpa [matIdReal, matIdIv, h] using RatInterval.mem_point (0 : ℚ)

private lemma list_foldl_add_eq {α : Type*} (l : List α) (f : α → ℝ) (s : ℝ) :
    l.foldl (fun acc k => acc + f k) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private lemma mem_list_foldl_add {α : Type*} (l : List α)
    (f : α → ℝ) (g : α → RatInterval)
    (hfg : ∀ k ∈ l, RatInterval.mem (f k) (g k))
    (s : ℝ) (acc : RatInterval) (hacc : RatInterval.mem s acc) :
    RatInterval.mem (l.foldl (fun a k => a + f k) s)
      (l.foldl (fun a k => RatInterval.add a (g k)) acc) := by
  induction l generalizing s acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (fun k hk => hfg k (List.mem_cons_of_mem x hk))
      (s + f x) (RatInterval.add acc (g x))
      (RatInterval.mem_add hacc (hfg x (List.mem_cons_self x xs)))

private lemma sum_fin_eq_list_foldl {N : ℕ} (f : Fin N → ℝ) :
    ∑ k : Fin N, f k = (List.finRange N).foldl (fun acc k => acc + f k) 0 := by
  rw [list_foldl_add_eq, zero_add]
  have htoFinset : (List.finRange N).toFinset = (Finset.univ : Finset (Fin N)) := by
    ext k
    simp
  rw [← htoFinset, List.sum_toFinset f (List.nodup_finRange N)]

/-- Soundness of rational-interval matrix multiplication: `A ∈ AI` and `B ∈ BI` imply
    `matMulReal A B ∈ matMulIv AI BI`. -/
theorem matMem_mul {N : ℕ} {A B : Fin N → Fin N → ℝ} {AI BI : RatMatInterval N}
    (hA : MatMem A AI) (hB : MatMem B BI) :
    MatMem (matMulReal A B) (matMulIv AI BI) := by
  intro i j
  unfold matMulReal matMulIv
  rw [sum_fin_eq_list_foldl]
  refine mem_list_foldl_add (List.finRange N)
    (fun k => A i k * B k j)
    (fun k => RatInterval.mul (AI i k) (BI k j))
    (fun k _ => RatInterval.mem_mul (hA i k) (hB k j))
    0 (RatInterval.point 0) ?_
  simpa using RatInterval.mem_point (0 : ℚ)

/-- Soundness of rational-interval matrix subtraction: `A ∈ AI` and `B ∈ BI` imply
    `A - B ∈ matSubIv AI BI`. -/
theorem matMem_sub {N : ℕ} {A B : Fin N → Fin N → ℝ} {AI BI : RatMatInterval N}
    (hA : MatMem A AI) (hB : MatMem B BI) :
    MatMem (fun i j => A i j - B i j) (matSubIv AI BI) :=
  fun i j => RatInterval.mem_sub (hA i j) (hB i j)

private lemma abs_mat_vec_le_rowSum {N : ℕ} (M : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (i : Fin N) :
    |∑ j : Fin N, M i j * v j| ≤ (∑ j : Fin N, |M i j|) * ‖v‖ := by
  calc
    |∑ j : Fin N, M i j * v j|
        ≤ ∑ j : Fin N, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin N, |M i j| * |v j| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin N, |M i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
        exact mul_le_mul_of_nonneg_left hvj (abs_nonneg _)
    _ = (∑ j : Fin N, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-- Real `N × N` matrix acting as a bounded linear operator on `Fin N → ℝ` (with Mathlib's
    standard `ℓ^∞` sup norm `‖v‖ = sup_i |v i|`). -/
noncomputable def matCLM {N : ℕ} (M : Fin N → Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v i => ∑ j : Fin N, M i j * v j
      map_add' := fun u v => by
        ext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
    (∑ i : Fin N, ∑ j : Fin N, |M i j|)
    (fun v => by
      have hC_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |M i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (norm_nonneg v))]
      intro i
      rw [Real.norm_eq_abs]
      have hrow_le : ∑ j : Fin N, |M i j| ≤ ∑ k : Fin N, ∑ j : Fin N, |M k j| :=
        Finset.single_le_sum (f := fun k : Fin N => ∑ j : Fin N, |M k j|)
          (fun k _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      exact le_trans (abs_mat_vec_le_rowSum M v i)
        (mul_le_mul_of_nonneg_right hrow_le (norm_nonneg v)))

@[simp]
theorem matCLM_apply {N : ℕ} (M : Fin N → Fin N → ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (matCLM M v) i = ∑ j : Fin N, M i j * v j := rfl

/-- `matCLM` sends the identity matrix `matIdReal N` to `ContinuousLinearMap.id ℝ (Fin N → ℝ)`. -/
theorem matCLM_id (N : ℕ) :
    matCLM (matIdReal N) = ContinuousLinearMap.id ℝ (Fin N → ℝ) := by
  ext v i
  simp only [matCLM_apply, matIdReal, ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `matCLM` preserves matrix multiplication as operator composition. -/
theorem matCLM_comp {N : ℕ} (A B : Fin N → Fin N → ℝ) :
    (matCLM A).comp (matCLM B) = matCLM (matMulReal A B) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, matCLM_apply, matMulReal]
  calc
    ∑ k : Fin N, A i k * (∑ j : Fin N, B k j * v j)
        = ∑ k : Fin N, ∑ j : Fin N, A i k * (B k j * v j) :=
          Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin N, ∑ k : Fin N, A i k * (B k j * v j) := Finset.sum_comm
    _ = ∑ j : Fin N, (∑ k : Fin N, A i k * B k j) * v j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring

/-- `matCLM` preserves matrix subtraction. -/
theorem matCLM_sub {N : ℕ} (A B : Fin N → Fin N → ℝ) :
    matCLM A - matCLM B = matCLM (fun i j => A i j - B i j) := by
  ext v i
  simp only [ContinuousLinearMap.sub_apply, Pi.sub_apply, matCLM_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/--
**Certified `ℓ^∞` Max-Row-Sum Operator Norm Bound (`opNorm_matCLM_le_rowSum`)**:
If `0 ≤ C` and every row sum satisfies `∑ j : Fin N, |M i j| ≤ C`, then `‖matCLM M‖ ≤ C`.
-/
theorem opNorm_matCLM_le_rowSum {N : ℕ} (M : Fin N → Fin N → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hrow : ∀ i : Fin N, ∑ j : Fin N, |M i j| ≤ C) :
    ‖matCLM M‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg v))]
  intro i
  rw [matCLM_apply, Real.norm_eq_abs]
  exact le_trans (abs_mat_vec_le_rowSum M v i)
    (mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg v))

/--
**Rational-Interval Matrix Operator Norm Certificate (`opNorm_matCLM_le_of_matMem`)**:
If `MatMem M MI`, `0 ≤ q`, and every row of `MI` satisfies
`∑ j : Fin N, RatInterval.absUpper (MI i j) ≤ q`, then `‖matCLM M‖ ≤ (q : ℝ)`.
-/
theorem opNorm_matCLM_le_of_matMem {N : ℕ} {M : Fin N → Fin N → ℝ} {MI : RatMatInterval N}
    (hM : MatMem M MI) (q : ℚ) (hq : 0 ≤ q)
    (hrow : ∀ i : Fin N, ∑ j : Fin N, RatInterval.absUpper (MI i j) ≤ q) :
    ‖matCLM M‖ ≤ (q : ℝ) := by
  refine opNorm_matCLM_le_rowSum M (q : ℝ) (by exact_mod_cast hq) fun i => ?_
  have hq_i : ((∑ j : Fin N, RatInterval.absUpper (MI i j) : ℚ) : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hrow i
  calc
    ∑ j : Fin N, |M i j|
        ≤ ∑ j : Fin N, (RatInterval.absUpper (MI i j) : ℝ) :=
          Finset.sum_le_sum fun j _ => RatInterval.abs_le_absUpper (hM i j)
    _ = ((∑ j : Fin N, RatInterval.absUpper (MI i j) : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (q : ℝ) := hq_i

/--
**Finite-Matrix Rational-Interval Neumann Invertibility Certificate (`finite_matrix_neumann_cert`)**:
Given real `N × N` matrices `A, Y` enclosed in rational interval matrices `AI, YI`, if `0 ≤ q < 1`,
`0 ≤ yNorm`, and the rational-interval row sums of `I - YI * AI`, `I - AI * YI`, and `YI` satisfy
`≤ q`, `≤ q`, and `≤ yNorm` respectively, then:
1. `‖id - matCLM Y ∘ matCLM A‖ ≤ (q : ℝ)`,
2. `‖id - matCLM A ∘ matCLM Y‖ ≤ (q : ℝ)`,
3. `‖matCLM Y‖ ≤ (yNorm : ℝ)`, and
4. `matCLM A` is invertible (`∃ Ainv : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ)`) with
   `‖Ainv.symm.toContinuousLinearMap‖ ≤ (yNorm : ℝ) / (1 - (q : ℝ))`.
-/
theorem finite_matrix_neumann_cert {N : ℕ}
    {A Y : Fin N → Fin N → ℝ} {AI YI : RatMatInterval N}
    (hA : MatMem A AI) (hY : MatMem Y YI)
    (q yNorm : ℚ) (hq_nn : 0 ≤ q) (hq_lt : q < 1) (hyNorm_nn : 0 ≤ yNorm)
    (hL_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (matSubIv (matIdIv N) (matMulIv YI AI) i j) ≤ q)
    (hR_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (matSubIv (matIdIv N) (matMulIv AI YI) i j) ≤ q)
    (hY_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (YI i j) ≤ yNorm) :
    ‖ContinuousLinearMap.id ℝ (Fin N → ℝ) - (matCLM Y).comp (matCLM A)‖ ≤ (q : ℝ) ∧
    ‖ContinuousLinearMap.id ℝ (Fin N → ℝ) - (matCLM A).comp (matCLM Y)‖ ≤ (q : ℝ) ∧
    ‖matCLM Y‖ ≤ (yNorm : ℝ) ∧
    ∃ Ainv : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ),
      Ainv.toContinuousLinearMap = matCLM A ∧
      Function.Bijective (matCLM A) ∧
      ‖Ainv.symm.toContinuousLinearMap‖ ≤ (yNorm : ℝ) / (1 - (q : ℝ)) := by
  have hL_mem : MatMem (fun i j => matIdReal N i j - matMulReal Y A i j)
      (matSubIv (matIdIv N) (matMulIv YI AI)) :=
    matMem_sub (matMem_id N) (matMem_mul hY hA)
  have hR_mem : MatMem (fun i j => matIdReal N i j - matMulReal A Y i j)
      (matSubIv (matIdIv N) (matMulIv AI YI)) :=
    matMem_sub (matMem_id N) (matMem_mul hA hY)
  have hL : ‖ContinuousLinearMap.id ℝ (Fin N → ℝ) - (matCLM Y).comp (matCLM A)‖ ≤ (q : ℝ) := by
    rw [← matCLM_id N, matCLM_comp, matCLM_sub]
    exact opNorm_matCLM_le_of_matMem hL_mem q hq_nn hL_row
  have hR : ‖ContinuousLinearMap.id ℝ (Fin N → ℝ) - (matCLM A).comp (matCLM Y)‖ ≤ (q : ℝ) := by
    rw [← matCLM_id N, matCLM_comp, matCLM_sub]
    exact opNorm_matCLM_le_of_matMem hR_mem q hq_nn hR_row
  have hY_norm : ‖matCLM Y‖ ≤ (yNorm : ℝ) :=
    opNorm_matCLM_le_of_matMem hY yNorm hyNorm_nn hY_row
  have hq_lt_r : (q : ℝ) < 1 := by exact_mod_cast hq_lt
  have h1q_pos : (0 : ℝ) < 1 - (q : ℝ) := sub_pos.mpr hq_lt_r
  rcases neumann_equiv_of_approx_inv (matCLM A) (matCLM Y) (q : ℝ) hq_lt_r hL hR with
    ⟨Ainv, hAinv_eq, hAinv_bij, hAinv_norm⟩
  have hAinv_bound : ‖Ainv.symm.toContinuousLinearMap‖ ≤ (yNorm : ℝ) / (1 - (q : ℝ)) :=
    le_trans hAinv_norm (div_le_div_of_nonneg_right hY_norm (le_of_lt h1q_pos))
  exact ⟨hL, hR, hY_norm, ⟨Ainv, hAinv_eq, hAinv_bij, hAinv_bound⟩⟩

end RatMatIntervalSection

/-! ## Pillar 2: Coupled Concrete Finite Matrix × Infinite `WeightedL1 ν` Tail Block-Schur Theorem -/

section ConcreteMatrixWeightedL1BlockSchur

/--
Explicit rational upper bound `C_M` on the Banachiewicz–Schur inverse norm
`‖(blockOp (matCLM A) B C D)⁻¹‖` with identity tail preconditioner `D₀ = id` (`‖D₀⁻¹‖ ≤ 1`),
expressed purely in `ℚ` from `(qA, yNorm, bB, bC, bDD)`.
-/
def blockSchurInvBoundRat (qA yNorm bB bC bDD : ℚ) : ℚ :=
  let aB : ℚ := yNorm / (1 - qA)
  let qS : ℚ := bDD + bC * aB * bB
  let sB : ℚ := 1 / (1 - qS)
  max (aB * (1 + bB * sB * (1 + bC * aB))) (sB * (1 + bC * aB))

/--
**Coupled Concrete Finite Matrix × Infinite `WeightedL1 ν` Tail Block-Schur Invertibility Theorem
(`concrete_matrix_weightedL1_block_schur_invertible`)**:
Combines `finite_matrix_neumann_cert` on `X = (Fin N → ℝ)` with
`S3SchurAndBanachCAP.block_schur_invertible_of_tail_bound` on `Y = WeightedL1 ν` (using the
identity tail preconditioner `D₀ = ContinuousLinearEquiv.refl ℝ (WeightedL1 ν)`).
From purely rational interval row-sum bounds `(qA, yNorm)` and tail/coupling bounds `(bB, bC, bDD)`
satisfying `qA < 1` and `bDD + bC * (yNorm / (1 - qA)) * bB < 1`, certifies that the full
infinite-dimensional operator `blockOp (matCLM A) B C D` is a continuous linear isomorphism on
`(Fin N → ℝ) × WeightedL1 ν` with explicit rational inverse norm bound
`C_M := blockSchurInvBoundRat qA yNorm bB bC bDD`.
-/
theorem concrete_matrix_weightedL1_block_schur_invertible
    {N : ℕ} {ν : ℝ}
    (A Y : Fin N → Fin N → ℝ) (AI YI : RatMatInterval N)
    (B : WeightedL1 ν →L[ℝ] (Fin N → ℝ))
    (C : (Fin N → ℝ) →L[ℝ] WeightedL1 ν)
    (D : WeightedL1 ν →L[ℝ] WeightedL1 ν)
    (qA yNorm bB bC bDD : ℚ)
    (hA : MatMem A AI) (hY : MatMem Y YI)
    (hqA_nn : 0 ≤ qA) (hqA_lt : qA < 1) (hyNorm_nn : 0 ≤ yNorm)
    (hL_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (matSubIv (matIdIv N) (matMulIv YI AI) i j) ≤ qA)
    (hR_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (matSubIv (matIdIv N) (matMulIv AI YI) i j) ≤ qA)
    (hY_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (YI i j) ≤ yNorm)
    (hB : ‖B‖ ≤ (bB : ℝ))
    (hC : ‖C‖ ≤ (bC : ℝ))
    (hDD : ‖D - ContinuousLinearMap.id ℝ (WeightedL1 ν)‖ ≤ (bDD : ℝ))
    (hqS : bDD + bC * (yNorm / (1 - qA)) * bB < 1) :
    let C_M : ℚ := blockSchurInvBoundRat qA yNorm bB bC bDD
    ∃ (Ainv : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ))
      (Sinv : WeightedL1 ν ≃L[ℝ] WeightedL1 ν)
      (M_equiv : ((Fin N → ℝ) × WeightedL1 ν) ≃L[ℝ] ((Fin N → ℝ) × WeightedL1 ν)),
      Ainv.toContinuousLinearMap = matCLM A ∧
      Sinv.toContinuousLinearMap = D - C.comp (Ainv.symm.toContinuousLinearMap.comp B) ∧
      M_equiv.toContinuousLinearMap = blockOp (matCLM A) B C D ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (C_M : ℝ) ∧
      (∀ z : (Fin N → ℝ) × WeightedL1 ν,
        ‖z‖ ≤ (C_M : ℝ) * ‖blockOp (matCLM A) B C D z‖) := by
  intro C_M
  rcases finite_matrix_neumann_cert hA hY qA yNorm hqA_nn hqA_lt hyNorm_nn hL_row hR_row hY_row
    with ⟨hAL, hAR, hY_norm, _⟩
  let D0 : WeightedL1 ν ≃L[ℝ] WeightedL1 ν := ContinuousLinearEquiv.refl ℝ (WeightedL1 ν)
  have hD0_to : D0.toContinuousLinearMap = ContinuousLinearMap.id ℝ (WeightedL1 ν) := rfl
  have hD0_inv : ‖D0.symm.toContinuousLinearMap‖ ≤ (1 : ℝ) := by
    change ‖ContinuousLinearMap.id ℝ (WeightedL1 ν)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  have hqA_lt_r : (qA : ℝ) < 1 := by exact_mod_cast hqA_lt
  have h1qA_pos : (0 : ℝ) < 1 - (qA : ℝ) := sub_pos.mpr hqA_lt_r
  have hbB_nn : (0 : ℝ) ≤ (bB : ℝ) := le_trans (norm_nonneg B) hB
  have hbC_nn : (0 : ℝ) ≤ (bC : ℝ) := le_trans (norm_nonneg C) hC
  have hbDD_nn : (0 : ℝ) ≤ (bDD : ℝ) := le_trans (norm_nonneg _) hDD
  set aB_real : ℝ := ‖matCLM Y‖ / (1 - (qA : ℝ))
  set aB_rat : ℝ := (yNorm : ℝ) / (1 - (qA : ℝ))
  have haB_nn : 0 ≤ aB_real := div_nonneg (norm_nonneg _) (le_of_lt h1qA_pos)
  have haB_le : aB_real ≤ aB_rat :=
    div_le_div_of_nonneg_right hY_norm (le_of_lt h1qA_pos)
  have haB_rat_nn : 0 ≤ aB_rat := le_trans haB_nn haB_le
  set qS_real : ℝ := (1 : ℝ) * ((bDD : ℝ) + (bC : ℝ) * aB_real * (bB : ℝ))
  set qS_rat : ℝ := (bDD : ℝ) + (bC : ℝ) * aB_rat * (bB : ℝ)
  have hqS_rat_lt : qS_rat < 1 := by
    have hqS_r :
        ((bDD + bC * (yNorm / (1 - qA)) * bB : ℚ) : ℝ) < (1 : ℝ) := by
      exact_mod_cast hqS
    simpa [qS_rat, aB_rat] using hqS_r
  have hqS_le : qS_real ≤ qS_rat := by
    dsimp only [qS_real, qS_rat]
    rw [one_mul]
    refine add_le_add_left ?_ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haB_le hbC_nn) hbB_nn
  have hqS_real_lt : qS_real < 1 := lt_of_le_of_lt hqS_le hqS_rat_lt
  have hDD' : ‖D - D0.toContinuousLinearMap‖ ≤ (bDD : ℝ) := by
    simpa [hD0_to] using hDD
  rcases block_schur_invertible_of_tail_bound (matCLM A) B C D (matCLM Y) (qA : ℝ)
    hqA_lt_r hAL hAR D0 (bB : ℝ) (bC : ℝ) (bDD : ℝ) 1 hB hC hDD' hD0_inv hqS_real_lt with
    ⟨Ainv, Sinv, M_equiv, hAinv_eq, hSinv_eq, hM_eq, hM_norm, hM_coerc⟩
  set sB_real : ℝ := (1 : ℝ) / (1 - qS_real)
  set sB_rat : ℝ := (1 : ℝ) / (1 - qS_rat)
  have h1qS_rat_pos : 0 < 1 - qS_rat := sub_pos.mpr hqS_rat_lt
  have hsB_nn : 0 ≤ sB_real := div_nonneg zero_le_one (sub_nonneg.mpr (le_of_lt hqS_real_lt))
  have hsB_le : sB_real ≤ sB_rat :=
    div_le_div_of_nonneg_left zero_le_one h1qS_rat_pos (sub_le_sub_left hqS_le 1)
  have hsB_rat_nn : 0 ≤ sB_rat := le_trans hsB_nn hsB_le
  have hterm_ca : 1 + (bC : ℝ) * aB_real ≤ 1 + (bC : ℝ) * aB_rat :=
    add_le_add_left (mul_le_mul_of_nonneg_left haB_le hbC_nn) 1
  have hterm_ca_nn : 0 ≤ 1 + (bC : ℝ) * aB_real := by positivity
  have hrow2_le :
      sB_real * (1 + (bC : ℝ) * aB_real) ≤ sB_rat * (1 + (bC : ℝ) * aB_rat) :=
    mul_le_mul hsB_le hterm_ca hterm_ca_nn hsB_rat_nn
  have hrow1_inner :
      1 + (bB : ℝ) * sB_real * (1 + (bC : ℝ) * aB_real) ≤
        1 + (bB : ℝ) * sB_rat * (1 + (bC : ℝ) * aB_rat) := by
    have hmul :
        (bB : ℝ) * (sB_real * (1 + (bC : ℝ) * aB_real)) ≤
          (bB : ℝ) * (sB_rat * (1 + (bC : ℝ) * aB_rat)) :=
      mul_le_mul_of_nonneg_left hrow2_le hbB_nn
    linarith
  have hrow1_le :
      aB_real * (1 + (bB : ℝ) * sB_real * (1 + (bC : ℝ) * aB_real)) ≤
        aB_rat * (1 + (bB : ℝ) * sB_rat * (1 + (bC : ℝ) * aB_rat)) :=
    mul_le_mul haB_le hrow1_inner (by positivity) haB_rat_nn
  have hCM_cast :
      (C_M : ℝ) =
        max (aB_rat * (1 + (bB : ℝ) * sB_rat * (1 + (bC : ℝ) * aB_rat)))
          (sB_rat * (1 + (bC : ℝ) * aB_rat)) := by
    dsimp only [C_M, blockSchurInvBoundRat, aB_rat, qS_rat, sB_rat]
    push_cast
    rfl
  have hCM_le :
      max (aB_real * (1 + (bB : ℝ) * sB_real * (1 + (bC : ℝ) * aB_real)))
          (sB_real * (1 + (bC : ℝ) * aB_real)) ≤ (C_M : ℝ) := by
    rw [hCM_cast]
    exact max_le_max hrow1_le hrow2_le
  have hM_norm' : ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (C_M : ℝ) :=
    le_trans hM_norm hCM_le
  refine ⟨Ainv, Sinv, M_equiv, hAinv_eq, hSinv_eq, hM_eq, hM_norm', ?_⟩
  intro z
  exact le_trans (hM_coerc z) (mul_le_mul_of_nonneg_right hCM_le (norm_nonneg _))

end ConcreteMatrixWeightedL1BlockSchur

/-! ## Pillar 3: Unconditional In-Kernel Verified 4×4 Matrix × Infinite `WeightedL1 (11/10)` Certification -/

section VerifiedConcrete4x4BlockSchur

/-- Concrete nontrivial symmetric tridiagonal 4×4 rational Galerkin model matrix:
    diagonal `[2, 3, 5, 7]`, off-diagonal coupling `1 / 10`. -/
def cap3ModelARat (i j : Fin 4) : ℚ :=
  match i.1, j.1 with
  | 0, 0 => 2
  | 1, 1 => 3
  | 2, 2 => 5
  | 3, 3 => 7
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 2 => 1 / 10
  | _, _ => 0

/-- Concrete nontrivial tridiagonal 4×4 rational approximate inverse `Y ≈ A⁻¹`
    (first-order Neumann preconditioner `D⁻¹ - D⁻¹ E D⁻¹`). -/
def cap3ModelYRat (i j : Fin 4) : ℚ :=
  match i.1, j.1 with
  | 0, 0 => 1 / 2
  | 1, 1 => 1 / 3
  | 2, 2 => 1 / 5
  | 3, 3 => 1 / 7
  | 0, 1 | 1, 0 => -1 / 60
  | 1, 2 | 2, 1 => -1 / 150
  | 2, 3 | 3, 2 => -1 / 350
  | _, _ => 0

/-- Real 4×4 Galerkin model matrix `cap3ModelA : Fin 4 → Fin 4 → ℝ`. -/
def cap3ModelA (i j : Fin 4) : ℝ := (cap3ModelARat i j : ℝ)

/-- Real 4×4 approximate inverse `cap3ModelY : Fin 4 → Fin 4 → ℝ`. -/
def cap3ModelY (i j : Fin 4) : ℝ := (cap3ModelYRat i j : ℝ)

/-- Exact rational-interval enclosure of `cap3ModelA`. -/
def cap3ModelAI : RatMatInterval 4 := fun i j => RatInterval.point (cap3ModelARat i j)

/-- Exact rational-interval enclosure of `cap3ModelY`. -/
def cap3ModelYI : RatMatInterval 4 := fun i j => RatInterval.point (cap3ModelYRat i j)

theorem cap3ModelA_mem : MatMem cap3ModelA cap3ModelAI :=
  fun i j => RatInterval.mem_point (cap3ModelARat i j)

theorem cap3ModelY_mem : MatMem cap3ModelY cap3ModelYI :=
  fun i j => RatInterval.mem_point (cap3ModelYRat i j)

private lemma ratInterval_ext {I J : RatInterval} (hlo : I.lo = J.lo) (hhi : I.hi = J.hi) :
    I = J := by
  cases I
  cases J
  simp only [RatInterval.mk.injEq]
  exact ⟨hlo, hhi⟩

private lemma ratInterval_add_point (a b : ℚ) :
    RatInterval.add (RatInterval.point a) (RatInterval.point b) = RatInterval.point (a + b) :=
  ratInterval_ext rfl rfl

private lemma ratInterval_sub_point (a b : ℚ) :
    RatInterval.sub (RatInterval.point a) (RatInterval.point b) = RatInterval.point (a - b) :=
  ratInterval_ext (by simp [RatInterval.sub, RatInterval.add, RatInterval.neg, RatInterval.point,
    sub_eq_add_neg])
    (by simp [RatInterval.sub, RatInterval.add, RatInterval.neg, RatInterval.point,
      sub_eq_add_neg])

private lemma ratInterval_mul_point (a b : ℚ) :
    RatInterval.mul (RatInterval.point a) (RatInterval.point b) = RatInterval.point (a * b) :=
  ratInterval_ext (by simp [RatInterval.mul, RatInterval.point])
    (by simp [RatInterval.mul, RatInterval.point])

private lemma ratInterval_add_zero_left (I : RatInterval) :
    RatInterval.add (RatInterval.point 0) I = I :=
  ratInterval_ext (zero_add I.lo) (zero_add I.hi)

private lemma ratInterval_add_zero_right (I : RatInterval) :
    RatInterval.add I (RatInterval.point 0) = I :=
  ratInterval_ext (add_zero I.lo) (add_zero I.hi)

private lemma ratInterval_mul_zero_left (J : RatInterval) :
    RatInterval.mul (RatInterval.point 0) J = RatInterval.point 0 :=
  ratInterval_ext (by simp [RatInterval.mul, RatInterval.point])
    (by simp [RatInterval.mul, RatInterval.point])

private lemma ratInterval_mul_zero_right (I : RatInterval) :
    RatInterval.mul I (RatInterval.point 0) = RatInterval.point 0 :=
  ratInterval_ext (by simp [RatInterval.mul, RatInterval.point])
    (by simp [RatInterval.mul, RatInterval.point])

private lemma ratInterval_mul_point_left (a : ℚ) (J : RatInterval) :
    RatInterval.mul (RatInterval.point a) J =
      { lo := min (a * J.lo) (a * J.hi)
        hi := max (a * J.lo) (a * J.hi)
        valid := le_trans (min_le_left _ _) (le_max_left _ _) } :=
  ratInterval_ext (by simp [RatInterval.mul, RatInterval.point])
    (by simp [RatInterval.mul, RatInterval.point])

private lemma ratInterval_mul_point_right (I : RatInterval) (b : ℚ) :
    RatInterval.mul I (RatInterval.point b) =
      { lo := min (I.lo * b) (I.hi * b)
        hi := max (I.lo * b) (I.hi * b)
        valid := le_trans (min_le_left _ _) (le_max_left _ _) } :=
  ratInterval_ext (by simp [RatInterval.mul, RatInterval.point])
    (by simp [RatInterval.mul, RatInterval.point])

private lemma ratInterval_absUpper_point (a : ℚ) :
    RatInterval.absUpper (RatInterval.point a) = |a| := by
  simp [RatInterval.absUpper, RatInterval.point]

private lemma rat_abs_ite (a : ℚ) : |a| = if 0 ≤ a then a else -a := by
  split_ifs with h
  · exact abs_of_nonneg h
  · exact abs_of_neg (lt_of_not_ge h)

private lemma rat_max_ite (a b : ℚ) : max a b = if a ≤ b then b else a := max_def a b

private lemma rat_min_ite (a b : ℚ) : min a b = if a ≤ b then a else b := min_def a b

private lemma list_finRange_four :
    List.finRange 4 = [(0 : Fin 4), 1, 2, 3] := rfl

private lemma fin4_val_3 : ((3 : Fin 4) : ℕ) = 3 := rfl

/-- Certified rational-interval left-defect row-sum bound `‖I - Y A‖_∞ ≤ 1 / 300`. -/
theorem cap3Model_left_defect_row_le :
    ∀ i : Fin 4,
      ∑ j : Fin 4,
        RatInterval.absUpper (matSubIv (matIdIv 4) (matMulIv cap3ModelYI cap3ModelAI) i j) ≤
        (1 / 300 : ℚ) := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_four, matSubIv, matIdIv, matMulIv, list_finRange_four,
      List.foldl_cons, List.foldl_nil, cap3ModelAI, cap3ModelYI,
      ratInterval_mul_point, ratInterval_add_point, ratInterval_sub_point,
      ratInterval_absUpper_point, cap3ModelARat, cap3ModelYRat, Fin.ext_iff, fin4_val_3,
      rat_abs_ite] <;>
    norm_num

/-- Certified rational-interval right-defect row-sum bound `‖I - A Y‖_∞ ≤ 1 / 300`. -/
theorem cap3Model_right_defect_row_le :
    ∀ i : Fin 4,
      ∑ j : Fin 4,
        RatInterval.absUpper (matSubIv (matIdIv 4) (matMulIv cap3ModelAI cap3ModelYI) i j) ≤
        (1 / 300 : ℚ) := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_four, matSubIv, matIdIv, matMulIv, list_finRange_four,
      List.foldl_cons, List.foldl_nil, cap3ModelAI, cap3ModelYI,
      ratInterval_mul_point, ratInterval_add_point, ratInterval_sub_point,
      ratInterval_absUpper_point, cap3ModelARat, cap3ModelYRat, Fin.ext_iff, fin4_val_3,
      rat_abs_ite] <;>
    norm_num

/-- Certified rational-interval row-sum norm bound `‖Y‖_∞ ≤ 31 / 60`. -/
theorem cap3Model_Y_row_le :
    ∀ i : Fin 4,
      ∑ j : Fin 4, RatInterval.absUpper (cap3ModelYI i j) ≤ (31 / 60 : ℚ) := by
  intro i
  fin_cases i <;>
    simp only [Fin.sum_univ_four, cap3ModelYI, ratInterval_absUpper_point, cap3ModelYRat,
      rat_abs_ite] <;>
    norm_num

private lemma nu11_ge_one : (1 : ℝ) ≤ (11 / 10 : ℝ) := by norm_num
private lemma nu11_pos : (0 : ℝ) < (11 / 10 : ℝ) := by norm_num

/--
Concrete nontrivial tail-to-core coupling operator `cap3ModelB : WeightedL1 (11/10) →L[ℝ] (Fin 4 → ℝ)`,
evaluating the real parts of coordinates `0..3` scaled by `1 / 20`.
-/
noncomputable def cap3ModelB : WeightedL1 (11 / 10) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun a i => (1 / 20 : ℝ) * (a.coeff i.1).re
      map_add' := fun a b => by
        ext i
        simp only [Pi.add_apply, WeightedL1.coeff_add, Complex.add_re]
        ring
      map_smul' := fun r a => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, WeightedL1.coeff_smul_real,
          Complex.re_ofReal_mul]
        ring }
    (1 / 20 : ℝ)
    (fun a => by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hre : |(a.coeff i.1).re| ≤ ‖a.coeff i.1‖ := by
        rw [Complex.norm_eq_abs]
        exact Complex.abs_re_le_abs (a.coeff i.1)
      have hpow : (1 : ℝ) ≤ (11 / 10 : ℝ) ^ i.1 := one_le_pow₀ nu11_ge_one
      have hle : ‖a.coeff i.1‖ ≤ ‖a.coeff i.1‖ * (11 / 10 : ℝ) ^ i.1 := by
        simpa using mul_le_mul_of_nonneg_left hpow (norm_nonneg (a.coeff i.1))
      exact le_trans hre (le_trans hle (WeightedL1.norm_coeff_mul_pow_le nu11_pos a i.1)))

theorem opNorm_cap3ModelB_le : ‖cap3ModelB‖ ≤ ((1 / 20 : ℚ) : ℝ) := by
  have h : ‖cap3ModelB‖ ≤ (1 / 20 : ℝ) :=
    LinearMap.mkContinuous_norm_le _ (by norm_num) _
  simpa using h

/--
Concrete nontrivial core-to-tail coupling operator `cap3ModelC : (Fin 4 → ℝ) →L[ℝ] WeightedL1 (11/10)`,
injecting `v : Fin 4 → ℝ` into modes `0..3` of `WeightedL1 (11/10)` scaled by `1 / 20`.
-/
noncomputable def cap3ModelC : (Fin 4 → ℝ) →L[ℝ] WeightedL1 (11 / 10) :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        polyToWeightedL1 nu11_pos 4 (fun j => if h : j < 4 then (1 / 20 : ℝ) * v ⟨j, h⟩ else 0)
      map_add' := fun u v => by
        refine WeightedL1.ext_coeff nu11_pos fun k => ?_
        simp only [WeightedL1.coeff_add, coeff_polyToWeightedL1]
        by_cases hk : k < 4
        · simp only [hk, ↓reduceIte, ↓reduceDIte, Pi.add_apply]
          push_cast
          ring
        · simp [hk]
      map_smul' := fun r v => by
        refine WeightedL1.ext_coeff nu11_pos fun k => ?_
        simp only [WeightedL1.coeff_smul_real, coeff_polyToWeightedL1, RingHom.id_apply]
        by_cases hk : k < 4
        · simp only [hk, ↓reduceIte, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        · simp [hk] }
    (4641 / 20000 : ℝ)
    (fun v => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_polyToWeightedL1 nu11_pos 4]
      have hsum4 :
          (∑ j ∈ Finset.range 4,
            |(if h : j < 4 then (1 / 20 : ℝ) * v ⟨j, h⟩ else 0)| * (11 / 10 : ℝ) ^ j) =
          (1 / 20 : ℝ) * (|v 0| * (11 / 10 : ℝ) ^ 0 + |v 1| * (11 / 10 : ℝ) ^ 1 +
            |v 2| * (11 / 10 : ℝ) ^ 2 + |v 3| * (11 / 10 : ℝ) ^ 3) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [Nat.reduceLT, ↓reduceDIte, zero_add, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
        have hv0 : v ⟨0, by decide⟩ = v 0 := rfl
        have hv1 : v ⟨1, by decide⟩ = v 1 := rfl
        have hv2 : v ⟨2, by decide⟩ = v 2 := rfl
        have hv3 : v ⟨3, by decide⟩ = v 3 := rfl
        rw [hv0, hv1, hv2, hv3]
        ring
      rw [hsum4]
      have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
      have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
      have h2 : |v 2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2
      have h3 : |v 3| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 3
      linarith)

theorem opNorm_cap3ModelC_le : ‖cap3ModelC‖ ≤ ((4641 / 20000 : ℚ) : ℝ) := by
  have h : ‖cap3ModelC‖ ≤ (4641 / 20000 : ℝ) :=
    LinearMap.mkContinuous_norm_le _ (by norm_num) _
  simpa using h

/--
Genuine infinite-dimensional inverse-Laplacian tail operator on `WeightedL1 (11/10)`:
`cap3ModelD = id - (1 / 10) • (k0CLM _ 2).restrictScalars ℝ`.
-/
noncomputable def cap3ModelD : WeightedL1 (11 / 10) →L[ℝ] WeightedL1 (11 / 10) :=
  ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10)) -
    (1 / 10 : ℝ) • (k0CLM nu11_ge_one 2).restrictScalars ℝ

theorem opNorm_cap3ModelD_sub_id_le :
    ‖cap3ModelD - ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10))‖ ≤ ((7 / 400 : ℚ) : ℝ) := by
  have hsub :
      cap3ModelD - ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10)) =
        -((1 / 10 : ℝ) • (k0CLM nu11_ge_one 2).restrictScalars ℝ) := by
    unfold cap3ModelD
    abel
  have hbound : ‖cap3ModelD - ContinuousLinearMap.id ℝ (WeightedL1 (11 / 10))‖ ≤ (7 / 400 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun a => ?_
    rw [hsub]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    have hle : ‖((k0CLM nu11_ge_one 2).restrictScalars ℝ) a‖ ≤ (7 / 40 : ℝ) * ‖a‖ := by
      change ‖k0Seq nu11_ge_one 2 a‖ ≤ (7 / 40 : ℝ) * ‖a‖
      have hk := norm_k0Seq_le nu11_ge_one 2 a
      have hconst : ((11 / 10 : ℝ) + 1) / (4 * ((2 + 1 : ℕ) : ℝ)) = (7 / 40 : ℝ) := by norm_num
      rw [hconst] at hk
      exact hk
    linarith
  simpa using hbound

/--
**Tight Unconditional In-Kernel Verified 4×4 Matrix × Infinite `WeightedL1 (11/10)` Block-Schur
Certification (`verified_concrete_4x4_plus_weightedL1_block_schur_tight`)**:
Zero hypotheses, zero `sorry`, zero `native_decide`: certifies full infinite-dimensional
invertibility of `blockOp (matCLM cap3ModelA) cap3ModelB cap3ModelC cap3ModelD` on
`(Fin 4 → ℝ) × WeightedL1 (11/10)` with tight certified inverse norm bound `‖M⁻¹‖ ≤ 6 / 5`.
-/
theorem verified_concrete_4x4_plus_weightedL1_block_schur_tight :
    ∃ M_equiv :
      ((Fin 4 → ℝ) × WeightedL1 (11 / 10)) ≃L[ℝ] ((Fin 4 → ℝ) × WeightedL1 (11 / 10)),
      M_equiv.toContinuousLinearMap =
        blockOp (matCLM cap3ModelA) cap3ModelB cap3ModelC cap3ModelD ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (6 / 5 : ℝ) ∧
      (∀ z : (Fin 4 → ℝ) × WeightedL1 (11 / 10),
        ‖z‖ ≤ (6 / 5 : ℝ) * ‖blockOp (matCLM cap3ModelA) cap3ModelB cap3ModelC cap3ModelD z‖) := by
  have hqS :
      (7 / 400 : ℚ) + (4641 / 20000 : ℚ) * ((31 / 60 : ℚ) / (1 - (1 / 300 : ℚ))) * (1 / 20 : ℚ) <
        1 := by norm_num
  rcases concrete_matrix_weightedL1_block_schur_invertible
      cap3ModelA cap3ModelY cap3ModelAI cap3ModelYI
      cap3ModelB cap3ModelC cap3ModelD
      (1 / 300 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ) (7 / 400 : ℚ)
      cap3ModelA_mem cap3ModelY_mem
      (by norm_num) (by norm_num) (by norm_num)
      cap3Model_left_defect_row_le cap3Model_right_defect_row_le cap3Model_Y_row_le
      opNorm_cap3ModelB_le opNorm_cap3ModelC_le opNorm_cap3ModelD_sub_id_le hqS with
    ⟨_, _, M_equiv, _, _, hM_eq, hM_norm, hM_coerc⟩
  have hCM_le_q :
      blockSchurInvBoundRat (1 / 300 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ)
        (7 / 400 : ℚ) ≤ (6 / 5 : ℚ) := by
    dsimp only [blockSchurInvBoundRat]
    rw [rat_max_ite]
    norm_num
  have hCM_le :
      (blockSchurInvBoundRat (1 / 300 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ)
        (7 / 400 : ℚ) : ℝ) ≤ (6 / 5 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hCM_le_q
    simpa using h
  refine ⟨M_equiv, hM_eq, le_trans hM_norm hCM_le, fun z => ?_⟩
  exact le_trans (hM_coerc z) (mul_le_mul_of_nonneg_right hCM_le (norm_nonneg _))

/--
**Unconditional In-Kernel Verified 4×4 Real Matrix × Infinite `WeightedL1 (11/10)` (`k0CLM`)
Block-Schur Certification (`verified_concrete_4x4_plus_weightedL1_block_schur`)**:
Zero hypotheses, zero `sorry`, zero `native_decide`: certifies full infinite-dimensional
invertibility of `blockOp (matCLM cap3ModelA) cap3ModelB cap3ModelC cap3ModelD` with
`‖M_equiv.symm.toContinuousLinearMap‖ ≤ (2 : ℝ)`.
-/
theorem verified_concrete_4x4_plus_weightedL1_block_schur :
    ∃ M_equiv :
      ((Fin 4 → ℝ) × WeightedL1 (11 / 10)) ≃L[ℝ] ((Fin 4 → ℝ) × WeightedL1 (11 / 10)),
      M_equiv.toContinuousLinearMap =
        blockOp (matCLM cap3ModelA) cap3ModelB cap3ModelC cap3ModelD ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (2 : ℝ) := by
  rcases verified_concrete_4x4_plus_weightedL1_block_schur_tight with
    ⟨M_equiv, hM_eq, hM_norm, _⟩
  exact ⟨M_equiv, hM_eq, le_trans hM_norm (by norm_num)⟩

/-- Non-degenerate interval-matrix enclosure `[A_{i,j} - 1/10000, A_{i,j} + 1/10000]` around
    `cap3ModelARat`, modeling transcendental Galerkin matrix entries with interval width `2 × 10⁻⁴`. -/
def cap3ModelAIntervalBall : RatMatInterval 4 :=
  fun i j =>
    { lo := cap3ModelARat i j - 1 / 10000
      hi := cap3ModelARat i j + 1 / 10000
      valid := by linarith }

/--
**Non-Degenerate Interval-Matrix Family Certification
(`verified_perturbed_4x4_interval_plus_weightedL1_block_schur`)**:
Certifies simultaneously for **EVERY** real 4×4 matrix `A' : Fin 4 → Fin 4 → ℝ` enclosed in the
non-degenerate rational interval box `cap3ModelAIntervalBall` (`|A'_{i,j} - A_{i,j}| ≤ 10⁻⁴`)
that the coupled infinite-dimensional operator
`blockOp (matCLM A') cap3ModelB cap3ModelC cap3ModelD` on `(Fin 4 → ℝ) × WeightedL1 (11/10)` is
a continuous linear isomorphism with `‖M⁻¹‖ ≤ 6 / 5`.
-/
theorem verified_perturbed_4x4_interval_plus_weightedL1_block_schur
    (A' : Fin 4 → Fin 4 → ℝ) (hA' : MatMem A' cap3ModelAIntervalBall) :
    ∃ M_equiv :
      ((Fin 4 → ℝ) × WeightedL1 (11 / 10)) ≃L[ℝ] ((Fin 4 → ℝ) × WeightedL1 (11 / 10)),
      M_equiv.toContinuousLinearMap =
        blockOp (matCLM A') cap3ModelB cap3ModelC cap3ModelD ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (6 / 5 : ℝ) := by
  have hL_row : ∀ i : Fin 4,
      ∑ j : Fin 4,
        RatInterval.absUpper (matSubIv (matIdIv 4)
          (matMulIv cap3ModelYI cap3ModelAIntervalBall) i j) ≤ (4 / 1000 : ℚ) := by
    intro i
    fin_cases i <;> (
      simp only [Fin.sum_univ_four, matSubIv, matIdIv, matMulIv, list_finRange_four,
        List.foldl_cons, List.foldl_nil, cap3ModelAIntervalBall, cap3ModelYI,
        cap3ModelARat, cap3ModelYRat, Fin.ext_iff, fin4_val_3,
        ratInterval_mul_zero_left, ratInterval_add_zero_left, ratInterval_add_zero_right,
        ratInterval_mul_point_left, RatInterval.sub, RatInterval.add, RatInterval.neg]
      simp only [RatInterval.point, rat_min_ite, rat_max_ite]
      norm_num only
      simp only [RatInterval.absUpper, rat_abs_ite, rat_max_ite]
      norm_num)
  have hR_row : ∀ i : Fin 4,
      ∑ j : Fin 4,
        RatInterval.absUpper (matSubIv (matIdIv 4)
          (matMulIv cap3ModelAIntervalBall cap3ModelYI) i j) ≤ (4 / 1000 : ℚ) := by
    intro i
    fin_cases i <;> (
      simp only [Fin.sum_univ_four, matSubIv, matIdIv, matMulIv, list_finRange_four,
        List.foldl_cons, List.foldl_nil, cap3ModelAIntervalBall, cap3ModelYI,
        cap3ModelARat, cap3ModelYRat, Fin.ext_iff, fin4_val_3,
        ratInterval_mul_zero_right, ratInterval_add_zero_left, ratInterval_add_zero_right,
        ratInterval_mul_point_right, RatInterval.sub, RatInterval.add, RatInterval.neg]
      simp only [RatInterval.point, rat_min_ite, rat_max_ite]
      norm_num only
      simp only [RatInterval.absUpper, rat_abs_ite, rat_max_ite]
      norm_num)
  have hqS :
      (7 / 400 : ℚ) + (4641 / 20000 : ℚ) * ((31 / 60 : ℚ) / (1 - (4 / 1000 : ℚ))) * (1 / 20 : ℚ) <
        1 := by norm_num
  rcases concrete_matrix_weightedL1_block_schur_invertible
      A' cap3ModelY cap3ModelAIntervalBall cap3ModelYI
      cap3ModelB cap3ModelC cap3ModelD
      (4 / 1000 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ) (7 / 400 : ℚ)
      hA' cap3ModelY_mem
      (by norm_num) (by norm_num) (by norm_num)
      hL_row hR_row cap3Model_Y_row_le
      opNorm_cap3ModelB_le opNorm_cap3ModelC_le opNorm_cap3ModelD_sub_id_le hqS with
    ⟨_, _, M_equiv, _, _, hM_eq, hM_norm, _⟩
  have hCM_le_q :
      blockSchurInvBoundRat (4 / 1000 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ)
        (7 / 400 : ℚ) ≤ (6 / 5 : ℚ) := by
    dsimp only [blockSchurInvBoundRat]
    rw [rat_max_ite]
    norm_num
  have hCM_le :
      (blockSchurInvBoundRat (4 / 1000 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ)
        (7 / 400 : ℚ) : ℝ) ≤ (6 / 5 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hCM_le_q
    simpa using h
  exact ⟨M_equiv, hM_eq, le_trans hM_norm hCM_le⟩

end VerifiedConcrete4x4BlockSchur

/-! ## Pillar 4: Unified CAP-3 Sector `0+` Machine-Certificate + Bessel Tail + Block-Schur + Weyl Pipeline -/

section UnifiedCAP3Pipeline

/--
Exact absolute-value recurrence for the Bessel power-series terms `besselTerm m k x` from
`S2BesselAndSturm`:
`|besselTerm m (k + 1) x| = (x^2 / (4 * (k + 1) * (m + k + 1))) * |besselTerm m k x|`.
-/
theorem besselTerm_abs_recurrence (m k : ℕ) (x : ℝ) :
    |besselTerm m (k + 1) x| =
      (x ^ 2 / (4 * ((k + 1 : ℕ) : ℝ) * ((m + k + 1 : ℕ) : ℝ))) * |besselTerm m k x| := by
  unfold besselTerm
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hmk_pos : (0 : ℝ) < ((m + k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m + k))
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hmk1_pos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := by positivity
  have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hfac2 : ((m + (k + 1)).factorial : ℝ) = ((m + k + 1 : ℕ) : ℝ) * ((m + k).factorial : ℝ) := by
    have hidx : m + (k + 1) = (m + k) + 1 := by omega
    rw [hidx]
    exact_mod_cast Nat.factorial_succ (m + k)
  have hden1_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) * ((m + (k + 1)).factorial : ℝ) := by
    rw [hfac1, hfac2]; positivity
  have hden0_pos : (0 : ℝ) < (k.factorial : ℝ) * ((m + k).factorial : ℝ) := mul_pos hk_pos hmk_pos
  simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hden1_pos, abs_of_pos hden0_pos]
  have hpow_idx : m + 2 * (k + 1) = (m + 2 * k) + 2 := by omega
  rw [hpow_idx, pow_add, hfac1, hfac2]
  simp only [div_pow, sq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  field_simp [hk_pos.ne', hmk_pos.ne', hk1_pos.ne', hmk1_pos.ne']
  ring

/--
**Certified Bessel Tail Truncation Bound at the Machine-Generated CAP-3 Wavenumber `k₀`**:
For any `k₀ ∈ cap3_k0_interval`, any Bessel order `m : ℕ`, and any truncation index
`M_bessel ≥ 16`, the contraction ratio `ratio := k₀^2 / (4 * (M_bessel + 1) * (m + M_bessel + 1))`
satisfies `ratio < 1` and
`|besselJ m k₀ - ∑ n ∈ Finset.range (M_bessel + 1), besselTerm m n k₀| ≤ |besselTerm m M_bessel k₀| * ratio / (1 - ratio)`,
discharged directly via `S3SchurAndBanachCAP.bessel_power_series_tail_bound`.
-/
theorem besselJ_tail_bound_of_cap3_k0
    (k0 : ℝ) (hk0 : RatInterval.mem k0 cap3_k0_interval)
    (m M_bessel : ℕ) (hM_bessel : 16 ≤ M_bessel) :
    let ratio : ℝ := k0 ^ 2 / (4 * ((M_bessel + 1 : ℕ) : ℝ) * ((m + M_bessel + 1 : ℕ) : ℝ))
    ratio < 1 ∧
    |besselJ m k0 - ∑ n ∈ Finset.range (M_bessel + 1), besselTerm m n k0| ≤
      |besselTerm m M_bessel k0| * ratio / (1 - ratio) := by
  intro ratio
  have hk0_lo : (0 : ℝ) ≤ k0 := by
    have hlo : (0 : ℝ) ≤ (cap3_k0_interval.lo : ℝ) := by
      dsimp only [cap3_k0_interval]; norm_num
    exact le_trans hlo hk0.1
  have hk0_sq : k0 ^ 2 ≤ (1036 : ℝ) := by
    have hhi : (cap3_k0_interval.hi : ℝ) ^ 2 ≤ (1036 : ℝ) := by
      dsimp only [cap3_k0_interval]; norm_num
    have hle : k0 ^ 2 ≤ (cap3_k0_interval.hi : ℝ) ^ 2 :=
      pow_le_pow_left₀ hk0_lo hk0.2 2
    exact le_trans hle hhi
  have hden_ge : (1156 : ℝ) ≤ 4 * ((M_bessel + 1 : ℕ) : ℝ) * ((m + M_bessel + 1 : ℕ) : ℝ) := by
    have h1 : (17 : ℝ) ≤ ((M_bessel + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 17 ≤ M_bessel + 1)
    have h2 : (17 : ℝ) ≤ ((m + M_bessel + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 17 ≤ m + M_bessel + 1)
    nlinarith
  have hden_pos : (0 : ℝ) < 4 * ((M_bessel + 1 : ℕ) : ℝ) * ((m + M_bessel + 1 : ℕ) : ℝ) := by
    positivity
  have hratio_lt : ratio < 1 := by
    dsimp only [ratio]
    rw [div_lt_one hden_pos]
    linarith
  have hrec : ∀ k : ℕ,
      |besselTerm m (M_bessel + k + 1) k0| =
        (k0 ^ 2 / (4 * ((M_bessel + k + 1 : ℕ) : ℝ) * ((m + M_bessel + k + 1 : ℕ) : ℝ))) *
          |besselTerm m (M_bessel + k) k0| := by
    intro k
    simpa [Nat.add_assoc] using besselTerm_abs_recurrence m (M_bessel + k) k0
  have htail := bessel_power_series_tail_bound (fun n => besselTerm m n k0) m M_bessel k0
    hratio_lt hrec
  refine ⟨hratio_lt, ?_⟩
  unfold besselJ
  exact htail.2

/--
**Unified CAP-3 Sector `0+` Machine-Certificate + Bessel Tail + Block-Schur + Weyl Isolation
Pipeline (`cap3_sector_0p_unified_block_schur_and_weyl`)**:
Unites all four pillars of the CAP-3 (`D₁₀`) verification architecture in a single theorem:
1. **Concrete Finite-Matrix Interval × Infinite `WeightedL1 ν` Block-Schur Invertibility**
   (`concrete_matrix_weightedL1_block_schur_invertible`) with explicit rational inverse norm bound
   `C_M = blockSchurInvBoundRat qA yNorm bB bC bDD` and coercive lower bound `‖z‖ ≤ C_M * ‖M z‖`;
2. **Certified Bessel Power-Series Tail Truncation Bound**
   (`S3SchurAndBanachCAP.bessel_power_series_tail_bound`) for `besselJ m k₀` at any
   `k₀ ∈ cap3_k0_interval` and truncation `M_bessel ≥ 16`;
3. **Certified CAP-3 Sector `0+` Multiplicative Weyl Spectral Isolation**
   (`S3CAP3AndCAP5Bridge.cap3_sector_0p_spectral_isolation_bridge` with `GeneratedCertificates`
   constants `cap3_sector_0p_tau_lo`, `cap3_sector_0p_tau_hi`, `cap3_min_delta_rel_rat`),
   certifying `lam_tilde ≠ 1` under every relative potential perturbation
   `0 ≤ δ < cap3_min_delta_rel_rat`.
-/
theorem cap3_sector_0p_unified_block_schur_and_weyl
    {N : ℕ} {ν : ℝ}
    (A Y : Fin N → Fin N → ℝ) (AI YI : RatMatInterval N)
    (B : WeightedL1 ν →L[ℝ] (Fin N → ℝ))
    (C : (Fin N → ℝ) →L[ℝ] WeightedL1 ν)
    (D : WeightedL1 ν →L[ℝ] WeightedL1 ν)
    (qA yNorm bB bC bDD : ℚ)
    (hA : MatMem A AI) (hY : MatMem Y YI)
    (hqA_nn : 0 ≤ qA) (hqA_lt : qA < 1) (hyNorm_nn : 0 ≤ yNorm)
    (hL_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (matSubIv (matIdIv N) (matMulIv YI AI) i j) ≤ qA)
    (hR_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (matSubIv (matIdIv N) (matMulIv AI YI) i j) ≤ qA)
    (hY_row : ∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (YI i j) ≤ yNorm)
    (hB : ‖B‖ ≤ (bB : ℝ))
    (hC : ‖C‖ ≤ (bC : ℝ))
    (hDD : ‖D - ContinuousLinearMap.id ℝ (WeightedL1 ν)‖ ≤ (bDD : ℝ))
    (hqS : bDD + bC * (yNorm / (1 - qA)) * bB < 1)
    (k0 : ℝ) (hk0 : RatInterval.mem k0 cap3_k0_interval)
    (m M_bessel : ℕ) (hM_bessel : 16 ≤ M_bessel) :
    let C_M : ℚ := blockSchurInvBoundRat qA yNorm bB bC bDD
    let ratio : ℝ := k0 ^ 2 / (4 * ((M_bessel + 1 : ℕ) : ℝ) * ((m + M_bessel + 1 : ℕ) : ℝ))
    (∃ M_equiv : ((Fin N → ℝ) × WeightedL1 ν) ≃L[ℝ] ((Fin N → ℝ) × WeightedL1 ν),
      M_equiv.toContinuousLinearMap = blockOp (matCLM A) B C D ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (C_M : ℝ) ∧
      (∀ z : (Fin N → ℝ) × WeightedL1 ν,
        ‖z‖ ≤ (C_M : ℝ) * ‖blockOp (matCLM A) B C D z‖)) ∧
    (ratio < 1 ∧
      |besselJ m k0 - ∑ n ∈ Finset.range (M_bessel + 1), besselTerm m n k0| ≤
        |besselTerm m M_bessel k0| * ratio / (1 - ratio)) ∧
    (0 < (cap3_min_delta_rel_rat : ℝ) ∧
      (cap3_sector_0p_tau_hi.hi : ℝ) < 1 ∧
      1 < (RatInterval.mid cap3_sector_0p_tau_lo : ℝ) ∧
      ∀ δ lam lam_tilde : ℝ,
        0 ≤ δ → δ < (cap3_min_delta_rel_rat : ℝ) →
        (1 - δ) * lam ≤ lam_tilde → lam_tilde ≤ (1 + δ) * lam →
        (lam ≤ (cap3_sector_0p_tau_hi.hi : ℝ) ∨
          (RatInterval.mid cap3_sector_0p_tau_lo : ℝ) ≤ lam) →
        lam_tilde ≠ 1) := by
  intro C_M ratio
  rcases concrete_matrix_weightedL1_block_schur_invertible
      A Y AI YI B C D qA yNorm bB bC bDD hA hY hqA_nn hqA_lt hyNorm_nn
      hL_row hR_row hY_row hB hC hDD hqS with
    ⟨_, _, M_equiv, _, _, hM_eq, hM_norm, hM_coerc⟩
  have hbessel := besselJ_tail_bound_of_cap3_k0 k0 hk0 m M_bessel hM_bessel
  have hcert := cap3_all_sectors_gap_pos.1
  have hδ_pos : (0 : ℝ) < (cap3_min_delta_rel_rat : ℝ) := by
    exact_mod_cast cap3_weyl_margin_pos.1
  have hτ_hi_lt : (cap3_sector_0p_tau_hi.hi : ℝ) < 1 := by
    exact_mod_cast hcert.2.2.2
  have hτ_lo_gt : (1 : ℝ) < (RatInterval.mid cap3_sector_0p_tau_lo : ℝ) := by
    have hmid : (1 : ℚ) < RatInterval.mid cap3_sector_0p_tau_lo := by
      unfold RatInterval.mid
      have hlo := hcert.2.2.1
      have hv := cap3_sector_0p_tau_lo.valid
      linarith
    exact_mod_cast hmid
  refine ⟨⟨M_equiv, hM_eq, hM_norm, hM_coerc⟩, hbessel, hδ_pos, hτ_hi_lt, hτ_lo_gt, ?_⟩
  intro δ lam lam_tilde hδ_nn hδ_lt hlam_lo hlam_hi hgap
  exact cap3_sector_0p_spectral_isolation_bridge δ lam lam_tilde
    hδ_nn hδ_lt hlam_lo hlam_hi hgap

/--
**Unconditional Non-Vacuity Instantiation of `cap3_sector_0p_unified_block_schur_and_weyl`**:
Instantiates the unified CAP-3 pipeline with the concrete 4×4 + `WeightedL1 (11/10)` (`k0CLM`)
operator, `k₀ = RatInterval.mid cap3_k0_interval`, Bessel order `m = 0`, and truncation
`M_bessel = 20`, with ZERO hypotheses and ZERO `sorry`.
-/
theorem cap3_sector_0p_concrete_4x4_unified_witness :
    let k0 : ℝ := (RatInterval.mid cap3_k0_interval : ℝ)
    let ratio : ℝ := k0 ^ 2 / (4 * ((20 + 1 : ℕ) : ℝ) * ((0 + 20 + 1 : ℕ) : ℝ))
    (∃ M_equiv :
      ((Fin 4 → ℝ) × WeightedL1 (11 / 10)) ≃L[ℝ] ((Fin 4 → ℝ) × WeightedL1 (11 / 10)),
      M_equiv.toContinuousLinearMap =
        blockOp (matCLM cap3ModelA) cap3ModelB cap3ModelC cap3ModelD ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (2 : ℝ)) ∧
    (ratio < 1 ∧
      |besselJ 0 k0 - ∑ n ∈ Finset.range 21, besselTerm 0 n k0| ≤
        |besselTerm 0 20 k0| * ratio / (1 - ratio)) ∧
    (∀ δ lam lam_tilde : ℝ,
      0 ≤ δ → δ < (cap3_min_delta_rel_rat : ℝ) →
      (1 - δ) * lam ≤ lam_tilde → lam_tilde ≤ (1 + δ) * lam →
      (lam ≤ (cap3_sector_0p_tau_hi.hi : ℝ) ∨
        (RatInterval.mid cap3_sector_0p_tau_lo : ℝ) ≤ lam) →
      lam_tilde ≠ 1) := by
  intro k0 ratio
  have hqS :
      (7 / 400 : ℚ) + (4641 / 20000 : ℚ) * ((31 / 60 : ℚ) / (1 - (1 / 300 : ℚ))) * (1 / 20 : ℚ) <
        1 := by norm_num
  have hunif := cap3_sector_0p_unified_block_schur_and_weyl
    cap3ModelA cap3ModelY cap3ModelAI cap3ModelYI
    cap3ModelB cap3ModelC cap3ModelD
    (1 / 300 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ) (7 / 400 : ℚ)
    cap3ModelA_mem cap3ModelY_mem
    (by norm_num) (by norm_num) (by norm_num)
    cap3Model_left_defect_row_le cap3Model_right_defect_row_le cap3Model_Y_row_le
    opNorm_cap3ModelB_le opNorm_cap3ModelC_le opNorm_cap3ModelD_sub_id_le hqS
    k0 (RatInterval.mem_mid cap3_k0_interval) 0 20 (by omega)
  rcases hunif with ⟨⟨M_equiv, hM_eq, hM_norm, _⟩, hbessel, _, _, _, hweyl⟩
  have hCM_le_q :
      blockSchurInvBoundRat (1 / 300 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ)
        (7 / 400 : ℚ) ≤ (2 : ℚ) := by
    dsimp only [blockSchurInvBoundRat]
    rw [rat_max_ite]
    norm_num
  have hCM_le :
      (blockSchurInvBoundRat (1 / 300 : ℚ) (31 / 60 : ℚ) (1 / 20 : ℚ) (4641 / 20000 : ℚ)
        (7 / 400 : ℚ) : ℝ) ≤ (2 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hCM_le_q
    simpa using h
  exact ⟨⟨M_equiv, hM_eq, le_trans hM_norm hCM_le⟩, hbessel, hweyl⟩

end UnifiedCAP3Pipeline

end PompeiuMathlib
