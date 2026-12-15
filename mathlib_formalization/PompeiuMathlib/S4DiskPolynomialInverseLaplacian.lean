import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Basic
import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S4ConformalGeometryAndGreen
import PompeiuMathlib.S4WeightedBanachAndDiskWitness

/-!
# S4 Module: Disk-Polynomial / Zernike Exact Laplacian, Zero-Trace Inverse Operator `K₀`,
# Conformal Pulled-Back Schiffer Equivalence & `WeightedL1` Operator Bounds

This module formalizes the exact 2D disk-polynomial / Zernike Laplacian and inverse Laplacian
operator layer (`K_rad` and `K₀`) together with the conformal pulled-back Schiffer equivalence
bridge and exponentially weighted Banach sequence operator bounds (with ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, and ZERO custom `axiom`s):

1. **Exact 2D Radial-Angular Monomial Basis & Laplacian Formula**
   (`diskHarmonicRe`, `diskHarmonicIm`, `diskModeRe`, `diskModeIm`,
   `contDiff_diskModeRe`, `contDiff_diskModeIm`, `laplacian_diskHarmonicRe`,
   `laplacian_diskHarmonicIm`, `laplacian_diskModeRe`, `laplacian_diskModeIm`):
   - Defines the globally smooth (`ContDiff ℝ ⊤`, singularity-free at `x = 0`) real radial-angular
     polynomial modes `diskModeRe m j x = ‖x‖^(2j) * Re(z^m)` and
     `diskModeIm m j x = ‖x‖^(2j) * Im(z^m)`.
   - Proves exact harmonicity `Δ(Re(z^m)) = 0` and `Δ(Im(z^m)) = 0` via the conformal Laplacian
     pullback `laplacian_comp_conformal` applied to `Φ(z) = z^m`.
   - Proves the general `d`-dimensional Laplacian product rule `laplacian_mul` and Euler's
     homogeneous function theorem `euler_homogeneous_fderiv`, yielding the exact Zernike /
     disk-polynomial Laplacian ladder identity for every `m, j : ℕ`:
     `Δ(diskModeRe m (j + 1)) x = 4 * (j + 1) * (j + m + 1) * diskModeRe m j x`
     (and identically for `diskModeIm`).

2. **Exact `(1 - ‖x‖²)²` Zero-Dirichlet & Zero-Neumann Schiffer Boundary Ansatz**
   (`schiffer_ansatz_boundary_conditions`, `schiffer_ansatz_hasFDerivAt_zero`):
   - For any `g ∈ C²(closedBall 0 1)`, the ansatz `u(x) = 1 + (1 - ‖x‖²)² * g(x)` satisfies
     `ContDiffOn ℝ 2 u (closure (ball 0 1))`, `u = 1` on `∂𝔻`, and vanishing intrinsic closure
     gradient `HasFDerivWithinAt u 0 (closure (ball 0 1)) x` on `∂𝔻` (and unrestricted
     `HasFDerivAt u 0 x` when `g` is globally `C²` or differentiable at `x`).

3. **Exact Inverse Laplacian `K_rad` & Zero-Trace Inverse `K₀` on Polynomial Disk Modes**
   (`polySourceRe`, `invLapRadRe`, `invLapK0Re`, `laplacian_invLapRadRe`, `laplacian_invLapK0Re`,
   `invLapK0Re_dirichlet_zero`, `hasFDerivAt_invLapK0Re_sphere`,
   `invLapK0Re_zero_trace_iff_harmonic_orthogonal`,
   `invLapK0Re_zero_trace_within_of_harmonic_orthogonal`, `invLap_coeff_decay`,
   plus imaginary-part counterparts `polySourceIm`, `invLapRadIm`, `invLapK0Im`):
   - Proves `Δ(invLapK0Re m N c) = polySourceRe m N c` globally on `Euc 2`.
   - Proves `invLapK0Re m N c = 0` identically on `∂𝔻`, computes the exact boundary Fréchet
     gradient `(1 / 2) * (∑_{j < N} c_j / (j + m + 1)) * Re(z^m) • innerSL ℝ x`, and proves
     that both Dirichlet and full gradient traces vanish on `∂𝔻` **if and only if** the
     harmonic-orthogonality moment vanishes: `∑ j ∈ Finset.range N, c j / (j + m + 1) = 0`.
   - Proves the exact quadratic coefficient decay bound
     `|c j / (4 (j + 1) (j + m + 1))| ≤ |c j| / (4 (j + 1)²)`.

4. **Exact Conformal Pulled-Back Schiffer Equivalence Bridge**
   (`IsDiskWeightedSchiffer`, `conformalPushforward`, `conformal_schiffer_of_disk_solution`,
   `disk_solution_of_conformal_schiffer`, `conformal_schiffer_iff_disk_weighted_helmholtz`):
   - For any near-identity analytic conformal map `Φ` on `closedBall 0 1` (`Φ 0 = 0`,
     `‖Φ' - 1‖ ≤ c < 1 / 4`), proves that pushing forward ANY solution `(U, μ)` of the
     pulled-back weighted Helmholtz overdetermined problem `ΔU + μ |Φ'|² U = 0` on the fixed
     unit disk `𝔻` yields an exact physical solution `IsSchifferOverdetermined Ω u μ` AND
     `¬ HasPompeiuProperty Ω` on `Ω = (complexToEuc2 ∘ Φ) '' ball 0 1`, and establishes the
     exact bidirectional equivalence `conformal_schiffer_iff_disk_weighted_helmholtz`.

5. **Finite-Truncation `WeightedL1 ν` Embedding & Bounded Operator Norms for `K_rad`, `K₀`**
   (`polyToWeightedL1`, `kRadSeq`, `kRadCLM`, `norm_kRadSeq_le`, `norm_kRadSeq_tail_le`,
   `k0Seq`, `k0CLM`, `norm_k0Seq_le`, `disk_poly_to_weightedL1_and_operator_bound`):
   - Embeds finite radial polynomials into `WeightedL1 ν` with exact norm and evaluation agreement
     with `polySourceRe`, `invLapRadRe`, and `invLapK0Re`.
   - Constructs `K_rad` and `K₀` as bounded `ℂ`-linear operators on `WeightedL1 ν` with explicit
     operator bounds `‖K_rad_seq m a‖_ν ≤ (ν / (4 (m + 1))) * ‖a‖_ν`, tail smoothing decay
     `≤ (ν / (4 (N + 1) (N + m + 1))) * ‖a‖_ν` on modes `j ≥ N`, and
     `‖K0_seq m a‖_ν ≤ ((ν + 1) / (4 (m + 1))) * ‖a‖_ν` for `1 ≤ ν`.

## References
- M. J. Colbrook & G. Stepaniants, *A computer-assisted counterexample to the planar Pompeiu and
  Schiffer conjectures*, `arXiv:2608.01579` (Aug 2026) / `MColbrook/Pompeiu_Schiffer`.
- C. F. Dunkl & Y. Xu, *Orthogonal Polynomials of Several Variables* (2nd ed., Cambridge Univ.
  Press, 2014), Ch. 2 (disk / Zernike polynomials on the unit disk `𝔻`).
- F. Wang, K. Mischaikow, M. Gameiro, *A Lean 4 Framework for the Radii Polynomial Method*,
  `arXiv:2610.02335` (Oct 2026).
-/

namespace PompeiuMathlib

open Set Filter Metric Topology
open scoped BigOperators RealInnerProductSpace

/-! ## 0. General Fréchet Laplacian Calculus & Euler Homogeneous Theorem -/

section LaplacianCalculus

/-- Locality of the Fréchet Laplacian: functions agreeing near `x` have the same Laplacian at `x`. -/
theorem laplacian_congr_of_eventuallyEq {d : ℕ} {u v : Euc d → ℝ} {x : Euc d}
    (h : u =ᶠ[𝓝 x] v) : laplacian u x = laplacian v x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 :
      (fun y : Euc d => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
      (fun y : Euc d => fderiv ℝ v y (EuclideanSpace.single i (1 : ℝ))) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]
  rw [h1.fderiv_eq]

/-- Scalar-multiplication linearity of the Fréchet Laplacian for `C²` functions. -/
theorem laplacian_const_mul {d : ℕ} (c : ℝ) {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) :
    laplacian (fun y => c * u y) x = c * laplacian u x := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  have hdu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have heq :
      (fun y : Euc d => fderiv ℝ (fun z => c * u z) y ei) =ᶠ[𝓝 x]
      (fun y : Euc d => c * fderiv ℝ u y ei) := by
    filter_upwards [hdu] with y hy
    rw [(hy.hasFDerivAt.const_mul c).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [heq.fderiv_eq]
  have hdu_i : DifferentiableAt ℝ (fun y : Euc d => fderiv ℝ u y ei) x :=
    (hu1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const ei)
  rw [(hdu_i.hasFDerivAt.const_mul c).fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- Subtraction linearity of the Fréchet Laplacian for `C²` functions. -/
theorem laplacian_sub {d : ℕ} {u v : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    laplacian (fun y => u y - v y) x = laplacian u x - laplacian v x := by
  have heq : (fun y : Euc d => u y - v y) = fun y => u y + (-1 : ℝ) * v y := by
    ext y; ring
  rw [heq, laplacian_add hu (contDiffAt_const.mul hv), laplacian_const_mul (-1) hv]
  ring

/-- Finite-sum linearity of the Fréchet Laplacian for `C²` functions. -/
theorem laplacian_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Euc d → ℝ) {x : Euc d}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    laplacian (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, laplacian (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using laplacian_const (0 : ℝ) x
  | @insert a s ha ih =>
    have ha_c2 : ContDiffAt ℝ 2 (f a) x := hf a (Finset.mem_insert_self a s)
    have hs_c2 : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_c2 : ContDiffAt ℝ 2 (fun y => ∑ i ∈ s, f i y) x :=
      ContDiffAt.sum fun i hi => hs_c2 i hi
    have hfun :
        (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
      ext y
      exact Finset.sum_insert ha
    rw [hfun, laplacian_add ha_c2 hsum_c2, Finset.sum_insert ha, ih hs_c2]

/--
**Product Rule for the `d`-Dimensional Fréchet Laplacian (`laplacian_mul`)**:
`Δ(f * g)(x) = Δf(x) * g(x) + 2 * ∑_i ∂_i f(x) * ∂_i g(x) + f(x) * Δg(x)`.
-/
theorem laplacian_mul {d : ℕ} {f g : Euc d → ℝ} {x : Euc d}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y => f y * g y) x =
      laplacian f x * g x +
      2 * (∑ i : Fin d,
        fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) +
      f x * laplacian g x := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (m := 1) (by norm_num)
  have hdf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hdg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hcoord : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ (fun z => f z * g z) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) * g x +
      2 * (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) +
      f x * fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    have hfirst :
        (fun y : Euc d => fderiv ℝ (fun z => f z * g z) y ei) =ᶠ[𝓝 x]
        (fun y : Euc d => f y * fderiv ℝ g y ei + g y * fderiv ℝ f y ei) := by
      filter_upwards [hdf_ev, hdg_ev] with y hyf hyg
      rw [(hyf.hasFDerivAt.mul hyg.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hfirst.fderiv_eq]
    have hfx : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
    have hgx : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
    have hdf_i : DifferentiableAt ℝ (fun y : Euc d => fderiv ℝ f y ei) x :=
      (hf1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const ei)
    have hdg_i : DifferentiableAt ℝ (fun y : Euc d => fderiv ℝ g y ei) x :=
      (hg1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const ei)
    have hsec :=
      (hfx.hasFDerivAt.mul hdg_i.hasFDerivAt).add (hgx.hasFDerivAt.mul hdf_i.hasFDerivAt)
    rw [hsec.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  unfold laplacian
  calc
    (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (fun z => f z * g z) y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ)))
        = ∑ i : Fin d,
            ((fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
                (EuclideanSpace.single i (1 : ℝ)) * g x +
              2 * (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
                fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)))) +
              f x * fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))) x
                (EuclideanSpace.single i (1 : ℝ))) :=
          Finset.sum_congr rfl fun i _ => hcoord i
    _ = (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
            (EuclideanSpace.single i (1 : ℝ))) * g x +
        2 * (∑ i : Fin d,
          fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) +
        f x * (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ))) x
            (EuclideanSpace.single i (1 : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, ← Finset.mul_sum]

/--
**Euler's Homogeneous Function Theorem (`euler_homogeneous_fderiv`)**:
If `g : Euc d → ℝ` is homogeneous of degree `m : ℕ` (`∀ t y, g (t • y) = t ^ m * g y`) and
differentiable at `x`, then `fderiv ℝ g x x = (m : ℝ) * g x`.
-/
theorem euler_homogeneous_fderiv {d : ℕ} {g : Euc d → ℝ} {m : ℕ} {x : Euc d}
    (hdeg : ∀ (t : ℝ) (y : Euc d), g (t • y) = t ^ m * g y)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ g x x = (m : ℝ) * g x := by
  have hray : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g x x) 1 := by
    have hfx : HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) := by
      simpa [one_smul] using hg.hasFDerivAt
    exact hfx.comp_hasDerivAt 1 hray
  have h2 : HasDerivAt (fun t : ℝ => g (t • x)) ((m : ℝ) * g x) 1 := by
    have heq : (fun t : ℝ => g (t • x)) = fun t : ℝ => t ^ m * g x := by
      ext t
      exact hdeg t x
    rw [heq]
    have hp := (hasDerivAt_pow m (1 : ℝ)).mul_const (g x)
    simpa [one_pow] using hp
  exact h1.unique h2

/-- Coordinate expansion of a continuous linear functional `L : Euc d →L[ℝ] ℝ` at `x`. -/
lemma sum_coord_mul_clm_single {d : ℕ} (L : Euc d →L[ℝ] ℝ) (x : Euc d) :
    ∑ i : Fin d, x i * L (EuclideanSpace.single i (1 : ℝ)) = L x := by
  have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.map_smul, smul_eq_mul]

end LaplacianCalculus

/-! ## 1. Exact 2D Radial-Angular Monomial Basis & Laplacian Formula -/

section DiskPolynomialModes

/-- Real part of the complex harmonic polynomial `z ↦ z ^ m` on `Euc 2`. -/
noncomputable def diskHarmonicRe (m : ℕ) (x : Euc 2) : ℝ :=
  ((complexToEuc2.symm x) ^ m).re

/-- Imaginary part of the complex harmonic polynomial `z ↦ z ^ m` on `Euc 2`. -/
noncomputable def diskHarmonicIm (m : ℕ) (x : Euc 2) : ℝ :=
  ((complexToEuc2.symm x) ^ m).im

/-- Smooth 2D radial-angular polynomial mode `‖x‖ ^ (2 * j) * Re(z ^ m)` on `Euc 2`. -/
noncomputable def diskModeRe (m j : ℕ) (x : Euc 2) : ℝ :=
  ‖x‖ ^ (2 * j) * diskHarmonicRe m x

/-- Smooth 2D radial-angular polynomial mode `‖x‖ ^ (2 * j) * Im(z ^ m)` on `Euc 2`. -/
noncomputable def diskModeIm (m j : ℕ) (x : Euc 2) : ℝ :=
  ‖x‖ ^ (2 * j) * diskHarmonicIm m x

private lemma norm_sq_euc2_eq (x : Euc 2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma contDiff_norm_sq_euc2_local : ContDiff ℝ ⊤ (fun x : Euc 2 => ‖x‖ ^ 2) := by
  have heq : (fun x : Euc 2 => ‖x‖ ^ 2) = fun x : Euc 2 => (x 0) ^ 2 + (x 1) ^ 2 := by
    ext x
    exact norm_sq_euc2_eq x
  rw [heq]
  exact ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2).add
    ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.pow 2)

private lemma contDiff_norm_pow_two_mul (j : ℕ) :
    ContDiff ℝ ⊤ (fun x : Euc 2 => ‖x‖ ^ (2 * j)) := by
  have heq : (fun x : Euc 2 => ‖x‖ ^ (2 * j)) = fun x : Euc 2 => (‖x‖ ^ 2) ^ j := by
    ext x
    rw [pow_mul]
  rw [heq]
  exact contDiff_norm_sq_euc2_local.pow j

private lemma hasFDerivAt_norm_sq_euc2_local (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have hfun : (fun y : Euc 2 => ‖y‖ ^ 2) = fun y : Euc 2 => (y 0) ^ 2 + (y 1) ^ 2 := by
    ext y
    exact norm_sq_euc2_eq y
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

private lemma inner_single_euc2_local (x : Euc 2) (i : Fin 2) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j _ hji
    simp [EuclideanSpace.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Global `C^∞` smoothness of `diskHarmonicRe m`. -/
theorem contDiff_diskHarmonicRe (m : ℕ) : ContDiff ℝ ⊤ (diskHarmonicRe m) := by
  have heq : diskHarmonicRe m =
      fun x : Euc 2 => Complex.reCLM ((complexToEuc2.symm.toContinuousLinearMap x) ^ m) := rfl
  rw [heq]
  exact Complex.reCLM.contDiff.comp (complexToEuc2.symm.toContinuousLinearMap.contDiff.pow m)

/-- Global `C^∞` smoothness of `diskHarmonicIm m`. -/
theorem contDiff_diskHarmonicIm (m : ℕ) : ContDiff ℝ ⊤ (diskHarmonicIm m) := by
  have heq : diskHarmonicIm m =
      fun x : Euc 2 => Complex.imCLM ((complexToEuc2.symm.toContinuousLinearMap x) ^ m) := rfl
  rw [heq]
  exact Complex.imCLM.contDiff.comp (complexToEuc2.symm.toContinuousLinearMap.contDiff.pow m)

/-- Global `C^∞` smoothness of `diskModeRe m j` everywhere on `Euc 2` (including `x = 0`). -/
theorem contDiff_diskModeRe (m j : ℕ) : ContDiff ℝ ⊤ (diskModeRe m j) :=
  (contDiff_norm_pow_two_mul j).mul (contDiff_diskHarmonicRe m)

/-- Global `C^∞` smoothness of `diskModeIm m j` everywhere on `Euc 2` (including `x = 0`). -/
theorem contDiff_diskModeIm (m j : ℕ) : ContDiff ℝ ⊤ (diskModeIm m j) :=
  (contDiff_norm_pow_two_mul j).mul (contDiff_diskHarmonicIm m)

private lemma analyticAt_pow_complex (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => w ^ m) z := by
  induction m with
  | zero =>
    simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := z))
  | succ k ih =>
    have hfun : (fun w : ℂ => w ^ (k + 1)) = fun w => w ^ k * w := by
      ext w
      exact pow_succ w k
    rw [hfun]
    exact ih.mul analyticAt_id

private lemma laplacian_proj_euc2 (i : Fin 2) (x : Euc 2) :
    laplacian (fun y : Euc 2 => y i) x = 0 := by
  unfold laplacian
  have hfirst : ∀ k : Fin 2,
      (fun y : Euc 2 => fderiv ℝ (fun z : Euc 2 => z i) y (EuclideanSpace.single k (1 : ℝ))) =
        fun _ : Euc 2 => (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ)
          (EuclideanSpace.single k (1 : ℝ)) := by
    intro k
    ext y
    change fderiv ℝ (EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ) y (EuclideanSpace.single k (1 : ℝ)) = _
    rw [(EuclideanSpace.proj i : Euc 2 →L[ℝ] ℝ).hasFDerivAt.fderiv]
  simp [hfirst, fderiv_const]

/-- Exact harmonicity of `diskHarmonicRe m`: `Δ(Re(z^m)) = 0` everywhere on `Euc 2`. -/
theorem laplacian_diskHarmonicRe (m : ℕ) (x : Euc 2) :
    laplacian (diskHarmonicRe m) x = 0 := by
  set z : ℂ := complexToEuc2.symm x
  have hu : ContDiffAt ℝ 2 (fun q : Euc 2 => q 0) (complexToEuc2 (z ^ m)) :=
    (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffAt
  have hpull := laplacian_comp_conformal (Φ := fun w : ℂ => w ^ m) (u := fun q : Euc 2 => q 0)
    (z := z) (analyticAt_pow_complex m z) hu
  have hcomp :
      (fun y : Euc 2 => (fun q : Euc 2 => q 0) (complexToEuc2 ((complexToEuc2.symm y) ^ m))) =
        diskHarmonicRe m := by
    ext y
    rfl
  rw [hcomp, laplacian_proj_euc2 0, mul_zero] at hpull
  simpa [z] using hpull

/-- Exact harmonicity of `diskHarmonicIm m`: `Δ(Im(z^m)) = 0` everywhere on `Euc 2`. -/
theorem laplacian_diskHarmonicIm (m : ℕ) (x : Euc 2) :
    laplacian (diskHarmonicIm m) x = 0 := by
  set z : ℂ := complexToEuc2.symm x
  have hu : ContDiffAt ℝ 2 (fun q : Euc 2 => q 1) (complexToEuc2 (z ^ m)) :=
    (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contDiffAt
  have hpull := laplacian_comp_conformal (Φ := fun w : ℂ => w ^ m) (u := fun q : Euc 2 => q 1)
    (z := z) (analyticAt_pow_complex m z) hu
  have hcomp :
      (fun y : Euc 2 => (fun q : Euc 2 => q 1) (complexToEuc2 ((complexToEuc2.symm y) ^ m))) =
        diskHarmonicIm m := by
    ext y
    rfl
  rw [hcomp, laplacian_proj_euc2 1, mul_zero] at hpull
  simpa [z] using hpull

private lemma diskHarmonicRe_smul (m : ℕ) (t : ℝ) (x : Euc 2) :
    diskHarmonicRe m (t • x) = t ^ m * diskHarmonicRe m x := by
  unfold diskHarmonicRe
  rw [map_smul, Complex.real_smul, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma diskHarmonicIm_smul (m : ℕ) (t : ℝ) (x : Euc 2) :
    diskHarmonicIm m (t • x) = t ^ m * diskHarmonicIm m x := by
  unfold diskHarmonicIm
  rw [map_smul, Complex.real_smul, mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul]

private lemma hasFDerivAt_norm_pow_two_succ (j : ℕ) (x : Euc 2) :
    HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1)))
      ((2 * ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * j)) • innerSL ℝ x) x := by
  have heq : (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1))) = fun y : Euc 2 => (‖y‖ ^ 2) ^ (j + 1) := by
    ext y
    rw [pow_mul]
  rw [heq]
  have hpow : HasDerivAt (fun t : ℝ => t ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * (‖x‖ ^ 2) ^ j) (‖x‖ ^ 2) := by
    simpa [Nat.add_sub_cancel] using hasDerivAt_pow (j + 1) (‖x‖ ^ 2)
  have hcomp := hpow.comp_hasFDerivAt x (hasFDerivAt_norm_sq_euc2_local x)
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ← pow_mul]
  ring

private lemma laplacian_norm_pow_two_succ (j : ℕ) (x : Euc 2) :
    laplacian (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1))) x =
      4 * ((j + 1 : ℕ) : ℝ) ^ 2 * ‖x‖ ^ (2 * j) := by
  have heq :
      (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1))) =
        fun y : Euc 2 => (fun t : ℝ => t ^ (j + 1)) ((1 : ℝ) ^ 2 * ‖y‖ ^ 2) := by
    ext y
    rw [one_pow, one_mul, pow_mul]
  have hg : ContDiff ℝ 2 (fun t : ℝ => t ^ (j + 1)) := (contDiff_id.pow (j + 1)).of_le le_top
  rw [heq, laplacian_radial_sq hg 1 x]
  have hd1 : deriv (fun t : ℝ => t ^ (j + 1)) = fun t : ℝ => ((j + 1 : ℕ) : ℝ) * t ^ j := by
    ext t
    exact (hasDerivAt_pow (j + 1) t).deriv
  have hd2 : ∀ t : ℝ,
      t * deriv (deriv (fun s : ℝ => s ^ (j + 1))) t =
        ((j + 1 : ℕ) : ℝ) * (j : ℝ) * t ^ j := by
    intro t
    rw [hd1]
    have hderiv2 :
        HasDerivAt (fun s : ℝ => ((j + 1 : ℕ) : ℝ) * s ^ j)
          (((j + 1 : ℕ) : ℝ) * ((j : ℝ) * t ^ (j - 1))) t :=
      (hasDerivAt_pow j t).const_mul ((j + 1 : ℕ) : ℝ)
    rw [hderiv2.deriv]
    cases j with
    | zero =>
      simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [one_pow, one_mul, one_mul]
  set t : ℝ := ‖x‖ ^ 2
  have hmul_assoc :
      4 * t * deriv (deriv (fun s : ℝ => s ^ (j + 1))) t =
        4 * (t * deriv (deriv (fun s : ℝ => s ^ (j + 1))) t) := by ring
  rw [hmul_assoc, hd2 t, hd1]
  have hpow : t ^ j = ‖x‖ ^ (2 * j) := by
    dsimp only [t]
    rw [← pow_mul]
  rw [hpow]
  push_cast
  ring

private lemma laplacian_norm_pow_mul_harmonic
    {g : Euc 2 → ℝ} {m : ℕ} (j : ℕ) (x : Euc 2)
    (hg_c2 : ContDiff ℝ ⊤ g)
    (hg_harm : laplacian g x = 0)
    (hg_hom : ∀ (t : ℝ) (y : Euc 2), g (t • y) = t ^ m * g y) :
    laplacian (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1)) * g y) x =
      4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) * (‖x‖ ^ (2 * j) * g x) := by
  have hf_c2 : ContDiffAt ℝ 2 (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1))) x :=
    ((contDiff_norm_pow_two_mul (j + 1)).of_le le_top).contDiffAt
  have hg_c2_at : ContDiffAt ℝ 2 g x := (hg_c2.of_le le_top).contDiffAt
  rw [laplacian_mul hf_c2 hg_c2_at, laplacian_norm_pow_two_succ j x, hg_harm, mul_zero, add_zero]
  have hcross :
      (∑ i : Fin 2,
          fderiv ℝ (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1))) x (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) =
      2 * ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * j) * ((m : ℝ) * g x) := by
    have hterm : ∀ i : Fin 2,
        fderiv ℝ (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1))) x (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) =
        (2 * ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * j)) *
          (x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) := by
      intro i
      rw [(hasFDerivAt_norm_pow_two_succ j x).fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply,
        inner_single_euc2_local]
      ring
    calc
      (∑ i : Fin 2,
          fderiv ℝ (fun y : Euc 2 => ‖y‖ ^ (2 * (j + 1))) x (EuclideanSpace.single i (1 : ℝ)) *
            fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)))
          = ∑ i : Fin 2,
              (2 * ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * j)) *
                (x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (2 * ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * j)) *
            (∑ i : Fin 2, x i * fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))) := by
            rw [← Finset.mul_sum]
      _ = (2 * ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * j)) * fderiv ℝ g x x := by
            rw [sum_coord_mul_clm_single (fderiv ℝ g x) x]
      _ = 2 * ((j + 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * j) * ((m : ℝ) * g x) := by
            rw [euler_homogeneous_fderiv hg_hom (hg_c2.differentiable le_top x)]
  rw [hcross]
  push_cast
  ring

/-- Exact Laplacian of the base radial mode `j = 0`: `Δ(diskModeRe m 0) = 0`. -/
theorem laplacian_diskModeRe_zero (m : ℕ) (x : Euc 2) :
    laplacian (diskModeRe m 0) x = 0 := by
  have heq : diskModeRe m 0 = diskHarmonicRe m := by
    ext y
    simp [diskModeRe]
  rw [heq]
  exact laplacian_diskHarmonicRe m x

/-- Exact Laplacian of the base radial mode `j = 0`: `Δ(diskModeIm m 0) = 0`. -/
theorem laplacian_diskModeIm_zero (m : ℕ) (x : Euc 2) :
    laplacian (diskModeIm m 0) x = 0 := by
  have heq : diskModeIm m 0 = diskHarmonicIm m := by
    ext y
    simp [diskModeIm]
  rw [heq]
  exact laplacian_diskHarmonicIm m x

/--
**Exact Radial-Angular Monomial Laplacian Identity (`laplacian_diskModeRe`)**:
For every angular frequency `m : ℕ`, radial index `j : ℕ`, and point `x : Euc 2`:
`Δ(diskModeRe m (j + 1)) x = 4 * (j + 1) * (j + m + 1) * diskModeRe m j x`.
-/
theorem laplacian_diskModeRe (m j : ℕ) (x : Euc 2) :
    laplacian (diskModeRe m (j + 1)) x =
      4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) * diskModeRe m j x :=
  laplacian_norm_pow_mul_harmonic j x (contDiff_diskHarmonicRe m)
    (laplacian_diskHarmonicRe m x) (diskHarmonicRe_smul m)

/--
**Exact Radial-Angular Monomial Laplacian Identity (`laplacian_diskModeIm`)**:
For every angular frequency `m : ℕ`, radial index `j : ℕ`, and point `x : Euc 2`:
`Δ(diskModeIm m (j + 1)) x = 4 * (j + 1) * (j + m + 1) * diskModeIm m j x`.
-/
theorem laplacian_diskModeIm (m j : ℕ) (x : Euc 2) :
    laplacian (diskModeIm m (j + 1)) x =
      4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) * diskModeIm m j x :=
  laplacian_norm_pow_mul_harmonic j x (contDiff_diskHarmonicIm m)
    (laplacian_diskHarmonicIm m x) (diskHarmonicIm_smul m)

end DiskPolynomialModes

/-! ## 2. Exact `(1 - ‖x‖²)²` Zero-Dirichlet & Zero-Neumann Schiffer Ansatz -/

section SchifferAnsatz

private lemma hasFDerivAt_one_sub_norm_sq_sq_sphere {x : Euc 2}
    (hx : x ∈ Metric.sphere (0 : Euc 2) 1) :
    HasFDerivAt (fun y : Euc 2 => (1 - ‖y‖ ^ 2) ^ 2) (0 : Euc 2 →L[ℝ] ℝ) x := by
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hinner : HasFDerivAt (fun y : Euc 2 => 1 - ‖y‖ ^ 2) (-((2 : ℝ) • innerSL ℝ x)) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_norm_sq_euc2_local x) |>.congr_fderiv (by simp)
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * (1 - ‖x‖ ^ 2)) (1 - ‖x‖ ^ 2) := by
    simpa using hasDerivAt_pow 2 (1 - ‖x‖ ^ 2)
  have hcomp := hsq.comp_hasFDerivAt x hinner
  rw [hx1, one_pow, sub_self, mul_zero, zero_smul] at hcomp
  exact hcomp

/--
**Exact `(1 - ‖x‖²)²` Zero-Dirichlet & Zero-Neumann Schiffer Boundary Ansatz
(`schiffer_ansatz_boundary_conditions`)**:
For any `g : Euc 2 → ℝ` with `ContDiffOn ℝ 2 g (Metric.closedBall (0 : Euc 2) 1)`, the function
`u(x) = 1 + (1 - ‖x‖²)² * g(x)` satisfies:
1. `ContDiffOn ℝ 2 u (closure (Metric.ball (0 : Euc 2) 1))`,
2. `∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), u x = 1`,
3. `∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), HasFDerivWithinAt u 0 (closure (Metric.ball 0 1)) x`.
-/
theorem schiffer_ansatz_boundary_conditions {g : Euc 2 → ℝ}
    (hg : ContDiffOn ℝ 2 g (Metric.closedBall (0 : Euc 2) 1)) :
    let u : Euc 2 → ℝ := fun x => 1 + (1 - ‖x‖ ^ 2) ^ 2 * g x
    ContDiffOn ℝ 2 u (closure (Metric.ball (0 : Euc 2) 1)) ∧
    (∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), u x = 1) ∧
    (∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1),
      HasFDerivWithinAt u (0 : Euc 2 →L[ℝ] ℝ) (closure (Metric.ball (0 : Euc 2) 1)) x) := by
  dsimp only
  have hcl : closure (Metric.ball (0 : Euc 2) 1) = Metric.closedBall (0 : Euc 2) 1 :=
    closure_ball (0 : Euc 2) one_ne_zero
  have hfr : frontier (Metric.ball (0 : Euc 2) 1) = Metric.sphere (0 : Euc 2) 1 :=
    frontier_ball (0 : Euc 2) one_ne_zero
  have hb_c2 : ContDiff ℝ 2 (fun x : Euc 2 => (1 - ‖x‖ ^ 2) ^ 2) :=
    (((contDiff_const.sub contDiff_norm_sq_euc2_local).pow 2).of_le le_top)
  refine ⟨?_, ?_, ?_⟩
  · rw [hcl]
    exact contDiffOn_const.add (hb_c2.contDiffOn.mul hg)
  · intro x hx
    rw [hfr, Metric.mem_sphere, dist_zero_right] at hx
    simp [hx]
  · intro x hx
    rw [hfr] at hx
    rw [hcl]
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx_cl : x ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.sphere_subset_closedBall hx
    have hb_fd : HasFDerivWithinAt (fun y : Euc 2 => (1 - ‖y‖ ^ 2) ^ 2)
        (0 : Euc 2 →L[ℝ] ℝ) (Metric.closedBall (0 : Euc 2) 1) x :=
      (hasFDerivAt_one_sub_norm_sq_sq_sphere hx).hasFDerivWithinAt
    have hg_fd : HasFDerivWithinAt g (fderivWithin ℝ g (Metric.closedBall (0 : Euc 2) 1) x)
        (Metric.closedBall (0 : Euc 2) 1) x :=
      ((hg x hx_cl).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have hmul := hb_fd.mul hg_fd
    have hzero :
        (1 - ‖x‖ ^ 2) ^ 2 • fderivWithin ℝ g (Metric.closedBall (0 : Euc 2) 1) x +
          g x • (0 : Euc 2 →L[ℝ] ℝ) = 0 := by
      rw [hx1, one_pow, sub_self]
      simp
    rw [hzero] at hmul
    simpa using (hasFDerivWithinAt_const (1 : ℝ) x (Metric.closedBall (0 : Euc 2) 1)).add hmul

/-- Unrestricted Fréchet derivative vanishing on `∂𝔻` for the `(1 - ‖x‖²)²` ansatz when `g` is
    globally `C²`. -/
theorem schiffer_ansatz_hasFDerivAt_zero {g : Euc 2 → ℝ} (hg : ContDiff ℝ 2 g)
    {x : Euc 2} (hx : x ∈ Metric.sphere (0 : Euc 2) 1) :
    HasFDerivAt (fun y : Euc 2 => 1 + (1 - ‖y‖ ^ 2) ^ 2 * g y) (0 : Euc 2 →L[ℝ] ℝ) x := by
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hb_fd := hasFDerivAt_one_sub_norm_sq_sq_sphere hx
  have hg_fd := (hg.differentiable (by norm_num) x).hasFDerivAt
  have hmul := hb_fd.mul hg_fd
  have hzero :
      (1 - ‖x‖ ^ 2) ^ 2 • fderiv ℝ g x + g x • (0 : Euc 2 →L[ℝ] ℝ) = 0 := by
    rw [hx1, one_pow, sub_self]
    simp
  rw [hzero] at hmul
  simpa using (hasFDerivAt_const (1 : ℝ) x).add hmul

end SchifferAnsatz

/-! ## 3. Exact Inverse Laplacian `K_rad` & Zero-Trace Inverse `K₀` on Polynomial Disk Modes -/

section PolynomialInverseLaplacian

/-- Finite radial polynomial source in angular cosine mode `m`. -/
noncomputable def polySourceRe (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) : ℝ :=
  ∑ j ∈ Finset.range N, c j * diskModeRe m j x

/-- Finite radial polynomial source in angular sine mode `m`. -/
noncomputable def polySourceIm (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) : ℝ :=
  ∑ j ∈ Finset.range N, c j * diskModeIm m j x

/-- Raw polynomial inverse Laplacian `K_rad` in angular cosine mode `m`. -/
noncomputable def invLapRadRe (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) : ℝ :=
  ∑ j ∈ Finset.range N,
    (c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * diskModeRe m (j + 1) x

/-- Raw polynomial inverse Laplacian `K_rad` in angular sine mode `m`. -/
noncomputable def invLapRadIm (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) : ℝ :=
  ∑ j ∈ Finset.range N,
    (c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * diskModeIm m (j + 1) x

/--
Zero-Dirichlet inverse Laplacian `K₀` on polynomial disk modes in angular cosine mode `m`,
obtained by subtracting from `invLapRadRe` the unique harmonic function matching it on `∂𝔻`.
-/
noncomputable def invLapK0Re (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) : ℝ :=
  invLapRadRe m N c x -
    (∑ j ∈ Finset.range N, c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) *
      diskHarmonicRe m x

/--
Zero-Dirichlet inverse Laplacian `K₀` on polynomial disk modes in angular sine mode `m`.
-/
noncomputable def invLapK0Im (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) : ℝ :=
  invLapRadIm m N c x -
    (∑ j ∈ Finset.range N, c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) *
      diskHarmonicIm m x

/-- Radial polynomial factor `R(t) = ∑_{j < N} (c_j / (4 (j + 1) (j + m + 1))) * (t^{j+1} - 1)`. -/
private noncomputable def invLapK0RadialPoly (m N : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N,
    (c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * (t ^ (j + 1) - 1)

private lemma invLapK0Re_eq_radialPoly_mul (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) :
    invLapK0Re m N c x = invLapK0RadialPoly m N c (‖x‖ ^ 2) * diskHarmonicRe m x := by
  unfold invLapK0Re invLapRadRe invLapK0RadialPoly diskModeRe
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_mul]
  ring

private lemma invLapK0Im_eq_radialPoly_mul (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) :
    invLapK0Im m N c x = invLapK0RadialPoly m N c (‖x‖ ^ 2) * diskHarmonicIm m x := by
  unfold invLapK0Im invLapRadIm invLapK0RadialPoly diskModeIm
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_mul]
  ring

private lemma invLapK0RadialPoly_one (m N : ℕ) (c : ℕ → ℝ) :
    invLapK0RadialPoly m N c 1 = 0 := by
  unfold invLapK0RadialPoly
  simp

private lemma hasDerivAt_invLapK0RadialPoly_one (m N : ℕ) (c : ℕ → ℝ) :
    HasDerivAt (invLapK0RadialPoly m N c)
      ((1 / 4 : ℝ) * ∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) 1 := by
  have hsum :
      HasDerivAt (invLapK0RadialPoly m N c)
        (∑ j ∈ Finset.range N,
          (c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) *
            (((j + 1 : ℕ) : ℝ) * (1 : ℝ) ^ j)) 1 := by
    unfold invLapK0RadialPoly
    refine HasDerivAt.sum fun j _ => ?_
    have hp : HasDerivAt (fun t : ℝ => t ^ (j + 1) - 1) (((j + 1 : ℕ) : ℝ) * (1 : ℝ) ^ j) 1 := by
      simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (j + 1) (1 : ℝ)).sub_const (1 : ℝ)
    exact hp.const_mul _
  convert hsum using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hjm : ((j + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [one_pow, mul_one]
  field_simp [hj1, hjm]
  ring

/-- Global `C^∞` smoothness of `polySourceRe m N c`. -/
theorem contDiff_polySourceRe (m N : ℕ) (c : ℕ → ℝ) : ContDiff ℝ ⊤ (polySourceRe m N c) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_diskModeRe m j)

/-- Global `C^∞` smoothness of `invLapRadRe m N c`. -/
theorem contDiff_invLapRadRe (m N : ℕ) (c : ℕ → ℝ) : ContDiff ℝ ⊤ (invLapRadRe m N c) :=
  ContDiff.sum fun j _ => contDiff_const.mul (contDiff_diskModeRe m (j + 1))

/-- Global `C^∞` smoothness of `invLapK0Re m N c`. -/
theorem contDiff_invLapK0Re (m N : ℕ) (c : ℕ → ℝ) : ContDiff ℝ ⊤ (invLapK0Re m N c) :=
  (contDiff_invLapRadRe m N c).sub (contDiff_const.mul (contDiff_diskHarmonicRe m))

/-- Global `C^∞` smoothness of `invLapK0Im m N c`. -/
theorem contDiff_invLapK0Im (m N : ℕ) (c : ℕ → ℝ) : ContDiff ℝ ⊤ (invLapK0Im m N c) :=
  (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_diskModeIm m (j + 1))).sub
    (contDiff_const.mul (contDiff_diskHarmonicIm m))

/-- Exact right-inverse Laplacian identity for `invLapRadRe`. -/
theorem laplacian_invLapRadRe (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) :
    laplacian (invLapRadRe m N c) x = polySourceRe m N c x := by
  unfold invLapRadRe polySourceRe
  rw [laplacian_finset_sum (Finset.range N)
    (fun j y => (c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * diskModeRe m (j + 1) y)
    (fun j _ => ((contDiff_const.mul (contDiff_diskModeRe m (j + 1))).of_le le_top).contDiffAt)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [laplacian_const_mul _ (((contDiff_diskModeRe m (j + 1)).of_le le_top).contDiffAt),
    laplacian_diskModeRe m j x]
  have hden : 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Exact right-inverse Laplacian identity for `invLapK0Re`: `Δ(K₀ f) = f` everywhere on `Euc 2`. -/
theorem laplacian_invLapK0Re (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) :
    laplacian (invLapK0Re m N c) x = polySourceRe m N c x := by
  unfold invLapK0Re
  rw [laplacian_sub (((contDiff_invLapRadRe m N c).of_le le_top).contDiffAt)
    (((contDiff_const.mul (contDiff_diskHarmonicRe m)).of_le le_top).contDiffAt),
    laplacian_invLapRadRe m N c x,
    laplacian_const_mul _ (((contDiff_diskHarmonicRe m).of_le le_top).contDiffAt),
    laplacian_diskHarmonicRe m x, mul_zero, sub_zero]

/-- Exact right-inverse Laplacian identity for `invLapK0Im`: `Δ(K₀ f) = f` everywhere on `Euc 2`. -/
theorem laplacian_invLapK0Im (m N : ℕ) (c : ℕ → ℝ) (x : Euc 2) :
    laplacian (invLapK0Im m N c) x = polySourceIm m N c x := by
  unfold invLapK0Im invLapRadIm polySourceIm
  have hrad_c2 :
      ContDiff ℝ ⊤ (fun y : Euc 2 =>
        ∑ j ∈ Finset.range N,
          (c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * diskModeIm m (j + 1) y) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_diskModeIm m (j + 1))
  rw [laplacian_sub ((hrad_c2.of_le le_top).contDiffAt)
    (((contDiff_const.mul (contDiff_diskHarmonicIm m)).of_le le_top).contDiffAt),
    laplacian_const_mul _ (((contDiff_diskHarmonicIm m).of_le le_top).contDiffAt),
    laplacian_diskHarmonicIm m x, mul_zero, sub_zero]
  rw [laplacian_finset_sum (Finset.range N)
    (fun j y => (c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * diskModeIm m (j + 1) y)
    (fun j _ => ((contDiff_const.mul (contDiff_diskModeIm m (j + 1))).of_le le_top).contDiffAt)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [laplacian_const_mul _ (((contDiff_diskModeIm m (j + 1)).of_le le_top).contDiffAt),
    laplacian_diskModeIm m j x]
  have hden : 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- `invLapK0Re m N c` always has zero Dirichlet trace on the unit circle `∂𝔻`. -/
theorem invLapK0Re_dirichlet_zero (m N : ℕ) (c : ℕ → ℝ)
    {x : Euc 2} (hx : x ∈ Metric.sphere (0 : Euc 2) 1) :
    invLapK0Re m N c x = 0 := by
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  rw [invLapK0Re_eq_radialPoly_mul, hx1, one_pow, invLapK0RadialPoly_one, zero_mul]

/-- `invLapK0Im m N c` always has zero Dirichlet trace on the unit circle `∂𝔻`. -/
theorem invLapK0Im_dirichlet_zero (m N : ℕ) (c : ℕ → ℝ)
    {x : Euc 2} (hx : x ∈ Metric.sphere (0 : Euc 2) 1) :
    invLapK0Im m N c x = 0 := by
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  rw [invLapK0Im_eq_radialPoly_mul, hx1, one_pow, invLapK0RadialPoly_one, zero_mul]

/--
**Exact Boundary Gradient Formula for `K₀` (`hasFDerivAt_invLapK0Re_sphere`)**:
At every point `x ∈ ∂𝔻`, the full Fréchet derivative of `invLapK0Re m N c` equals
`((1 / 2) * (∑ j ∈ Finset.range N, c j / (j + m + 1)) * diskHarmonicRe m x) • innerSL ℝ x`.
The `(j + 1)` factor from radial differentiation cancels the `(j + 1)` factor in the Laplacian
eigenvalue `4 (j + 1) (j + m + 1)`, leaving the exact harmonic-orthogonality moment.
-/
theorem hasFDerivAt_invLapK0Re_sphere (m N : ℕ) (c : ℕ → ℝ)
    {x : Euc 2} (hx : x ∈ Metric.sphere (0 : Euc 2) 1) :
    HasFDerivAt (invLapK0Re m N c)
      (((1 / 2 : ℝ) * (∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) *
        diskHarmonicRe m x) • innerSL ℝ x) x := by
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hfun : invLapK0Re m N c =
      fun y : Euc 2 => invLapK0RadialPoly m N c (‖y‖ ^ 2) * diskHarmonicRe m y := by
    ext y
    exact invLapK0Re_eq_radialPoly_mul m N c y
  rw [hfun]
  have hrad :
      HasFDerivAt (fun y : Euc 2 => invLapK0RadialPoly m N c (‖y‖ ^ 2))
        (((1 / 4 : ℝ) * ∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) •
          ((2 : ℝ) • innerSL ℝ x)) x := by
    have hd : HasDerivAt (invLapK0RadialPoly m N c)
        ((1 / 4 : ℝ) * ∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) (‖x‖ ^ 2) := by
      rw [hx1, one_pow]
      exact hasDerivAt_invLapK0RadialPoly_one m N c
    exact hd.comp_hasFDerivAt x (hasFDerivAt_norm_sq_euc2_local x)
  have hharm : HasFDerivAt (diskHarmonicRe m) (fderiv ℝ (diskHarmonicRe m) x) x :=
    ((contDiff_diskHarmonicRe m).differentiable le_top x).hasFDerivAt
  have hmul := hrad.mul hharm
  convert hmul using 1
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hx1, one_pow, invLapK0RadialPoly_one, zero_mul, zero_add]
  ring

/-- Exact boundary gradient formula for `invLapK0Im m N c` on `∂𝔻`. -/
theorem hasFDerivAt_invLapK0Im_sphere (m N : ℕ) (c : ℕ → ℝ)
    {x : Euc 2} (hx : x ∈ Metric.sphere (0 : Euc 2) 1) :
    HasFDerivAt (invLapK0Im m N c)
      (((1 / 2 : ℝ) * (∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) *
        diskHarmonicIm m x) • innerSL ℝ x) x := by
  have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hfun : invLapK0Im m N c =
      fun y : Euc 2 => invLapK0RadialPoly m N c (‖y‖ ^ 2) * diskHarmonicIm m y := by
    ext y
    exact invLapK0Im_eq_radialPoly_mul m N c y
  rw [hfun]
  have hrad :
      HasFDerivAt (fun y : Euc 2 => invLapK0RadialPoly m N c (‖y‖ ^ 2))
        (((1 / 4 : ℝ) * ∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) •
          ((2 : ℝ) • innerSL ℝ x)) x := by
    have hd : HasDerivAt (invLapK0RadialPoly m N c)
        ((1 / 4 : ℝ) * ∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) (‖x‖ ^ 2) := by
      rw [hx1, one_pow]
      exact hasDerivAt_invLapK0RadialPoly_one m N c
    exact hd.comp_hasFDerivAt x (hasFDerivAt_norm_sq_euc2_local x)
  have hharm : HasFDerivAt (diskHarmonicIm m) (fderiv ℝ (diskHarmonicIm m) x) x :=
    ((contDiff_diskHarmonicIm m).differentiable le_top x).hasFDerivAt
  have hmul := hrad.mul hharm
  convert hmul using 1
  ext v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hx1, one_pow, invLapK0RadialPoly_one, zero_mul, zero_add]
  ring

/--
**Zero-Trace Equivalence via Harmonic Orthogonality
(`invLapK0Re_zero_trace_iff_harmonic_orthogonal`)**:
For every angular frequency `m : ℕ`, truncation degree `N : ℕ`, and radial coefficients `c : ℕ → ℝ`,
`invLapK0Re m N c` has BOTH zero Dirichlet trace and zero full Fréchet gradient everywhere on the
unit circle `∂𝔻` **if and only if** the harmonic-orthogonality moment vanishes:
`∑ j ∈ Finset.range N, c j / (j + m + 1) = 0`.
-/
theorem invLapK0Re_zero_trace_iff_harmonic_orthogonal (m N : ℕ) (c : ℕ → ℝ) :
    ((∀ x ∈ Metric.sphere (0 : Euc 2) 1, invLapK0Re m N c x = 0) ∧
     (∀ x ∈ Metric.sphere (0 : Euc 2) 1,
       HasFDerivAt (invLapK0Re m N c) (0 : Euc 2 →L[ℝ] ℝ) x)) ↔
      ∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ) = 0 := by
  constructor
  · rintro ⟨_, hgrad⟩
    set x0 : Euc 2 := complexToEuc2 1
    have hx0_sph : x0 ∈ Metric.sphere (0 : Euc 2) 1 := by
      simp [x0, Metric.mem_sphere, dist_zero_right, norm_complexToEuc2]
    have h1 := hasFDerivAt_invLapK0Re_sphere m N c hx0_sph
    have h2 := hgrad x0 hx0_sph
    have hL :
        ((1 / 2 : ℝ) * (∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ)) *
          diskHarmonicRe m x0) • innerSL ℝ x0 = (0 : Euc 2 →L[ℝ] ℝ) :=
      h1.unique h2
    have hval := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L x0) hL
    have hharm : diskHarmonicRe m x0 = 1 := by
      simp [diskHarmonicRe, x0]
    have hnorm : ‖x0‖ = 1 := by
      simp [x0, norm_complexToEuc2]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply,
      real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, hharm,
      ContinuousLinearMap.zero_apply] at hval
    linarith
  · intro horth
    refine ⟨fun x hx => invLapK0Re_dirichlet_zero m N c hx, fun x hx => ?_⟩
    have h := hasFDerivAt_invLapK0Re_sphere m N c hx
    rw [horth, mul_zero, zero_mul, zero_smul] at h
    exact h

/-- Corollary giving intrinsic closure boundary gradient vanishing `HasFDerivWithinAt` on
    `closure (Metric.ball (0 : Euc 2) 1)` under the harmonic-orthogonality condition. -/
theorem invLapK0Re_zero_trace_within_of_harmonic_orthogonal (m N : ℕ) (c : ℕ → ℝ)
    (horth : ∑ j ∈ Finset.range N, c j / ((j + m + 1 : ℕ) : ℝ) = 0) :
    (∀ x ∈ Metric.sphere (0 : Euc 2) 1, invLapK0Re m N c x = 0) ∧
    (∀ x ∈ Metric.sphere (0 : Euc 2) 1,
      HasFDerivWithinAt (invLapK0Re m N c) (0 : Euc 2 →L[ℝ] ℝ)
        (closure (Metric.ball (0 : Euc 2) 1)) x) := by
  have h := (invLapK0Re_zero_trace_iff_harmonic_orthogonal m N c).mpr horth
  exact ⟨h.1, fun x hx => (h.2 x hx).hasFDerivWithinAt⟩

/-- Exact quadratic decay bound on `K_rad` / `K₀` coefficients:
    `|c j / (4 * (j + 1) * (j + m + 1))| ≤ |c j| / (4 * (j + 1) ^ 2)`. -/
theorem invLap_coeff_decay (m j : ℕ) (c : ℕ → ℝ) :
    |c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))| ≤
      |c j| / (4 * ((j + 1 : ℕ) : ℝ) ^ 2) := by
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hjm_pos : (0 : ℝ) < ((j + m + 1 : ℕ) : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden_pos]
  refine div_le_div_of_nonneg_left (abs_nonneg (c j)) hsq_pos ?_
  have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ j + m + 1)
  nlinarith

end PolynomialInverseLaplacian

/-! ## 4. Exact Conformal Pulled-Back Schiffer Equivalence Bridge -/

section ConformalSchifferBridge

/--
Pulled-back weighted Helmholtz overdetermined Schiffer problem on the fixed unit disk `𝔻`:
`0 < μ`, `U ∈ C²(closedBall 0 1)`, `ΔU(x) + μ * ‖Φ'(x)‖² * U(x) = 0` on `ball 0 1`,
`U = 1` on `sphere 0 1`, and vanishing intrinsic closure gradient `HasFDerivWithinAt U 0 (closedBall 0 1) x`
on `sphere 0 1`.
-/
def IsDiskWeightedSchiffer (Φ : ℂ → ℂ) (U : Euc 2 → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧
  ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1) ∧
  (∀ x ∈ Metric.ball (0 : Euc 2) 1,
    laplacian U x + μ * ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * U x = 0) ∧
  (∀ x ∈ Metric.sphere (0 : Euc 2) 1, U x = 1) ∧
  (∀ x ∈ Metric.sphere (0 : Euc 2) 1,
    HasFDerivWithinAt U (0 : Euc 2 →L[ℝ] ℝ) (Metric.closedBall (0 : Euc 2) 1) x)

/-- Pushforward of a unit-disk function `U : Euc 2 → ℝ` along the conformal map
    `F(x) = complexToEuc2 (Φ (complexToEuc2.symm x))` via its inverse on `closedBall 0 1`. -/
noncomputable def conformalPushforward (Φ : ℂ → ℂ) (U : Euc 2 → ℝ) : Euc 2 → ℝ :=
  fun y =>
    U (Function.invFunOn (fun x : Euc 2 => complexToEuc2 (Φ (complexToEuc2.symm x)))
      (Metric.closedBall (0 : Euc 2) 1) y)

/-- Real-linear homeomorphism `Euc 2 ≃L[ℝ] Euc 2` representing `conformalMapDeriv a` for `a ≠ 0`. -/
private noncomputable def conformalMapDerivCLE {a : ℂ} (ha : a ≠ 0) : Euc 2 ≃L[ℝ] Euc 2 :=
  complexToEuc2.symm.toContinuousLinearEquiv.trans (conformalDerivCLE ha)

private lemma conformalMapDerivCLE_toCLM {a : ℂ} (ha : a ≠ 0) :
    (conformalMapDerivCLE ha : Euc 2 →L[ℝ] Euc 2) = conformalMapDeriv a := by
  ext v
  rfl

/--
**Conformal Pushforward of a Unit-Disk Weighted-Helmholtz Solution
(`conformal_schiffer_of_disk_solution`)**:
Given any analytic near-identity conformal map `Φ : ℂ → ℂ` on `closedBall 0 1`
(`Φ 0 = 0`, `‖deriv Φ z - 1‖ ≤ c < 1 / 4`), let
`Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1`.
If `(U, μ)` solves the pulled-back weighted Helmholtz overdetermined problem on the fixed unit disk
`Metric.ball (0 : Euc 2) 1`, then its conformal pushforward `u := conformalPushforward Φ U` solves
`IsSchifferOverdetermined Ω u μ`, and consequently `¬ HasPompeiuProperty Ω`.
-/
theorem conformal_schiffer_of_disk_solution
    {Φ : ℂ → ℂ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / 4)
    (hΦ0 : Φ 0 = 0)
    (hΦ_an : AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1))
    (hΦ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ z - 1‖ ≤ c)
    {U : Euc 2 → ℝ} {μ : ℝ}
    (hμ : 0 < μ)
    (hU_c2 : ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1))
    (hU_pde : ∀ x ∈ Metric.ball (0 : Euc 2) 1,
      laplacian U x + μ * ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * U x = 0)
    (hU_bd : ∀ x ∈ Metric.sphere (0 : Euc 2) 1, U x = 1)
    (hU_grad : ∀ x ∈ Metric.sphere (0 : Euc 2) 1,
      HasFDerivWithinAt U (0 : Euc 2 →L[ℝ] ℝ) (Metric.closedBall (0 : Euc 2) 1) x) :
    let Ω : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1
    IsSchifferOverdetermined Ω (conformalPushforward Φ U) μ ∧ ¬ HasPompeiuProperty Ω := by
  dsimp only
  set Ω : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1
  set F : Euc 2 → Euc 2 := fun x => complexToEuc2 (Φ (complexToEuc2.symm x))
  set D : Set (Euc 2) := Metric.ball (0 : Euc 2) 1
  set Dbar : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
  set S : Set (Euc 2) := Metric.sphere (0 : Euc 2) 1
  set G : Euc 2 → Euc 2 := Function.invFunOn F Dbar
  set u : Euc 2 → ℝ := conformalPushforward Φ U
  have hu_eq : u = fun y => U (G y) := rfl
  -- Geometry & global injectivity on closedBall 0 1.
  have hgeom := isC2Domain_of_conformal_near_id hc0 hc hΦ0 hΦ_an hΦ_deriv
  have hΩ_open : IsOpen Ω := hgeom.1.1.1
  have hΩ_fr : frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1 := hgeom.2
  have hΦ_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℂ Φ z :=
    fun z hz => (hΦ_an z hz).differentiableAt
  have hΦ_deriv_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv Φ z ≠ 0 := by
    intro z hz hzero
    have h1 := hΦ_deriv z hz
    rw [hzero, zero_sub, norm_neg, norm_one] at h1
    linarith
  have hΦ_inj : Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1) :=
    power_series_domination_injOn_closedBall hΦ_diff
      (fun z hz => lt_of_le_of_lt (hΦ_deriv z hz) (by linarith))
  have hF_img_D : F '' D = Ω := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, F, D, Ω]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨complexToEuc2.symm x, by simpa using hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨complexToEuc2 z, by simpa [norm_complexToEuc2] using hz, by simp⟩
  have hF_img_S : F '' S = frontier Ω := by
    rw [hΩ_fr]
    ext y
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, F, S]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨complexToEuc2.symm x, by simpa using hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨complexToEuc2 z, by simpa [norm_complexToEuc2] using hz, by simp⟩
  have hF_img_Dbar : F '' Dbar = closure Ω := by
    have hDbar_union : D ∪ S = Dbar := by
      ext x
      simp only [Set.mem_union, Metric.mem_ball, Metric.mem_sphere, Metric.mem_closedBall,
        dist_zero_right, D, S, Dbar]
      exact le_iff_lt_or_eq.symm
    have hcl_union : Ω ∪ frontier Ω = closure Ω := by
      rw [frontier, hΩ_open.interior_eq]
      exact Set.union_diff_cancel subset_closure
    rw [← hDbar_union, Set.image_union, hF_img_D, hF_img_S, hcl_union]
  have hF_inj : Set.InjOn F Dbar := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hz₁ : complexToEuc2.symm x₁ ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Dbar, Metric.mem_closedBall, dist_zero_right] using hx₁
    have hz₂ : complexToEuc2.symm x₂ ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Dbar, Metric.mem_closedBall, dist_zero_right] using hx₂
    exact complexToEuc2.symm.injective (hΦ_inj hz₁ hz₂ (complexToEuc2.injective hEq))
  have hF_c2_at : ∀ x ∈ Dbar, ContDiffAt ℝ 2 F x := by
    intro x hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Dbar, Metric.mem_closedBall, dist_zero_right] using hx
    have h1 : ContDiffAt ℝ 2 Φ (complexToEuc2.symm x) :=
      ((hΦ_an _ hzx).contDiffAt (n := 2)).restrict_scalars ℝ
    exact complexToEuc2.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (h1.comp x complexToEuc2.symm.toContinuousLinearMap.contDiff.contDiffAt)
  have hF_cont : ContinuousOn F Dbar :=
    fun x hx => (hF_c2_at x hx).continuousAt.continuousWithinAt
  -- Basic algebraic inverse identities for G on closure Ω and Dbar.
  have hG_maps_cl : MapsTo G (closure Ω) Dbar := by
    intro y hy
    rw [← hF_img_Dbar] at hy
    exact Function.invFunOn_mem hy
  have hFG : ∀ y ∈ closure Ω, F (G y) = y := by
    intro y hy
    rw [← hF_img_Dbar] at hy
    exact Function.invFunOn_eq hy
  have hGF : ∀ x ∈ Dbar, G (F x) = x := by
    intro x hx
    have hFx_cl : F x ∈ closure Ω := hF_img_Dbar ▸ ⟨x, hx, rfl⟩
    exact hF_inj (hG_maps_cl hFx_cl) hx (hFG (F x) hFx_cl)
  have hG_maps_Ω : MapsTo G Ω D := by
    intro y hy
    rw [← hF_img_D] at hy
    rcases hy with ⟨x, hxD, rfl⟩
    rw [hGF x (Metric.ball_subset_closedBall hxD)]
    exact hxD
  have hG_maps_fr : MapsTo G (frontier Ω) S := by
    intro y hy
    rw [← hF_img_S] at hy
    rcases hy with ⟨x, hxS, rfl⟩
    rw [hGF x (Metric.sphere_subset_closedBall hxS)]
    exact hxS
  -- Local C² inverse characterization of G at every y ∈ closure Ω.
  have hG_local : ∀ y ∈ closure Ω,
      ContDiffWithinAt ℝ 2 G (closure Ω) y ∧
      ∃ L : Euc 2 ≃L[ℝ] Euc 2, HasFDerivWithinAt G (L : Euc 2 →L[ℝ] Euc 2) (closure Ω) y := by
    intro y hy
    set x : Euc 2 := G y
    have hx_cl : x ∈ Dbar := hG_maps_cl hy
    have hFx : F x = y := hFG y hy
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Dbar, Metric.mem_closedBall, dist_zero_right] using hx_cl
    have hne : deriv Φ (complexToEuc2.symm x) ≠ 0 := hΦ_deriv_ne _ hzx
    let L : Euc 2 ≃L[ℝ] Euc 2 := conformalMapDerivCLE hne
    have hF_fd : HasFDerivAt F (L : Euc 2 →L[ℝ] Euc 2) x := by
      rw [conformalMapDerivCLE_toCLM]
      have h1 := hasFDerivAt_conformalEuc2 (hΦ_diff _ hzx).hasDerivAt
      simpa [F, complexToEuc2.apply_symm_apply] using h1
    let e := (hF_c2_at x hx_cl).toPartialHomeomorph F hF_fd (by norm_num)
    have he_c2 : ContDiffAt ℝ 2 e.symm y := by
      rw [← hFx]
      exact (hF_c2_at x hx_cl).to_localInverse hF_fd (by norm_num)
    have he_fd : HasFDerivAt e.symm (L.symm : Euc 2 →L[ℝ] Euc 2) y := by
      rw [← hFx]
      exact (((hF_c2_at x hx_cl).hasStrictFDerivAt' hF_fd (by norm_num)).to_localInverse).hasFDerivAt
    have hx_src : x ∈ e.source :=
      (hF_c2_at x hx_cl).mem_toPartialHomeomorph_source hF_fd (by norm_num)
    have hy_tgt : y ∈ e.target := by
      rw [← hFx]
      exact (hF_c2_at x hx_cl).image_mem_toPartialHomeomorph_target hF_fd (by norm_num)
    let K : Set (Euc 2) := Dbar \ e.source
    have hK_comp : IsCompact K := (isCompact_closedBall (0 : Euc 2) 1).diff e.open_source
    have hFK_closed : IsClosed (F '' K) :=
      (hK_comp.image_of_continuousOn (hF_cont.mono diff_subset)).isClosed
    have hy_not_FK : y ∉ F '' K := by
      rintro ⟨x', ⟨hx'_cl, hx'_nsrc⟩, hx'_eq⟩
      have heq : x' = x := hF_inj hx'_cl hx_cl (hx'_eq.trans hFx.symm)
      subst heq
      exact hx'_nsrc hx_src
    let W : Set (Euc 2) := e.target ∩ (F '' K)ᶜ
    have hW_open : IsOpen W := e.open_target.inter hFK_closed.isOpen_compl
    have hy_W : y ∈ W := ⟨hy_tgt, hy_not_FK⟩
    have hG_eq_ev : G =ᶠ[𝓝[closure Ω] y] e.symm := by
      have hW_mem : W ∈ 𝓝[closure Ω] y := nhdsWithin_le_nhds (hW_open.mem_nhds hy_W)
      filter_upwards [hW_mem, self_mem_nhdsWithin] with w hwW hwcl
      have hGw_cl : G w ∈ Dbar := hG_maps_cl hwcl
      have hFGw : F (G w) = w := hFG w hwcl
      have hGw_src : G w ∈ e.source := by
        by_contra hns
        exact hwW.2 ⟨G w, ⟨hGw_cl, hns⟩, hFGw⟩
      have hleft : e.symm (F (G w)) = G w := e.left_inv hGw_src
      rw [hFGw] at hleft
      exact hleft.symm
    have hG_eq_y : G y = e.symm y := by
      have hleft : e.symm (F x) = x := e.left_inv hx_src
      rw [hFx] at hleft
      exact hleft.symm
    exact ⟨he_c2.contDiffWithinAt.congr_of_eventuallyEq hG_eq_ev hG_eq_y,
      L.symm, he_fd.hasFDerivWithinAt.congr_of_eventuallyEq hG_eq_ev hG_eq_y⟩
  have hG_c2 : ContDiffOn ℝ 2 G (closure Ω) := fun y hy => (hG_local y hy).1
  have hu_c2 : ContDiffOn ℝ 2 u (closure Ω) := hU_c2.comp hG_c2 hG_maps_cl
  -- Verify all clauses of IsSchifferOverdetermined Ω u μ.
  have hsch : IsSchifferOverdetermined Ω u μ := by
    refine ⟨hμ, hu_c2, ?_, ?_, ?_⟩
    · -- PDE Δu + μ u = 0 on Ω via laplacian_comp_conformal on u ∘ F = U.
      intro y hy
      set x : Euc 2 := G y
      have hxD : x ∈ D := hG_maps_Ω hy
      have hx_cl : x ∈ Dbar := Metric.ball_subset_closedBall hxD
      have hFx : F x = y := hFG y (subset_closure hy)
      have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa [Dbar, Metric.mem_closedBall, dist_zero_right] using hx_cl
      have hu_at : ContDiffAt ℝ 2 u (complexToEuc2 (Φ (complexToEuc2.symm x))) := by
        have hmem : closure Ω ∈ 𝓝 y :=
          Filter.mem_of_superset (hΩ_open.mem_nhds hy) subset_closure
        have h1 : ContDiffAt ℝ 2 u y := hu_c2.contDiffAt hmem
        simpa [F, hFx] using h1
      have hcomp_ev : (fun w : Euc 2 => u (F w)) =ᶠ[𝓝 x] U := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxD] with w hw
        change U (G (F w)) = U w
        rw [hGF w (Metric.ball_subset_closedBall hw)]
      have hlap_eq : laplacian U x =
          ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * laplacian u y := by
        rw [← laplacian_congr_of_eventuallyEq hcomp_ev]
        have hpull := laplacian_comp_conformal (hΦ_an _ hzx) hu_at
        simpa [F, hFx, complexToEuc2.apply_symm_apply] using hpull
      have hpde := hU_pde x hxD
      have hu_y : u y = U x := rfl
      rw [hlap_eq, ← hu_y] at hpde
      have hfac : ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * (laplacian u y + μ * u y) = 0 := by
        linarith
      have hnorm_ne : ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (hΦ_deriv_ne _ hzx))
      exact (mul_eq_zero.mp hfac).resolve_left hnorm_ne
    · -- Dirichlet trace u = 1 on frontier Ω.
      intro y hy
      exact hU_bd (G y) (hG_maps_fr hy)
    · -- Vanishing intrinsic closure gradient HasFDerivWithinAt u 0 (closure Ω) y on frontier Ω.
      intro y hy
      rcases (hG_local y (frontier_subset_closure hy)).2 with ⟨L, hG_fd⟩
      have hU_fd := hU_grad (G y) (hG_maps_fr hy)
      have hcomp := hU_fd.comp y hG_fd hG_maps_cl
      simpa [hu_eq, Function.comp] using hcomp
  -- Deduce ¬ HasPompeiuProperty Ω via conformal Green's second identity.
  have hgreen : SatisfiesGreenSecondId Ω := fun v w hv hv_bd hv_grad hw =>
    greenSecondId_of_conformal hΩ_open hΦ_an hΦ_inj rfl hΩ_fr hv hv_bd hv_grad hw
  exact ⟨hsch, schiffer_implies_not_pompeiu_of_green (by norm_num) hsch hgreen⟩

/--
**Conformal Pullback of a Physical Schiffer Solution (`disk_solution_of_conformal_schiffer`)**:
Conversely, if `(u, μ)` solves `IsSchifferOverdetermined Ω u μ` on the conformal image `Ω`, then
its pullback `U(x) = u (complexToEuc2 (Φ (complexToEuc2.symm x)))` solves
`IsDiskWeightedSchiffer Φ U μ` on the fixed unit disk `𝔻`.
-/
theorem disk_solution_of_conformal_schiffer
    {Φ : ℂ → ℂ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / 4)
    (hΦ0 : Φ 0 = 0)
    (hΦ_an : AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1))
    (hΦ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ z - 1‖ ≤ c)
    {u : Euc 2 → ℝ} {μ : ℝ}
    (hsch : IsSchifferOverdetermined
      ((fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1) u μ) :
    IsDiskWeightedSchiffer Φ (fun x : Euc 2 => u (complexToEuc2 (Φ (complexToEuc2.symm x)))) μ := by
  set Ω : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1
  set F : Euc 2 → Euc 2 := fun x => complexToEuc2 (Φ (complexToEuc2.symm x))
  set U : Euc 2 → ℝ := fun x => u (F x)
  have hgeom := isC2Domain_of_conformal_near_id hc0 hc hΦ0 hΦ_an hΦ_deriv
  have hΩ_open : IsOpen Ω := hgeom.1.1.1
  have hΩ_fr : frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1 := hgeom.2
  have hF_img_D : F '' Metric.ball (0 : Euc 2) 1 = Ω := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, F, Ω]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨complexToEuc2.symm x, by simpa using hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨complexToEuc2 z, by simpa [norm_complexToEuc2] using hz, by simp⟩
  have hF_img_S : F '' Metric.sphere (0 : Euc 2) 1 = frontier Ω := by
    rw [hΩ_fr]
    ext y
    simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, F]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨complexToEuc2.symm x, by simpa using hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨complexToEuc2 z, by simpa [norm_complexToEuc2] using hz, by simp⟩
  have hF_maps_cl : MapsTo F (Metric.closedBall (0 : Euc 2) 1) (closure Ω) := by
    intro x hx
    have hDbar_union : Metric.ball (0 : Euc 2) 1 ∪ Metric.sphere (0 : Euc 2) 1 =
        Metric.closedBall (0 : Euc 2) 1 := by
      ext y
      simp only [Set.mem_union, Metric.mem_ball, Metric.mem_sphere, Metric.mem_closedBall,
        dist_zero_right]
      exact le_iff_lt_or_eq.symm
    rw [← hDbar_union] at hx
    rcases hx with hxD | hxS
    · exact subset_closure (hF_img_D ▸ ⟨x, hxD, rfl⟩)
    · exact frontier_subset_closure (hF_img_S ▸ ⟨x, hxS, rfl⟩)
  have hF_c2 : ContDiffOn ℝ 2 F (Metric.closedBall (0 : Euc 2) 1) := by
    intro x hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h1 : ContDiffAt ℝ 2 Φ (complexToEuc2.symm x) :=
      ((hΦ_an _ hzx).contDiffAt (n := 2)).restrict_scalars ℝ
    exact (complexToEuc2.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (h1.comp x complexToEuc2.symm.toContinuousLinearMap.contDiff.contDiffAt)).contDiffWithinAt
  refine ⟨hsch.1, hsch.2.1.comp hF_c2 hF_maps_cl, ?_, ?_, ?_⟩
  · intro x hx
    have hx_cl : x ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.ball_subset_closedBall hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_cl
    have hFx_Ω : F x ∈ Ω := hF_img_D ▸ ⟨x, hx, rfl⟩
    have hu_at : ContDiffAt ℝ 2 u (complexToEuc2 (Φ (complexToEuc2.symm x))) :=
      (hsch.2.1.mono subset_closure).contDiffAt (hΩ_open.mem_nhds hFx_Ω)
    have hlapU : laplacian U x = ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * laplacian u (F x) := by
      have h1 := laplacian_comp_conformal (hΦ_an _ hzx) hu_at
      simpa [U, F, complexToEuc2.apply_symm_apply] using h1
    have hpde := hsch.2.2.1 (F x) hFx_Ω
    rw [hlapU]
    change ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * laplacian u (F x) +
      μ * ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * u (F x) = 0
    have hfac :
        ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * laplacian u (F x) +
          μ * ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * u (F x) =
        ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * (laplacian u (F x) + μ * u (F x)) := by ring
    rw [hfac, hpde, mul_zero]
  · intro x hx
    exact hsch.2.2.2.1 (F x) (hF_img_S ▸ ⟨x, hx, rfl⟩)
  · intro x hx
    have hx_cl : x ∈ Metric.closedBall (0 : Euc 2) 1 := Metric.sphere_subset_closedBall hx
    have hzx : complexToEuc2.symm x ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx_cl
    have hFx_fr : F x ∈ frontier Ω := hF_img_S ▸ ⟨x, hx, rfl⟩
    have hF_fd : HasFDerivWithinAt F (conformalMapDeriv (deriv Φ (complexToEuc2.symm x)))
        (Metric.closedBall (0 : Euc 2) 1) x := by
      have h1 := hasFDerivAt_conformalEuc2 (hΦ_an _ hzx).differentiableAt.hasDerivAt
      simpa [F, complexToEuc2.apply_symm_apply] using h1.hasFDerivWithinAt
    have hcomp := (hsch.2.2.2.2 (F x) hFx_fr).comp x hF_fd hF_maps_cl
    simpa [U, Function.comp] using hcomp

/--
**Exact Conformal Pulled-Back Schiffer Equivalence
(`conformal_schiffer_iff_disk_weighted_helmholtz`)**:
For any analytic near-identity conformal map `Φ` on `closedBall 0 1` (`Φ 0 = 0`,
`‖deriv Φ z - 1‖ ≤ c < 1 / 4`), existence of a physical Schiffer eigenfunction on
`Ω = (complexToEuc2 ∘ Φ) '' ball 0 1` at eigenvalue `μ` is **equivalent** to existence of a
pulled-back weighted Helmholtz overdetermined solution on the fixed unit disk `𝔻`.
-/
theorem conformal_schiffer_iff_disk_weighted_helmholtz
    {Φ : ℂ → ℂ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / 4)
    (hΦ0 : Φ 0 = 0)
    (hΦ_an : AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1))
    (hΦ_deriv : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ z - 1‖ ≤ c)
    (μ : ℝ) :
    let Ω : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1
    (∃ u : Euc 2 → ℝ, IsSchifferOverdetermined Ω u μ) ↔
      (∃ U : Euc 2 → ℝ, IsDiskWeightedSchiffer Φ U μ) := by
  dsimp only
  constructor
  · rintro ⟨u, hsch⟩
    exact ⟨fun x => u (complexToEuc2 (Φ (complexToEuc2.symm x))),
      disk_solution_of_conformal_schiffer hc0 hc hΦ0 hΦ_an hΦ_deriv hsch⟩
  · rintro ⟨U, hμ, hU_c2, hU_pde, hU_bd, hU_grad⟩
    exact ⟨conformalPushforward Φ U,
      (conformal_schiffer_of_disk_solution hc0 hc hΦ0 hΦ_an hΦ_deriv
        hμ hU_c2 hU_pde hU_bd hU_grad).1⟩

end ConformalSchifferBridge

/-! ## 5. Finite-Truncation `WeightedL1 ν` Embedding & Bounded Operator Norms for `K_rad`, `K₀` -/

section WeightedL1InverseLaplacian

/-- Raw sequence-space action of `K_rad` on coefficient sequences:
    `(K_rad a)_0 = 0` and `(K_rad a)_{j+1} = a_j / (4 (j + 1) (j + m + 1))`. -/
private noncomputable def kRadCoeff (m : ℕ) (c : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | j + 1 => c j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)

private lemma norm_kRadCoeff_succ_le {ν : ℝ} (hν : 0 < ν) (m j : ℕ) (c : ℕ → ℂ) :
    ‖kRadCoeff m c (j + 1)‖ * ν ^ (j + 1) ≤
      (ν / (4 * ((m + 1 : ℕ) : ℝ))) * (‖c j‖ * ν ^ j) := by
  have hden_pos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hden_ge : 4 * ((m + 1 : ℕ) : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
    have hjm : ((m + 1 : ℕ) : ℝ) ≤ ((j + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 ≤ j + m + 1)
    nlinarith
  have hnorm_den :
      ‖((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)‖ =
        4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
  have hcast :
      ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) =
        (((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
    push_cast
    rfl
  simp only [kRadCoeff, hcast, norm_div, hnorm_den, pow_succ]
  have hdiv_le :
      ν / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) ≤ ν / (4 * ((m + 1 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left hν.le hm_pos hden_ge
  have hlhs :
      ‖c j‖ / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) * (ν ^ j * ν) =
        (ν / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * (‖c j‖ * ν ^ j) := by ring
  rw [hlhs]
  exact mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg (norm_nonneg _) (pow_nonneg hν.le j))

private lemma summable_kRadCoeff_weighted {ν : ℝ} (hν : 0 < ν) (m : ℕ) (a : WeightedL1 ν) :
    Summable (fun k : ℕ => ‖kRadCoeff m a.coeff k‖ * ν ^ k) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hν.le (j + 1)))
    (fun j => norm_kRadCoeff_succ_le hν m j a.coeff)
    ((WeightedL1.summable_weighted hν a).mul_left (ν / (4 * ((m + 1 : ℕ) : ℝ))))

/--
Sequence-space radial inverse Laplacian `K_rad` acting on `WeightedL1 ν` (`0 < ν`):
`(kRadSeq hν m a).coeff 0 = 0`,
`(kRadSeq hν m a).coeff (j + 1) = a.coeff j / (4 * (j + 1) * (j + m + 1))`.
-/
noncomputable def kRadSeq {ν : ℝ} (hν : 0 < ν) (m : ℕ) (a : WeightedL1 ν) : WeightedL1 ν :=
  WeightedL1.ofCoeff hν (kRadCoeff m a.coeff) (summable_kRadCoeff_weighted hν m a)

@[simp]
theorem coeff_kRadSeq_zero {ν : ℝ} (hν : 0 < ν) (m : ℕ) (a : WeightedL1 ν) :
    (kRadSeq hν m a).coeff 0 = 0 := by
  simp [kRadSeq, kRadCoeff]

@[simp]
theorem coeff_kRadSeq_succ {ν : ℝ} (hν : 0 < ν) (m : ℕ) (a : WeightedL1 ν) (j : ℕ) :
    (kRadSeq hν m a).coeff (j + 1) =
      a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) := by
  simp [kRadSeq, kRadCoeff]

/--
**Exact Banach-Space Contraction / Smoothing Bound for `K_rad` (`norm_kRadSeq_le`)**:
For every weight `0 < ν` (in particular `1 ≤ ν`), angular frequency `m : ℕ`, and `a : WeightedL1 ν`:
`‖kRadSeq hν m a‖ ≤ (ν / (4 * (m + 1))) * ‖a‖`.
-/
theorem norm_kRadSeq_le {ν : ℝ} (hν : 0 < ν) (m : ℕ) (a : WeightedL1 ν) :
    ‖kRadSeq hν m a‖ ≤ (ν / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ := by
  rw [WeightedL1.norm_eq_tsum_weighted hν (kRadSeq hν m a),
    WeightedL1.norm_eq_tsum_weighted hν a]
  have hsum := WeightedL1.summable_weighted hν (kRadSeq hν m a)
  rw [tsum_eq_zero_add hsum, coeff_kRadSeq_zero, norm_zero, zero_mul, zero_add]
  have hsum_shift : Summable (fun j : ℕ => ‖(kRadSeq hν m a).coeff (j + 1)‖ * ν ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hrhs_sum :
      Summable (fun j : ℕ => (ν / (4 * ((m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j)) :=
    (WeightedL1.summable_weighted hν a).mul_left _
  calc
    (∑' j : ℕ, ‖(kRadSeq hν m a).coeff (j + 1)‖ * ν ^ (j + 1))
        ≤ ∑' j : ℕ, (ν / (4 * ((m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j) := by
          refine tsum_le_tsum (fun j => ?_) hsum_shift hrhs_sum
          simpa [kRadSeq] using norm_kRadCoeff_succ_le hν m j a.coeff
    _ = (ν / (4 * ((m + 1 : ℕ) : ℝ))) * ∑' j : ℕ, ‖a.coeff j‖ * ν ^ j := tsum_mul_left

/--
**Tail Smoothing / Compactness Bound for `K_rad` (`norm_kRadSeq_tail_le`)**:
If `a : WeightedL1 ν` is supported on tail modes `j ≥ N` (`∀ j < N, a.coeff j = 0`), then
`‖kRadSeq hν m a‖ ≤ (ν / (4 * (N + 1) * (N + m + 1))) * ‖a‖` — showing `O(1 / N²)` tail decay.
-/
theorem norm_kRadSeq_tail_le {ν : ℝ} (hν : 0 < ν) (m N : ℕ) {a : WeightedL1 ν}
    (htail : ∀ j < N, a.coeff j = 0) :
    ‖kRadSeq hν m a‖ ≤
      (ν / (4 * ((N + 1 : ℕ) : ℝ) * ((N + m + 1 : ℕ) : ℝ))) * ‖a‖ := by
  rw [WeightedL1.norm_eq_tsum_weighted hν (kRadSeq hν m a),
    WeightedL1.norm_eq_tsum_weighted hν a]
  have hsum := WeightedL1.summable_weighted hν (kRadSeq hν m a)
  rw [tsum_eq_zero_add hsum, coeff_kRadSeq_zero, norm_zero, zero_mul, zero_add]
  have hsum_shift : Summable (fun j : ℕ => ‖(kRadSeq hν m a).coeff (j + 1)‖ * ν ^ (j + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hrhs_sum :
      Summable (fun j : ℕ =>
        (ν / (4 * ((N + 1 : ℕ) : ℝ) * ((N + m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j)) :=
    (WeightedL1.summable_weighted hν a).mul_left _
  calc
    (∑' j : ℕ, ‖(kRadSeq hν m a).coeff (j + 1)‖ * ν ^ (j + 1))
        ≤ ∑' j : ℕ,
            (ν / (4 * ((N + 1 : ℕ) : ℝ) * ((N + m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j) := by
          refine tsum_le_tsum (fun j => ?_) hsum_shift hrhs_sum
          by_cases hj : j < N
          · rw [coeff_kRadSeq_succ, htail j hj]
            simp
          · push_neg at hj
            have hden_pos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
              positivity
            have hN_pos : (0 : ℝ) < 4 * ((N + 1 : ℕ) : ℝ) * ((N + m + 1 : ℕ) : ℝ) := by
              positivity
            have hden_ge :
                4 * ((N + 1 : ℕ) : ℝ) * ((N + m + 1 : ℕ) : ℝ) ≤
                  4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
              have h1 : ((N + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ j + 1)
              have h2 : ((N + m + 1 : ℕ) : ℝ) ≤ ((j + m + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : N + m + 1 ≤ j + m + 1)
              nlinarith
            have hcast :
                ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) =
                  (((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
              push_cast; rfl
            have hnorm_den :
                ‖(((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ =
                  4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
            rw [coeff_kRadSeq_succ, hcast, norm_div, hnorm_den, pow_succ]
            have hlhs :
                ‖a.coeff j‖ / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) * (ν ^ j * ν) =
                  (ν / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j) := by
              ring
            rw [hlhs]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left hν.le hN_pos hden_ge)
              (mul_nonneg (norm_nonneg _) (pow_nonneg hν.le j))
    _ = (ν / (4 * ((N + 1 : ℕ) : ℝ) * ((N + m + 1 : ℕ) : ℝ))) *
          ∑' j : ℕ, ‖a.coeff j‖ * ν ^ j := tsum_mul_left

/-- Bounded `ℂ`-linear operator `kRadCLM hν m : WeightedL1 ν →L[ℂ] WeightedL1 ν` with operator norm
    `≤ ν / (4 * (m + 1))`. -/
noncomputable def kRadCLM {ν : ℝ} (hν : 0 < ν) (m : ℕ) : WeightedL1 ν →L[ℂ] WeightedL1 ν :=
  LinearMap.mkContinuous
    { toFun := kRadSeq hν m
      map_add' := fun a b => by
        refine WeightedL1.ext_coeff hν fun k => ?_
        cases k with
        | zero => simp
        | succ j =>
          simp only [coeff_kRadSeq_succ, WeightedL1.coeff_add]
          ring
      map_smul' := fun c a => by
        refine WeightedL1.ext_coeff hν fun k => ?_
        cases k with
        | zero => simp
        | succ j =>
          simp only [coeff_kRadSeq_succ, WeightedL1.coeff_smul, RingHom.id_apply]
          ring }
    (ν / (4 * ((m + 1 : ℕ) : ℝ)))
    (fun a => norm_kRadSeq_le hν m a)

theorem opNorm_kRadCLM_le {ν : ℝ} (hν : 0 < ν) (m : ℕ) :
    ‖kRadCLM hν m‖ ≤ ν / (4 * ((m + 1 : ℕ) : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Summability of the harmonic boundary-cancellation series for `K₀` on `WeightedL1 ν` (`1 ≤ ν`). -/
private lemma summable_k0_boundary_norm {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) (a : WeightedL1 ν) :
    Summable (fun j : ℕ =>
      ‖a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)‖) := by
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((WeightedL1.summable_weighted hν_pos a).mul_left (1 / (4 * ((m + 1 : ℕ) : ℝ))))
  have hden_pos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
  have hden_ge : 4 * ((m + 1 : ℕ) : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
    have hjm : ((m + 1 : ℕ) : ℝ) ≤ ((j + m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m + 1 ≤ j + m + 1)
    nlinarith
  have hcast :
      ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) =
        (((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
    push_cast; rfl
  have hnorm_den :
      ‖(((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ =
        4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
  rw [hcast, norm_div, hnorm_den]
  have h1 : 1 ≤ ν ^ j := one_le_pow₀ hν
  have hdiv :
      1 / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) ≤ 1 / (4 * ((m + 1 : ℕ) : ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one hm_pos hden_ge
  calc
    ‖a.coeff j‖ / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))
        = (1 / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * ‖a.coeff j‖ := by ring
    _ ≤ (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a.coeff j‖ :=
        mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
    _ ≤ (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg (a.coeff j))

private noncomputable def k0Coeff {ν : ℝ} (m : ℕ) (a : WeightedL1 ν) : ℕ → ℂ
  | 0 => -(∑' j : ℕ, a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ))
  | j + 1 => a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)

/--
Sequence-space zero-Dirichlet inverse Laplacian `K₀` acting on `WeightedL1 ν` (`1 ≤ ν`):
`(k0Seq hν m a).coeff 0 = -∑' j, a.coeff j / (4 (j + 1) (j + m + 1))`,
`(k0Seq hν m a).coeff (j + 1) = a.coeff j / (4 (j + 1) (j + m + 1))`.
-/
noncomputable def k0Seq {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) (a : WeightedL1 ν) : WeightedL1 ν :=
  WeightedL1.ofCoeff (lt_of_lt_of_le zero_lt_one hν) (k0Coeff m a) <| by
    have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hν_pos.le (j + 1)))
      (fun j => norm_kRadCoeff_succ_le hν_pos m j a.coeff)
      ((WeightedL1.summable_weighted hν_pos a).mul_left (ν / (4 * ((m + 1 : ℕ) : ℝ))))

@[simp]
theorem coeff_k0Seq_zero {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) (a : WeightedL1 ν) :
    (k0Seq hν m a).coeff 0 =
      -(∑' j : ℕ, a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)) := by
  simp [k0Seq, k0Coeff]

@[simp]
theorem coeff_k0Seq_succ {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) (a : WeightedL1 ν) (j : ℕ) :
    (k0Seq hν m a).coeff (j + 1) =
      a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) := by
  simp [k0Seq, k0Coeff]

/--
**Exact Banach-Space Bound for `K₀` (`norm_k0Seq_le`)**:
For `1 ≤ ν`, angular mode `m : ℕ`, and `a : WeightedL1 ν`:
`‖k0Seq hν m a‖ ≤ ((ν + 1) / (4 * (m + 1))) * ‖a‖`.
-/
theorem norm_k0Seq_le {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) (a : WeightedL1 ν) :
    ‖k0Seq hν m a‖ ≤ ((ν + 1) / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ := by
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  rw [WeightedL1.norm_eq_tsum_weighted hν_pos (k0Seq hν m a),
    tsum_eq_zero_add (WeightedL1.summable_weighted hν_pos (k0Seq hν m a))]
  have hzero_bound :
      ‖(k0Seq hν m a).coeff 0‖ * ν ^ 0 ≤ (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ := by
    rw [pow_zero, mul_one, coeff_k0Seq_zero, norm_neg, WeightedL1.norm_eq_tsum_weighted hν_pos a]
    have hsum_bd := summable_k0_boundary_norm hν m a
    calc
      ‖∑' j : ℕ, a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)‖
          ≤ ∑' j : ℕ, ‖a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hsum_bd
      _ ≤ ∑' j : ℕ, (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j) := by
            refine tsum_le_tsum (fun j => ?_) hsum_bd
              ((WeightedL1.summable_weighted hν_pos a).mul_left _)
            have hden_pos : (0 : ℝ) < 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
              positivity
            have hm_pos : (0 : ℝ) < 4 * ((m + 1 : ℕ) : ℝ) := by positivity
            have hden_ge : 4 * ((m + 1 : ℕ) : ℝ) ≤ 4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
              have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
              have hjm : ((m + 1 : ℕ) : ℝ) ≤ ((j + m + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : m + 1 ≤ j + m + 1)
              nlinarith
            have hcast :
                ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) =
                  (((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
              push_cast; rfl
            have hnorm_den :
                ‖(((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ))‖ =
                  4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
            rw [hcast, norm_div, hnorm_den]
            have h1 : 1 ≤ ν ^ j := one_le_pow₀ hν
            have hdiv := div_le_div_of_nonneg_left zero_le_one hm_pos hden_ge
            calc
              ‖a.coeff j‖ / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))
                  = (1 / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) * ‖a.coeff j‖ := by ring
              _ ≤ (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a.coeff j‖ :=
                  mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
              _ ≤ (1 / (4 * ((m + 1 : ℕ) : ℝ))) * (‖a.coeff j‖ * ν ^ j) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg (a.coeff j))
      _ = (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ∑' j : ℕ, ‖a.coeff j‖ * ν ^ j := tsum_mul_left
  have htail_eq :
      (∑' j : ℕ, ‖(k0Seq hν m a).coeff (j + 1)‖ * ν ^ (j + 1)) = ‖kRadSeq hν_pos m a‖ := by
    rw [WeightedL1.norm_eq_tsum_weighted hν_pos (kRadSeq hν_pos m a),
      tsum_eq_zero_add (WeightedL1.summable_weighted hν_pos (kRadSeq hν_pos m a)),
      coeff_kRadSeq_zero, norm_zero, zero_mul, zero_add]
    refine tsum_congr fun j => ?_
    simp
  rw [htail_eq]
  have hrad := norm_kRadSeq_le hν_pos m a
  have hsplit :
      ((ν + 1) / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ =
        (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ + (ν / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ := by ring
  linarith

/-- Bounded `ℂ`-linear operator `k0CLM hν m : WeightedL1 ν →L[ℂ] WeightedL1 ν` with operator norm
    `≤ (ν + 1) / (4 * (m + 1))`. -/
noncomputable def k0CLM {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) : WeightedL1 ν →L[ℂ] WeightedL1 ν :=
  LinearMap.mkContinuous
    { toFun := k0Seq hν m
      map_add' := fun a b => by
        have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
        refine WeightedL1.ext_coeff hν_pos fun k => ?_
        cases k with
        | zero =>
          simp only [coeff_k0Seq_zero, WeightedL1.coeff_add]
          have ha := (summable_k0_boundary_norm hν m a).of_norm
          have hb := (summable_k0_boundary_norm hν m b).of_norm
          have hsum_add :
              (∑' j : ℕ, (a.coeff j + b.coeff j) /
                ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)) =
              (∑' j : ℕ, a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)) +
              (∑' j : ℕ, b.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)) := by
            rw [← tsum_add ha hb]
            refine tsum_congr fun j => by ring
          rw [hsum_add]
          ring
        | succ j =>
          simp only [coeff_k0Seq_succ, WeightedL1.coeff_add]
          ring
      map_smul' := fun c a => by
        have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
        refine WeightedL1.ext_coeff hν_pos fun k => ?_
        cases k with
        | zero =>
          simp only [coeff_k0Seq_zero, WeightedL1.coeff_smul, RingHom.id_apply]
          have hmul :
              (∑' j : ℕ, c * a.coeff j /
                ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ)) =
              c * ∑' j : ℕ, a.coeff j / ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) := by
            rw [← tsum_mul_left]
            refine tsum_congr fun j => by ring
          rw [hmul]
          ring
        | succ j =>
          simp only [coeff_k0Seq_succ, WeightedL1.coeff_smul, RingHom.id_apply]
          ring }
    ((ν + 1) / (4 * ((m + 1 : ℕ) : ℝ)))
    (fun a => norm_k0Seq_le hν m a)

theorem opNorm_k0CLM_le {ν : ℝ} (hν : 1 ≤ ν) (m : ℕ) :
    ‖k0CLM hν m‖ ≤ (ν + 1) / (4 * ((m + 1 : ℕ) : ℝ)) :=
  LinearMap.mkContinuous_norm_le _ (by
    have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
    positivity) _

/-- Embedding of a finite radial real polynomial `∑_{j < N} c_j r^{2j}` into `WeightedL1 ν`. -/
noncomputable def polyToWeightedL1 {ν : ℝ} (hν : 0 < ν) (N : ℕ) (c : ℕ → ℝ) : WeightedL1 ν :=
  WeightedL1.ofCoeff hν (fun j => if j < N then (c j : ℂ) else 0) <| by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj => ?_
    have hge : ¬ j < N := by simpa [Finset.mem_range] using hj
    simp [hge]

@[simp]
theorem coeff_polyToWeightedL1 {ν : ℝ} (hν : 0 < ν) (N : ℕ) (c : ℕ → ℝ) (j : ℕ) :
    (polyToWeightedL1 hν N c).coeff j = if j < N then (c j : ℂ) else 0 := by
  simp [polyToWeightedL1]

/-- Exact `WeightedL1 ν` norm of a finitely supported radial polynomial. -/
theorem norm_polyToWeightedL1 {ν : ℝ} (hν : 0 < ν) (N : ℕ) (c : ℕ → ℝ) :
    ‖polyToWeightedL1 hν N c‖ = ∑ j ∈ Finset.range N, |c j| * ν ^ j := by
  rw [WeightedL1.norm_eq_tsum_weighted hν (polyToWeightedL1 hν N c)]
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N := Finset.mem_range.mp hj
    simp [hjN, Complex.norm_real, Real.norm_eq_abs]
  · intro j hj
    have hge : ¬ j < N := by simpa [Finset.mem_range] using hj
    simp [hge]

/-- Exact evaluation agreement between `WeightedL1.evalSeries (polyToWeightedL1 ...)` and
    `polySourceRe`. -/
theorem evalSeries_polyToWeightedL1_eq_polySourceRe {ν : ℝ} (hν : 0 < ν) (m N : ℕ)
    (c : ℕ → ℝ) (x : Euc 2) :
    (WeightedL1.evalSeries (polyToWeightedL1 hν N c) ((‖x‖ ^ 2 : ℝ) : ℂ)).re *
        diskHarmonicRe m x =
      polySourceRe m N c x := by
  unfold WeightedL1.evalSeries polySourceRe diskModeRe
  rw [tsum_eq_sum (s := Finset.range N)]
  · rw [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N := Finset.mem_range.mp hj
    simp only [coeff_polyToWeightedL1, hjN, ↓reduceIte, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← pow_mul]
    ring
  · intro j hj
    have hge : ¬ j < N := by simpa [Finset.mem_range] using hj
    simp [hge]

/-- Exact evaluation agreement between `WeightedL1.evalSeries (kRadSeq ...)` and `invLapRadRe`. -/
theorem evalSeries_kRadSeq_polyToWeightedL1_eq_invLapRadRe {ν : ℝ} (hν : 0 < ν) (m N : ℕ)
    (c : ℕ → ℝ) (x : Euc 2) :
    (WeightedL1.evalSeries (kRadSeq hν m (polyToWeightedL1 hν N c)) ((‖x‖ ^ 2 : ℝ) : ℂ)).re *
        diskHarmonicRe m x =
      invLapRadRe m N c x := by
  unfold WeightedL1.evalSeries invLapRadRe diskModeRe
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · rw [Finset.sum_range_succ', coeff_kRadSeq_zero, zero_mul, add_zero,
      Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N := Finset.mem_range.mp hj
    have hcast :
        ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) =
          (((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
      push_cast; rfl
    simp only [coeff_kRadSeq_succ, coeff_polyToWeightedL1, hjN, ↓reduceIte, hcast,
      ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      ← pow_mul]
    ring
  · intro k hk
    cases k with
    | zero => simp
    | succ j =>
      have hge : ¬ j < N := by
        have hk' : N + 1 ≤ j + 1 := by simpa [Finset.mem_range] using hk
        omega
      simp [hge]

/-- Exact evaluation agreement between `WeightedL1.evalSeries (k0Seq ...)` and `invLapK0Re`. -/
theorem evalSeries_k0Seq_polyToWeightedL1_eq_invLapK0Re {ν : ℝ} (hν : 1 ≤ ν) (m N : ℕ)
    (c : ℕ → ℝ) (x : Euc 2) :
    let hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
    (WeightedL1.evalSeries (k0Seq hν m (polyToWeightedL1 hν_pos N c)) ((‖x‖ ^ 2 : ℝ) : ℂ)).re *
        diskHarmonicRe m x =
      invLapK0Re m N c x := by
  dsimp only
  set hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  unfold WeightedL1.evalSeries invLapK0Re invLapRadRe diskModeRe
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · rw [Finset.sum_range_succ', pow_zero, mul_one, Complex.add_re, Complex.re_sum,
      add_mul, Finset.sum_mul]
    have hcoeff0 :
        ((k0Seq hν m (polyToWeightedL1 hν_pos N c)).coeff 0).re =
          -(∑ j ∈ Finset.range N, c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ))) := by
      rw [coeff_k0Seq_zero, Complex.neg_re]
      congr 1
      rw [tsum_eq_sum (s := Finset.range N)]
      · rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN : j < N := Finset.mem_range.mp hj
        have hcast :
            ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) =
              (((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
          push_cast; rfl
        simp only [coeff_polyToWeightedL1, hjN, ↓reduceIte, hcast,
          ← Complex.ofReal_div, Complex.ofReal_re]
      · intro j hj
        have hge : ¬ j < N := by simpa [Finset.mem_range] using hj
        simp [hge]
    rw [hcoeff0]
    have hsum_eq :
        (∑ j ∈ Finset.range N,
          (((k0Seq hν m (polyToWeightedL1 hν_pos N c)).coeff (j + 1) *
              ((‖x‖ ^ 2 : ℝ) : ℂ) ^ (j + 1)).re * diskHarmonicRe m x)) =
        ∑ j ∈ Finset.range N,
          c j / (4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) *
            (‖x‖ ^ (2 * (j + 1)) * diskHarmonicRe m x) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have hcast :
          ((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ)) : ℂ) =
            (((4 * ((j + 1 : ℕ) : ℝ) * ((j + m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) := by
        push_cast; rfl
      simp only [coeff_k0Seq_succ, coeff_polyToWeightedL1, hjN, ↓reduceIte, hcast,
        ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
        ← pow_mul]
      ring
    rw [hsum_eq]
    ring
  · intro k hk
    cases k with
    | zero =>
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) hk
    | succ j =>
      have hge : ¬ j < N := by
        have hk' : N + 1 ≤ j + 1 := by simpa [Finset.mem_range] using hk
        omega
      simp [hge]

/--
**Bundled Finite-Truncation `WeightedL1 ν` Embedding & Operator Contraction Theorem
(`disk_poly_to_weightedL1_and_operator_bound`)**:
For any weight `1 ≤ ν`, angular mode `m : ℕ`, truncation degree `N : ℕ`, and radial polynomial
coefficients `c : ℕ → ℝ`, let `a := polyToWeightedL1 (lt_of_lt_of_le zero_lt_one hν) N c`:
1. `‖a‖ = ∑ j ∈ Finset.range N, |c j| * ν ^ j`,
2. `∀ x : Euc 2, (evalSeries a (‖x‖²)).re * diskHarmonicRe m x = polySourceRe m N c x`,
3. `∀ x : Euc 2, (evalSeries (kRadSeq _ m a) (‖x‖²)).re * diskHarmonicRe m x = invLapRadRe m N c x`,
4. `∀ x : Euc 2, (evalSeries (k0Seq hν m a) (‖x‖²)).re * diskHarmonicRe m x = invLapK0Re m N c x`,
5. `‖kRadSeq _ m a‖ ≤ (ν / (4 * (m + 1))) * ‖a‖`,
6. `‖k0Seq hν m a‖ ≤ ((ν + 1) / (4 * (m + 1))) * ‖a‖`,
7. `∀ b : WeightedL1 ν, ‖kRadSeq _ m b‖ ≤ (ν / (4 * (m + 1))) * ‖b‖`.
-/
theorem disk_poly_to_weightedL1_and_operator_bound {ν : ℝ} (hν : 1 ≤ ν) (m N : ℕ) (c : ℕ → ℝ) :
    let hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
    let a : WeightedL1 ν := polyToWeightedL1 hν_pos N c
    ‖a‖ = (∑ j ∈ Finset.range N, |c j| * ν ^ j) ∧
    (∀ x : Euc 2,
      (WeightedL1.evalSeries a ((‖x‖ ^ 2 : ℝ) : ℂ)).re * diskHarmonicRe m x =
        polySourceRe m N c x) ∧
    (∀ x : Euc 2,
      (WeightedL1.evalSeries (kRadSeq hν_pos m a) ((‖x‖ ^ 2 : ℝ) : ℂ)).re *
          diskHarmonicRe m x =
        invLapRadRe m N c x) ∧
    (∀ x : Euc 2,
      (WeightedL1.evalSeries (k0Seq hν m a) ((‖x‖ ^ 2 : ℝ) : ℂ)).re *
          diskHarmonicRe m x =
        invLapK0Re m N c x) ∧
    ‖kRadSeq hν_pos m a‖ ≤ (ν / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ ∧
    ‖k0Seq hν m a‖ ≤ ((ν + 1) / (4 * ((m + 1 : ℕ) : ℝ))) * ‖a‖ ∧
    (∀ b : WeightedL1 ν, ‖kRadSeq hν_pos m b‖ ≤ (ν / (4 * ((m + 1 : ℕ) : ℝ))) * ‖b‖) :=
  ⟨norm_polyToWeightedL1 (lt_of_lt_of_le zero_lt_one hν) N c,
   fun x => evalSeries_polyToWeightedL1_eq_polySourceRe (lt_of_lt_of_le zero_lt_one hν) m N c x,
   fun x => evalSeries_kRadSeq_polyToWeightedL1_eq_invLapRadRe
     (lt_of_lt_of_le zero_lt_one hν) m N c x,
   fun x => evalSeries_k0Seq_polyToWeightedL1_eq_invLapK0Re hν m N c x,
   norm_kRadSeq_le (lt_of_lt_of_le zero_lt_one hν) m _,
   norm_k0Seq_le hν m _,
   fun b => norm_kRadSeq_le (lt_of_lt_of_le zero_lt_one hν) m b⟩

end WeightedL1InverseLaplacian

end PompeiuMathlib
