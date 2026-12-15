import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S4Target6MeasurePompeiu
import PompeiuMathlib.S4ConvexGreenAndHighDimWitness
import PompeiuMathlib.S4Target5FourierAndSmoothEquiv
import PompeiuMathlib.S4GeneralGreenAndTarget2To1
import PompeiuMathlib.S4HighDimSpectralAndPohozaev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# S4 Module (Wave 8A): Complexified Fourier–Laplace Transform, Williams (1976) Complex
# Eigenvalue Reality & Strict Positivity, Complex Sphere Vanishing, and 1-Hypothesis Target 5 Closure

This module deepens Part I **Target 5** (`ChallengeSpecs.Target_SchifferPompeiuEquivalence`)
over Mathlib 4's genuine `Euc d = EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume`, Bochner
integrals `∫`, and Fréchet derivatives `fderiv` across four unconditional analytic pillars
(all proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`s, and
ZERO compiler warnings):

## 1. Complexified Fourier–Laplace Transform & Paley–Wiener Exponential-Type Bound
- **`fourierLaplaceChar`**: `ζ ↦ ∫ x in Ω, exp (-i ∑ j, ζ j * x j)` on `Fin d → ℂ`.
- **`fourierLaplaceChar_ofReal`**: restricts on real frequencies `ξ : Euc d` to `fourierChar Ω ξ`.
- **`fourierLaplaceChar_zero`**: evaluates at `0` to `((volume Ω).toReal : ℂ)`.
- **`norm_fourierLaplaceChar_le_paleyWiener`**: if `Ω ⊆ Metric.closedBall (0 : Euc d) R`, then
  `‖fourierLaplaceChar Ω ζ‖ ≤ (volume Ω).toReal * Real.exp (R * Real.sqrt (∑ j, (ζ j).im ^ 2))`
  (proved unconditionally via Cauchy–Schwarz).
- **`differentiable_fourierLaplaceChar_ray`** & **`isEntireComplex_fourierLaplaceChar_ray`**:
  for every bounded `Ω` and every `ζ₀, ζ₁ : Fin d → ℂ`, the complex affine slice
  `z ↦ fourierLaplaceChar Ω (fun j => ζ₀ j + z * ζ₁ j)` is entire (`Differentiable ℂ`) via
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.

## 2. Complex-Valued Inhomogeneous Helmholtz Problem & Williams (1976) Complex Eigenvalue Theorem
- **`IsComplexInhomogeneousHelmholtz`**: complex-valued zero-trace inhomogeneous Helmholtz
  problem `Δ v_re + i Δ v_im + μ v = -1` in `Ω`, `v = 0` and vanishing closure Fréchet gradients
  of `v_re`, `v_im` on `frontier Ω`, for an arbitrary complex parameter `μ : ℂ`.
- **Unconditionally for every `d ≥ 1` and every bounded open nonempty `Ω : Set (Euc d)`**
  (with NO convexity, finite-slice, connectedness, or boundary-regularity hypothesis):
  - **`complex_helmholtz_integral_eq`** & **`complex_helmholtz_eigenvalue_ne_zero`**:
    `μ * ∫ x in Ω, v x = -((volume Ω).toReal : ℂ)` and `μ ≠ 0`.
  - **`complex_helmholtz_green_energy_identity`**:
    `μ * (∫ x in Ω, ‖v x‖ ^ 2) - (∫ x in Ω, (‖∇v_re‖ ^ 2 + ‖∇v_im‖ ^ 2)) = Vol(Ω) / star μ`.
  - **`complex_helmholtz_grad_energy_pos`**:
    `0 < ∫ x in Ω, (‖fderiv ℝ v_re x‖ ^ 2 + ‖fderiv ℝ v_im x‖ ^ 2)` (proved via 1D coordinate
    slicing into connected-component open intervals `(a, b)` with boundary endpoints).
  - **`complex_helmholtz_eigenvalue_im_eq_zero`**: multiplying the energy identity by `star μ`
    and taking imaginary parts yields `μ.im = 0`.
  - **`complex_helmholtz_eigenvalue_re_pos`** & **`complex_helmholtz_eigenvalue_real_and_pos`**:
    shifting to the real Schiffer eigenfunction `u = 1 + μ.re * v_re` yields
    `μ.re * ∫_Ω u² = μ.re² * ∫_Ω ‖∇v_re‖² > 0`, forcing `0 < μ.re`.
  - **`williams_complex_helmholtz_gives_real_schiffer`**:
    `IsComplexInhomogeneousHelmholtz Ω v μ → μ.im = 0 ∧ 0 < μ.re ∧ IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re`.
  - **`complex_helmholtz_pohozaev_grad_energy`**:
    exact Pohozaev gradient energy identity
    `∫ x in Ω, ‖fderiv ℝ v_re x‖ ^ 2 = ((d : ℝ) / 2) * (volume Ω).toReal / μ.re`.

## 3. Unconditional Complexified Fourier–Laplace Sphere Vanishing
- **`open_bounded_schiffer_integral_helmholtz_eq_zero`**: any globally `C²` real solution of
  `Δw + μw = 0` on an open bounded Schiffer domain integrates to `0` over `Ω`.
- **`open_bounded_schiffer_implies_fourierLaplace_zero`**: for every open bounded `Ω ⊆ Euc d`
  admitting `IsSchifferOverdetermined Ω u μ`, `fourierLaplaceChar Ω ζ = 0` on the entire complex
  quadric `{ζ : Fin d → ℂ | ∑ j, (ζ j) ^ 2 = (μ : ℂ)}`.

## 4. Complex Fourier-Division Bridge & Sharp 1-Hypothesis Closure of Part I Target 5
- **`complex_fourier_division_gives_schiffer_of_c2Domain`**: upgrades any compactly supported
  `C²` complex-valued solution `v` of `(μ - ‖ξ‖²) * eucFourier v ξ = -fourierChar Ω ξ` (for
  arbitrary `μ : ℂ`, with NO reality or positivity assumed) directly to
  `IsComplexInhomogeneousHelmholtz Ω v μ`, `μ.im = 0`, `0 < μ.re`, and
  `IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re`.
- **`target5_full_equivalence_of_bst_williams_reverse`** &
  **`target5_full_equivalence_of_complex_fourier_division`**: combine Wave 7A's unconditional
  `target5_forward_isC2Domain` with the single remaining reverse BST–Williams–Schauder analytic
  hypothesis to discharge the complete `ChallengeSpecs.Target_SchifferPompeiuEquivalence d hd`.

## References
- L. Brown, B. M. Schreiber, B. A. Taylor (1973), *Spectral synthesis and the Pompeiu problem*,
  *Ann. Inst. Fourier* 23(3), 125–154.
- S. A. Williams (1976), *A partial solution of the Pompeiu problem*,
  *Indiana Univ. Math. J.* 25(2), 183–190.
- L. Hörmander (1990), *The Analysis of Linear Partial Differential Operators I* (2nd ed.,
  Springer), Ch. VII (Paley–Wiener–Schwartz theorem & `L²` `∂̄` division).
- S. I. Pohozaev (1965), *On the eigenfunctions of the equation `Δu + λf(u) = 0`*,
  *Dokl. Akad. Nauk SSSR* 165, 36–39 (*Soviet Math. Dokl.* 6, 1408–1411).

## Honest Scope Note (What Remains Open for Unconditional Reverse Target 5)
The forward direction of Part I Target 5 (`target5_forward_isC2Domain`), complexified
Fourier–Laplace vanishing on `{∑ ζ_j² = μ}`, and the Williams (1976) spectral reality/positivity
reduction (`williams_complex_helmholtz_gives_real_schiffer`,
`complex_fourier_division_gives_schiffer_of_c2Domain`) are all proved unconditionally here.
Proving the reverse implication of `ChallengeSpecs.Target_SchifferPompeiuEquivalence`
unconditionally (discharging `hrev` / `hdiv`) still requires formalizing in Mathlib 4:
1. the topological vector space of compactly supported distributions `ℰ'(ℝ^d)` and the
   Brown–Schreiber–Taylor spectral-synthesis theorem extracting a complex quadric
   `{ζ ∈ ℂ^d | ∑ ζ_j² = μ}` on which `fourierLaplaceChar Ω` vanishes from `¬ HasPompeiuProperty Ω`,
2. the Paley–Wiener–Schwartz characterization and Hörmander `L²` `∂̄` / Malgrange–Ehrenpreis
   entire-function division theorem producing a compactly supported distribution `v ∈ ℰ'(ℝ^d)`
   solving `(μ - ‖ξ‖²) v̂(ξ) = -χ̂_Ω(ξ)` (equivalently `Δv + μv = -χ_Ω`), and
3. Calderón–Zygmund `W^{2,p}` and Schauder boundary elliptic regularity on `IsC2Domain Ω`
   upgrading that distributional solution to `C²(closure Ω)` regularity up to `frontier Ω`.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: Complexified Fourier–Laplace Transform & Paley–Wiener Bound -/

section ComplexFourierLaplace

/--
Complexified Fourier–Laplace transform of the indicator function `χ_Ω`:
`ζ ↦ ∫ x in Ω, exp (-i ∑ j, ζ j * x j)` for `ζ : Fin d → ℂ`.
-/
noncomputable def fourierLaplaceChar {d : ℕ} (Ω : Set (Euc d)) (ζ : Fin d → ℂ) : ℂ :=
  ∫ x in Ω, Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))

/--
Restriction to real frequencies: for every `ξ : Euc d`,
`fourierLaplaceChar Ω (fun j => (ξ j : ℂ)) = fourierChar Ω ξ`.
-/
theorem fourierLaplaceChar_ofReal {d : ℕ} (Ω : Set (Euc d)) (ξ : Euc d) :
    fourierLaplaceChar Ω (fun j => (ξ j : ℂ)) = fourierChar Ω ξ := by
  unfold fourierLaplaceChar fourierChar
  congr 1
  ext x
  congr 2
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [RCLike.inner_apply, Complex.ofReal_mul, mul_comm]

/--
Zero-frequency evaluation: `fourierLaplaceChar Ω 0 = ((volume Ω).toReal : ℂ)`.
-/
theorem fourierLaplaceChar_zero {d : ℕ} (Ω : Set (Euc d)) :
    fourierLaplaceChar Ω 0 = ((volume Ω).toReal : ℂ) := by
  have h := fourierLaplaceChar_ofReal Ω (0 : Euc d)
  have h0 : (fun j : Fin d => (((0 : Euc d) j : ℝ) : ℂ)) = (0 : Fin d → ℂ) := by
    ext j
    simp
  rw [h0] at h
  rw [h, fourierChar_zero_eq_volume]

private lemma re_neg_I_mul_sum_complex {d : ℕ} (ζ : Fin d → ℂ) (x : Euc d) :
    (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ)).re = ∑ j : Fin d, (ζ j).im * x j := by
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

private lemma norm_cexp_fourierLaplace_le {d : ℕ} {R : ℝ} (ζ : Fin d → ℂ)
    {x : Euc d} (hx : ‖x‖ ≤ R) :
    ‖Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))‖ ≤
      Real.exp (R * Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2)) := by
  rw [Complex.norm_eq_abs, Complex.abs_exp, re_neg_I_mul_sum_complex]
  apply Real.exp_le_exp.mpr
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin d => (ζ j).im) (fun j : Fin d => x j)
  have hx_sq : ∑ j : Fin d, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  rw [hx_sq] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg x)] at hsqrt
  calc
    ∑ j : Fin d, (ζ j).im * x j
        ≤ |∑ j : Fin d, (ζ j).im * x j| := le_abs_self _
    _ ≤ Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2) * ‖x‖ := hsqrt
    _ ≤ Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2) * R :=
          mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
    _ = R * Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2) := mul_comm _ _

private lemma ae_norm_le_of_subset_closedBall {d : ℕ} {Ω : Set (Euc d)} {R : ℝ}
    (hΩ : Ω ⊆ Metric.closedBall (0 : Euc d) R) :
    ∀ᵐ x ∂(volume.restrict Ω), ‖x‖ ≤ R := by
  rw [ae_iff]
  have hmeas : MeasurableSet {x : Euc d | ¬ ‖x‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet.compl
  rw [Measure.restrict_apply hmeas]
  have hempty : {x : Euc d | ¬ ‖x‖ ≤ R} ∩ Ω = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hx
    have hmem : x ∈ Metric.closedBall (0 : Euc d) R := hΩ hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hnot hmem
  rw [hempty, measure_empty]

private lemma abs_coord_le_norm_w8a {d : ℕ} (x : Euc d) (j : Fin d) : |x j| ≤ ‖x‖ := by
  have hsq : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    have h1 := Finset.single_le_sum (f := fun k : Fin d => ‖x k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] at hsqrt

/--
**Paley–Wiener Exponential-Type Bound (`norm_fourierLaplaceChar_le_paleyWiener`)**:
For every set `Ω ⊆ Metric.closedBall (0 : Euc d) R` (which is automatically bounded) and every
complex frequency vector `ζ : Fin d → ℂ`:
`‖fourierLaplaceChar Ω ζ‖ ≤ (volume Ω).toReal * Real.exp (R * Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2))`.
-/
theorem norm_fourierLaplaceChar_le_paleyWiener {d : ℕ} {Ω : Set (Euc d)} {R : ℝ}
    (hΩ : Ω ⊆ Metric.closedBall (0 : Euc d) R) (ζ : Fin d → ℂ) :
    ‖fourierLaplaceChar Ω ζ‖ ≤
      (volume Ω).toReal * Real.exp (R * Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2)) := by
  have hbdd : Bornology.IsBounded Ω := Metric.isBounded_closedBall.subset hΩ
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  let C : ℝ := Real.exp (R * Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2))
  have hae : ∀ᵐ x ∂(volume.restrict Ω),
      ‖Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))‖ ≤ C := by
    filter_upwards [ae_norm_le_of_subset_closedBall hΩ] with x hx
    exact norm_cexp_fourierLaplace_le ζ hx
  have hcont : Continuous (fun x : Euc d =>
      Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (continuous_finset_sum Finset.univ fun j _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)))
  have hint_norm : Integrable (fun x : Euc d =>
      ‖Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))‖) (volume.restrict Ω) :=
    ((integrable_const C).mono' hcont.aestronglyMeasurable hae).norm
  calc
    ‖fourierLaplaceChar Ω ζ‖
        ≤ ∫ x in Ω, ‖Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _x in Ω, C := integral_mono_ae hint_norm (integrable_const C) hae
    _ = (volume Ω).toReal * C := by simp [setIntegral_const]

/--
**Entire Analyticity Along Complex Affine Rays (`differentiable_fourierLaplaceChar_ray`)**:
For every bounded set `Ω ⊆ Euc d` and every `ζ₀, ζ₁ : Fin d → ℂ`, the complex slice
`z ↦ fourierLaplaceChar Ω (fun j => ζ₀ j + z * ζ₁ j)` is entire (`Differentiable ℂ`).
-/
theorem differentiable_fourierLaplaceChar_ray {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ζ₀ ζ₁ : Fin d → ℂ) :
    Differentiable ℂ (fun z : ℂ => fourierLaplaceChar Ω (fun j => ζ₀ j + z * ζ₁ j)) := by
  intro z₀
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  rcases hbdd.subset_closedBall (0 : Euc d) with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : Euc d) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hae_norm : ∀ᵐ x ∂(volume.restrict Ω), ‖x‖ ≤ R :=
    ae_norm_le_of_subset_closedBall hΩ_sub
  let a : Euc d → ℂ := fun x => ∑ j : Fin d, ζ₀ j * (x j : ℂ)
  let b : Euc d → ℂ := fun x => ∑ j : Fin d, ζ₁ j * (x j : ℂ)
  let F : ℂ → Euc d → ℂ := fun z x =>
    Complex.exp (-Complex.I * ∑ j : Fin d, (ζ₀ j + z * ζ₁ j) * (x j : ℂ))
  let F' : ℂ → Euc d → ℂ := fun z x => (-Complex.I * b x) * F z x
  set A : ℝ := ∑ j : Fin d, ‖ζ₀ j‖ * R
  set B : ℝ := ∑ j : Fin d, ‖ζ₁ j‖ * R
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) hR_nn
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) hR_nn
  set C : ℝ := B * Real.exp (A + (‖z₀‖ + 1) * B)
  have hlin_sum : ∀ (z : ℂ) (x : Euc d),
      (∑ j : Fin d, (ζ₀ j + z * ζ₁ j) * (x j : ℂ)) = a x + z * b x := by
    intro z x
    dsimp only [a, b]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have ha_cont : Continuous a :=
    continuous_finset_sum Finset.univ fun j _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)
  have hb_cont : Continuous b :=
    continuous_finset_sum Finset.univ fun j _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous)
  have hcontF : ∀ z : ℂ, Continuous (F z) := fun z => by
    have hfun : F z = fun x => Complex.exp (-Complex.I * (a x + z * b x)) := by
      ext x; simp only [F, hlin_sum]
    rw [hfun]
    exact Complex.continuous_exp.comp (continuous_const.mul (ha_cont.add (continuous_const.mul hb_cont)))
  have hcontF' : Continuous (F' z₀) :=
    (continuous_const.mul hb_cont).mul (hcontF z₀)
  have ha_bound : ∀ {x : Euc d}, ‖x‖ ≤ R → ‖a x‖ ≤ A := by
    intro x hx
    calc
      ‖a x‖ ≤ ∑ j : Fin d, ‖ζ₀ j * (x j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖ζ₀ j‖ * R := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((abs_coord_le_norm_w8a x j).trans hx) (norm_nonneg _)
  have hb_bound : ∀ {x : Euc d}, ‖x‖ ≤ R → ‖b x‖ ≤ B := by
    intro x hx
    calc
      ‖b x‖ ≤ ∑ j : Fin d, ‖ζ₁ j * (x j : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖ζ₁ j‖ * R := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((abs_coord_le_norm_w8a x j).trans hx) (norm_nonneg _)
  have hF_norm_le : ∀ {z : ℂ} {x : Euc d}, ‖x‖ ≤ R →
      ‖F z x‖ ≤ Real.exp (A + ‖z‖ * B) := by
    intro z x hx
    simp only [F, hlin_sum, Complex.norm_eq_abs, Complex.abs_exp]
    apply Real.exp_le_exp.mpr
    calc
      (-Complex.I * (a x + z * b x)).re
          ≤ ‖-Complex.I * (a x + z * b x)‖ := by
            rw [Complex.norm_eq_abs]; exact Complex.re_le_abs _
      _ = ‖a x + z * b x‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      _ ≤ ‖a x‖ + ‖z * b x‖ := norm_add_le _ _
      _ = ‖a x‖ + ‖z‖ * ‖b x‖ := by rw [norm_mul]
      _ ≤ A + ‖z‖ * B := add_le_add (ha_bound hx)
            (mul_le_mul_of_nonneg_left (hb_bound hx) (norm_nonneg z))
  have hF_int : Integrable (F z₀) (volume.restrict Ω) := by
    refine (integrable_const (Real.exp (A + ‖z₀‖ * B))).mono'
      (hcontF z₀).aestronglyMeasurable ?_
    filter_upwards [hae_norm] with x hx
    exact hF_norm_le hx
  have h_bound : ∀ᵐ x ∂(volume.restrict Ω), ∀ z ∈ Metric.ball z₀ 1, ‖F' z x‖ ≤ C := by
    filter_upwards [hae_norm] with x hx z hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - z₀) z₀
      linarith
    have hF_le : ‖F z x‖ ≤ Real.exp (A + (‖z₀‖ + 1) * B) :=
      (hF_norm_le hx).trans (Real.exp_le_exp.mpr
        (add_le_add_left (mul_le_mul_of_nonneg_right hz_norm hB_nn) A))
    dsimp only [F', C]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_mul (hb_bound hx) hF_le (norm_nonneg _) hB_nn
  have h_diff : ∀ᵐ x ∂(volume.restrict Ω), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w x) (F' z x) z := by
    refine Eventually.of_forall fun x z _ => ?_
    have hfun : (fun w : ℂ => F w x) = fun w => Complex.exp (-Complex.I * (a x + w * b x)) := by
      ext w; simp only [F, hlin_sum]
    rw [hfun]
    have hlin : HasDerivAt (fun w : ℂ => -Complex.I * (a x + w * b x)) (-Complex.I * b x) z := by
      have h1 := (((hasDerivAt_id z).mul_const (b x)).const_add (a x)).const_mul (-Complex.I)
      simpa using h1
    have hder_eq : F' z x = Complex.exp (-Complex.I * (a x + z * b x)) * (-Complex.I * b x) := by
      dsimp only [F', F]
      rw [hlin_sum]
      ring
    rw [hder_eq]
    exact hlin.cexp
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ε := (1 : ℝ)) zero_lt_one
    (Eventually.of_forall fun z => (hcontF z).aestronglyMeasurable) hF_int
    hcontF'.aestronglyMeasurable h_bound (integrable_const C) h_diff
  exact hres.2.differentiableAt

/-- Every complex affine slice of `fourierLaplaceChar Ω` satisfies `IsEntireComplex`. -/
theorem isEntireComplex_fourierLaplaceChar_ray {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) (ζ₀ ζ₁ : Fin d → ℂ) :
    IsEntireComplex (fun z : ℂ => fourierLaplaceChar Ω (fun j => ζ₀ j + z * ζ₁ j)) :=
  differentiable_fourierLaplaceChar_ray hbdd ζ₀ ζ₁

end ComplexFourierLaplace

/-! ## Section 2: Complex Inhomogeneous Helmholtz Problem & Williams (1976) Eigenvalue Theorem -/

section WilliamsComplexHelmholtz

/--
Complex-valued inhomogeneous Helmholtz zero-trace problem on `Ω ⊆ Euc d` with arbitrary complex
spectral parameter `μ : ℂ`:
- real and imaginary parts `v_re, v_im` belong to `C²(closure Ω)`,
- `Δ v_re + i Δ v_im + μ v = -1` pointwise on `Ω`,
- `v = 0` on `frontier Ω`, and
- both intrinsic closure Fréchet gradients `HasFDerivWithinAt v_re 0 (closure Ω) x` and
  `HasFDerivWithinAt v_im 0 (closure Ω) x` vanish on `frontier Ω`.
-/
def IsComplexInhomogeneousHelmholtz {d : ℕ} (Ω : Set (Euc d)) (v : Euc d → ℂ) (μ : ℂ) : Prop :=
  let v_re : Euc d → ℝ := fun x => (v x).re
  let v_im : Euc d → ℝ := fun x => (v x).im
  ContDiffOn ℝ 2 v_re (closure Ω) ∧
  ContDiffOn ℝ 2 v_im (closure Ω) ∧
  (∀ x ∈ Ω, (laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ) + μ * v x = -1) ∧
  (∀ x ∈ frontier Ω, v x = 0) ∧
  (∀ x ∈ frontier Ω,
    HasFDerivWithinAt v_re (0 : Euc d →L[ℝ] ℝ) (closure Ω) x ∧
    HasFDerivWithinAt v_im (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)

private lemma coordLine_self_w8a {d : ℕ} (i : Fin d) (x : Euc d) :
    coordLine i x (x i) = x := by
  ext j
  change Function.update (x : Fin d → ℝ) i (x i) j = x j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma eucPartial2_eq_snd_fderiv_w8a {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    eucPartial2 i u x =
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] := by
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (eucPartial1 i u)
      ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp x hfd_diff.hasFDerivAt
  rw [eucPartial2, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
  rfl

private lemma abs_eucPartial2_le_iteratedFDeriv_w8a {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    |eucPartial2 i u x| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hei : ‖ei‖ = 1 := by rw [EuclideanSpace.norm_single]; norm_num
  rw [eucPartial2_eq_snd_fderiv_w8a hu i, ← Real.norm_eq_abs]
  have hop := (iteratedFDeriv ℝ 2 u x).le_opNorm ![ei, ei]
  have hprod : (∏ k : Fin 2, ‖(![ei, ei] : Fin 2 → Euc d) k‖) = 1 := by
    simp [Fin.prod_univ_two, hei]
  simpa [hprod] using hop

private lemma continuousOn_eucPartial2_w8a {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) :
    ContinuousOn (eucPartial2 i u) Ω := by
  intro x hx
  have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have h1 : ContDiffAt ℝ 1 (eucPartial1 i u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp x
      (hu_at.fderiv_right (m := 1) (by norm_num))
  have hfd_cont : ContinuousAt (fderiv ℝ (eucPartial1 i u)) x :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt.comp
    hfd_cont).continuousWithinAt

private lemma hasDerivAt_u_coordLine_w8a {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) {x : Euc d} (hx : x ∈ Ω) :
    HasDerivAt (fun t => u (coordLine i x t)) (eucPartial1 i u x) (x i) := by
  have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have hline : coordLine i x (x i) = x := coordLine_self_w8a i x
  have hdiff : HasFDerivAt u (fderiv ℝ u x) (coordLine i x (x i)) := by
    rw [hline]
    exact (hu_at.differentiableAt (by norm_num)).hasFDerivAt
  simpa [eucPartial1] using hdiff.comp_hasDerivAt (x i) (hasDerivAt_coordLine i x (x i))

private lemma hasDerivAt_zeroExtPartial_coordLine_w8a {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) {x : Euc d} (hx : x ∈ Ω) :
    HasDerivAt (fun t => zeroExtPartial Ω i u (coordLine i x t)) (eucPartial2 i u x) (x i) := by
  have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have hp1_at : ContDiffAt ℝ 1 (eucPartial1 i u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp x
      (hu_at.fderiv_right (m := 1) (by norm_num))
  have hline : coordLine i x (x i) = x := coordLine_self_w8a i x
  have hraw : HasDerivAt (fun t => eucPartial1 i u (coordLine i x t)) (eucPartial2 i u x) (x i) := by
    have hdiff : HasFDerivAt (eucPartial1 i u) (fderiv ℝ (eucPartial1 i u) x) (coordLine i x (x i)) := by
      rw [hline]
      exact (hp1_at.differentiableAt (by norm_num)).hasFDerivAt
    simpa [eucPartial2] using hdiff.comp_hasDerivAt (x i) (hasDerivAt_coordLine i x (x i))
  have hev : (fun t => eucPartial1 i u (coordLine i x t)) =ᶠ[𝓝 (x i)]
      fun t => zeroExtPartial Ω i u (coordLine i x t) := by
    have hpre : coordLine i x ⁻¹' Ω ∈ 𝓝 (x i) :=
      (hopen.preimage (continuous_coordLine i x)).mem_nhds (by simpa [hline] using hx)
    filter_upwards [hpre] with t ht
    exact (zeroExtPartial_eq_on_open i u ht).symm
  exact hraw.congr_of_eventuallyEq hev.symm

private lemma bounded_of_continuousOn_closure_w8a {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ} (hf : ContinuousOn f (closure Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |f x| ≤ C := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  rcases (hcomp.image_of_continuousOn hf).isBounded.subset_closedBall (0 : ℝ) with ⟨C₀, hC₀⟩
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx => ?_⟩
  have hm := hC₀ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
  exact le_trans hm (le_max_left _ _)

private lemma integrableOn_of_continuousOn_abs_le_w8a {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ}
    (hcont : ContinuousOn f Ω) {M : ℝ} (hM : ∀ x ∈ Ω, |f x| ≤ M) :
    IntegrableOn f Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  refine (integrable_const M).mono' (hcont.aestronglyMeasurable hopen.measurableSet) ?_
  rw [ae_restrict_iff' hopen.measurableSet]
  exact Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hM x hx

/-- For any `w ∈ C²(closure Ω)` with vanishing closure Fréchet gradient on `frontier Ω`,
    `∫ x in Ω, laplacian w x = 0` on every open bounded `Ω ⊆ Euc d`. -/
private lemma integral_laplacian_eq_zero_of_zero_grad {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {w : Euc d → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hw_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt w (0 : Euc d →L[ℝ] ℝ) (closure Ω) x) :
    ∫ x in Ω, laplacian w x = 0 := by
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hw with ⟨M, _, hM⟩
  have hcoord_zero : ∀ i : Fin d, ∫ x in Ω, eucPartial2 i w x = 0 := by
    intro i
    refine open_bounded_integral_coord_deriv_eq_zero hopen hbdd i
      (P := zeroExtPartial Ω i w) (dP := eucPartial2 i w)
      (continuousOn_zeroExtPartial_closure hopen hbdd hw hw_grad i)
      (fun x hx => zeroExtPartial_eq_zero_on_frontier hopen i w hx)
      (fun x hx => hasDerivAt_zeroExtPartial_coordLine_w8a hopen hw i hx)
      ((continuousOn_eucPartial2_w8a hopen hw i).aestronglyMeasurable hopen.measurableSet)
      ⟨M, fun x hx => ?_⟩
    have hw_at : ContDiffAt ℝ 2 w x := (hw.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    exact le_trans (abs_eucPartial2_le_iteratedFDeriv_w8a hw_at i) (hM x hx)
  have hcoord_int : ∀ i : Fin d, IntegrableOn (eucPartial2 i w) Ω volume := by
    intro i
    refine integrableOn_of_continuousOn_abs_le_w8a hopen hbdd (continuousOn_eucPartial2_w8a hopen hw i)
      (M := M) fun x hx => ?_
    have hw_at : ContDiffAt ℝ 2 w x := (hw.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    exact le_trans (abs_eucPartial2_le_iteratedFDeriv_w8a hw_at i) (hM x hx)
  have hlap_eq : (fun x => laplacian w x) = fun x => ∑ i : Fin d, eucPartial2 i w x := by
    ext x; rfl
  rw [hlap_eq, integral_finset_sum Finset.univ fun i _ => hcoord_int i]
  exact Finset.sum_eq_zero fun i _ => hcoord_zero i

/-- Bilinear Green's first identity on any open bounded `Ω ⊆ Euc d` for `f, g ∈ C²(closure Ω)`
    with vanishing boundary values and vanishing closure Fréchet gradients on `frontier Ω`. -/
private lemma integral_mul_laplacian_eq_neg_grad_dot {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {f g : Euc d → ℝ}
    (hf : ContDiffOn ℝ 2 f (closure Ω))
    (hf_val : ∀ x ∈ frontier Ω, f x = 0)
    (hf_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt f (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (hg : ContDiffOn ℝ 2 g (closure Ω))
    (hg_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt g (0 : Euc d →L[ℝ] ℝ) (closure Ω) x) :
    ∫ x in Ω, f x * laplacian g x =
      -(∫ x in Ω, ∑ i : Fin d, eucPartial1 i f x * eucPartial1 i g x) := by
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hg with ⟨M2, _, hM2⟩
  rcases bounded_of_continuousOn_closure_w8a hbdd hf.continuousOn with ⟨Mf, hMf_nn, hMf⟩
  have hzf_cont : ∀ i : Fin d, ContinuousOn (zeroExtPartial Ω i f) (closure Ω) :=
    continuousOn_zeroExtPartial_closure hopen hbdd hf hf_grad
  have hzg_cont : ∀ i : Fin d, ContinuousOn (zeroExtPartial Ω i g) (closure Ω) :=
    continuousOn_zeroExtPartial_closure hopen hbdd hg hg_grad
  have hzf_bdd : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |zeroExtPartial Ω i f x| ≤ C :=
    fun i => bounded_of_continuousOn_closure_w8a hbdd (hzf_cont i)
  have hzg_bdd : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |zeroExtPartial Ω i g x| ≤ C :=
    fun i => bounded_of_continuousOn_closure_w8a hbdd (hzg_cont i)
  choose Mdf hMdf_nn hMdf using hzf_bdd
  choose Mdg hMdg_nn hMdg using hzg_bdd
  have hp1f_cont : ∀ i : Fin d, ContinuousOn (eucPartial1 i f) Ω := fun i =>
    ((hzf_cont i).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open i f hx).symm
  have hp1g_cont : ∀ i : Fin d, ContinuousOn (eucPartial1 i g) Ω := fun i =>
    ((hzg_cont i).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open i g hx).symm
  have hcoord_zero : ∀ i : Fin d,
      ∫ x in Ω, (eucPartial1 i f x * eucPartial1 i g x + f x * eucPartial2 i g x) = 0 := by
    intro i
    let P : Euc d → ℝ := fun x => f x * zeroExtPartial Ω i g x
    let dP : Euc d → ℝ := fun x => eucPartial1 i f x * eucPartial1 i g x + f x * eucPartial2 i g x
    have hP_cont : ContinuousOn P (closure Ω) := hf.continuousOn.mul (hzg_cont i)
    have hP_zero : ∀ x ∈ frontier Ω, P x = 0 := fun x hx => by simp [P, hf_val x hx]
    have hdP_deriv : ∀ x ∈ Ω, HasDerivAt (fun t => P (coordLine i x t)) (dP x) (x i) := by
      intro x hx
      have h1 := hasDerivAt_u_coordLine_w8a hopen hf i hx
      have h2 := hasDerivAt_zeroExtPartial_coordLine_w8a hopen hg i hx
      have hmul := h1.mul h2
      have hline : coordLine i x (x i) = x := coordLine_self_w8a i x
      rw [hline, zeroExtPartial_eq_on_open i g hx] at hmul
      convert hmul using 1
    have hdP_cont : ContinuousOn dP Ω :=
      ((hp1f_cont i).mul (hp1g_cont i)).add
        ((hf.continuousOn.mono subset_closure).mul (continuousOn_eucPartial2_w8a hopen hg i))
    refine open_bounded_integral_coord_deriv_eq_zero hopen hbdd i hP_cont hP_zero hdP_deriv
      (hdP_cont.aestronglyMeasurable hopen.measurableSet)
      ⟨Mdf i * Mdg i + Mf * M2, fun x hx => ?_⟩
    have hg_at : ContDiffAt ℝ 2 g x := (hg.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have h1 : |eucPartial1 i f x| ≤ Mdf i := by
      rw [← zeroExtPartial_eq_on_open i f hx]; exact hMdf i x (subset_closure hx)
    have h2 : |eucPartial1 i g x| ≤ Mdg i := by
      rw [← zeroExtPartial_eq_on_open i g hx]; exact hMdg i x (subset_closure hx)
    have h3 : |f x| ≤ Mf := hMf x (subset_closure hx)
    have h4 : |eucPartial2 i g x| ≤ M2 :=
      le_trans (abs_eucPartial2_le_iteratedFDeriv_w8a hg_at i) (hM2 x hx)
    calc
      |eucPartial1 i f x * eucPartial1 i g x + f x * eucPartial2 i g x|
          ≤ |eucPartial1 i f x * eucPartial1 i g x| + |f x * eucPartial2 i g x| := abs_add_le _ _
      _ = |eucPartial1 i f x| * |eucPartial1 i g x| + |f x| * |eucPartial2 i g x| := by
            rw [abs_mul, abs_mul]
      _ ≤ Mdf i * Mdg i + Mf * M2 :=
            add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (hMdf_nn i))
              (mul_le_mul h3 h4 (abs_nonneg _) hMf_nn)
  have hprod_int : ∀ i : Fin d,
      IntegrableOn (fun x => eucPartial1 i f x * eucPartial1 i g x) Ω volume := by
    intro i
    refine integrableOn_of_continuousOn_abs_le_w8a hopen hbdd ((hp1f_cont i).mul (hp1g_cont i))
      (M := Mdf i * Mdg i) fun x hx => ?_
    have h1 : |eucPartial1 i f x| ≤ Mdf i := by
      rw [← zeroExtPartial_eq_on_open i f hx]; exact hMdf i x (subset_closure hx)
    have h2 : |eucPartial1 i g x| ≤ Mdg i := by
      rw [← zeroExtPartial_eq_on_open i g hx]; exact hMdg i x (subset_closure hx)
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (hMdf_nn i)
  have hlap_term_int : ∀ i : Fin d,
      IntegrableOn (fun x => f x * eucPartial2 i g x) Ω volume := by
    intro i
    refine integrableOn_of_continuousOn_abs_le_w8a hopen hbdd
      ((hf.continuousOn.mono subset_closure).mul (continuousOn_eucPartial2_w8a hopen hg i))
      (M := Mf * M2) fun x hx => ?_
    have hg_at : ContDiffAt ℝ 2 g x := (hg.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    rw [abs_mul]
    exact mul_le_mul (hMf x (subset_closure hx))
      (le_trans (abs_eucPartial2_le_iteratedFDeriv_w8a hg_at i) (hM2 x hx))
      (abs_nonneg _) hMf_nn
  have hterm_int : ∀ i : Fin d,
      IntegrableOn (fun x => eucPartial1 i f x * eucPartial1 i g x + f x * eucPartial2 i g x)
        Ω volume := fun i => (hprod_int i).add (hlap_term_int i)
  have hsum_zero :
      ∫ x in Ω, (∑ i : Fin d, (eucPartial1 i f x * eucPartial1 i g x + f x * eucPartial2 i g x)) = 0 := by
    rw [integral_finset_sum Finset.univ fun i _ => hterm_int i]
    exact Finset.sum_eq_zero fun i _ => hcoord_zero i
  have hrew :
      (fun x => ∑ i : Fin d, (eucPartial1 i f x * eucPartial1 i g x + f x * eucPartial2 i g x)) =
      fun x => (∑ i : Fin d, eucPartial1 i f x * eucPartial1 i g x) + f x * laplacian g x := by
    ext x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hrew] at hsum_zero
  have hint_dot : IntegrableOn (fun x => ∑ i : Fin d, eucPartial1 i f x * eucPartial1 i g x) Ω volume :=
    integrable_finset_sum Finset.univ fun i _ => hprod_int i
  have hint_flap : IntegrableOn (fun x => f x * laplacian g x) Ω volume := by
    have hfun : (fun x => f x * laplacian g x) = fun x => ∑ i : Fin d, f x * eucPartial2 i g x := by
      ext x
      rw [← Finset.mul_sum]
      rfl
    rw [hfun]
    exact integrable_finset_sum Finset.univ fun i _ => hlap_term_int i
  rw [integral_add hint_dot hint_flap] at hsum_zero
  linarith

/--
If `d ≥ 1`, `Ω ⊆ Euc d` is open and bounded, and `w : Euc d → ℝ` is continuous on `closure Ω`,
vanishes on `frontier Ω`, and has zero Fréchet derivative throughout `Ω`, then `w = 0` on `Ω`.
Proved unconditionally via 1D coordinate-slice connected-component intervals and the Mean Value
Theorem (without requiring `Ω` to be connected).
-/
private lemma eq_zero_on_open_of_fderiv_zero_and_frontier_zero {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {w : Euc d → ℝ}
    (hw_cont : ContinuousOn w (closure Ω))
    (hw_diff : ∀ x ∈ Ω, DifferentiableAt ℝ w x)
    (hw_fderiv : ∀ x ∈ Ω, fderiv ℝ w x = 0)
    (hw_fr : ∀ x ∈ frontier Ω, w x = 0) :
    ∀ x ∈ Ω, w x = 0 := by
  intro x hx
  let i0 : Fin d := ⟨0, hd⟩
  set U : Set ℝ := sliceSet Ω i0 x
  have hU_open : IsOpen U := sliceSet_isOpen hopen i0 x
  have hU_bdd : Bornology.IsBounded U := sliceSet_isBounded hbdd i0 x
  have ht0_U : x i0 ∈ U := by
    change coordLine i0 x (x i0) ∈ Ω
    rwa [coordLine_self_w8a]
  rcases connectedComponentIn_open_bounded_real_eq_Ioo hU_open hU_bdd ht0_U with
    ⟨_, hC_eq, ha_frU, _, hIcc_clU⟩
  set a : ℝ := sInf (connectedComponentIn U (x i0))
  set b : ℝ := sSup (connectedComponentIn U (x i0))
  have ht0_Ioo : x i0 ∈ Set.Ioo a b := hC_eq ▸ mem_connectedComponentIn ht0_U
  have ha_lt_t0 : a < x i0 := ht0_Ioo.1
  have ht0_lt_b : x i0 < b := ht0_Ioo.2
  let φ : ℝ → ℝ := fun t => w (coordLine i0 x t)
  have hmaps_cl : Set.MapsTo (coordLine i0 x) (Set.Icc a (x i0)) (closure Ω) := fun t ht =>
    coordLine_mem_closure_of_mem_closure_sliceSet i0 x
      (hIcc_clU ⟨ht.1, le_trans ht.2 ht0_lt_b.le⟩)
  have hφ_cont : ContinuousOn φ (Set.Icc a (x i0)) :=
    hw_cont.comp (continuous_coordLine i0 x).continuousOn hmaps_cl
  have hφ_deriv : ∀ t ∈ Set.Ioo a (x i0), HasDerivAt φ 0 t := by
    intro t ht
    have ht_C : t ∈ connectedComponentIn U (x i0) :=
      hC_eq.symm ▸ ⟨ht.1, lt_trans ht.2 ht0_lt_b⟩
    have ht_Ω : coordLine i0 x t ∈ Ω := connectedComponentIn_subset U (x i0) ht_C
    have hcomp := (hw_diff _ ht_Ω).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_coordLine i0 x t)
    rw [hw_fderiv _ ht_Ω] at hcomp
    simpa [φ] using hcomp
  rcases exists_hasDerivAt_eq_slope φ (fun _ => (0 : ℝ)) ha_lt_t0 hφ_cont hφ_deriv with
    ⟨_, _, hslope⟩
  have hdiff_zero : φ (x i0) - φ a = 0 := by
    have hne : x i0 - a ≠ 0 := sub_ne_zero.mpr ha_lt_t0.ne'
    have h1 := (div_eq_iff hne).mp hslope.symm
    simpa using h1
  have hφ_a : φ a = 0 :=
    hw_fr _ (coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i0 x ha_frU)
  have hφ_t0 : φ (x i0) = w x := by
    dsimp only [φ]
    rw [coordLine_self_w8a]
  linarith

private lemma integrableOn_grad_norm_sq_of_contDiffOn {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {w : Euc d → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hw_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt w (0 : Euc d →L[ℝ] ℝ) (closure Ω) x) :
    ContinuousOn (fun x => ‖fderiv ℝ w x‖ ^ 2) Ω ∧
    IntegrableOn (fun x => ‖fderiv ℝ w x‖ ^ 2) Ω volume := by
  have hz_cont : ∀ i : Fin d, ContinuousOn (zeroExtPartial Ω i w) (closure Ω) :=
    continuousOn_zeroExtPartial_closure hopen hbdd hw hw_grad
  have hz_bdd : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |zeroExtPartial Ω i w x| ≤ C :=
    fun i => bounded_of_continuousOn_closure_w8a hbdd (hz_cont i)
  choose M hM_nn hM using hz_bdd
  have hrew : (fun x : Euc d => ‖fderiv ℝ w x‖ ^ 2) =
      fun x : Euc d => ∑ i : Fin d, (eucPartial1 i w x) ^ 2 := by
    ext x
    exact norm_sq_clm_eq_sum_single (fderiv ℝ w x)
  have hcont : ContinuousOn (fun x : Euc d => ‖fderiv ℝ w x‖ ^ 2) Ω := by
    rw [hrew]
    exact continuousOn_finset_sum Finset.univ fun i _ =>
      (((hz_cont i).mono subset_closure).congr fun x hx =>
        (zeroExtPartial_eq_on_open i w hx).symm).pow 2
  refine ⟨hcont, integrableOn_of_continuousOn_abs_le_w8a hopen hbdd hcont
    (M := ∑ i : Fin d, (M i) ^ 2) fun x hx => ?_⟩
  rw [norm_sq_clm_eq_sum_single (fderiv ℝ w x), abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : |eucPartial1 i w x| ≤ M i := by
    rw [← zeroExtPartial_eq_on_open i w hx]
    exact hM i x (subset_closure hx)
  simpa [eucPartial1, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2

private lemma continuousOn_of_re_im {d : ℕ} {S : Set (Euc d)} {v : Euc d → ℂ}
    (hre : ContinuousOn (fun x => (v x).re) S) (him : ContinuousOn (fun x => (v x).im) S) :
    ContinuousOn v S := by
  have hfun : v = fun x => ((v x).re : ℂ) + ((v x).im : ℂ) * Complex.I := by
    ext x
    exact (Complex.re_add_im (v x)).symm
  rw [hfun]
  exact (Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)

private lemma integral_complex_split {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {v : Euc d → ℂ}
    (hre : ContinuousOn (fun x => (v x).re) (closure Ω))
    (him : ContinuousOn (fun x => (v x).im) (closure Ω)) :
    ∫ x in Ω, v x =
      ((∫ x in Ω, (v x).re : ℝ) : ℂ) + Complex.I * ((∫ x in Ω, (v x).im : ℝ) : ℂ) := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hint_re : IntegrableOn (fun x => ((v x).re : ℂ)) Ω volume :=
    ((Complex.continuous_ofReal.comp_continuousOn hre).integrableOn_compact hcomp).mono_set
      subset_closure
  have hint_im : IntegrableOn (fun x => Complex.I * ((v x).im : ℂ)) Ω volume :=
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn him)).integrableOn_compact
      hcomp).mono_set subset_closure
  have hfun : v = fun x => ((v x).re : ℂ) + Complex.I * ((v x).im : ℂ) := by
    ext x
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hof_re : ∫ x in Ω, ((v x).re : ℂ) = ((∫ x in Ω, (v x).re : ℝ) : ℂ) := integral_ofReal
  have hof_im : ∫ x in Ω, ((v x).im : ℂ) = ((∫ x in Ω, (v x).im : ℝ) : ℂ) := integral_ofReal
  conv_lhs => rw [hfun]
  rw [integral_add hint_re hint_im, integral_mul_left, hof_re, hof_im]

/--
**Complex Helmholtz Integral Identity (`complex_helmholtz_integral_eq`)**:
For every dimension `d : ℕ`, every open bounded set `Ω : Set (Euc d)`, and every solution
`IsComplexInhomogeneousHelmholtz Ω v μ`:
`μ * ∫ x in Ω, v x = -((volume Ω).toReal : ℂ)`.
-/
theorem complex_helmholtz_integral_eq {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    μ * ∫ x in Ω, v x = -((volume Ω).toReal : ℂ) := by
  rcases hv with ⟨hre_c2, him_c2, hpde, _, hgrad⟩
  let v_re : Euc d → ℝ := fun x => (v x).re
  let v_im : Euc d → ℝ := fun x => (v x).im
  have hre_lap0 : ∫ x in Ω, laplacian v_re x = 0 :=
    integral_laplacian_eq_zero_of_zero_grad hopen hbdd hre_c2 fun x hx => (hgrad x hx).1
  have him_lap0 : ∫ x in Ω, laplacian v_im x = 0 :=
    integral_laplacian_eq_zero_of_zero_grad hopen hbdd him_c2 fun x hx => (hgrad x hx).2
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hv_int : IntegrableOn v Ω volume :=
    ((continuousOn_of_re_im hre_c2.continuousOn him_c2.continuousOn).integrableOn_compact hcomp).mono_set
      subset_closure
  have hmu_v_int : IntegrableOn (fun x => μ * v x) Ω volume := hv_int.const_mul μ
  have h1_int : IntegrableOn (fun _ : Euc d => (-1 : ℂ)) Ω volume :=
    integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  have hlap_re_int : IntegrableOn (fun x => (laplacian v_re x : ℂ)) Ω volume := by
    rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hre_c2 with ⟨M, _, hM⟩
    have hlap_r : IntegrableOn (laplacian v_re) Ω volume := by
      have hfun : laplacian v_re = fun x => ∑ i : Fin d, eucPartial2 i v_re x := by ext x; rfl
      rw [hfun]
      refine integrable_finset_sum Finset.univ fun i _ =>
        integrableOn_of_continuousOn_abs_le_w8a hopen hbdd (continuousOn_eucPartial2_w8a hopen hre_c2 i)
          (M := M) fun x hx => ?_
      exact le_trans (abs_eucPartial2_le_iteratedFDeriv_w8a
        ((hre_c2.mono subset_closure).contDiffAt (hopen.mem_nhds hx)) i) (hM x hx)
    exact hlap_r.ofReal
  have hlap_im_int : IntegrableOn (fun x => Complex.I * (laplacian v_im x : ℂ)) Ω volume := by
    rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd him_c2 with ⟨M, _, hM⟩
    have hlap_i : IntegrableOn (laplacian v_im) Ω volume := by
      have hfun : laplacian v_im = fun x => ∑ i : Fin d, eucPartial2 i v_im x := by ext x; rfl
      rw [hfun]
      refine integrable_finset_sum Finset.univ fun i _ =>
        integrableOn_of_continuousOn_abs_le_w8a hopen hbdd (continuousOn_eucPartial2_w8a hopen him_c2 i)
          (M := M) fun x hx => ?_
      exact le_trans (abs_eucPartial2_le_iteratedFDeriv_w8a
        ((him_c2.mono subset_closure).contDiffAt (hopen.mem_nhds hx)) i) (hM x hx)
    exact hlap_i.ofReal.const_mul Complex.I
  have hlap_sum_int : IntegrableOn
      (fun x => (laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ)) Ω volume :=
    hlap_re_int.add hlap_im_int
  have hof_re : ∫ x in Ω, (laplacian v_re x : ℂ) = ((∫ x in Ω, laplacian v_re x : ℝ) : ℂ) :=
    integral_ofReal
  have hof_im : ∫ x in Ω, (laplacian v_im x : ℂ) = ((∫ x in Ω, laplacian v_im x : ℝ) : ℂ) :=
    integral_ofReal
  have hsum_eq :
      ∫ x in Ω, ((laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ) + μ * v x) =
      ∫ _x in Ω, (-1 : ℂ) :=
    setIntegral_congr_fun hopen.measurableSet fun x hx => hpde x hx
  rw [integral_add hlap_sum_int hmu_v_int,
    integral_add hlap_re_int hlap_im_int,
    hof_re, hre_lap0, Complex.ofReal_zero, zero_add,
    integral_mul_left, hof_im, him_lap0, Complex.ofReal_zero, mul_zero, zero_add,
    integral_mul_left, setIntegral_const] at hsum_eq
  simpa using hsum_eq

/--
**Non-Vanishing of Complex Helmholtz Eigenvalues (`complex_helmholtz_eigenvalue_ne_zero`)**:
For every open, nonempty, bounded `Ω : Set (Euc d)`, any `IsComplexInhomogeneousHelmholtz Ω v μ`
forces `μ ≠ 0`.
-/
theorem complex_helmholtz_eigenvalue_ne_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    μ ≠ 0 := by
  have hint := complex_helmholtz_integral_eq hopen hbdd hv
  have hpos : 0 < volume Ω := hopen.measure_pos volume hne
  have hrpos : 0 < (volume Ω).toReal := ENNReal.toReal_pos hpos.ne' hbdd.measure_lt_top.ne
  intro hμ0
  rw [hμ0, zero_mul] at hint
  have hvol0 : ((volume Ω).toReal : ℂ) = 0 := neg_eq_zero.mp hint.symm
  exact hrpos.ne' (Complex.ofReal_eq_zero.mp hvol0)

/--
**Williams (1976) Complex Green Energy Identity (`complex_helmholtz_green_energy_identity`)**:
For every open, nonempty, bounded `Ω : Set (Euc d)` and every solution
`IsComplexInhomogeneousHelmholtz Ω v μ`:
`μ * ((∫ x in Ω, ‖v x‖ ^ 2 : ℝ) : ℂ) - ((∫ x in Ω, (‖fderiv ℝ v_re x‖ ^ 2 + ‖fderiv ℝ v_im x‖ ^ 2) : ℝ) : ℂ) = ((volume Ω).toReal : ℂ) / starRingEnd ℂ μ`.
-/
theorem complex_helmholtz_green_energy_identity {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    μ * ((∫ x in Ω, ‖v x‖ ^ 2 : ℝ) : ℂ) -
      ((∫ x in Ω,
        (‖fderiv ℝ (fun y => (v y).re) x‖ ^ 2 + ‖fderiv ℝ (fun y => (v y).im) x‖ ^ 2) : ℝ) : ℂ) =
    ((volume Ω).toReal : ℂ) / starRingEnd ℂ μ := by
  have hμ_ne : μ ≠ 0 := complex_helmholtz_eigenvalue_ne_zero hopen hne hbdd hv
  have hint_eq : μ * ∫ x in Ω, v x = -((volume Ω).toReal : ℂ) :=
    complex_helmholtz_integral_eq hopen hbdd hv
  rcases hv with ⟨hre_c2, him_c2, hpde, hval, hgrad⟩
  let v_re : Euc d → ℝ := fun x => (v x).re
  let v_im : Euc d → ℝ := fun x => (v x).im
  have hre_val : ∀ x ∈ frontier Ω, v_re x = 0 := fun x hx => by simp [v_re, hval x hx]
  have him_val : ∀ x ∈ frontier Ω, v_im x = 0 := fun x hx => by simp [v_im, hval x hx]
  have hre_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt v_re 0 (closure Ω) x := fun x hx => (hgrad x hx).1
  have him_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt v_im 0 (closure Ω) x := fun x hx => (hgrad x hx).2
  -- Apply real bilinear Green's first identity to `(v_re, v_re)`, `(v_im, v_im)`, `(v_re, v_im)`, `(v_im, v_re)`.
  have hrr := integral_mul_laplacian_eq_neg_grad_dot hopen hbdd hre_c2 hre_val hre_grad hre_c2 hre_grad
  have hii := integral_mul_laplacian_eq_neg_grad_dot hopen hbdd him_c2 him_val him_grad him_c2 him_grad
  have hri := integral_mul_laplacian_eq_neg_grad_dot hopen hbdd hre_c2 hre_val hre_grad him_c2 him_grad
  have hir := integral_mul_laplacian_eq_neg_grad_dot hopen hbdd him_c2 him_val him_grad hre_c2 hre_grad
  have hcross_eq : ∫ x in Ω, v_re x * laplacian v_im x = ∫ x in Ω, v_im x * laplacian v_re x := by
    rw [hri, hir]
    congr 2
    ext x
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hrr_norm : ∫ x in Ω, v_re x * laplacian v_re x = -(∫ x in Ω, ‖fderiv ℝ v_re x‖ ^ 2) := by
    rw [hrr]
    congr 1
    refine setIntegral_congr_fun hopen.measurableSet fun x _ => ?_
    rw [norm_sq_clm_eq_sum_single (fderiv ℝ v_re x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v_re, eucPartial1, sq]
  have hii_norm : ∫ x in Ω, v_im x * laplacian v_im x = -(∫ x in Ω, ‖fderiv ℝ v_im x‖ ^ 2) := by
    rw [hii]
    congr 1
    refine setIntegral_congr_fun hopen.measurableSet fun x _ => ?_
    rw [norm_sq_clm_eq_sum_single (fderiv ℝ v_im x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v_im, eucPartial1, sq]
  -- Integrability of all real and complex pieces on `Ω`.
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hv_re_int : IntegrableOn v_re Ω volume :=
    (hre_c2.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have hv_im_int : IntegrableOn v_im Ω volume :=
    (him_c2.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have hnorm_sq_int : IntegrableOn (fun x => ‖v x‖ ^ 2) Ω volume := by
    have hcont : ContinuousOn (fun x => ‖v x‖ ^ 2) (closure Ω) :=
      ((continuousOn_of_re_im hre_c2.continuousOn him_c2.continuousOn).norm).pow 2
    exact (hcont.integrableOn_compact hcomp).mono_set subset_closure
  have hgr_re_int : IntegrableOn (fun x => ‖fderiv ℝ v_re x‖ ^ 2) Ω volume :=
    (integrableOn_grad_norm_sq_of_contDiffOn hopen hbdd hre_c2 hre_grad).2
  have hgr_im_int : IntegrableOn (fun x => ‖fderiv ℝ v_im x‖ ^ 2) Ω volume :=
    (integrableOn_grad_norm_sq_of_contDiffOn hopen hbdd him_c2 him_grad).2
  have hmul_lap_int : ∀ {f g : Euc d → ℝ},
      ContDiffOn ℝ 2 f (closure Ω) → ContDiffOn ℝ 2 g (closure Ω) →
      IntegrableOn (fun x => f x * laplacian g x) Ω volume := by
    intro f g hf hg
    rcases bounded_of_continuousOn_closure_w8a hbdd hf.continuousOn with ⟨Mf, hMf_nn, hMf⟩
    rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hg with ⟨M2, _, hM2⟩
    have hfun : (fun x => f x * laplacian g x) = fun x => ∑ i : Fin d, f x * eucPartial2 i g x := by
      ext x; rw [← Finset.mul_sum]; rfl
    rw [hfun]
    refine integrable_finset_sum Finset.univ fun i _ =>
      integrableOn_of_continuousOn_abs_le_w8a hopen hbdd
        ((hf.continuousOn.mono subset_closure).mul (continuousOn_eucPartial2_w8a hopen hg i))
        (M := Mf * M2) fun x hx => ?_
    rw [abs_mul]
    exact mul_le_mul (hMf x (subset_closure hx))
      (le_trans (abs_eucPartial2_le_iteratedFDeriv_w8a
        ((hg.mono subset_closure).contDiffAt (hopen.mem_nhds hx)) i) (hM2 x hx))
      (abs_nonneg _) hMf_nn
  have h_rr_int := hmul_lap_int hre_c2 hre_c2
  have h_ii_int := hmul_lap_int him_c2 him_c2
  have h_ri_int := hmul_lap_int hre_c2 him_c2
  have h_ir_int := hmul_lap_int him_c2 hre_c2
  -- Multiply the complex PDE by `starRingEnd ℂ (v x)` and integrate over `Ω`.
  have hpt : ∀ x ∈ Ω,
      (((v_re x * laplacian v_re x + v_im x * laplacian v_im x : ℝ) : ℂ) +
        Complex.I * ((v_re x * laplacian v_im x - v_im x * laplacian v_re x : ℝ) : ℂ)) +
        μ * ((‖v x‖ ^ 2 : ℝ) : ℂ) =
      -((v_re x : ℂ) - Complex.I * (v_im x : ℂ)) := by
    intro x hx
    have h1 := congrArg (fun z : ℂ => starRingEnd ℂ (v x) * z) (hpde x hx)
    dsimp only at h1
    have hstar : starRingEnd ℂ (v x) = (v_re x : ℂ) - Complex.I * (v_im x : ℂ) := by
      apply Complex.ext <;> simp [v_re, v_im]
    have hnorm_sq : starRingEnd ℂ (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.norm_eq_abs, Complex.ofReal_pow]
    have hcalc : starRingEnd ℂ (v x) *
          ((laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ) + μ * v x) =
        (((v_re x * laplacian v_re x + v_im x * laplacian v_im x : ℝ) : ℂ) +
          Complex.I * ((v_re x * laplacian v_im x - v_im x * laplacian v_re x : ℝ) : ℂ)) +
          μ * ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      have hmul_v : starRingEnd ℂ (v x) * (μ * v x) = μ * ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
        calc
          starRingEnd ℂ (v x) * (μ * v x) = μ * (starRingEnd ℂ (v x) * v x) := by ring
          _ = μ * ((‖v x‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm_sq]
      rw [mul_add, hmul_v, hstar]
      push_cast
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(v_im x : ℂ) * (laplacian v_im x : ℂ) * hI2
    rw [← hcalc, h1, mul_neg_one, hstar]
  have hint_pt := setIntegral_congr_fun (μ := volume) hopen.measurableSet hpt
  have h1_int : IntegrableOn
      (fun x => ((v_re x * laplacian v_re x + v_im x * laplacian v_im x : ℝ) : ℂ)) Ω volume :=
    (h_rr_int.add h_ii_int).ofReal
  have h2_int : IntegrableOn
      (fun x => Complex.I * ((v_re x * laplacian v_im x - v_im x * laplacian v_re x : ℝ) : ℂ))
      Ω volume :=
    (h_ri_int.sub h_ir_int).ofReal.const_mul Complex.I
  have h12_int : IntegrableOn
      (fun x => ((v_re x * laplacian v_re x + v_im x * laplacian v_im x : ℝ) : ℂ) +
        Complex.I * ((v_re x * laplacian v_im x - v_im x * laplacian v_re x : ℝ) : ℂ))
      Ω volume := h1_int.add h2_int
  have h3_int : IntegrableOn (fun x => μ * ((‖v x‖ ^ 2 : ℝ) : ℂ)) Ω volume :=
    hnorm_sq_int.ofReal.const_mul μ
  have h4_int : IntegrableOn (fun x => (v_re x : ℂ)) Ω volume := hv_re_int.ofReal
  have h5_int : IntegrableOn (fun x => Complex.I * (v_im x : ℂ)) Ω volume :=
    hv_im_int.ofReal.const_mul Complex.I
  have hof1 : ∫ x in Ω, ((v_re x * laplacian v_re x + v_im x * laplacian v_im x : ℝ) : ℂ) =
      ((∫ x in Ω, (v_re x * laplacian v_re x + v_im x * laplacian v_im x) : ℝ) : ℂ) :=
    integral_ofReal
  have hof2 : ∫ x in Ω, ((v_re x * laplacian v_im x - v_im x * laplacian v_re x : ℝ) : ℂ) =
      ((∫ x in Ω, (v_re x * laplacian v_im x - v_im x * laplacian v_re x) : ℝ) : ℂ) :=
    integral_ofReal
  have hof3 : ∫ x in Ω, ((‖v x‖ ^ 2 : ℝ) : ℂ) = ((∫ x in Ω, ‖v x‖ ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  have hof4 : ∫ x in Ω, (v_re x : ℂ) = ((∫ x in Ω, v_re x : ℝ) : ℂ) := integral_ofReal
  have hof5 : ∫ x in Ω, (v_im x : ℂ) = ((∫ x in Ω, v_im x : ℝ) : ℂ) := integral_ofReal
  rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
    hof1, integral_add h_rr_int h_ii_int, hrr_norm, hii_norm,
    integral_mul_left, hof2, integral_sub h_ri_int h_ir_int, hcross_eq, sub_self,
    Complex.ofReal_zero, mul_zero, add_zero,
    integral_mul_left, hof3,
    integral_neg, integral_sub h4_int h5_int, hof4, integral_mul_left, hof5]
    at hint_pt
  -- Simplify `-((∫ v_re) - I * (∫ v_im)) = Vol(Ω) / star μ` using the conjugate of `μ * ∫ v = -Vol(Ω)`.
  have hstar_int : ((∫ x in Ω, v_re x : ℝ) : ℂ) - Complex.I * ((∫ x in Ω, v_im x : ℝ) : ℂ) =
      starRingEnd ℂ (∫ x in Ω, v x) := by
    rw [integral_complex_split hbdd hre_c2.continuousOn him_c2.continuousOn]
    simp [v_re, v_im, sub_eq_add_neg]
  have hconj_eq : starRingEnd ℂ μ * starRingEnd ℂ (∫ x in Ω, v x) = -((volume Ω).toReal : ℂ) := by
    have h := congrArg (starRingEnd ℂ) hint_eq
    simpa [map_mul, map_neg, Complex.conj_ofReal] using h
  have hstar_mu_ne : starRingEnd ℂ μ ≠ 0 := by
    intro h0
    exact hμ_ne (by simpa using congrArg (starRingEnd ℂ) h0)
  have hrhs : -(((∫ x in Ω, v_re x : ℝ) : ℂ) - Complex.I * ((∫ x in Ω, v_im x : ℝ) : ℂ)) =
      ((volume Ω).toReal : ℂ) / starRingEnd ℂ μ := by
    rw [hstar_int]
    apply eq_div_of_mul_eq hstar_mu_ne
    calc
      -starRingEnd ℂ (∫ x in Ω, v x) * starRingEnd ℂ μ
          = -(starRingEnd ℂ μ * starRingEnd ℂ (∫ x in Ω, v x)) := by ring
      _ = -(-((volume Ω).toReal : ℂ)) := by rw [hconj_eq]
      _ = ((volume Ω).toReal : ℂ) := neg_neg _
  rw [hrhs, ← neg_add, ← integral_add hgr_re_int hgr_im_int, Complex.ofReal_neg] at hint_pt
  have hsub : μ * ((∫ x in Ω, ‖v x‖ ^ 2 : ℝ) : ℂ) -
      ((∫ x in Ω, (‖fderiv ℝ v_re x‖ ^ 2 + ‖fderiv ℝ v_im x‖ ^ 2) : ℝ) : ℂ) =
      -((∫ x in Ω, (‖fderiv ℝ v_re x‖ ^ 2 + ‖fderiv ℝ v_im x‖ ^ 2) : ℝ) : ℂ) +
        μ * ((∫ x in Ω, ‖v x‖ ^ 2 : ℝ) : ℂ) := by ring
  rw [hsub]
  exact hint_pt

/--
**Strict Positivity of Complex Helmholtz Gradient Energy (`complex_helmholtz_grad_energy_pos`)**:
For every dimension `d ≥ 1`, every open, nonempty, bounded `Ω : Set (Euc d)`, and every solution
`IsComplexInhomogeneousHelmholtz Ω v μ`:
`0 < ∫ x in Ω, (‖fderiv ℝ v_re x‖ ^ 2 + ‖fderiv ℝ v_im x‖ ^ 2)`.
-/
theorem complex_helmholtz_grad_energy_pos {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    0 < ∫ x in Ω,
      (‖fderiv ℝ (fun y => (v y).re) x‖ ^ 2 + ‖fderiv ℝ (fun y => (v y).im) x‖ ^ 2) := by
  have hint_eq : μ * ∫ x in Ω, v x = -((volume Ω).toReal : ℂ) :=
    complex_helmholtz_integral_eq hopen hbdd hv
  rcases hv with ⟨hre_c2, him_c2, _, hval, hgrad⟩
  let v_re : Euc d → ℝ := fun x => (v x).re
  let v_im : Euc d → ℝ := fun x => (v x).im
  have hre_reg := integrableOn_grad_norm_sq_of_contDiffOn hopen hbdd hre_c2 fun x hx => (hgrad x hx).1
  have him_reg := integrableOn_grad_norm_sq_of_contDiffOn hopen hbdd him_c2 fun x hx => (hgrad x hx).2
  let g : Euc d → ℝ := fun x => ‖fderiv ℝ v_re x‖ ^ 2 + ‖fderiv ℝ v_im x‖ ^ 2
  have hg_cont : ContinuousOn g Ω := hre_reg.1.add him_reg.1
  have hg_int : IntegrableOn g Ω volume := hre_reg.2.add him_reg.2
  have hg_nn : ∀ x : Euc d, 0 ≤ g x := fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint_nn : 0 ≤ ∫ x in Ω, g x := integral_nonneg hg_nn
  refine lt_of_le_of_ne hint_nn ?_
  intro hzero
  have hae0 : g =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp hzero.symm
  have hg_zero_on : ∀ x ∈ Ω, g x = 0 := by
    intro x hx
    by_contra hne0
    have hopen_nz : IsOpen (Ω ∩ {y : Euc d | g y ≠ 0}) := by
      have hcont_at : ∀ y ∈ Ω, ContinuousAt g y := fun y hy =>
        hg_cont.continuousAt (hopen.mem_nhds hy)
      rw [Metric.isOpen_iff]
      intro y ⟨hyΩ, hgy⟩
      have hnhds : {z : Euc d | g z ≠ 0} ∈ 𝓝 y := (hcont_at y hyΩ) (isOpen_ne.mem_nhds hgy)
      rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hopen.mem_nhds hyΩ) hnhds) with
        ⟨r, hr, hr_sub⟩
      exact ⟨r, hr, hr_sub⟩
    have hpos : 0 < volume (Ω ∩ {y : Euc d | g y ≠ 0}) :=
      hopen_nz.measure_pos volume ⟨x, hx, hne0⟩
    have hnull : volume.restrict Ω {y : Euc d | g y ≠ 0} = 0 := ae_iff.mp hae0
    have hmeas_nz : MeasurableSet (Ω ∩ {y : Euc d | g y ≠ 0}) := hopen_nz.measurableSet
    have hle : volume (Ω ∩ {y : Euc d | g y ≠ 0}) ≤ volume.restrict Ω {y : Euc d | g y ≠ 0} := by
      have h1 : volume.restrict Ω (Ω ∩ {y : Euc d | g y ≠ 0}) =
          volume (Ω ∩ {y : Euc d | g y ≠ 0}) := by
        rw [Measure.restrict_apply hmeas_nz]
        have hself : (Ω ∩ {y : Euc d | g y ≠ 0}) ∩ Ω = Ω ∩ {y : Euc d | g y ≠ 0} := by
          ext y; simp only [Set.mem_inter_iff]; tauto
        rw [hself]
      rw [← h1]
      exact measure_mono Set.inter_subset_right
    rw [hnull] at hle
    exact not_lt_of_ge hle hpos
  have hfd_re0 : ∀ x ∈ Ω, fderiv ℝ v_re x = 0 := by
    intro x hx
    have hgx := hg_zero_on x hx
    have hsq : ‖fderiv ℝ v_re x‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ‖fderiv ℝ v_re x‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖fderiv ℝ v_im x‖ ^ 2 := sq_nonneg _
      dsimp only [g] at hgx
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hfd_im0 : ∀ x ∈ Ω, fderiv ℝ v_im x = 0 := by
    intro x hx
    have hgx := hg_zero_on x hx
    have hsq : ‖fderiv ℝ v_im x‖ ^ 2 = 0 := by
      have h1 : 0 ≤ ‖fderiv ℝ v_re x‖ ^ 2 := sq_nonneg _
      have h2 : 0 ≤ ‖fderiv ℝ v_im x‖ ^ 2 := sq_nonneg _
      dsimp only [g] at hgx
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hre0 : ∀ x ∈ Ω, v_re x = 0 :=
    eq_zero_on_open_of_fderiv_zero_and_frontier_zero hd hopen hbdd hre_c2.continuousOn
      (fun x hx => ((hre_c2.mono subset_closure).contDiffAt (hopen.mem_nhds hx)).differentiableAt
        (by norm_num))
      hfd_re0 (fun x hx => by simp [v_re, hval x hx])
  have him0 : ∀ x ∈ Ω, v_im x = 0 :=
    eq_zero_on_open_of_fderiv_zero_and_frontier_zero hd hopen hbdd him_c2.continuousOn
      (fun x hx => ((him_c2.mono subset_closure).contDiffAt (hopen.mem_nhds hx)).differentiableAt
        (by norm_num))
      hfd_im0 (fun x hx => by simp [v_im, hval x hx])
  have hv0 : ∀ x ∈ Ω, v x = 0 := fun x hx => Complex.ext (hre0 x hx) (him0 x hx)
  have hint_v0 : ∫ x in Ω, v x = 0 := setIntegral_eq_zero_of_forall_eq_zero hv0
  rw [hint_v0, mul_zero] at hint_eq
  have hpos_vol : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
  exact hpos_vol.ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hint_eq.symm))

/--
**Williams (1976) Eigenvalue Reality (`complex_helmholtz_eigenvalue_im_eq_zero`)**:
For every dimension `d ≥ 1`, every open, nonempty, bounded `Ω : Set (Euc d)`, and every solution
`IsComplexInhomogeneousHelmholtz Ω v μ`, the complex spectral parameter `μ` is purely real:
`μ.im = 0`.
-/
theorem complex_helmholtz_eigenvalue_im_eq_zero {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    μ.im = 0 := by
  have hμ_ne : μ ≠ 0 := complex_helmholtz_eigenvalue_ne_zero hopen hne hbdd hv
  have hstar_ne : starRingEnd ℂ μ ≠ 0 := by
    intro h0
    exact hμ_ne (by simpa using congrArg (starRingEnd ℂ) h0)
  have henergy := complex_helmholtz_green_energy_identity hopen hne hbdd hv
  have hg_pos := complex_helmholtz_grad_energy_pos hd hopen hne hbdd hv
  set Iv : ℝ := ∫ x in Ω, ‖v x‖ ^ 2
  set Ig : ℝ := ∫ x in Ω,
    (‖fderiv ℝ (fun y => (v y).re) x‖ ^ 2 + ‖fderiv ℝ (fun y => (v y).im) x‖ ^ 2)
  have hmul := congrArg (fun z : ℂ => starRingEnd ℂ μ * z) henergy
  dsimp only at hmul
  have hrhs : starRingEnd ℂ μ * (((volume Ω).toReal : ℂ) / starRingEnd ℂ μ) =
      ((volume Ω).toReal : ℂ) := mul_div_cancel₀ _ hstar_ne
  rw [hrhs, mul_sub, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow] at hmul
  have him := congrArg Complex.im hmul
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_im, mul_zero, zero_mul, add_zero, zero_sub, neg_mul, neg_neg] at him
  have him' : μ.im * Ig = 0 := by linarith
  exact (mul_eq_zero.mp him').resolve_right hg_pos.ne'

/--
**Williams (1976) Strict Eigenvalue Positivity (`complex_helmholtz_eigenvalue_re_pos`)**:
For every dimension `d ≥ 1`, every open, nonempty, bounded `Ω : Set (Euc d)`, and every solution
`IsComplexInhomogeneousHelmholtz Ω v μ`, the eigenvalue satisfies `0 < μ.re`.
-/
theorem complex_helmholtz_eigenvalue_re_pos {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    0 < μ.re := by
  have him0 : μ.im = 0 := complex_helmholtz_eigenvalue_im_eq_zero hd hopen hne hbdd hv
  have hμ_ne : μ ≠ 0 := complex_helmholtz_eigenvalue_ne_zero hopen hne hbdd hv
  set μ₀ : ℝ := μ.re
  have hμ_eq : μ = (μ₀ : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him0
  have hμ₀_ne : μ₀ ≠ 0 := by
    intro h0
    apply hμ_ne
    rw [hμ_eq, h0, Complex.ofReal_zero]
  rcases hv with ⟨hre_c2, _, hpde, hval, hgrad⟩
  let w : Euc d → ℝ := fun x => (v x).re
  have hw_val : ∀ x ∈ frontier Ω, w x = 0 := fun x hx => by simp [w, hval x hx]
  have hw_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt w 0 (closure Ω) x := fun x hx => (hgrad x hx).1
  have hw_pde : ∀ x ∈ Ω, laplacian w x + μ₀ * w x = -1 := by
    intro x hx
    have hre := congrArg Complex.re (hpde x hx)
    rw [hμ_eq] at hre
    simpa [w] using hre
  -- Step 1: Mean identity `μ₀ * ∫_Ω w = -Vol(Ω)`.
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hw_int : IntegrableOn w Ω volume :=
    (hre_c2.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have hw2_int : IntegrableOn (fun x => (w x) ^ 2) Ω volume :=
    ((hre_c2.continuousOn.pow 2).integrableOn_compact hcomp).mono_set subset_closure
  have h1_int : IntegrableOn (fun _ : Euc d => (1 : ℝ)) Ω volume :=
    integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  have hneg1_int : IntegrableOn (fun _ : Euc d => (-1 : ℝ)) Ω volume := h1_int.neg
  have hnegw_int : IntegrableOn (fun x => -w x) Ω volume := hw_int.neg
  have hlap_zero : ∫ x in Ω, laplacian w x = 0 :=
    integral_laplacian_eq_zero_of_zero_grad hopen hbdd hre_c2 hw_grad
  have hlap_rew : ∫ x in Ω, laplacian w x = ∫ x in Ω, (-1 - μ₀ * w x) :=
    setIntegral_congr_fun hopen.measurableSet fun x hx => by linarith [hw_pde x hx]
  rw [hlap_rew, integral_sub hneg1_int (hw_int.const_mul μ₀), integral_neg,
    setIntegral_const, smul_eq_mul, mul_one, integral_mul_left] at hlap_zero
  have hmean : μ₀ * ∫ x in Ω, w x = -(volume Ω).toReal := by linarith
  -- Step 2: Real Dirichlet energy identity `∫_Ω ‖∇w‖² = μ₀ * ∫_Ω w² + ∫_Ω w`.
  have hgreen_w := integral_mul_laplacian_eq_neg_grad_dot hopen hbdd hre_c2 hw_val hw_grad
    hre_c2 hw_grad
  have hgrad_rew : ∫ x in Ω, ∑ i : Fin d, eucPartial1 i w x * eucPartial1 i w x =
      ∫ x in Ω, ‖fderiv ℝ w x‖ ^ 2 := by
    refine setIntegral_congr_fun hopen.measurableSet fun x _ => ?_
    rw [norm_sq_clm_eq_sum_single (fderiv ℝ w x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, eucPartial1, sq]
  rw [hgrad_rew] at hgreen_w
  have hwlap_rew : ∫ x in Ω, w x * laplacian w x = ∫ x in Ω, (-w x - μ₀ * (w x) ^ 2) :=
    setIntegral_congr_fun hopen.measurableSet fun x hx => by
      have h1 : laplacian w x = -1 - μ₀ * w x := by linarith [hw_pde x hx]
      rw [h1]
      ring
  rw [hwlap_rew, integral_sub hnegw_int (hw2_int.const_mul μ₀), integral_neg,
    integral_mul_left] at hgreen_w
  have hdir_w : ∫ x in Ω, ‖fderiv ℝ w x‖ ^ 2 = μ₀ * (∫ x in Ω, (w x) ^ 2) + ∫ x in Ω, w x := by
    linarith
  -- Step 3: Strict positivity `0 < ∫_Ω ‖∇w‖²` via 1D coordinate-slice constancy.
  have hw_grad_reg := integrableOn_grad_norm_sq_of_contDiffOn hopen hbdd hre_c2 hw_grad
  have hgrad_pos : 0 < ∫ x in Ω, ‖fderiv ℝ w x‖ ^ 2 := by
    have hnn : 0 ≤ ∫ x in Ω, ‖fderiv ℝ w x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    refine lt_of_le_of_ne hnn ?_
    intro h0
    have hae0 : (fun x => ‖fderiv ℝ w x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
        hw_grad_reg.2).mp h0.symm
    have hfd0 : ∀ x ∈ Ω, fderiv ℝ w x = 0 := by
      intro x hx
      have hsq0 : ‖fderiv ℝ w x‖ ^ 2 = 0 := by
        by_contra hne0
        have hopen_nz : IsOpen (Ω ∩ {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0}) := by
          rw [Metric.isOpen_iff]
          intro y ⟨hyΩ, hgy⟩
          have hnhds : {z : Euc d | ‖fderiv ℝ w z‖ ^ 2 ≠ 0} ∈ 𝓝 y :=
            (hw_grad_reg.1.continuousAt (hopen.mem_nhds hyΩ)) (isOpen_ne.mem_nhds hgy)
          rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (hopen.mem_nhds hyΩ) hnhds) with
            ⟨r, hr, hr_sub⟩
          exact ⟨r, hr, hr_sub⟩
        have hpos : 0 < volume (Ω ∩ {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0}) :=
          hopen_nz.measure_pos volume ⟨x, hx, hne0⟩
        have hnull : volume.restrict Ω {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0} = 0 := ae_iff.mp hae0
        have hle : volume (Ω ∩ {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0}) ≤
            volume.restrict Ω {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0} := by
          have h1 : volume.restrict Ω (Ω ∩ {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0}) =
              volume (Ω ∩ {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0}) := by
            rw [Measure.restrict_apply hopen_nz.measurableSet]
            have hself : (Ω ∩ {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0}) ∩ Ω =
                Ω ∩ {y : Euc d | ‖fderiv ℝ w y‖ ^ 2 ≠ 0} := by
              ext y; simp only [Set.mem_inter_iff]; tauto
            rw [hself]
          rw [← h1]
          exact measure_mono Set.inter_subset_right
        rw [hnull] at hle
        exact not_lt_of_ge hle hpos
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hw0 : ∀ x ∈ Ω, w x = 0 :=
      eq_zero_on_open_of_fderiv_zero_and_frontier_zero hd hopen hbdd hre_c2.continuousOn
        (fun x hx => ((hre_c2.mono subset_closure).contDiffAt (hopen.mem_nhds hx)).differentiableAt
          (by norm_num))
        hfd0 hw_val
    have hint_w0 : ∫ x in Ω, w x = 0 := setIntegral_eq_zero_of_forall_eq_zero hw0
    rw [hint_w0, mul_zero] at hmean
    have hvol_pos : 0 < (volume Ω).toReal :=
      ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
    linarith
  -- Step 4: Shifted Rayleigh identity `μ₀ * ∫_Ω (1 + μ₀ w)² = μ₀² * ∫_Ω ‖∇w‖² > 0 ⇒ μ₀ > 0`.
  have h12_int : IntegrableOn (fun x => 1 + (2 * μ₀) * w x) Ω volume :=
    h1_int.add (hw_int.const_mul (2 * μ₀))
  have hu2_expand : ∫ x in Ω, (1 + μ₀ * w x) ^ 2 =
      (volume Ω).toReal + 2 * μ₀ * (∫ x in Ω, w x) + μ₀ ^ 2 * (∫ x in Ω, (w x) ^ 2) := by
    have hfun : (fun x => (1 + μ₀ * w x) ^ 2) =
        fun x => (1 + (2 * μ₀) * w x) + μ₀ ^ 2 * (w x) ^ 2 := by
      ext x; ring
    rw [hfun, integral_add h12_int (hw2_int.const_mul (μ₀ ^ 2)),
      integral_add h1_int (hw_int.const_mul (2 * μ₀)),
      setIntegral_const, smul_eq_mul, mul_one, integral_mul_left, integral_mul_left]
  have hshifted : μ₀ * ∫ x in Ω, (1 + μ₀ * w x) ^ 2 = μ₀ ^ 2 * ∫ x in Ω, ‖fderiv ℝ w x‖ ^ 2 := by
    rw [hu2_expand, hdir_w]
    calc
      μ₀ * ((volume Ω).toReal + 2 * μ₀ * (∫ x in Ω, w x) + μ₀ ^ 2 * (∫ x in Ω, (w x) ^ 2))
          = μ₀ * ((volume Ω).toReal + 2 * (μ₀ * ∫ x in Ω, w x) + μ₀ ^ 2 * (∫ x in Ω, (w x) ^ 2)) := by
            ring
      _ = μ₀ * ((volume Ω).toReal + 2 * (-(volume Ω).toReal) + μ₀ ^ 2 * (∫ x in Ω, (w x) ^ 2)) := by
            rw [hmean]
      _ = μ₀ ^ 3 * (∫ x in Ω, (w x) ^ 2) + μ₀ * (-(volume Ω).toReal) := by ring
      _ = μ₀ ^ 3 * (∫ x in Ω, (w x) ^ 2) + μ₀ * (μ₀ * ∫ x in Ω, w x) := by rw [← hmean]
      _ = μ₀ ^ 2 * (μ₀ * (∫ x in Ω, (w x) ^ 2) + ∫ x in Ω, w x) := by ring
  have hprod_pos : 0 < μ₀ * ∫ x in Ω, (1 + μ₀ * w x) ^ 2 := by
    rw [hshifted]
    exact mul_pos (sq_pos_of_ne_zero hμ₀_ne) hgrad_pos
  have hu2_nn : 0 ≤ ∫ x in Ω, (1 + μ₀ * w x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  by_contra hnot_pos
  push_neg at hnot_pos
  have hprod_le : μ₀ * ∫ x in Ω, (1 + μ₀ * w x) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hnot_pos hu2_nn
  linarith

/--
**Williams (1976) Complex Eigenvalue Reality & Strict Positivity
(`complex_helmholtz_eigenvalue_real_and_pos`)**:
For every dimension `d ≥ 1`, every open, nonempty, bounded `Ω : Set (Euc d)`, and every solution
`IsComplexInhomogeneousHelmholtz Ω v μ`: `μ.im = 0 ∧ 0 < μ.re`.
-/
theorem complex_helmholtz_eigenvalue_real_and_pos {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    μ.im = 0 ∧ 0 < μ.re :=
  ⟨complex_helmholtz_eigenvalue_im_eq_zero hd hopen hne hbdd hv,
   complex_helmholtz_eigenvalue_re_pos hd hopen hne hbdd hv⟩

/--
**Williams (1976) Complex-to-Real Schiffer Reduction
(`williams_complex_helmholtz_gives_real_schiffer`)**:
For every dimension `d ≥ 1` and every open, nonempty, bounded `Ω : Set (Euc d)`, any solution
`IsComplexInhomogeneousHelmholtz Ω v μ` automatically has purely real strictly positive eigenvalue
(`μ.im = 0`, `0 < μ.re`) and produces a genuine real Schiffer overdetermined Neumann eigenfunction
`IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re`.
-/
theorem williams_complex_helmholtz_gives_real_schiffer {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    μ.im = 0 ∧
    0 < μ.re ∧
    IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re := by
  rcases complex_helmholtz_eigenvalue_real_and_pos hd hopen hne hbdd hv with ⟨him0, hre_pos⟩
  have hμ_eq : μ = (μ.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using him0
  rcases hv with ⟨hre_c2, _, hpde, hval, hgrad⟩
  have hreal_inhom : IsInhomogeneousHelmholtzZeroTrace Ω (fun x => (v x).re) μ.re := by
    refine ⟨hre_pos, hre_c2, ?_, ?_, ?_⟩
    · intro x hx
      have hre := congrArg Complex.re (hpde x hx)
      rw [hμ_eq] at hre
      simpa using hre
    · intro x hx
      simp [hval x hx]
    · intro x hx
      exact (hgrad x hx).1
  exact ⟨him0, hre_pos, isSchifferOverdetermined_of_inhomogeneousHelmholtz hreal_inhom⟩

/--
**Exact Pohozaev Gradient-Energy Formula for Complex Inhomogeneous Helmholtz Solutions
(`complex_helmholtz_pohozaev_grad_energy`)**:
Combining `williams_complex_helmholtz_gives_real_schiffer` with `schiffer_exact_rayleigh_norm_energy`
gives the exact all-dimensional identity
`∫ x in Ω, ‖fderiv ℝ (fun y => (v y).re) x‖ ^ 2 = ((d : ℝ) / 2) * (volume Ω).toReal / μ.re`.
-/
theorem complex_helmholtz_pohozaev_grad_energy {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {v : Euc d → ℂ} {μ : ℂ} (hv : IsComplexInhomogeneousHelmholtz Ω v μ) :
    ∫ x in Ω, ‖fderiv ℝ (fun y => (v y).re) x‖ ^ 2 =
      ((d : ℝ) / 2) * (volume Ω).toReal / μ.re := by
  rcases williams_complex_helmholtz_gives_real_schiffer hd hopen hne hbdd hv with
    ⟨_, hre_pos, hsch⟩
  have hray := schiffer_exact_rayleigh_norm_energy hopen hbdd hsch
  have hscale : ∫ x in Ω, ‖fderiv ℝ (fun y => 1 + μ.re * (v y).re) x‖ ^ 2 =
      μ.re ^ 2 * ∫ x in Ω, ‖fderiv ℝ (fun y => (v y).re) x‖ ^ 2 := by
    rw [← integral_mul_left]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
    have hdiff : DifferentiableAt ℝ (fun y => (v y).re) x :=
      ((hv.1.mono subset_closure).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)
    have hfd : HasFDerivAt (fun y => 1 + μ.re * (v y).re)
        (μ.re • fderiv ℝ (fun y => (v y).re) x) x :=
      (hdiff.hasFDerivAt.const_mul μ.re).const_add 1
    rw [hfd.fderiv, norm_sq_clm_eq_sum_single, norm_sq_clm_eq_sum_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_pow]
  rw [hscale] at hray
  have hne0 : μ.re ≠ 0 := hre_pos.ne'
  apply mul_left_cancel₀ hne0
  field_simp [hne0] at hray ⊢
  linarith

end WilliamsComplexHelmholtz

/-! ## Section 3: Unconditional Complexified Fourier–Laplace Sphere Vanishing -/

section ComplexLaplaceSphereVanishing

/--
**All-Dimensional Schiffer Orthogonality to Global Helmholtz Solutions
(`open_bounded_schiffer_integral_helmholtz_eq_zero`)**:
On any open bounded set `Ω ⊆ Euc d` admitting `IsSchifferOverdetermined Ω u μ`, every globally
`C²` real function `w : Euc d → ℝ` solving `Δw + μw = 0` on `Ω` integrates to zero over `Ω`.
-/
theorem open_bounded_schiffer_integral_helmholtz_eq_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : Euc d → ℝ} {μ : ℝ} (hsch : IsSchifferOverdetermined Ω u μ)
    {w : Euc d → ℝ} (hw : ContDiff ℝ 2 w)
    (hw_helm : ∀ x ∈ Ω, laplacian w x + μ * w x = 0) :
    ∫ x in Ω, w x = 0 := by
  have hgreen := open_bounded_satisfiesGreenSecondId hopen hbdd u w
    hsch.2.1 hsch.2.2.2.1 hsch.2.2.2.2 hw
  have hzero_int : ∀ x ∈ Ω, u x * laplacian w x - w x * laplacian u x = 0 := by
    intro x hx
    have hu_h : laplacian u x = -μ * u x := by linarith [hsch.2.2.1 x hx]
    have hw_h : laplacian w x = -μ * w x := by linarith [hw_helm x hx]
    rw [hu_h, hw_h]
    ring
  have hlhs : ∫ x in Ω, (u x * laplacian w x - w x * laplacian u x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hzero_int
  have hrhs : ∫ x in Ω, laplacian w x = 0 := hlhs ▸ hgreen.symm
  have hrew : ∫ x in Ω, laplacian w x = (-μ) * ∫ x in Ω, w x := by
    rw [← integral_mul_left]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
    linarith [hw_helm x hx]
  rw [hrew] at hrhs
  exact (mul_eq_zero.mp hrhs).resolve_left (neg_ne_zero.mpr hsch.1.ne')

private lemma linear_sum_hasFDerivAt {d : ℕ} (c : Fin d → ℝ) (x : Euc d) :
    HasFDerivAt (fun y : Euc d => ∑ j : Fin d, c j * y j)
      (∑ j : Fin d, c j • (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)) x := by
  have h : HasFDerivAt
      (fun y : Euc d => ∑ j : Fin d, c j * (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ) y)
      (∑ j : Fin d, c j • (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)) x :=
    HasFDerivAt.sum fun j _ => (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).hasFDerivAt.const_mul (c j)
  exact h

private lemma linear_sum_eval_single {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :
    (∑ j : Fin d, c j • (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ))
      (EuclideanSpace.single i (1 : ℝ)) = c i := by
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul]
  change ∑ j : Fin d, c j * (EuclideanSpace.single i (1 : ℝ)) j = c i
  simp [EuclideanSpace.single_apply]

private lemma contDiff_linear_sum {d : ℕ} (c : Fin d → ℝ) :
    ContDiff ℝ 2 (fun y : Euc d => ∑ j : Fin d, c j * y j) :=
  ContDiff.sum fun j _ => contDiff_const.mul (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).contDiff

private lemma exp_cos_laplacian {d : ℕ} (a b : Fin d → ℝ) (x : Euc d) :
    let A : Euc d → ℝ := fun y => ∑ j : Fin d, a j * y j
    let B : Euc d → ℝ := fun y => ∑ j : Fin d, b j * y j
    laplacian (fun y => Real.exp (B y) * Real.cos (A y)) x =
      (∑ i : Fin d, (b i ^ 2 - a i ^ 2)) * (Real.exp (B x) * Real.cos (A x)) -
      (∑ i : Fin d, 2 * a i * b i) * (Real.exp (B x) * Real.sin (A x)) := by
  intro A B
  let f : Euc d → ℝ := fun y => Real.exp (B y) * Real.cos (A y)
  let LA : Euc d →L[ℝ] ℝ := ∑ j : Fin d, a j • EuclideanSpace.proj j
  let LB : Euc d →L[ℝ] ℝ := ∑ j : Fin d, b j • EuclideanSpace.proj j
  have hA : ∀ y, HasFDerivAt A LA y := fun y => linear_sum_hasFDerivAt a y
  have hB : ∀ y, HasFDerivAt B LB y := fun y => linear_sum_hasFDerivAt b y
  have hfirst : ∀ y : Euc d, ∀ i : Fin d,
      fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) =
        b i * (Real.exp (B y) * Real.cos (A y)) - a i * (Real.exp (B y) * Real.sin (A y)) := by
    intro y i
    have hexp : HasFDerivAt (fun z => Real.exp (B z)) (Real.exp (B y) • LB) y :=
      (Real.hasDerivAt_exp (B y)).comp_hasFDerivAt y (hB y)
    have hcos : HasFDerivAt (fun z => Real.cos (A z)) ((-Real.sin (A y)) • LA) y :=
      (Real.hasDerivAt_cos (A y)).comp_hasFDerivAt y (hA y)
    have hmul := hexp.mul hcos
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      LA, LB, linear_sum_eval_single]
    ring
  have hsecond : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      (b i ^ 2 - a i ^ 2) * (Real.exp (B x) * Real.cos (A x)) -
        (2 * a i * b i) * (Real.exp (B x) * Real.sin (A x)) := by
    intro i
    have hfun : (fun y : Euc d => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) =
        fun y => b i * (Real.exp (B y) * Real.cos (A y)) -
          a i * (Real.exp (B y) * Real.sin (A y)) := by
      ext y; exact hfirst y i
    rw [hfun]
    have hexp : HasFDerivAt (fun z => Real.exp (B z)) (Real.exp (B x) • LB) x :=
      (Real.hasDerivAt_exp (B x)).comp_hasFDerivAt x (hB x)
    have hcos : HasFDerivAt (fun z => Real.cos (A z)) ((-Real.sin (A x)) • LA) x :=
      (Real.hasDerivAt_cos (A x)).comp_hasFDerivAt x (hA x)
    have hsin : HasFDerivAt (fun z => Real.sin (A z)) ((Real.cos (A x)) • LA) x :=
      (Real.hasDerivAt_sin (A x)).comp_hasFDerivAt x (hA x)
    have htot := ((hexp.mul hcos).const_mul (b i)).sub ((hexp.mul hsin).const_mul (a i))
    rw [htot.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, LA, LB, linear_sum_eval_single]
    ring
  unfold laplacian
  have hsum :
      (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ))) =
      ∑ i : Fin d, ((b i ^ 2 - a i ^ 2) * (Real.exp (B x) * Real.cos (A x)) -
        (2 * a i * b i) * (Real.exp (B x) * Real.sin (A x))) :=
    Finset.sum_congr rfl fun i _ => hsecond i
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

private lemma neg_exp_sin_laplacian {d : ℕ} (a b : Fin d → ℝ) (x : Euc d) :
    let A : Euc d → ℝ := fun y => ∑ j : Fin d, a j * y j
    let B : Euc d → ℝ := fun y => ∑ j : Fin d, b j * y j
    laplacian (fun y => -(Real.exp (B y) * Real.sin (A y))) x =
      (∑ i : Fin d, (b i ^ 2 - a i ^ 2)) * (-(Real.exp (B x) * Real.sin (A x))) -
      (∑ i : Fin d, 2 * a i * b i) * (Real.exp (B x) * Real.cos (A x)) := by
  intro A B
  let f : Euc d → ℝ := fun y => -(Real.exp (B y) * Real.sin (A y))
  let LA : Euc d →L[ℝ] ℝ := ∑ j : Fin d, a j • EuclideanSpace.proj j
  let LB : Euc d →L[ℝ] ℝ := ∑ j : Fin d, b j • EuclideanSpace.proj j
  have hA : ∀ y, HasFDerivAt A LA y := fun y => linear_sum_hasFDerivAt a y
  have hB : ∀ y, HasFDerivAt B LB y := fun y => linear_sum_hasFDerivAt b y
  have hfirst : ∀ y : Euc d, ∀ i : Fin d,
      fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ)) =
        -(b i * (Real.exp (B y) * Real.sin (A y)) + a i * (Real.exp (B y) * Real.cos (A y))) := by
    intro y i
    have hexp : HasFDerivAt (fun z => Real.exp (B z)) (Real.exp (B y) • LB) y :=
      (Real.hasDerivAt_exp (B y)).comp_hasFDerivAt y (hB y)
    have hsin : HasFDerivAt (fun z => Real.sin (A z)) ((Real.cos (A y)) • LA) y :=
      (Real.hasDerivAt_sin (A y)).comp_hasFDerivAt y (hA y)
    have hmul := (hexp.mul hsin).neg
    rw [hmul.fderiv]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, LA, LB, linear_sum_eval_single]
    ring
  have hsecond : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      (b i ^ 2 - a i ^ 2) * (-(Real.exp (B x) * Real.sin (A x))) -
        (2 * a i * b i) * (Real.exp (B x) * Real.cos (A x)) := by
    intro i
    have hfun : (fun y : Euc d => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) =
        fun y => -(b i * (Real.exp (B y) * Real.sin (A y)) +
          a i * (Real.exp (B y) * Real.cos (A y))) := by
      ext y; exact hfirst y i
    rw [hfun]
    have hexp : HasFDerivAt (fun z => Real.exp (B z)) (Real.exp (B x) • LB) x :=
      (Real.hasDerivAt_exp (B x)).comp_hasFDerivAt x (hB x)
    have hcos : HasFDerivAt (fun z => Real.cos (A z)) ((-Real.sin (A x)) • LA) x :=
      (Real.hasDerivAt_cos (A x)).comp_hasFDerivAt x (hA x)
    have hsin : HasFDerivAt (fun z => Real.sin (A z)) ((Real.cos (A x)) • LA) x :=
      (Real.hasDerivAt_sin (A x)).comp_hasFDerivAt x (hA x)
    have htot := (((hexp.mul hsin).const_mul (b i)).add ((hexp.mul hcos).const_mul (a i))).neg
    rw [htot.fderiv]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, LA, LB, linear_sum_eval_single]
    ring
  unfold laplacian
  have hsum :
      (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ))) =
      ∑ i : Fin d, ((b i ^ 2 - a i ^ 2) * (-(Real.exp (B x) * Real.sin (A x))) -
        (2 * a i * b i) * (Real.exp (B x) * Real.cos (A x))) :=
    Finset.sum_congr rfl fun i _ => hsecond i
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

/--
**Unconditional Complexified Fourier–Laplace Sphere Vanishing
(`open_bounded_schiffer_implies_fourierLaplace_zero`)**:
For every dimension `d : ℕ` and every open bounded set `Ω ⊆ Euc d`, any Schiffer overdetermined
Neumann solution `(u, μ)` forces `fourierLaplaceChar Ω ζ = 0` for every complex vector
`ζ : Fin d → ℂ` on the complex quadric `∑ j : Fin d, (ζ j) ^ 2 = (μ : ℂ)`.
-/
theorem open_bounded_schiffer_implies_fourierLaplace_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : Euc d → ℝ} {μ : ℝ} (hsch : IsSchifferOverdetermined Ω u μ) :
    ∀ ζ : Fin d → ℂ, ∑ j : Fin d, (ζ j) ^ 2 = (μ : ℂ) →
      fourierLaplaceChar Ω ζ = 0 := by
  intro ζ hζ
  let a : Fin d → ℝ := fun j => (ζ j).re
  let b : Fin d → ℝ := fun j => (ζ j).im
  let A : Euc d → ℝ := fun x => ∑ j : Fin d, a j * x j
  let B : Euc d → ℝ := fun x => ∑ j : Fin d, b j * x j
  let w_re : Euc d → ℝ := fun x => Real.exp (B x) * Real.cos (A x)
  let w_im : Euc d → ℝ := fun x => -(Real.exp (B x) * Real.sin (A x))
  have hsum_re : ∑ i : Fin d, (b i ^ 2 - a i ^ 2) = -μ := by
    have hre := congrArg Complex.re hζ
    rw [Complex.re_sum, Complex.ofReal_re] at hre
    have hterm : ∑ i : Fin d, ((ζ i) ^ 2).re = ∑ i : Fin d, (a i ^ 2 - b i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, b, sq, Complex.mul_re]
    rw [hterm] at hre
    have hneg : ∑ i : Fin d, (b i ^ 2 - a i ^ 2) = -(∑ i : Fin d, (a i ^ 2 - b i ^ 2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hsum_im : ∑ i : Fin d, 2 * a i * b i = 0 := by
    have him := congrArg Complex.im hζ
    rw [Complex.im_sum, Complex.ofReal_im] at him
    have hterm : ∑ i : Fin d, ((ζ i) ^ 2).im = ∑ i : Fin d, 2 * a i * b i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, b, sq, Complex.mul_im]
      ring
    linarith
  have hw_re_c2 : ContDiff ℝ 2 w_re :=
    (Real.contDiff_exp.comp (contDiff_linear_sum b)).mul
      (Real.contDiff_cos.comp (contDiff_linear_sum a))
  have hw_im_c2 : ContDiff ℝ 2 w_im :=
    ((Real.contDiff_exp.comp (contDiff_linear_sum b)).mul
      (Real.contDiff_sin.comp (contDiff_linear_sum a))).neg
  have hw_re_helm : ∀ x ∈ Ω, laplacian w_re x + μ * w_re x = 0 := by
    intro x _
    have hlap := exp_cos_laplacian a b x
    dsimp only at hlap
    rw [hsum_re, hsum_im, zero_mul, sub_zero] at hlap
    change laplacian (fun y => Real.exp (B y) * Real.cos (A y)) x +
      μ * (Real.exp (B x) * Real.cos (A x)) = 0
    rw [hlap]
    ring
  have hw_im_helm : ∀ x ∈ Ω, laplacian w_im x + μ * w_im x = 0 := by
    intro x _
    have hlap := neg_exp_sin_laplacian a b x
    dsimp only at hlap
    rw [hsum_re, hsum_im, zero_mul, sub_zero] at hlap
    change laplacian (fun y => -(Real.exp (B y) * Real.sin (A y))) x +
      μ * (-(Real.exp (B x) * Real.sin (A x))) = 0
    rw [hlap]
    ring
  have hint_re : ∫ x in Ω, w_re x = 0 :=
    open_bounded_schiffer_integral_helmholtz_eq_zero hopen hbdd hsch hw_re_c2 hw_re_helm
  have hint_im : ∫ x in Ω, w_im x = 0 :=
    open_bounded_schiffer_integral_helmholtz_eq_zero hopen hbdd hsch hw_im_c2 hw_im_helm
  have hexp_split : ∀ x : Euc d,
      Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ)) =
        (w_re x : ℂ) + Complex.I * (w_im x : ℂ) := by
    intro x
    have harg : -Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ) =
        (B x : ℂ) + ((-(A x) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [re_neg_I_mul_sum_complex]
        simp [B, b]
      · rw [Finset.mul_sum, Complex.im_sum]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, Complex.ofReal_neg,
          Complex.neg_re, Complex.neg_im, neg_zero, A, a]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Complex.mul_re, Complex.mul_im]
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [w_re, w_im, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hint1 : IntegrableOn (fun x => (w_re x : ℂ)) Ω volume :=
    ((Complex.continuous_ofReal.comp hw_re_c2.continuous).continuousOn.integrableOn_compact
      hcomp).mono_set subset_closure
  have hint2 : IntegrableOn (fun x => Complex.I * (w_im x : ℂ)) Ω volume :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp hw_im_c2.continuous)).continuousOn.integrableOn_compact
      hcomp).mono_set subset_closure
  have hof1 : ∫ x in Ω, (w_re x : ℂ) = ((∫ x in Ω, w_re x : ℝ) : ℂ) := integral_ofReal
  have hof2 : ∫ x in Ω, (w_im x : ℂ) = ((∫ x in Ω, w_im x : ℝ) : ℂ) := integral_ofReal
  unfold fourierLaplaceChar
  have hfun : (fun x : Euc d => Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))) =
      fun x => (w_re x : ℂ) + Complex.I * (w_im x : ℂ) := funext hexp_split
  rw [hfun, integral_add hint1 hint2, hof1, integral_mul_left, hof2,
    hint_re, hint_im]
  simp

end ComplexLaplaceSphereVanishing

/-! ## Section 4: Complex Fourier-Division Bridge & Sharp 1-Hypothesis Closure of Part I Target 5 -/

section Target5Closure

private lemma continuous_laplacian_w8a {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) := by
  have heq : laplacian f = fun x => ∑ i : Fin d, eucPartial2 i f x := by ext x; rfl
  rw [heq]
  refine continuous_finset_sum Finset.univ fun i _ => ?_
  have h1 : ContDiff ℝ 1 (eucPartial1 i f) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := 1) (by norm_num))
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
    (h1.continuous_fderiv (by norm_num))

private lemma hasCompactSupport_laplacian_w8a {d : ℕ} {v : Euc d → ℝ}
    (hcs : HasCompactSupport v) :
    HasCompactSupport (laplacian v) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs ?_
  intro x hx
  by_contra hnot
  have hev : v =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_nmem_tsupport hy
  have hlap0 : laplacian v x = 0 := by
    unfold laplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    have hev1 : (fun y => fderiv ℝ v y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]
      simp [fderiv_const]
    rw [hev1.fderiv_eq]
    simp [fderiv_const]
  exact hx hlap0

/--
**Complex Fourier-Division to Real Schiffer Bridge (`complex_fourier_division_gives_schiffer_of_c2Domain`)**:
Let `d ≥ 1` and `Ω ⊆ Euc d` satisfy `IsC2Domain Ω`. Let `μ : ℂ` be ANY complex number (NOT
assumed real, positive, or nonzero!) and let `v : Euc d → ℂ` have globally `C²` real and imaginary
parts, vanish outside `closure Ω`, and satisfy the Paley–Wiener–Helmholtz Fourier quotient
`(μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * eucFourier v ξ = -fourierChar Ω ξ` for all `ξ : Euc d`.
Then:
1. `IsComplexInhomogeneousHelmholtz Ω v μ` holds unconditionally, and
2. by Williams (1976) (`williams_complex_helmholtz_gives_real_schiffer`), `μ.im = 0`, `0 < μ.re`,
   and `IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re`!
-/
theorem complex_fourier_division_gives_schiffer_of_c2Domain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} (hdom : IsC2Domain Ω)
    {v : Euc d → ℂ} {μ : ℂ}
    (hv_re : ContDiff ℝ 2 (fun x => (v x).re))
    (hv_im : ContDiff ℝ 2 (fun x => (v x).im))
    (hv_supp : ∀ x ∉ closure Ω, v x = 0)
    (hquot : ∀ ξ : Euc d,
      (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * eucFourier v ξ = -fourierChar Ω ξ) :
    IsComplexInhomogeneousHelmholtz Ω v μ ∧
    μ.im = 0 ∧
    0 < μ.re ∧
    IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re := by
  have hopen : IsOpen Ω := hdom.1.1
  have hne : Ω.Nonempty := hdom.1.2.1
  have hbdd : Bornology.IsBounded Ω := hdom.1.2.2.1
  have hreg : frontier Ω ⊆ closure (closure Ω)ᶜ :=
    isC2Boundary_frontier_subset_closure_compl_closure hdom.2
  let v_re : Euc d → ℝ := fun x => (v x).re
  let v_im : Euc d → ℝ := fun x => (v x).im
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hv_re_supp : ∀ x ∉ closure Ω, v_re x = 0 := fun x hx => by simp [v_re, hv_supp x hx]
  have hv_im_supp : ∀ x ∉ closure Ω, v_im x = 0 := fun x hx => by simp [v_im, hv_supp x hx]
  have hv_re_cs : HasCompactSupport v_re :=
    HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
      by_contra hnot; exact hx (hv_re_supp x hnot)
  have hv_im_cs : HasCompactSupport v_im :=
    HasCompactSupport.of_support_subset_isCompact hcomp fun x hx => by
      by_contra hnot; exact hx (hv_im_supp x hnot)
  have hlap_re_cs : HasCompactSupport (laplacian v_re) := hasCompactSupport_laplacian_w8a hv_re_cs
  have hlap_im_cs : HasCompactSupport (laplacian v_im) := hasCompactSupport_laplacian_w8a hv_im_cs
  have hv_re_int : Integrable v_re volume := hv_re.continuous.integrable_of_hasCompactSupport hv_re_cs
  have hv_im_int : Integrable v_im volume := hv_im.continuous.integrable_of_hasCompactSupport hv_im_cs
  have hlap_re_int : Integrable (laplacian v_re) volume :=
    (continuous_laplacian_w8a hv_re).integrable_of_hasCompactSupport hlap_re_cs
  have hlap_im_int : Integrable (laplacian v_im) volume :=
    (continuous_laplacian_w8a hv_im).integrable_of_hasCompactSupport hlap_im_cs
  have hv_int : Integrable v volume := by
    have hfun : v = fun x => (v_re x : ℂ) + Complex.I * (v_im x : ℂ) := by
      ext x; rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hfun]
    exact hv_re_int.ofReal.add (hv_im_int.ofReal.const_mul Complex.I)
  have hind_int : Integrable (Set.indicator Ω (fun _ : Euc d => (1 : ℂ))) volume := by
    rw [integrable_indicator_iff hopen.measurableSet]
    exact integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  let h : Euc d → ℂ := fun x =>
    ((laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ) + μ * v x) +
      Set.indicator Ω (fun _ => (1 : ℂ)) x
  have hh_int : Integrable h volume :=
    ((hlap_re_int.ofReal.add (hlap_im_int.ofReal.const_mul Complex.I)).add
      (hv_int.const_mul μ)).add hind_int
  have hh_hat : ∀ ξ : Euc d, eucFourier h ξ = 0 := by
    intro ξ
    have hexp_cont : Continuous (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))
    have hnorm_exp : ∀ x : Euc d, ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := fun x => by
      have heq : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    have hmul_int : ∀ {F : Euc d → ℂ}, Integrable F volume →
        Integrable (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * F x) volume :=
      fun {F} hF =>
        hF.norm.mono' (hexp_cont.aestronglyMeasurable.mul hF.aestronglyMeasurable)
          (Eventually.of_forall fun x => by rw [norm_mul, hnorm_exp x, one_mul])
    have heuc_v : eucFourier v ξ =
        eucFourier (fun x => (v_re x : ℂ)) ξ + Complex.I * eucFourier (fun x => (v_im x : ℂ)) ξ := by
      unfold eucFourier
      have hv_re_m : Integrable (fun x : Euc d =>
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (v_re x : ℂ)) volume :=
        hmul_int hv_re_int.ofReal
      have hv_im_m : Integrable (fun x : Euc d =>
          Complex.I * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (v_im x : ℂ))) volume :=
        (hmul_int hv_im_int.ofReal).const_mul Complex.I
      have hfun : (fun x => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * v x) =
          fun x => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (v_re x : ℂ) +
            Complex.I * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (v_im x : ℂ)) := by
        ext x
        have hvx : v x = (v_re x : ℂ) + Complex.I * (v_im x : ℂ) := by
          rw [mul_comm Complex.I, Complex.re_add_im]
        rw [hvx]; ring
      rw [hfun, integral_add hv_re_m hv_im_m, integral_mul_left]
    have hind_fourier :
        ∫ x : Euc d,
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x =
          fourierChar Ω ξ := by
      have hrew : (fun x : Euc d =>
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x) =
          Set.indicator Ω (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) := by
        ext x
        by_cases hx : x ∈ Ω
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_not_mem hx]
      rw [hrew, integral_indicator hopen.measurableSet]
      rfl
    have hfun : (fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * h x) =
        fun x =>
          ((Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_re x : ℂ) +
            Complex.I * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_im x : ℂ))) +
            μ * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * v x)) +
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x := by
      ext x
      dsimp only [h]
      ring
    have i1 : Integrable (fun x : Euc d =>
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_re x : ℂ)) volume :=
      hmul_int hlap_re_int.ofReal
    have i2 : Integrable (fun x : Euc d =>
        Complex.I * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_im x : ℂ))) volume :=
      (hmul_int hlap_im_int.ofReal).const_mul Complex.I
    have i12 : Integrable (fun x : Euc d =>
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_re x : ℂ) +
          Complex.I * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_im x : ℂ))) volume :=
      i1.add i2
    have i3 : Integrable (fun x : Euc d =>
        μ * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * v x)) volume :=
      (hmul_int hv_int).const_mul μ
    have i123 : Integrable (fun x : Euc d =>
        (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_re x : ℂ) +
          Complex.I * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (laplacian v_im x : ℂ))) +
          μ * (Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * v x)) volume :=
      i12.add i3
    have i4 : Integrable (fun x : Euc d =>
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * Set.indicator Ω (fun _ => (1 : ℂ)) x) volume :=
      hmul_int hind_int
    unfold eucFourier
    rw [hfun, integral_add i123 i4, integral_add i12 i3,
      integral_add i1 i2, integral_mul_left, integral_mul_left, hind_fourier]
    change eucFourier (fun x => (laplacian v_re x : ℂ)) ξ +
        Complex.I * eucFourier (fun x => (laplacian v_im x : ℂ)) ξ +
        μ * eucFourier v ξ + fourierChar Ω ξ = 0
    rw [eucFourier_laplacian_of_compactSupport hv_re hv_re_cs ξ,
      eucFourier_laplacian_of_compactSupport hv_im hv_im_cs ξ]
    have hcomb :
        -((‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v_re x : ℂ)) ξ +
          Complex.I * (-((‖ξ‖ ^ 2 : ℝ) : ℂ) * eucFourier (fun x => (v_im x : ℂ)) ξ) +
          μ * eucFourier v ξ =
        (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * eucFourier v ξ := by
      rw [heuc_v]
      ring
    rw [hcomb, hquot ξ, neg_add_cancel]
  -- `L¹` Fourier uniqueness forces `h = 0` a.e., hence the complex PDE holds pointwise on open `Ω`.
  have hh_ae : h =ᵐ[volume] 0 := l1_eucFourier_eq_zero_imp_ae_eq_zero hh_int hh_hat
  let g : Euc d → ℂ := fun x =>
    (laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ) + μ * v x + 1
  have hv_cont : Continuous v := by
    have hfun : v = fun x => (v_re x : ℂ) + Complex.I * (v_im x : ℂ) := by
      ext x; rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hfun]
    exact (Complex.continuous_ofReal.comp hv_re.continuous).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hv_im.continuous))
  have hg_cont : Continuous g :=
    (((Complex.continuous_ofReal.comp (continuous_laplacian_w8a hv_re)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_laplacian_w8a hv_im)))).add
      (continuous_const.mul hv_cont)).add continuous_const
  have hpde : ∀ x ∈ Ω,
      (laplacian v_re x : ℂ) + Complex.I * (laplacian v_im x : ℂ) + μ * v x = -1 := by
    intro x hx
    have hgx0 : g x = 0 := by
      by_contra hne0
      have hopen_nz : IsOpen (Ω ∩ {y : Euc d | g y ≠ 0}) :=
        hopen.inter (isOpen_ne.preimage hg_cont)
      have hpos : 0 < volume (Ω ∩ {y : Euc d | g y ≠ 0}) :=
        hopen_nz.measure_pos volume ⟨x, hx, hne0⟩
      have hsub : Ω ∩ {y : Euc d | g y ≠ 0} ⊆ {y : Euc d | h y ≠ 0} := by
        intro y ⟨hyΩ, hgy⟩
        simpa [h, g, Set.indicator_of_mem hyΩ] using hgy
      have hnull : volume {y : Euc d | h y ≠ 0} = 0 := ae_iff.mp hh_ae
      have hle : volume (Ω ∩ {y : Euc d | g y ≠ 0}) ≤ 0 := hnull ▸ measure_mono hsub
      exact not_lt_of_ge hle hpos
    dsimp only [g] at hgx0
    exact eq_neg_of_add_eq_zero_left hgx0
  -- Boundary values and closure gradients vanish on `frontier Ω` via `frontier Ω ⊆ closure (closure Ω)ᶜ`.
  have hv_val : ∀ x ∈ frontier Ω, v x = 0 := by
    intro x hx
    have hsub : (closure Ω)ᶜ ⊆ {y : Euc d | v y = 0} := fun y hy => hv_supp y hy
    exact closure_minimal hsub (isClosed_eq hv_cont continuous_const) (hreg hx)
  have hgrad_zero_of_c2 : ∀ {f : Euc d → ℝ}, ContDiff ℝ 2 f → (∀ x ∉ closure Ω, f x = 0) →
      ∀ x ∈ frontier Ω, HasFDerivWithinAt f (0 : Euc d →L[ℝ] ℝ) (closure Ω) x := by
    intro f hf hf_supp x hx
    have hsub : (closure Ω)ᶜ ⊆ {y : Euc d | fderiv ℝ f y = 0} := by
      intro y hy
      have hev : f =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
        exact hf_supp z hz
      change fderiv ℝ f y = 0
      rw [hev.fderiv_eq]
      simp [fderiv_const]
    have hclosed : IsClosed {y : Euc d | fderiv ℝ f y = 0} :=
      isClosed_eq (hf.continuous_fderiv (by norm_num)) continuous_const
    have hfd0 : fderiv ℝ f x = 0 := closure_minimal hsub hclosed (hreg hx)
    have hhat : HasFDerivAt f 0 x := hfd0 ▸ (hf.differentiable (by norm_num) x).hasFDerivAt
    exact hhat.hasFDerivWithinAt
  have hcomplex : IsComplexInhomogeneousHelmholtz Ω v μ :=
    ⟨hv_re.contDiffOn, hv_im.contDiffOn, hpde, hv_val,
      fun x hx => ⟨hgrad_zero_of_c2 hv_re hv_re_supp x hx, hgrad_zero_of_c2 hv_im hv_im_supp x hx⟩⟩
  rcases williams_complex_helmholtz_gives_real_schiffer hd hopen hne hbdd hcomplex with
    ⟨him0, hre_pos, hsch⟩
  exact ⟨hcomplex, him0, hre_pos, hsch⟩

/--
**Sharp 1-Hypothesis Closure of Part I Target 5 via BST–Williams Complex Helmholtz
(`target5_full_equivalence_of_bst_williams_reverse`)**:
Combines Wave 7A's unconditional forward theorem (`target5_forward_isC2Domain`) and Williams
(1976) (`williams_complex_helmholtz_gives_real_schiffer`) with the single cleanly isolated reverse
BST–Hörmander–Schauder hypothesis (producing ANY complex `μ : ℂ` and `v : Euc d → ℂ` solving
`IsComplexInhomogeneousHelmholtz Ω v μ`) to discharge the complete
`ChallengeSpecs.Target_SchifferPompeiuEquivalence d hd`.
-/
theorem target5_full_equivalence_of_bst_williams_reverse (d : ℕ) (hd : 2 ≤ d)
    (hrev : ∀ Ω : Set (Euc d), IsC2Domain Ω → ¬ HasPompeiuProperty Ω →
      ∃ (v : Euc d → ℂ) (μ : ℂ), IsComplexInhomogeneousHelmholtz Ω v μ) :
    ChallengeSpecs.Target_SchifferPompeiuEquivalence d hd := by
  intro Ω hdom
  constructor
  · intro hnotpomp
    rcases hrev Ω hdom hnotpomp with ⟨v, μ, hv⟩
    rcases williams_complex_helmholtz_gives_real_schiffer (by omega)
        hdom.1.1 hdom.1.2.1 hdom.1.2.2.1 hv with ⟨_, _, hsch⟩
    exact ⟨fun x => 1 + μ.re * (v x).re, μ.re, hsch⟩
  · exact target5_forward_isC2Domain d hd Ω hdom

/--
**Sharp 1-Hypothesis Closure of Part I Target 5 via Complex Fourier Division
(`target5_full_equivalence_of_complex_fourier_division`)**:
Combines `target5_forward_isC2Domain` and `complex_fourier_division_gives_schiffer_of_c2Domain`
with the single Paley–Wiener–Hörmander–Schauder complex Fourier-quotient hypothesis to discharge
the complete `ChallengeSpecs.Target_SchifferPompeiuEquivalence d hd`.
-/
theorem target5_full_equivalence_of_complex_fourier_division (d : ℕ) (hd : 2 ≤ d)
    (hdiv : ∀ Ω : Set (Euc d), IsC2Domain Ω → ¬ HasPompeiuProperty Ω →
      ∃ (v : Euc d → ℂ) (μ : ℂ),
        ContDiff ℝ 2 (fun x => (v x).re) ∧
        ContDiff ℝ 2 (fun x => (v x).im) ∧
        (∀ x ∉ closure Ω, v x = 0) ∧
        (∀ ξ : Euc d, (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * eucFourier v ξ = -fourierChar Ω ξ)) :
    ChallengeSpecs.Target_SchifferPompeiuEquivalence d hd := by
  intro Ω hdom
  constructor
  · intro hnotpomp
    rcases hdiv Ω hdom hnotpomp with ⟨v, μ, hv_re, hv_im, hv_supp, hquot⟩
    rcases complex_fourier_division_gives_schiffer_of_c2Domain (by omega)
        hdom hv_re hv_im hv_supp hquot with ⟨_, _, _, hsch⟩
    exact ⟨fun x => 1 + μ.re * (v x).re, μ.re, hsch⟩
  · exact target5_forward_isC2Domain d hd Ω hdom

end Target5Closure

end PompeiuMathlib
