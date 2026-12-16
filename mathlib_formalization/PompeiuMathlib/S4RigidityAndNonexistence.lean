import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S4Target6MeasurePompeiu
import PompeiuMathlib.S4ConvexGreenAndHighDimWitness
import PompeiuMathlib.S4GeneralGreenAndTarget2To1
import PompeiuMathlib.S4HighDimSpectralAndPohozaev
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# S4 Module: All-Dimensional Pompeiu / Schiffer Rigidity & Nonexistence Theorems
# (Open Hyperrectangles, Non-Spherical Ellipsoids, and Universal Eigenvalue / Oscillation / Orthogonality Bounds)

This module proves unconditional classical Pompeiu–Schiffer rigidity and universal spectral
consequences in **every** dimension `d ≥ 2` directly over Mathlib's genuine `Euc d = EuclideanSpace ℝ (Fin d)`,
`MeasureTheory.volume`, Bochner integrals `∫`, and Fréchet derivatives `fderiv` (with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`s, and ZERO compiler warnings).

## Main Pillars

1. **All-Dimensional Open Hyperrectangles / Boxes Admit NO Schiffer Overdetermined Solution
   (`openBox`, `fourierChar_openBox`, `openBox_fourierChar_not_zero_on_sphere`,
   `hyperrectangle_no_schiffer`, `unitSquare_no_schiffer`)**:
   - Defines `openBox a b = {x : Euc d | ∀ i, a i < x i ∧ x i < b i}` and proves it is open,
     bounded, and nonempty whenever `∀ i, a i < b i`.
   - Proves the exact Fubini product formula
     `fourierChar (openBox a b) ξ = ∏ i : Fin d, ∫ t in Set.Ioo (a i) (b i), Complex.exp (-I * ξ_i * t)`.
   - Evaluates the 1D box integral explicitly (`b - a ≠ 0` for `ξ_i = 0`, and
     `(exp(-I ξ_i a) - exp(-I ξ_i b)) / (I ξ_i)` for `ξ_i ≠ 0`, vanishing iff
     `sin(ξ_i (b_i - a_i) / 2) = 0` iff `∃ k : ℤ, ξ_i (b_i - a_i) = 2 k π`).
   - Proves `openBox_fourierChar_not_zero_on_sphere`: for every `d ≥ 2`, `∀ i, a i < b i`, and
     `μ > 0`, there exists `ξ : Euc d` with `‖ξ‖ ^ 2 = μ` and `fourierChar (openBox a b) ξ ≠ 0`.
   - Deduces via `open_bounded_schiffer_implies_fourierChar_sphere_zero` that NO open
     hyperrectangle in any dimension `d ≥ 2` (in particular the 2D unit square `(0, 1)²`) admits a
     Schiffer overdetermined eigenfunction (`hyperrectangle_no_schiffer`, `unitSquare_no_schiffer`).

2. **All-Dimensional Non-Spherical Ellipsoids: `IsC2Domain` + `¬ CongruentToBall` + NO Schiffer
   Eigenfunction (`openEllipsoid`, `openEllipsoid_isC2Domain`, `openEllipsoid_not_congruentToBall`,
   `fourierChar_unitBall_radial`, `fourierChar_openEllipsoid_eq`,
   `openEllipsoid_fourierChar_not_zero_on_sphere`, `ellipsoid_no_schiffer`)**:
   - Defines `openEllipsoid r = {x : Euc d | ∑ i, (x i / r i) ^ 2 < 1}` for positive semi-axes
     `∀ i, 0 < r i`, together with the diagonal scaling isomorphism `diagScale r hr : Euc d ≃L[ℝ] Euc d`.
   - Proves `openEllipsoid_isC2Domain` (every clause of `IsC2Domain`, including connected exterior
     in every `d ≥ 2` by transport from `unitBall_isC2Domain` and global `C^∞` defining function
     `g(x) = ∑ i, (x i / r i) ^ 2 - 1`) and `openEllipsoid_not_congruentToBall` whenever
     `∃ i j, r i ≠ r j`.
   - Proves radial invariance `fourierChar_unitBall_radial` via explicit Householder reflections
     in every dimension `d`, and the exact Jacobian scaling identity
     `fourierChar_openEllipsoid_eq` (`|det D_r| = ∏ i, r i`).
   - Implements the classic 6-line `n`D ellipsoid rigidity proof (Monograph §4.2): if
     `fourierChar (openEllipsoid r)` vanished on `‖ξ‖² = μ`, IVT along a 2-plane of unequal axes
     plus `fourierChar_unitBall_radial` would force the entire holomorphic ray function
     `fourierCharRay (Metric.ball 0 1) e₀` to vanish on a nondegenerate real interval, hence
     identically zero by the complex identity theorem, contradicting `Vol(B_1) > 0`.
   - Deduces `ellipsoid_no_schiffer`: every non-spherical ellipsoid in every dimension `d ≥ 2` is a
     `C²` domain not congruent to a ball that admits NO Schiffer overdetermined eigenfunction.

3. **Universal Schiffer Eigenvalue Bounds, Sign Change / Oscillation & `L²` Orthogonality
   (`schiffer_volume_times_sup_grad_sq_lower_bound`, `schiffer_exists_neg`,
   `schiffer_oscillation_ge_one`, `schiffer_l2_orthogonality_distinct_eigenvalues`)**:
   - From `schiffer_exact_rayleigh_norm_energy` (`S4HighDimSpectralAndPohozaev`), every Schiffer
     solution on an open bounded nonempty `Ω ⊆ Euc d` satisfies
     `∃ x ∈ Ω, ((d : ℝ) / 2) * μ ≤ ‖fderiv ℝ u x‖ ^ 2`.
   - For every `d ≥ 1` and open bounded nonempty `Ω ⊆ Euc d`, every Schiffer eigenfunction takes
     strictly negative values inside `Ω` (`∃ x ∈ Ω, u x < 0`) and achieves strict oscillation
     `1 < sSup (u '' Ω) - sInf (u '' Ω)`.
   - For every dimension `d : ℕ` and every open bounded `Ω ⊆ Euc d`, Schiffer eigenfunctions
     corresponding to distinct eigenvalues `μ₁ ≠ μ₂` are `L²(Ω)`-orthogonal:
     `∫ x in Ω, u₁ x * u₂ x = 0`.

## References
- L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  Ann. Inst. Fourier 23(3) (1973), 125–154.
- S. A. Williams, *A partial solution of the Pompeiu problem*,
  Math. Ann. 223 (1976), 183–190; *Analyticity of the boundary for Lipschitz domains without the
  Pompeiu property*, Indiana Univ. Math. J. 30 (1981), 357–369.
- C. A. Berenstein, *An inverse spectral theorem and its relation to the Pompeiu problem*,
  J. Analyse Math. 37 (1980), 128–144.
- N. Garofalo, F. Segàla, *New results on the Pompeiu problem*,
  Trans. Amer. Math. Soc. 325 (1991), 273–286 (and preprint 1990).
- Monograph §4.2 (6-line `n`D ellipsoid rigidity via entire ray analyticity and radial symmetry).

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: All-Dimensional Open Hyperrectangles & Nonexistence of Schiffer Solutions -/

section OpenHyperrectangles

/-- Open axis-aligned hyperrectangle (box) `∏_{i=1}^d (a_i, b_i)` in `Euc d`. -/
def openBox {d : ℕ} (a b : Fin d → ℝ) : Set (Euc d) :=
  {x : Euc d | ∀ i : Fin d, a i < x i ∧ x i < b i}

/-- Every open hyperrectangle `openBox a b` is open in `Euc d`. -/
theorem openBox_isOpen {d : ℕ} (a b : Fin d → ℝ) : IsOpen (openBox a b) := by
  have heq : openBox a b = ⋂ i : Fin d, (fun x : Euc d => x i) ⁻¹' Set.Ioo (a i) (b i) := by
    ext x
    simp [openBox, Set.mem_Ioo]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

/-- Every open hyperrectangle `openBox a b` is bounded in `Euc d`. -/
theorem openBox_isBounded {d : ℕ} (a b : Fin d → ℝ) : Bornology.IsBounded (openBox a b) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc d)]
  refine ⟨Real.sqrt (∑ i : Fin d, (|a i| + |b i|) ^ 2), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum_nn : 0 ≤ ∑ i : Fin d, (|a i| + |b i|) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ ∑ i : Fin d, (|a i| + |b i|) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hx i
    have habs : |x i| ≤ |a i| + |b i| := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (a i), abs_nonneg (b i)]
      · linarith [le_abs_self (b i), abs_nonneg (a i)]
    have hpow := pow_le_pow_left₀ (abs_nonneg (x i)) habs 2
    simpa [Real.norm_eq_abs] using hpow
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x)] at hsqrt

/-- An open hyperrectangle `openBox a b` is nonempty whenever `a i < b i` for every coordinate. -/
theorem openBox_nonempty {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) :
    (openBox a b).Nonempty := by
  refine ⟨(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (a i + b i) / 2), fun i => ?_⟩
  change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
  constructor <;> linarith [hab i]

private lemma setIntegral_pi_prod_complex :
    ∀ {d : ℕ} (s : Fin d → Set ℝ) (f : Fin d → ℝ → ℂ),
      ∫ x in Set.univ.pi s, (∏ i : Fin d, f i (x i)) = ∏ i : Fin d, ∫ t in s i, f i t
  | 0, s, f => by
    have hpi : Set.univ.pi s = (Set.univ : Set (Fin 0 → ℝ)) := by
      ext x
      simp
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]
      simp
    rw [hpi]
    simp [setIntegral_const, hvol]
  | n + 1, s, f => by
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have himg : e '' Set.univ.pi s = s 0 ×ˢ Set.univ.pi (fun j : Fin n => s j.succ) := by
      ext ⟨t, y⟩
      simp only [Set.mem_image, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have h0 : x 0 = t := by
          have := congrArg Prod.fst hxy
          simpa [e] using this
        have hsuc : ∀ j : Fin n, x j.succ = y j := by
          intro j
          have := congrArg (fun p : ℝ × (Fin n → ℝ) => p.2 j) hxy
          simpa [e, Fin.succAbove_zero] using this
        exact ⟨h0 ▸ hx 0, fun j => hsuc j ▸ hx j.succ⟩
      · rintro ⟨ht, hy⟩
        refine ⟨e.symm (t, y), ?_, e.apply_symm_apply (t, y)⟩
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa [e] using ht
        · intro j
          simpa [e, Fin.succAbove_zero] using hy j
    have hpull :=
      hmp.setIntegral_image_emb e.measurableEmbedding
        (fun p : ℝ × (Fin n → ℝ) => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j))
        (Set.univ.pi s)
    have hcomp :
        (fun x : Fin (n + 1) → ℝ =>
          f 0 (e x).1 * ∏ j : Fin n, f j.succ ((e x).2 j)) =
        fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f i (x i) := by
      ext x
      rw [Fin.prod_univ_succ]
      rfl
    rw [himg, hcomp] at hpull
    rw [← hpull,
      MeasureTheory.setIntegral_prod_mul (f 0) (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j))
        (s 0) (Set.univ.pi (fun j : Fin n => s j.succ)),
      setIntegral_pi_prod_complex (fun j : Fin n => s j.succ) (fun j : Fin n => f j.succ),
      Fin.prod_univ_succ]

/--
**Exact Product Formula for `fourierChar (openBox a b)`**:
For every dimension `d : ℕ`, every box `openBox a b ⊆ Euc d`, and every frequency `ξ : Euc d`:
`fourierChar (openBox a b) ξ = ∏ i : Fin d, ∫ t in Set.Ioo (a i) (b i), exp(-i * ξ_i * t)`.
-/
theorem fourierChar_openBox {d : ℕ} (a b : Fin d → ℝ) (ξ : Euc d) :
    fourierChar (openBox a b) ξ =
      ∏ i : Fin d, ∫ t in Set.Ioo (a i) (b i), Complex.exp (-Complex.I * ((ξ i * t : ℝ) : ℂ)) := by
  unfold fourierChar
  let e := EuclideanSpace.measurableEquiv (Fin d)
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin d)
  have himg : e '' openBox a b = Set.univ.pi (fun i : Fin d => Set.Ioo (a i) (b i)) := by
    ext y
    simp only [Set.mem_image, openBox, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Ioo]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      exact hx i
    · intro hy
      exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
  have hpull :=
    hmp.setIntegral_image_emb e.measurableEmbedding
      (fun y : Fin d → ℝ => ∏ i : Fin d, Complex.exp (-Complex.I * ((ξ i * y i : ℝ) : ℂ)))
      (openBox a b)
  have hcomp :
      (fun x : Euc d => ∏ i : Fin d, Complex.exp (-Complex.I * ((ξ i * (e x) i : ℝ) : ℂ))) =
      fun x : Euc d => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
    ext x
    rw [← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    rw [PiLp.inner_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    norm_cast
  rw [himg, hcomp] at hpull
  rw [← hpull]
  exact setIntegral_pi_prod_complex
    (fun i : Fin d => Set.Ioo (a i) (b i))
    (fun i t => Complex.exp (-Complex.I * ((ξ i * t : ℝ) : ℂ)))

/-- Explicit 1D box integral at frequency `0`: `∫ t in Ioo a b, exp(0) = b - a`. -/
theorem integral_Ioo_cexp_zero {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Ioo a b, Complex.exp (-Complex.I * (((0 : ℝ) * t : ℝ) : ℂ)) = ((b - a : ℝ) : ℂ) := by
  simp [setIntegral_const, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Explicit 1D box integral at nonzero frequency `s ≠ 0`:
    `∫ t in Ioo a b, exp(-i s t) = (exp(-i s a) - exp(-i s b)) / (i s)`. -/
theorem integral_Ioo_cexp_ne_zero {a b s : ℝ} (hab : a ≤ b) (hs : s ≠ 0) :
    ∫ t in Set.Ioo a b, Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ)) =
      (Complex.exp (-Complex.I * ((s * a : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((s * b : ℝ) : ℂ))) / (Complex.I * (s : ℂ)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  have hcs : (-Complex.I * (s : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs)
  have his : Complex.I * (s : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs)
  let F : ℝ → ℂ := fun t => Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ)) / (-Complex.I * (s : ℂ))
  have hF_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ))) t := by
    intro t _
    have hofReal : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := by
      simpa using Complex.ofRealCLM.hasDerivAt (x := t)
    have harg : HasDerivAt (fun u : ℝ => -Complex.I * ((s * u : ℝ) : ℂ))
        (-Complex.I * (s : ℂ)) t := by
      have h1 : (fun u : ℝ => -Complex.I * ((s * u : ℝ) : ℂ)) =
          fun u : ℝ => (-Complex.I * (s : ℂ)) * (u : ℂ) := by
        ext u
        push_cast
        ring
      rw [h1]
      simpa using hofReal.const_mul (-Complex.I * (s : ℂ))
    have hexp := harg.cexp
    have hdiv := hexp.div_const (-Complex.I * (s : ℂ))
    convert hdiv using 1
    field_simp [his]
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ))) volume a b :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp only [F]
  field_simp [hcs, his]
  ring

/-- Vanishing characterization of the 1D box Fourier factor (integer-multiple form):
    for `a < b` and `s ≠ 0`, `∫ t in Ioo a b, exp(-i s t) = 0 ↔ ∃ k : ℤ, s * (b - a) = 2 k π`. -/
theorem integral_Ioo_cexp_eq_zero_iff_exists_int {a b s : ℝ} (hab : a < b) (hs : s ≠ 0) :
    (∫ t in Set.Ioo a b, Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ))) = 0 ↔
      ∃ k : ℤ, s * (b - a) = 2 * (k : ℝ) * Real.pi := by
  rw [integral_Ioo_cexp_ne_zero hab.le hs]
  have his : Complex.I * (s : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hs)
  rw [div_eq_zero_iff]
  simp only [his, or_false, sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, neg_zero, zero_sub,
      add_zero, sub_zero, mul_zero, mul_one] at him
    have him' : -(s * a) = -(s * b) + (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] using congrArg Complex.im hk
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
    · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
      linarith

/-- Vanishing characterization of the 1D box Fourier factor (sine form):
    for `a < b` and `s ≠ 0`, `∫ t in Ioo a b, exp(-i s t) = 0 ↔ sin(s * (b - a) / 2) = 0`. -/
theorem integral_Ioo_cexp_eq_zero_iff {a b s : ℝ} (hab : a < b) (hs : s ≠ 0) :
    (∫ t in Set.Ioo a b, Complex.exp (-Complex.I * ((s * t : ℝ) : ℂ))) = 0 ↔
      Real.sin (s * (b - a) / 2) = 0 := by
  rw [integral_Ioo_cexp_eq_zero_iff_exists_int hab hs, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith⟩

/--
**Non-Vanishing of `fourierChar (openBox a b)` on Every Positive Sphere (`d ≥ 2`)**:
For every dimension `d ≥ 2`, every open box `openBox a b` with `∀ i, a i < b i`, and every
`μ > 0`, there exists a frequency vector `ξ : Euc d` with `‖ξ‖ ^ 2 = μ` and
`fourierChar (openBox a b) ξ ≠ 0`.
-/
theorem openBox_fourierChar_not_zero_on_sphere {d : ℕ} (hd : 2 ≤ d)
    {a b : Fin d → ℝ} (hab : ∀ i : Fin d, a i < b i) {μ : ℝ} (hμ : 0 < μ) :
    ∃ ξ : Euc d, ‖ξ‖ ^ 2 = μ ∧ fourierChar (openBox a b) ξ ≠ 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  set rμ : ℝ := Real.sqrt μ
  have hrμ_pos : 0 < rμ := Real.sqrt_pos.mpr hμ
  set c₀ : ℝ := rμ * (b i₀ - a i₀)
  set c₁ : ℝ := rμ * (b i₁ - a i₁)
  have hc₀_pos : 0 < c₀ := mul_pos hrμ_pos (sub_pos.mpr (hab i₀))
  have hc₁_pos : 0 < c₁ := mul_pos hrμ_pos (sub_pos.mpr (hab i₁))
  -- Choose δ ∈ (0, π/4] small enough so that c₁ * δ ≤ π, guaranteeing sin(c₁ sin θ / 2) > 0 on (0, δ).
  set δ : ℝ := min (Real.pi / 4) (Real.pi / c₁)
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos Real.pi_pos hc₁_pos)
  have hδ_le_pi4 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le_div : δ ≤ Real.pi / c₁ := min_le_right _ _
  have hcos_lt : Real.cos δ < Real.cos 0 := by
    refine Real.strictAntiOn_cos ?_ ?_ hδ_pos
    · exact ⟨le_rfl, Real.pi_pos.le⟩
    · exact ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩
  rw [Real.cos_zero] at hcos_lt
  set u : ℝ := c₀ * Real.cos δ / 2
  set v : ℝ := c₀ / 2
  have huv : u < v := by
    dsimp only [u, v]
    have h1 : c₀ * Real.cos δ < c₀ * 1 := mul_lt_mul_of_pos_left hcos_lt hc₀_pos
    linarith
  -- Find y ∈ (u, v) with Real.sin y ≠ 0.
  have hex_y : ∃ y ∈ Set.Ioo u v, Real.sin y ≠ 0 := by
    set m : ℝ := (u + v) / 2
    by_cases hsm : Real.sin m ≠ 0
    · exact ⟨m, ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩, hsm⟩
    · push_neg at hsm
      set t : ℝ := min ((v - u) / 4) (Real.pi / 4)
      have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
      have ht_lt_pi : t < Real.pi :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
      have ht_le_quarter : t ≤ (v - u) / 4 := min_le_left _ _
      refine ⟨m + t, ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩, ?_⟩
      rw [Real.sin_add, hsm, zero_mul, zero_add]
      have hcos_ne : Real.cos m ≠ 0 := by
        intro hcm
        have hsq := Real.sin_sq_add_cos_sq m
        rw [hsm, hcm] at hsq
        norm_num at hsq
      have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt_pi).ne'
      exact mul_ne_zero hcos_ne hsin_ne
  rcases hex_y with ⟨y, ⟨hy_gt, hy_lt⟩, hsin_y_ne⟩
  -- Pull y back to θ ∈ (0, δ) along the continuous function θ ↦ c₀ * cos θ / 2 via IVT.
  let g : ℝ → ℝ := fun θ => c₀ * Real.cos θ / 2
  have hg_cont : ContinuousOn g (Set.Icc 0 δ) :=
    ((continuous_const.mul Real.continuous_cos).div_const 2).continuousOn
  have hg_0 : g 0 = v := by simp [g, v]
  have hg_δ : g δ = u := rfl
  rcases intermediate_value_Icc' hδ_pos.le hg_cont
      (by rw [hg_δ, hg_0]; exact ⟨hy_gt.le, hy_lt.le⟩) with ⟨θ, hθ_icc, hθ_eq⟩
  have hθ_pos : 0 < θ := by
    refine lt_of_le_of_ne hθ_icc.1 ?_
    intro h0
    rw [← h0, hg_0] at hθ_eq
    linarith
  have hθ_lt_δ : θ < δ := by
    refine lt_of_le_of_ne hθ_icc.2 ?_
    intro h1
    rw [h1, hg_δ] at hθ_eq
    linarith
  have hθ_lt_pi2 : θ < Real.pi / 2 := lt_of_lt_of_le hθ_lt_δ (by linarith [Real.pi_pos])
  have hsin_θ_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos (lt_trans hθ_lt_pi2 (by linarith [Real.pi_pos]))
  have hcos_θ_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
  -- Construct ξ on the sphere ‖ξ‖² = μ supported on coordinates {i₀, i₁}.
  let ξ : Euc d :=
    (rμ * Real.cos θ) • EuclideanSpace.single i₀ (1 : ℝ) +
    (rμ * Real.sin θ) • EuclideanSpace.single i₁ (1 : ℝ)
  have hξ_i₀ : ξ i₀ = rμ * Real.cos θ := by
    change (rμ * Real.cos θ) * (EuclideanSpace.single i₀ (1 : ℝ)) i₀ +
      (rμ * Real.sin θ) * (EuclideanSpace.single i₁ (1 : ℝ)) i₀ = rμ * Real.cos θ
    simp [EuclideanSpace.single_apply, hi01]
  have hξ_i₁ : ξ i₁ = rμ * Real.sin θ := by
    change (rμ * Real.cos θ) * (EuclideanSpace.single i₀ (1 : ℝ)) i₁ +
      (rμ * Real.sin θ) * (EuclideanSpace.single i₁ (1 : ℝ)) i₁ = rμ * Real.sin θ
    simp [EuclideanSpace.single_apply, hi01.symm]
  have hξ_other : ∀ j : Fin d, j ≠ i₀ → j ≠ i₁ → ξ j = 0 := by
    intro j hj0 hj1
    change (rμ * Real.cos θ) * (EuclideanSpace.single i₀ (1 : ℝ)) j +
      (rμ * Real.sin θ) * (EuclideanSpace.single i₁ (1 : ℝ)) j = 0
    simp [EuclideanSpace.single_apply, hj0, hj1]
  have hξ_norm_sq : ‖ξ‖ ^ 2 = μ := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    have hsum : ∑ j : Fin d, ‖ξ j‖ ^ 2 = (ξ i₀) ^ 2 + (ξ i₁) ^ 2 := by
      have hrew : ∀ j : Fin d, ‖ξ j‖ ^ 2 = (ξ j) ^ 2 := fun j => by
        rw [Real.norm_eq_abs, sq_abs]
      simp_rw [hrew]
      rw [← Finset.sum_subset (s₁ := ({i₀, i₁} : Finset (Fin d))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hi01]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        rw [hξ_other j hjnot.1 hjnot.2, zero_pow two_ne_zero]
    rw [hsum, hξ_i₀, hξ_i₁]
    have htrig := Real.cos_sq_add_sin_sq θ
    have hrμ_sq : rμ ^ 2 = μ := Real.sq_sqrt hμ.le
    calc
      (rμ * Real.cos θ) ^ 2 + (rμ * Real.sin θ) ^ 2
          = rμ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = μ * 1 := by rw [hrμ_sq, htrig]
      _ = μ := mul_one μ
  refine ⟨ξ, hξ_norm_sq, ?_⟩
  rw [fourierChar_openBox]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  by_cases hj0 : j = i₀
  · subst hj0
    have hs0 : ξ i₀ ≠ 0 := by
      rw [hξ_i₀]
      exact (mul_pos hrμ_pos hcos_θ_pos).ne'
    rw [ne_eq, integral_Ioo_cexp_eq_zero_iff (hab i₀) hs0, hξ_i₀]
    have harg_eq : rμ * Real.cos θ * (b i₀ - a i₀) / 2 = y := by
      calc
        rμ * Real.cos θ * (b i₀ - a i₀) / 2 = c₀ * Real.cos θ / 2 := by dsimp only [c₀]; ring
        _ = g θ := rfl
        _ = y := hθ_eq
    rwa [harg_eq]
  · by_cases hj1 : j = i₁
    · subst hj1
      have hs1 : ξ i₁ ≠ 0 := by
        rw [hξ_i₁]
        exact (mul_pos hrμ_pos hsin_θ_pos).ne'
      rw [ne_eq, integral_Ioo_cexp_eq_zero_iff (hab i₁) hs1, hξ_i₁]
      have hsin_lt_θ : Real.sin θ < θ := Real.sin_lt hθ_pos
      have harg_pos : 0 < rμ * Real.sin θ * (b i₁ - a i₁) / 2 := by
        have h1 : 0 < rμ * Real.sin θ := mul_pos hrμ_pos hsin_θ_pos
        have h2 : 0 < b i₁ - a i₁ := sub_pos.mpr (hab i₁)
        positivity
      have harg_lt_pi : rμ * Real.sin θ * (b i₁ - a i₁) / 2 < Real.pi := by
        have hmul : c₁ * δ ≤ Real.pi := by
          calc
            c₁ * δ ≤ c₁ * (Real.pi / c₁) := mul_le_mul_of_nonneg_left hδ_le_div hc₁_pos.le
            _ = Real.pi := mul_div_cancel₀ Real.pi hc₁_pos.ne'
        have hsin_lt_δ : Real.sin θ < δ := lt_trans hsin_lt_θ hθ_lt_δ
        have hprod : c₁ * Real.sin θ < Real.pi :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hsin_lt_δ hc₁_pos) hmul
        have heq : rμ * Real.sin θ * (b i₁ - a i₁) = c₁ * Real.sin θ := by
          dsimp only [c₁]; ring
        rw [heq]
        linarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt_pi).ne'
    · rw [hξ_other j hj0 hj1, integral_Ioo_cexp_zero (hab j).le]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hab j)).ne'

/--
**All-Dimensional Hyperrectangle Nonexistence Theorem (`hyperrectangle_no_schiffer`)**:
In EVERY dimension `d ≥ 2`, NO open hyperrectangle `openBox a b` (`∀ i, a i < b i`) admits a
solution `(u, μ)` to the Schiffer overdetermined Neumann eigenvalue problem.
-/
theorem hyperrectangle_no_schiffer {d : ℕ} (hd : 2 ≤ d) {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, a i < b i) :
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined (openBox a b) u μ := by
  rintro ⟨u, μ, hsch⟩
  have hsphere := open_bounded_schiffer_implies_fourierChar_sphere_zero
    (openBox_isOpen a b) (openBox_isBounded a b) hsch
  rcases openBox_fourierChar_not_zero_on_sphere hd hab hsch.1 with ⟨ξ, hξ_norm, hξ_ne⟩
  exact hξ_ne (hsphere ξ hξ_norm)

/--
**Unit Square Nonexistence Theorem (`unitSquare_no_schiffer`)**:
The 2D open unit square `(0, 1)² ⊂ Euc 2` admits NO Schiffer overdetermined eigenfunction.
-/
theorem unitSquare_no_schiffer :
    ¬ ∃ (u : Euc 2 → ℝ) (μ : ℝ), IsSchifferOverdetermined (openBox (0 : Fin 2 → ℝ) 1) u μ :=
  hyperrectangle_no_schiffer le_rfl fun _ => zero_lt_one

end OpenHyperrectangles

/-! ## Section 2: All-Dimensional Non-Spherical Ellipsoids — `IsC2Domain`, Non-Ball & Rigidity -/

section OpenEllipsoids

/-- Open axis-aligned ellipsoid `{x : Euc d | ∑ i, (x i / r i) ^ 2 < 1}` with semi-axes `r`. -/
def openEllipsoid {d : ℕ} (r : Fin d → ℝ) : Set (Euc d) :=
  {x : Euc d | ∑ i : Fin d, (x i / r i) ^ 2 < 1}

private noncomputable def diagScaleLinearEquiv {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i : Fin d, 0 < r i) :
    Euc d ≃ₗ[ℝ] Euc d where
  toFun x := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => r i * x i)
  invFun y := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (r i)⁻¹ * y i)
  left_inv x := by
    ext i
    change (r i)⁻¹ * (r i * x i) = x i
    rw [← mul_assoc, inv_mul_cancel₀ (hr i).ne', one_mul]
  right_inv y := by
    ext i
    change r i * ((r i)⁻¹ * y i) = y i
    rw [← mul_assoc, mul_inv_cancel₀ (hr i).ne', one_mul]
  map_add' x y := by
    ext i
    change r i * (x i + y i) = r i * x i + r i * y i
    ring
  map_smul' c x := by
    ext i
    change r i * (c * x i) = c * (r i * x i)
    ring

/-- Diagonal scaling linear homeomorphism `x ↦ (r_i x_i)_i` on `Euc d` for positive semi-axes `r`. -/
noncomputable def diagScale {d : ℕ} (r : Fin d → ℝ) (hr : ∀ i : Fin d, 0 < r i) :
    Euc d ≃L[ℝ] Euc d :=
  (diagScaleLinearEquiv r hr).toContinuousLinearEquiv

private lemma diagScale_apply {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i)
    (x : Euc d) (i : Fin d) :
    diagScale r hr x i = r i * x i := rfl

private lemma diagScale_symm_apply {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i)
    (y : Euc d) (i : Fin d) :
    (diagScale r hr).symm y i = (r i)⁻¹ * y i := rfl

private lemma norm_sq_euc_eq_sum {d : ℕ} (x : Euc d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_diagScale_symm {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i)
    (y : Euc d) :
    ‖(diagScale r hr).symm y‖ ^ 2 = ∑ i : Fin d, (y i / r i) ^ 2 := by
  rw [norm_sq_euc_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagScale_symm_apply, div_eq_inv_mul]

/-- The open ellipsoid `openEllipsoid r` is the exact image of the open unit ball under `diagScale r hr`. -/
theorem openEllipsoid_eq_image_unitBall {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i) :
    openEllipsoid r = diagScale r hr '' Metric.ball (0 : Euc d) 1 := by
  ext y
  simp only [openEllipsoid, Set.mem_setOf_eq, Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · intro hy
    refine ⟨(diagScale r hr).symm y, ?_, (diagScale r hr).apply_symm_apply y⟩
    have hsq : ‖(diagScale r hr).symm y‖ ^ 2 < 1 := by
      rwa [norm_sq_diagScale_symm hr y]
    nlinarith [norm_nonneg ((diagScale r hr).symm y)]
  · rintro ⟨x, hx, rfl⟩
    rw [← norm_sq_diagScale_symm hr, (diagScale r hr).symm_apply_apply]
    nlinarith [norm_nonneg x]

/-- Every open ellipsoid `openEllipsoid r` (with `∀ i, 0 < r i`) is open. -/
theorem openEllipsoid_isOpen {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i) :
    IsOpen (openEllipsoid r) := by
  rw [openEllipsoid_eq_image_unitBall hr]
  exact (diagScale r hr).toHomeomorph.isOpen_image.mpr Metric.isOpen_ball

/-- Every open ellipsoid `openEllipsoid r` (with `∀ i, 0 < r i`) is bounded. -/
theorem openEllipsoid_isBounded {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i) :
    Bornology.IsBounded (openEllipsoid r) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc d)]
  refine ⟨Real.sqrt (∑ i : Fin d, (r i) ^ 2), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ ∑ i : Fin d, (r i) ^ 2 := by
    rw [norm_sq_euc_eq_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : (x i / r i) ^ 2 ≤ 1 := by
      have hsingle := Finset.single_le_sum (f := fun j : Fin d => (x j / r j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      exact le_trans hsingle (le_of_lt hx)
    have hpos : 0 < (r i) ^ 2 := sq_pos_of_pos (hr i)
    rw [div_pow, div_le_one hpos] at hterm
    exact hterm
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x)] at hsqrt

/-- Every open ellipsoid `openEllipsoid r` contains `0` and is therefore nonempty. -/
theorem openEllipsoid_nonempty {d : ℕ} (r : Fin d → ℝ) : (openEllipsoid r).Nonempty := by
  refine ⟨0, ?_⟩
  simp [openEllipsoid]

private lemma frontier_openEllipsoid {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i) :
    frontier (openEllipsoid r) = {x : Euc d | ∑ i : Fin d, (x i / r i) ^ 2 = 1} := by
  rw [openEllipsoid_eq_image_unitBall hr]
  change frontier ((diagScale r hr).toHomeomorph '' Metric.ball (0 : Euc d) 1) = _
  rw [← (diagScale r hr).toHomeomorph.image_frontier,
    frontier_ball (0 : Euc d) one_ne_zero]
  ext y
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ∑ i : Fin d, ((diagScale r hr x) i / r i) ^ 2 = 1
    rw [← norm_sq_diagScale_symm hr, (diagScale r hr).symm_apply_apply, hx, one_pow]
  · intro hy
    refine ⟨(diagScale r hr).symm y, ?_, (diagScale r hr).apply_symm_apply y⟩
    have hsq : ‖(diagScale r hr).symm y‖ ^ 2 = 1 := by
      rwa [norm_sq_diagScale_symm hr y]
    nlinarith [norm_nonneg ((diagScale r hr).symm y)]

/--
**All-Dimensional Ellipsoid `C²` Domain Theorem (`openEllipsoid_isC2Domain`)**:
For every dimension `d ≥ 2` and every choice of positive semi-axes `∀ i, 0 < r i`,
`openEllipsoid r` is a genuine `C²` bounded domain with connected interior, connected exterior,
and smooth (`C²`) boundary (`IsC2Domain (openEllipsoid r)`).
-/
theorem openEllipsoid_isC2Domain {d : ℕ} (hd : 2 ≤ d) {r : Fin d → ℝ}
    (hr : ∀ i : Fin d, 0 < r i) :
    IsC2Domain (openEllipsoid r) := by
  let D := diagScale r hr
  let hD : Euc d ≃ₜ Euc d := D.toHomeomorph
  have hballC2 := unitBall_isC2Domain hd
  have himg : openEllipsoid r = hD '' Metric.ball (0 : Euc d) 1 :=
    openEllipsoid_eq_image_unitBall hr
  have hconn : IsConnected (openEllipsoid r) := by
    rw [himg]
    exact hballC2.1.2.2.2.1.image hD hD.continuous.continuousOn
  have hext_eq : (closure (openEllipsoid r))ᶜ = hD '' (closure (Metric.ball (0 : Euc d) 1))ᶜ := by
    rw [himg, ← hD.image_closure]
    exact (Set.image_compl_eq hD.bijective).symm
  have hext_conn : IsConnected (closure (openEllipsoid r))ᶜ := by
    rw [hext_eq]
    exact hballC2.1.2.2.2.2.image hD hD.continuous.continuousOn
  refine ⟨⟨openEllipsoid_isOpen hr, openEllipsoid_nonempty r, openEllipsoid_isBounded hr,
    hconn, hext_conn⟩, ?_⟩
  -- Global C^∞ defining function g(x) = ‖D.symm x‖² - 1 = ∑ i, (x i / r i)² - 1.
  let A : Euc d →L[ℝ] Euc d := D.symm.toContinuousLinearMap
  let g : Euc d → ℝ := fun x => ‖A x‖ ^ 2 - 1
  have hg_eq : ∀ x : Euc d, g x = (∑ i : Fin d, (x i / r i) ^ 2) - 1 := fun x => by
    change ‖(diagScale r hr).symm x‖ ^ 2 - 1 = _
    rw [norm_sq_diagScale_symm hr x]
  have hg_c2 : ContDiff ℝ 2 g := by
    have hfun : g = fun x : Euc d => (∑ i : Fin d, ((r i)⁻¹ * x i) ^ 2) - 1 := by
      ext x
      rw [hg_eq x]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul]
    rw [hfun]
    refine (ContDiff.sum fun i _ => ?_).sub contDiff_const
    exact (contDiff_const.mul (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff).pow 2
  intro p hp
  have hp_eq : ∑ i : Fin d, (p i / r i) ^ 2 = 1 := by
    rwa [frontier_openEllipsoid hr] at hp
  refine ⟨Set.univ, g, isOpen_univ, Set.mem_univ p, hg_c2.contDiffOn, ?_, ?_, ?_⟩
  · intro hzero
    have hnorm_fd : HasFDerivAt (fun y : Euc d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (A p)) (A p) := by
      have hfun : (fun y : Euc d => ‖y‖ ^ 2) = fun y : Euc d => ⟪y, y⟫ := by
        ext y
        exact (real_inner_self_eq_norm_sq y).symm
      rw [hfun]
      have hprod := (hasFDerivAt_id (𝕜 := ℝ) (A p)).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) (A p))
      convert hprod using 1
      ext v
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, innerSL_apply, real_inner_comm v (A p),
        smul_eq_mul, id_eq]
      ring
    have hg_fd : HasFDerivAt g (((2 : ℝ) • innerSL ℝ (A p)).comp A) p :=
      (hnorm_fd.comp p A.hasFDerivAt).sub_const 1
    have hval : fderiv ℝ g p p = 2 := by
      rw [hg_fd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, innerSL_apply, real_inner_self_eq_norm_sq]
      change 2 * ‖D.symm p‖ ^ 2 = 2
      rw [norm_sq_diagScale_symm hr p, hp_eq, mul_one]
    rw [hzero] at hval
    simp at hval
  · ext x
    simp only [Set.mem_inter_iff, openEllipsoid, Set.mem_setOf_eq, Set.mem_univ, and_true,
      true_and, hg_eq x, sub_neg]
  · ext x
    simp only [Set.mem_inter_iff, frontier_openEllipsoid hr, Set.mem_setOf_eq, Set.mem_univ,
      and_true, true_and, hg_eq x, sub_eq_zero]

/-- Alias for `openEllipsoid_isC2Domain`. -/
theorem ellipsoid_isC2Domain {d : ℕ} (hd : 2 ≤ d) {r : Fin d → ℝ}
    (hr : ∀ i : Fin d, 0 < r i) :
    IsC2Domain (openEllipsoid r) :=
  openEllipsoid_isC2Domain hd hr

/--
**Non-Spherical Ellipsoids Are Not Congruent to Any Ball (`openEllipsoid_not_congruentToBall`)**:
Whenever two semi-axes differ (`∃ i j, r i ≠ r j`) with `∀ k, 0 < r k`, `openEllipsoid r` is
NOT congruent to any Euclidean ball (`¬ CongruentToBall (openEllipsoid r)`).
-/
theorem openEllipsoid_not_congruentToBall {d : ℕ} {r : Fin d → ℝ}
    (hr : ∀ k : Fin d, 0 < r k) (hne : ∃ i j : Fin d, r i ≠ r j) :
    ¬ CongruentToBall (openEllipsoid r) := by
  rintro ⟨c, R, hR_pos, heq⟩
  -- Central symmetry of `openEllipsoid r` forces the ball center `c = 0`.
  have hsymm : ∀ x : Euc d, x ∈ openEllipsoid r → -x ∈ openEllipsoid r := by
    intro x hx
    change ∑ k : Fin d, ((-x k) / r k) ^ 2 < 1
    simpa [neg_div, neg_sq] using hx
  have hc0 : c = 0 := by
    by_contra hc_ne
    have hcnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    set δ : ℝ := min (R / 2) ‖c‖
    have hδ_pos : 0 < δ := lt_min (half_pos hR_pos) hcnorm_pos
    have hδ_lt_R : δ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR_pos)
    have hδ_le_c : δ ≤ ‖c‖ := min_le_right _ _
    let u : Euc d := ‖c‖⁻¹ • c
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, abs_of_pos (inv_pos.mpr hcnorm_pos), inv_mul_cancel₀ hcnorm_pos.ne']
    have hc_eq : c = ‖c‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hcnorm_pos.ne']
    let x : Euc d := c + (R - δ) • u
    have hx_ball : x ∈ Metric.ball c R := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x - c = (R - δ) • u := by simp [x]
      rw [hsub, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    have hnx_ball : -x ∈ Metric.ball c R := by
      rw [← heq] at hx_ball ⊢
      exact hsymm x hx_ball
    rw [Metric.mem_ball, dist_eq_norm] at hnx_ball
    have hsub2 : -x - c = -((2 * ‖c‖ + (R - δ)) • u) := by
      dsimp only [x]
      conv_lhs => rw [hc_eq]
      rw [add_smul, mul_smul]
      module
    rw [hsub2, norm_neg, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at hnx_ball
    linarith
  subst hc0
  -- Compare radial extents along every coordinate axis to force `r k = R`.
  have haxis : ∀ k : Fin d, r k = R := by
    intro k
    have hiff : ∀ t : ℝ, 0 < t → (t < r k ↔ t < R) := by
      intro t ht
      let pt : Euc d := t • EuclideanSpace.single k (1 : ℝ)
      have hmem_iff : pt ∈ openEllipsoid r ↔ pt ∈ Metric.ball (0 : Euc d) R := by
        rw [heq]
      have hleft : pt ∈ openEllipsoid r ↔ t < r k := by
        simp only [openEllipsoid, Set.mem_setOf_eq]
        have hsum : ∑ l : Fin d, (pt l / r l) ^ 2 = (t / r k) ^ 2 := by
          rw [Finset.sum_eq_single k]
          · change (t * (EuclideanSpace.single k (1 : ℝ)) k / r k) ^ 2 = (t / r k) ^ 2
            simp [EuclideanSpace.single_apply]
          · intro l _ hlk
            change (t * (EuclideanSpace.single k (1 : ℝ)) l / r l) ^ 2 = 0
            simp [EuclideanSpace.single_apply, hlk]
          · intro hk
            exact absurd (Finset.mem_univ k) hk
        rw [hsum, div_pow, div_lt_one (sq_pos_of_pos (hr k))]
        constructor <;> intro h <;> nlinarith [hr k]
      have hright : pt ∈ Metric.ball (0 : Euc d) R ↔ t < R := by
        rw [Metric.mem_ball, dist_zero_right]
        simp [pt, norm_smul, abs_of_pos ht]
      rwa [← hleft, ← hright]
    by_contra hne_k
    rcases lt_or_gt_of_ne hne_k with hlt | hgt
    · set t : ℝ := (r k + R) / 2
      have ht_pos : 0 < t := by dsimp only [t]; linarith [hr k]
      have h1 : t < R := by dsimp only [t]; linarith
      have h2 : t < r k := (hiff t ht_pos).mpr h1
      dsimp only [t] at h2
      linarith
    · set t : ℝ := (r k + R) / 2
      have ht_pos : 0 < t := by dsimp only [t]; linarith [hr k]
      have h1 : t < r k := by dsimp only [t]; linarith
      have h2 : t < R := (hiff t ht_pos).mp h1
      dsimp only [t] at h2
      linarith
  rcases hne with ⟨i, j, hij⟩
  exact hij ((haxis i).trans (haxis j).symm)

/--
**Radial Invariance of the Unit Ball Characteristic Fourier Transform (`fourierChar_unitBall_radial`)**:
For every dimension `d : ℕ` and any frequency vectors `ξ₁ ξ₂ : Euc d` with `‖ξ₁‖ = ‖ξ₂‖`,
`fourierChar (Metric.ball 0 1) ξ₁ = fourierChar (Metric.ball 0 1) ξ₂`.
Proved unconditionally via an explicit Householder reflection across `(ξ₁ - ξ₂)ᗮ`.
-/
theorem fourierChar_unitBall_radial {d : ℕ} {ξ₁ ξ₂ : Euc d} (hnorm : ‖ξ₁‖ = ‖ξ₂‖) :
    fourierChar (Metric.ball (0 : Euc d) 1) ξ₁ = fourierChar (Metric.ball (0 : Euc d) 1) ξ₂ := by
  by_cases heq : ξ₁ = ξ₂
  · rw [heq]
  · set v : Euc d := ξ₁ - ξ₂
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr heq
    have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    let reflFun : Euc d → Euc d := fun x => x - (2 * ⟪x, v⟫ / ‖v‖ ^ 2) • v
    have hrefl_invol : ∀ x : Euc d, reflFun (reflFun x) = x := by
      intro x
      dsimp only [reflFun]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hcoeff : 2 * (⟪x, v⟫ - 2 * ⟪x, v⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * ⟪x, v⟫ / ‖v‖ ^ 2) := by
        field_simp [hv_sq_ne]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hrefl_norm : ∀ x : Euc d, ‖reflFun x‖ = ‖x‖ := by
      intro x
      have hsq : ‖reflFun x‖ ^ 2 = ‖x‖ ^ 2 := by
        dsimp only [reflFun]
        set t : ℝ := 2 * ⟪x, v⟫ / ‖v‖ ^ 2
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hcancel : -(2 * (t * ⟪x, v⟫)) + t ^ 2 * ‖v‖ ^ 2 = 0 := by
          dsimp only [t]
          field_simp [hv_sq_ne]
          ring
        linarith
      nlinarith [norm_nonneg (reflFun x), norm_nonneg x]
    let U : Euc d ≃ₗᵢ[ℝ] Euc d :=
      { toFun := reflFun
        invFun := reflFun
        left_inv := hrefl_invol
        right_inv := hrefl_invol
        map_add' := fun x y => by
          dsimp only [reflFun]
          rw [inner_add_left]
          have h1 : 2 * (⟪x, v⟫ + ⟪y, v⟫) / ‖v‖ ^ 2 =
              2 * ⟪x, v⟫ / ‖v‖ ^ 2 + 2 * ⟪y, v⟫ / ‖v‖ ^ 2 := by ring
          rw [h1, add_smul]
          abel
        map_smul' := fun c x => by
          dsimp only [reflFun, RingHom.id_apply]
          rw [real_inner_smul_left]
          have h1 : 2 * (c * ⟪x, v⟫) / ‖v‖ ^ 2 = c * (2 * ⟪x, v⟫ / ‖v‖ ^ 2) := by ring
          rw [h1, mul_smul, ← smul_sub]
        norm_map' := hrefl_norm }
    have hU_ξ₁ : U ξ₁ = ξ₂ := by
      change ξ₁ - (2 * ⟪ξ₁, v⟫ / ‖v‖ ^ 2) • v = ξ₂
      have hinner : 2 * ⟪ξ₁, v⟫ = ‖v‖ ^ 2 := by
        have hv_sq : ‖v‖ ^ 2 = ‖ξ₁‖ ^ 2 - 2 * ⟪ξ₁, ξ₂⟫ + ‖ξ₂‖ ^ 2 := by
          dsimp only [v]
          rw [norm_sub_sq_real]
        have h2 : 2 * ⟪ξ₁, v⟫ = 2 * ‖ξ₁‖ ^ 2 - 2 * ⟪ξ₁, ξ₂⟫ := by
          dsimp only [v]
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
          ring
        rw [hnorm] at hv_sq h2
        linarith
      rw [hinner, div_self hv_sq_ne, one_smul]
      dsimp only [v]
      abel
    have hU_ball : U '' Metric.ball (0 : Euc d) 1 = Metric.ball (0 : Euc d) 1 := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [U.norm_map] using hx
      · intro hy
        refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
        simpa [U.symm.norm_map] using hy
    unfold fourierChar
    have hpull := U.measurePreserving.setIntegral_image_emb U.toHomeomorph.measurableEmbedding
      (fun y : Euc d => Complex.exp (-Complex.I * (⟪ξ₂, y⟫ : ℂ))) (Metric.ball (0 : Euc d) 1)
    rw [hU_ball] at hpull
    rw [hpull]
    refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    have hinner_eq : ⟪ξ₂, U x⟫ = ⟪ξ₁, x⟫ := by
      rw [← hU_ξ₁, U.inner_map_map]
    rw [hinner_eq]

private lemma det_diagScale {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i) :
    LinearMap.det ((diagScale r hr).toContinuousLinearMap : Euc d →ₗ[ℝ] Euc d) =
      ∏ i : Fin d, r i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((diagScale r hr).toContinuousLinearMap : Euc d →ₗ[ℝ] Euc d) = Matrix.diagonal r := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (diagScale r hr (EuclideanSpace.single j (1 : ℝ))) i = _
    rw [diagScale_apply]
    by_cases hij : i = j
    · subst hij
      simp [EuclideanSpace.single_apply]
    · simp [EuclideanSpace.single_apply, hij]
  rw [hmat, Matrix.det_diagonal]

/--
**Exact Jacobian Scaling Formula for `fourierChar (openEllipsoid r)`**:
For every dimension `d : ℕ`, positive semi-axes `∀ i, 0 < r i`, and frequency `ξ : Euc d`:
`fourierChar (openEllipsoid r) ξ = (∏ i, r i) * fourierChar (Metric.ball 0 1) (r_i * ξ_i)`.
-/
theorem fourierChar_openEllipsoid_eq {d : ℕ} {r : Fin d → ℝ} (hr : ∀ i : Fin d, 0 < r i)
    (ξ : Euc d) :
    fourierChar (openEllipsoid r) ξ =
      ((∏ i : Fin d, r i : ℝ) : ℂ) *
        fourierChar (Metric.ball (0 : Euc d) 1)
          ((WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => r i * ξ i)) := by
  let D := diagScale r hr
  let L : Euc d →L[ℝ] Euc d := D.toContinuousLinearMap
  have hdet : L.det = ∏ i : Fin d, r i := det_diagScale hr
  have hprod_pos : 0 < ∏ i : Fin d, r i := Finset.prod_pos fun i _ => hr i
  unfold fourierChar
  rw [openEllipsoid_eq_image_unitBall hr]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (Euc d)))
    (f := fun x : Euc d => D x)
    (f' := fun _ : Euc d => L)
    (s := Metric.ball (0 : Euc d) 1)
    measurableSet_ball
    (fun x _ => L.hasFDerivWithinAt)
    D.injective.injOn
    (fun y : Euc d => Complex.exp (-Complex.I * (⟪ξ, y⟫ : ℂ)))
  rw [hchg]
  have hrew :
      (fun x : Euc d => |L.det| • Complex.exp (-Complex.I * (⟪ξ, D x⟫ : ℂ))) =
      fun x : Euc d => ((∏ i : Fin d, r i : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => r i * ξ i), x⟫ : ℂ)) := by
    ext x
    rw [hdet, abs_of_pos hprod_pos, Complex.real_smul]
    congr 2
    have hinner : ⟪ξ, D x⟫ = ⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => r i * ξ i), x⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
      change ξ i * (D x i) = (r i * ξ i) * x i
      rw [diagScale_apply]
      ring
    rw [hinner]
  rw [hrew, integral_mul_left]

/--
**Non-Vanishing of `fourierChar (openEllipsoid r)` on Every Positive Sphere (Monograph §4.2)**:
For every non-spherical ellipsoid (`∀ k, 0 < r k` and `∃ i j, r i ≠ r j`) and every `μ > 0`,
there exists a frequency vector `ξ : Euc d` with `‖ξ‖ ^ 2 = μ` and
`fourierChar (openEllipsoid r) ξ ≠ 0`.
-/
theorem openEllipsoid_fourierChar_not_zero_on_sphere {d : ℕ} {r : Fin d → ℝ}
    (hr : ∀ k : Fin d, 0 < r k) (hne : ∃ i j : Fin d, r i ≠ r j)
    {μ : ℝ} (hμ : 0 < μ) :
    ∃ ξ : Euc d, ‖ξ‖ ^ 2 = μ ∧ fourierChar (openEllipsoid r) ξ ≠ 0 := by
  by_contra hzero
  push_neg at hzero
  rcases hne with ⟨i₀, i₁, hr_ne⟩
  have hi01 : i₀ ≠ i₁ := fun h => hr_ne (congrArg r h)
  set rμ : ℝ := Real.sqrt μ
  have hrμ_pos : 0 < rμ := Real.sqrt_pos.mpr hμ
  set r_min : ℝ := min (r i₀) (r i₁)
  set r_max : ℝ := max (r i₀) (r i₁)
  have hr_min_pos : 0 < r_min := lt_min (hr i₀) (hr i₁)
  have hr_min_lt_max : r_min < r_max := by
    dsimp only [r_min, r_max]
    rcases lt_or_gt_of_ne hr_ne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  -- Parametrize a quarter-circle on ‖ξ‖² = μ in the (e_{i₀}, e_{i₁})-plane.
  let ξθ : ℝ → Euc d := fun θ =>
    (rμ * Real.cos θ) • EuclideanSpace.single i₀ (1 : ℝ) +
    (rμ * Real.sin θ) • EuclideanSpace.single i₁ (1 : ℝ)
  have hξθ_coord0 : ∀ θ : ℝ, ξθ θ i₀ = rμ * Real.cos θ := fun θ => by
    change (rμ * Real.cos θ) * (EuclideanSpace.single i₀ (1 : ℝ)) i₀ +
      (rμ * Real.sin θ) * (EuclideanSpace.single i₁ (1 : ℝ)) i₀ = rμ * Real.cos θ
    simp [EuclideanSpace.single_apply, hi01]
  have hξθ_coord1 : ∀ θ : ℝ, ξθ θ i₁ = rμ * Real.sin θ := fun θ => by
    change (rμ * Real.cos θ) * (EuclideanSpace.single i₀ (1 : ℝ)) i₁ +
      (rμ * Real.sin θ) * (EuclideanSpace.single i₁ (1 : ℝ)) i₁ = rμ * Real.sin θ
    simp [EuclideanSpace.single_apply, hi01.symm]
  have hξθ_other : ∀ θ : ℝ, ∀ j : Fin d, j ≠ i₀ → j ≠ i₁ → ξθ θ j = 0 := fun θ j hj0 hj1 => by
    change (rμ * Real.cos θ) * (EuclideanSpace.single i₀ (1 : ℝ)) j +
      (rμ * Real.sin θ) * (EuclideanSpace.single i₁ (1 : ℝ)) j = 0
    simp [EuclideanSpace.single_apply, hj0, hj1]
  have hξθ_norm_sq : ∀ θ : ℝ, ‖ξθ θ‖ ^ 2 = μ := by
    intro θ
    rw [norm_sq_euc_eq_sum]
    have hsum : ∑ j : Fin d, (ξθ θ j) ^ 2 = (ξθ θ i₀) ^ 2 + (ξθ θ i₁) ^ 2 := by
      rw [← Finset.sum_subset (s₁ := ({i₀, i₁} : Finset (Fin d))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hi01]
      · intro j _ hjnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
        rw [hξθ_other θ j hjnot.1 hjnot.2, zero_pow two_ne_zero]
    rw [hsum, hξθ_coord0, hξθ_coord1]
    have htrig := Real.cos_sq_add_sin_sq θ
    have hrμ_sq : rμ ^ 2 = μ := Real.sq_sqrt hμ.le
    calc
      (rμ * Real.cos θ) ^ 2 + (rμ * Real.sin θ) ^ 2
          = rμ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = μ * 1 := by rw [hrμ_sq, htrig]
      _ = μ := mul_one μ
  let D := diagScale r hr
  let ρ : ℝ → ℝ := fun θ => ‖D (ξθ θ)‖
  have hρ_cont : Continuous ρ := by
    refine D.continuous.norm.comp ?_
    exact ((continuous_const.mul Real.continuous_cos).smul continuous_const).add
      ((continuous_const.mul Real.continuous_sin).smul continuous_const)
  have hρ_sq : ∀ θ : ℝ, (ρ θ) ^ 2 = (r i₀ * rμ * Real.cos θ) ^ 2 + (r i₁ * rμ * Real.sin θ) ^ 2 := by
    intro θ
    dsimp only [ρ]
    rw [norm_sq_euc_eq_sum]
    rw [← Finset.sum_subset (s₁ := ({i₀, i₁} : Finset (Fin d))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hi01, diagScale_apply, diagScale_apply, hξθ_coord0, hξθ_coord1]
      ring
    · intro j _ hjnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
      rw [diagScale_apply, hξθ_other θ j hjnot.1 hjnot.2, mul_zero, zero_pow two_ne_zero]
  have hρ_0 : ρ 0 = r i₀ * rμ := by
    have hsq := hρ_sq 0
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_pow two_ne_zero, add_zero] at hsq
    have hnn : 0 ≤ r i₀ * rμ := mul_nonneg (hr i₀).le hrμ_pos.le
    nlinarith [norm_nonneg (D (ξθ 0))]
  have hρ_pi2 : ρ (Real.pi / 2) = r i₁ * rμ := by
    have hsq := hρ_sq (Real.pi / 2)
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one,
      zero_pow two_ne_zero, zero_add] at hsq
    have hnn : 0 ≤ r i₁ * rμ := mul_nonneg (hr i₁).le hrμ_pos.le
    nlinarith [norm_nonneg (D (ξθ (Real.pi / 2)))]
  -- Show fourierChar (ball 0 1) vanishes on t • e₀ for all t ∈ [r_min * √μ, r_max * √μ].
  let e₀ : Euc d := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hprod_ne : ((∏ k : Fin d, r k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Finset.prod_pos fun k _ => hr k).ne'
  have hray_zero_Icc : ∀ t ∈ Set.Icc (r_min * rμ) (r_max * rμ),
      fourierCharRay (Metric.ball (0 : Euc d) 1) e₀ (t : ℂ) = 0 := by
    intro t ht
    have hθ_ex : ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), ρ θ = t := by
      rcases lt_or_gt_of_ne hr_ne with hlt | hgt
      · have hmin : r_min = r i₀ := min_eq_left hlt.le
        have hmax : r_max = r i₁ := max_eq_right hlt.le
        rw [hmin, hmax] at ht
        exact intermediate_value_Icc (by positivity) hρ_cont.continuousOn
          (by rw [hρ_0, hρ_pi2]; exact ht)
      · have hmin : r_min = r i₁ := min_eq_right hgt.le
        have hmax : r_max = r i₀ := max_eq_left hgt.le
        rw [hmin, hmax] at ht
        exact intermediate_value_Icc' (by positivity) hρ_cont.continuousOn
          (by rw [hρ_0, hρ_pi2]; exact ht)
    rcases hθ_ex with ⟨θ, _, hρθ⟩
    have hE_zero : fourierChar (openEllipsoid r) (ξθ θ) = 0 := hzero (ξθ θ) (hξθ_norm_sq θ)
    rw [fourierChar_openEllipsoid_eq hr (ξθ θ)] at hE_zero
    have hB_zero : fourierChar (Metric.ball (0 : Euc d) 1) (D (ξθ θ)) = 0 :=
      (mul_eq_zero.mp hE_zero).resolve_left hprod_ne
    have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hr_min_pos hrμ_pos) ht.1
    have hnorm_eq : ‖t • e₀‖ = ‖D (ξθ θ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, he₀_norm, mul_one]
      exact hρθ.symm
    rw [fourierCharRay_ofReal, fourierChar_unitBall_radial hnorm_eq, hB_zero]
  -- Apply the complex identity theorem to the entire function fourierCharRay (ball 0 1) e₀.
  set a : ℝ := r_min * rμ
  set b : ℝ := r_max * rμ
  have hab : a < b := mul_lt_mul_of_pos_right hr_min_lt_max hrμ_pos
  set t₀ : ℝ := (a + b) / 2
  set halfLen : ℝ := (b - a) / 2
  have hhalf_pos : 0 < halfLen := by dsimp only [halfLen]; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (t₀ : ℂ),
      fourierCharRay (Metric.ball (0 : Euc d) 1) e₀ z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    rcases hU with ⟨ε, hε, hUsub⟩
    set s : ℝ := min (ε / 2) halfLen
    have hs_pos : 0 < s := lt_min (half_pos hε) hhalf_pos
    have hs_lt_ε : s < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hs_le_half : s ≤ halfLen := min_le_right _ _
    refine ⟨((t₀ + s : ℝ) : ℂ), hUsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : ((t₀ + s : ℝ) : ℂ) - (t₀ : ℂ) = (s : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      exact hs_lt_ε
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hEq
      have hR : t₀ + s = t₀ := by exact_mod_cast hEq
      linarith
    · refine hray_zero_Icc (t₀ + s) ⟨?_, ?_⟩
      · dsimp only [t₀]; linarith
      · dsimp only [t₀, halfLen] at hs_le_half ⊢; linarith
  have hray_analytic : AnalyticOnNhd ℂ (fourierCharRay (Metric.ball (0 : Euc d) 1) e₀) Set.univ :=
    fun z _ => (differentiable_fourierCharRay Metric.isBounded_ball e₀).analyticAt z
  have hident : Set.EqOn (fourierCharRay (Metric.ball (0 : Euc d) 1) e₀) 0 Set.univ :=
    hray_analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (t₀ : ℂ)) hfreq
  have h0 : fourierChar (Metric.ball (0 : Euc d) 1) 0 = 0 := by
    rw [← fourierCharRay_zero (Metric.ball (0 : Euc d) 1) e₀]
    exact hident (Set.mem_univ (0 : ℂ))
  exact fourierChar_zero_ne_zero Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩
    Metric.isBounded_ball h0

/--
**All-Dimensional Non-Spherical Ellipsoid Rigidity Theorem (`ellipsoid_no_schiffer`)**:
(Brown–Schreiber–Taylor 1973, Williams 1976, Berenstein 1980, Garofalo–Segàla 1990, Monograph §4.2.)
In EVERY dimension `d ≥ 2`, EVERY non-spherical open ellipsoid `openEllipsoid r`
(`∀ k, 0 < r k` and `∃ i j, r i ≠ r j`) simultaneously satisfies:
1. `IsC2Domain (openEllipsoid r)`,
2. `¬ CongruentToBall (openEllipsoid r)`, and
3. `¬ ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined (openEllipsoid r) u μ`.
-/
theorem ellipsoid_no_schiffer {d : ℕ} (hd : 2 ≤ d) {r : Fin d → ℝ}
    (hr : ∀ k : Fin d, 0 < r k) (hne : ∃ i j : Fin d, r i ≠ r j) :
    IsC2Domain (openEllipsoid r) ∧
    ¬ CongruentToBall (openEllipsoid r) ∧
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined (openEllipsoid r) u μ := by
  refine ⟨openEllipsoid_isC2Domain hd hr, openEllipsoid_not_congruentToBall hr hne, ?_⟩
  rintro ⟨u, μ, hsch⟩
  have hsphere := open_bounded_schiffer_implies_fourierChar_sphere_zero
    (openEllipsoid_isOpen hr) (openEllipsoid_isBounded hr) hsch
  rcases openEllipsoid_fourierChar_not_zero_on_sphere hr hne hsch.1 with ⟨ξ, hξ_norm, hξ_ne⟩
  exact hξ_ne (hsphere ξ hξ_norm)

end OpenEllipsoids

/-! ## Section 3: Universal Schiffer Gradient Lower Bounds, Oscillation & `L²` Orthogonality -/

section UniversalSchifferBounds

/--
**Universal Interior Gradient Lower Bound (`schiffer_volume_times_sup_grad_sq_lower_bound`)**:
From `schiffer_exact_rayleigh_norm_energy` (`∫_Ω ‖∇u‖² = (d / 2) * μ * Vol(Ω)`), on every open,
bounded, nonempty set `Ω ⊆ Euc d` any Schiffer overdetermined eigenfunction `(u, μ)` satisfies
`∃ x ∈ Ω, ((d : ℝ) / 2) * μ ≤ ‖fderiv ℝ u x‖ ^ 2`.
-/
theorem schiffer_volume_times_sup_grad_sq_lower_bound {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∃ x ∈ Ω, ((d : ℝ) / 2) * μ ≤ ‖fderiv ℝ u x‖ ^ 2 := by
  by_contra hlt
  push_neg at hlt
  rcases hne with ⟨x₀, hx₀⟩
  set c : ℝ := ((d : ℝ) / 2) * μ
  set ε : ℝ := (c - ‖fderiv ℝ u x₀‖ ^ 2) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hlt x₀ hx₀]
  have hcont_grad : ContinuousOn (fun x : Euc d => ‖fderiv ℝ u x‖ ^ 2) Ω := by
    intro x hx
    have hu_at : ContDiffAt ℝ 2 u x :=
      (hsch.2.1.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have hfd_cont : ContinuousAt (fderiv ℝ u) x :=
      (hu_at.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (hfd_cont.norm.pow 2).continuousWithinAt
  have hcont_at : ContinuousAt (fun x : Euc d => ‖fderiv ℝ u x‖ ^ 2) x₀ :=
    hcont_grad.continuousAt (hopen.mem_nhds hx₀)
  rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r₁, hr₁_pos, hr₁_sub⟩
  rcases Metric.continuousAt_iff.mp hcont_at ε hε_pos with ⟨r₂, hr₂_pos, hr₂_sub⟩
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hball_sub : Metric.ball x₀ r ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
  have hdiff_nonneg : ∀ x ∈ Ω, 0 ≤ c - ‖fderiv ℝ u x‖ ^ 2 := fun x hx =>
    sub_nonneg.mpr (hlt x hx).le
  have hdiff_ball : ∀ x ∈ Metric.ball x₀ r, ε ≤ c - ‖fderiv ℝ u x‖ ^ 2 := by
    intro x hx
    have hdist : dist (‖fderiv ℝ u x‖ ^ 2) (‖fderiv ℝ u x₀‖ ^ 2) < ε :=
      hr₂_sub (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right r₁ r₂))
    rw [Real.dist_eq, abs_lt] at hdist
    dsimp only [ε] at hdist ⊢
    linarith
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hbdd.measure_lt_top⟩
  have hint_grad : IntegrableOn (fun x : Euc d => ‖fderiv ℝ u x‖ ^ 2) Ω volume := by
    refine (integrable_const c).mono' (hcont_grad.aestronglyMeasurable hopen.measurableSet) ?_
    rw [ae_restrict_iff' hopen.measurableSet]
    exact Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (hlt x hx).le
  have hint_c : IntegrableOn (fun _ : Euc d => c) Ω volume :=
    integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  have hint_diff : IntegrableOn (fun x : Euc d => c - ‖fderiv ℝ u x‖ ^ 2) Ω volume :=
    hint_c.sub hint_grad
  have hball_vol_pos : 0 < (volume (Metric.ball x₀ r)).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hr_pos⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hpos_int : 0 < ∫ x in Ω, (c - ‖fderiv ℝ u x‖ ^ 2) := by
    have h1 : ∫ x in Metric.ball x₀ r, ε ≤ ∫ x in Metric.ball x₀ r, (c - ‖fderiv ℝ u x‖ ^ 2) :=
      setIntegral_mono_on (integrableOn_const.mpr (Or.inr Metric.isBounded_ball.measure_lt_top))
        (hint_diff.mono_set hball_sub) measurableSet_ball hdiff_ball
    have h2 : ∫ x in Metric.ball x₀ r, (c - ‖fderiv ℝ u x‖ ^ 2) ≤
        ∫ x in Ω, (c - ‖fderiv ℝ u x‖ ^ 2) :=
      setIntegral_mono_set hint_diff
        (ae_restrict_of_forall_mem hopen.measurableSet hdiff_nonneg)
        (Eventually.of_forall hball_sub)
    have h3 : ∫ x in Metric.ball x₀ r, ε = (volume (Metric.ball x₀ r)).toReal * ε := by
      rw [setIntegral_const, smul_eq_mul]
    have h4 : 0 < (volume (Metric.ball x₀ r)).toReal * ε := mul_pos hball_vol_pos hε_pos
    linarith
  have hzero_int : ∫ x in Ω, (c - ‖fderiv ℝ u x‖ ^ 2) = 0 := by
    rw [integral_sub hint_c hint_grad, setIntegral_const, smul_eq_mul,
      schiffer_exact_rayleigh_norm_energy hopen hbdd hsch]
    dsimp only [c]
    ring
  linarith

private lemma frontier_nonempty_of_open_nonempty_bounded {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) :
    (frontier Ω).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hcl_eq : closure Ω = Ω := Set.Subset.antisymm (fun x hx => by
    by_contra hxnot
    have hfr : x ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hx, hxnot⟩
    rw [hempty] at hfr
    exact hfr) subset_closure
  have hclosed : IsClosed Ω := hcl_eq ▸ isClosed_closure
  have hclopen : IsClopen Ω := ⟨hclosed, hopen⟩
  have huniv : Ω = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp hbdd with ⟨R, hR⟩
  let e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmem : (max R 0 + 1) • e₀ ∈ Metric.closedBall (0 : Euc d) R :=
    hR (huniv.symm ▸ Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith [le_max_right R 0])] at hmem
  linarith [le_max_left R 0]

/--
**Sign Change of Every Schiffer Eigenfunction (`schiffer_exists_neg`)**:
For every dimension `d ≥ 1` and every open, bounded, nonempty set `Ω ⊆ Euc d`, any Schiffer
overdetermined eigenfunction `u` achieves strictly negative values inside `Ω`: `∃ x ∈ Ω, u x < 0`.
-/
theorem schiffer_exists_neg {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∃ x ∈ Ω, u x < 0 := by
  by_contra hnn
  push_neg at hnn
  have hmean : ∫ x in Ω, u x = 0 := schiffer_integral_eq_zero hopen hbdd hsch
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hint_u : IntegrableOn u Ω volume :=
    (hsch.2.1.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  -- Nonnegative continuous function on open `Ω` with zero integral vanishes identically on `Ω`.
  have hu_zero : ∀ x ∈ Ω, u x = 0 := by
    intro x₀ hx₀
    by_contra hne0
    have hpos : 0 < u x₀ := lt_of_le_of_ne (hnn x₀ hx₀) (Ne.symm hne0)
    have hcont_at : ContinuousAt u x₀ :=
      (hsch.2.1.continuousOn.mono subset_closure).continuousAt (hopen.mem_nhds hx₀)
    rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r₁, hr₁_pos, hr₁_sub⟩
    rcases Metric.continuousAt_iff.mp hcont_at (u x₀ / 2) (half_pos hpos) with ⟨r₂, hr₂_pos, hr₂_sub⟩
    set r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    have hball_sub : Metric.ball x₀ r ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
    have hu_ball : ∀ x ∈ Metric.ball x₀ r, u x₀ / 2 ≤ u x := by
      intro x hx
      have hdist : dist (u x) (u x₀) < u x₀ / 2 :=
        hr₂_sub (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right r₁ r₂))
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hball_vol_pos : 0 < (volume (Metric.ball x₀ r)).toReal :=
      ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hr_pos⟩).ne'
        Metric.isBounded_ball.measure_lt_top.ne
    have h1 : ∫ x in Metric.ball x₀ r, (u x₀ / 2) ≤ ∫ x in Metric.ball x₀ r, u x :=
      setIntegral_mono_on (integrableOn_const.mpr (Or.inr Metric.isBounded_ball.measure_lt_top))
        (hint_u.mono_set hball_sub) measurableSet_ball hu_ball
    have h2 : ∫ x in Metric.ball x₀ r, u x ≤ ∫ x in Ω, u x :=
      setIntegral_mono_set hint_u
        (ae_restrict_of_forall_mem hopen.measurableSet hnn)
        (Eventually.of_forall hball_sub)
    have h3 : ∫ x in Metric.ball x₀ r, (u x₀ / 2) = (volume (Metric.ball x₀ r)).toReal * (u x₀ / 2) := by
      rw [setIntegral_const, smul_eq_mul]
    have h4 : 0 < (volume (Metric.ball x₀ r)).toReal * (u x₀ / 2) :=
      mul_pos hball_vol_pos (half_pos hpos)
    linarith
  -- Contradicts Pohozaev mass identity `∫_Ω u² = (d / 2) Vol(Ω) > 0`.
  have hsq_zero : ∫ x in Ω, (u x) ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [hu_zero x hx, zero_pow two_ne_zero]
  have hpoh := schiffer_pohozaev_mass_identity hopen hbdd hsch
  have hvol_pos : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hopen.measure_pos volume hne).ne' hbdd.measure_lt_top.ne
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpos_mass : 0 < ((d : ℝ) / 2) * (volume Ω).toReal := mul_pos hd_pos hvol_pos
  linarith

/--
**Universal Schiffer Sign-Change & Oscillation Theorem (`schiffer_oscillation_ge_one`)**:
For every dimension `d ≥ 1` and every open, bounded, nonempty set `Ω ⊆ Euc d`, any Schiffer
overdetermined eigenfunction `u` takes strictly negative values inside `Ω` and achieves strict
oscillation `1 < sSup (u '' Ω) - sInf (u '' Ω)` (since `u = 1` on `frontier Ω ≠ ∅` forces
`1 ≤ sSup (u '' Ω)` while `sInf (u '' Ω) < 0`).
-/
theorem schiffer_oscillation_ge_one {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    (∃ x ∈ Ω, u x < 0) ∧ 1 < sSup (u '' Ω) - sInf (u '' Ω) := by
  have hneg := schiffer_exists_neg hd hopen hne hbdd hsch
  refine ⟨hneg, ?_⟩
  rcases hneg with ⟨x_neg, hx_neg, hu_neg⟩
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have himg_bdd : Bornology.IsBounded (u '' Ω) :=
    (hcomp.image_of_continuousOn hsch.2.1.continuousOn).isBounded.subset
      (Set.image_subset u subset_closure)
  have hinf_lt : sInf (u '' Ω) < 0 :=
    lt_of_le_of_lt (csInf_le himg_bdd.bddBelow ⟨x_neg, hx_neg, rfl⟩) hu_neg
  have hsup_ge : 1 ≤ sSup (u '' Ω) := by
    by_contra hlt
    push_neg at hlt
    rcases frontier_nonempty_of_open_nonempty_bounded hd hopen hne hbdd with ⟨x_b, hx_b⟩
    have hx_b_cl : x_b ∈ closure Ω := frontier_subset_closure hx_b
    have hu_b : u x_b = 1 := hsch.2.2.2.1 x_b hx_b
    set ε : ℝ := 1 - sSup (u '' Ω)
    have hε_pos : 0 < ε := sub_pos.mpr hlt
    have hcont_at : ContinuousWithinAt u (closure Ω) x_b := hsch.2.1.continuousOn x_b hx_b_cl
    rcases Metric.continuousWithinAt_iff.mp hcont_at ε hε_pos with ⟨δ, hδ_pos, hδ⟩
    rcases Metric.mem_closure_iff.mp hx_b_cl δ hδ_pos with ⟨y, hy_Ω, hy_dist⟩
    rw [dist_comm] at hy_dist
    have hdu := hδ (subset_closure hy_Ω) hy_dist
    rw [hu_b, Real.dist_eq, abs_lt] at hdu
    have hle_sup : u y ≤ sSup (u '' Ω) := le_csSup himg_bdd.bddAbove ⟨y, hy_Ω, rfl⟩
    dsimp only [ε] at hdu
    linarith
  linarith

private lemma abs_eucPartial2_le_iteratedFDeriv {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    |eucPartial2 i u x| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hei : ‖ei‖ = 1 := by simp [ei]
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (eucPartial1 i u)
      ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp x hfd_diff.hasFDerivAt
  have heq : eucPartial2 i u x = iteratedFDeriv ℝ 2 u x ![ei, ei] := by
    rw [eucPartial2, hcomp.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, iteratedFDeriv_two_apply]
    rfl
  rw [heq, ← Real.norm_eq_abs]
  have hop := (iteratedFDeriv ℝ 2 u x).le_opNorm ![ei, ei]
  have hprod : (∏ k : Fin 2, ‖(![ei, ei] : Fin 2 → Euc d) k‖) = 1 := by
    simp [Fin.prod_univ_two, hei]
  simpa [hprod] using hop

private lemma continuousOn_eucPartial2_open {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) :
    ContinuousOn (eucPartial2 i u) Ω := by
  intro x hx
  have hu_at : ContDiffAt ℝ 2 u x :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have h1 : ContDiffAt ℝ 1 (eucPartial1 i u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp x
      (hu_at.fderiv_right (m := 1) (by norm_num))
  have hfd_cont : ContinuousAt (fderiv ℝ (eucPartial1 i u)) x :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt.comp
    hfd_cont).continuousWithinAt

private lemma hasDerivAt_u_coordLine' {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) {x : Euc d} (hx : x ∈ Ω) :
    HasDerivAt (fun t => u (coordLine i x t)) (eucPartial1 i u x) (x i) := by
  have hu_at : ContDiffAt ℝ 2 u x :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have hline_at : coordLine i x (x i) = x := by
    ext j
    change Function.update (x : Fin d → ℝ) i (x i) j = x j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  have hdiff : HasFDerivAt u (fderiv ℝ u x) (coordLine i x (x i)) := by
    rw [hline_at]
    exact (hu_at.differentiableAt (by norm_num)).hasFDerivAt
  simpa [eucPartial1] using hdiff.comp_hasDerivAt (x i) (hasDerivAt_coordLine i x (x i))

private lemma hasDerivAt_zeroExtPartial_coordLine' {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) {x : Euc d} (hx : x ∈ Ω) :
    HasDerivAt (fun t => zeroExtPartial Ω i u (coordLine i x t)) (eucPartial2 i u x) (x i) := by
  have hu_at : ContDiffAt ℝ 2 u x :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have hp1_at : ContDiffAt ℝ 1 (eucPartial1 i u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp x
      (hu_at.fderiv_right (m := 1) (by norm_num))
  have hline_at : coordLine i x (x i) = x := by
    ext j
    change Function.update (x : Fin d → ℝ) i (x i) j = x j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  have hcomp : HasDerivAt (fun t => eucPartial1 i u (coordLine i x t)) (eucPartial2 i u x) (x i) := by
    have hdiff : HasFDerivAt (eucPartial1 i u) (fderiv ℝ (eucPartial1 i u) x) (coordLine i x (x i)) := by
      rw [hline_at]
      exact (hp1_at.differentiableAt (by norm_num)).hasFDerivAt
    simpa [eucPartial2] using hdiff.comp_hasDerivAt (x i) (hasDerivAt_coordLine i x (x i))
  have hev : (fun t => zeroExtPartial Ω i u (coordLine i x t)) =ᶠ[𝓝 (x i)]
      fun t => eucPartial1 i u (coordLine i x t) := by
    have hpre : coordLine i x ⁻¹' Ω ∈ 𝓝 (x i) :=
      (continuous_coordLine i x).continuousAt.preimage_mem_nhds
        (by rw [hline_at]; exact hopen.mem_nhds hx)
    filter_upwards [hpre] with t ht
    exact zeroExtPartial_eq_on_open i u ht
  exact hcomp.congr_of_eventuallyEq hev

/--
**All-Dimensional `L²` Orthogonality of Schiffer Eigenfunctions for Distinct Eigenvalues
(`schiffer_l2_orthogonality_distinct_eigenvalues`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d`, and any two Schiffer
overdetermined solutions `(u₁, μ₁)` and `(u₂, μ₂)` with `μ₁ ≠ μ₂`:
`∫ x in Ω, u₁ x * u₂ x = 0`.
-/
theorem schiffer_l2_orthogonality_distinct_eigenvalues {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u₁ u₂ : Euc d → ℝ} {μ₁ μ₂ : ℝ}
    (hsch₁ : IsSchifferOverdetermined Ω u₁ μ₁)
    (hsch₂ : IsSchifferOverdetermined Ω u₂ μ₂)
    (hne : μ₁ ≠ μ₂) :
    ∫ x in Ω, u₁ x * u₂ x = 0 := by
  have hmean₁ : ∫ x in Ω, u₁ x = 0 := schiffer_integral_eq_zero hopen hbdd hsch₁
  have hmean₂ : ∫ x in Ω, u₂ x = 0 := schiffer_integral_eq_zero hopen hbdd hsch₂
  rcases hsch₁ with ⟨_, hu₁, hpde₁, hu₁_val, hu₁_grad⟩
  rcases hsch₂ with ⟨_, hu₂, hpde₂, hu₂_val, hu₂_grad⟩
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hu₁ with ⟨M₁, hM₁_nn, hM₁⟩
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hu₂ with ⟨M₂, hM₂_nn, hM₂⟩
  rcases (hcomp.image_of_continuousOn (hu₁.continuousOn.sub continuousOn_const)).isBounded.subset_closedBall
    (0 : ℝ) with ⟨B₁₀, hB₁₀⟩
  rcases (hcomp.image_of_continuousOn (hu₂.continuousOn.sub continuousOn_const)).isBounded.subset_closedBall
    (0 : ℝ) with ⟨B₂₀, hB₂₀⟩
  set B₁ : ℝ := max B₁₀ 0
  set B₂ : ℝ := max B₂₀ 0
  have hB₁_nn : 0 ≤ B₁ := le_max_right _ _
  have hB₂_nn : 0 ≤ B₂ := le_max_right _ _
  have hB₁ : ∀ x ∈ closure Ω, |u₁ x - 1| ≤ B₁ := fun x hx => by
    have hm := hB₁₀ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact le_trans hm (le_max_left _ _)
  have hB₂ : ∀ x ∈ closure Ω, |u₂ x - 1| ≤ B₂ := fun x hx => by
    have hm := hB₂₀ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact le_trans hm (le_max_left _ _)
  have hcoord_zero : ∀ i : Fin d,
      ∫ x in Ω, ((u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x) = 0 := by
    intro i
    let P : Euc d → ℝ := fun x =>
      (u₁ x - 1) * zeroExtPartial Ω i u₂ x - (u₂ x - 1) * zeroExtPartial Ω i u₁ x
    let dP : Euc d → ℝ := fun x =>
      (u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x
    have hP_cont : ContinuousOn P (closure Ω) :=
      ((hu₁.continuousOn.sub continuousOn_const).mul
        (continuousOn_zeroExtPartial_closure hopen hbdd hu₂ hu₂_grad i)).sub
        ((hu₂.continuousOn.sub continuousOn_const).mul
          (continuousOn_zeroExtPartial_closure hopen hbdd hu₁ hu₁_grad i))
    have hP_zero : ∀ x ∈ frontier Ω, P x = 0 := fun x hx => by
      simp [P, hu₁_val x hx, hu₂_val x hx]
    have hdP_deriv : ∀ x ∈ Ω, HasDerivAt (fun t => P (coordLine i x t)) (dP x) (x i) := by
      intro x hx
      have hline : coordLine i x (x i) = x := by
        ext j
        change Function.update (x : Fin d → ℝ) i (x i) j = x j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
      have h1a := (hasDerivAt_u_coordLine' hopen hu₁ i hx).sub_const 1
      have h1b := hasDerivAt_zeroExtPartial_coordLine' hopen hu₂ i hx
      have h2a := (hasDerivAt_u_coordLine' hopen hu₂ i hx).sub_const 1
      have h2b := hasDerivAt_zeroExtPartial_coordLine' hopen hu₁ i hx
      have htot := (h1a.mul h1b).sub (h2a.mul h2b)
      rw [hline, zeroExtPartial_eq_on_open i u₁ hx, zeroExtPartial_eq_on_open i u₂ hx] at htot
      convert htot using 1
      dsimp only [dP]
      ring
    have hdP_cont : ContinuousOn dP Ω :=
      (((hu₁.continuousOn.mono subset_closure).sub continuousOn_const).mul
        (continuousOn_eucPartial2_open hopen hu₂ i)).sub
        (((hu₂.continuousOn.mono subset_closure).sub continuousOn_const).mul
          (continuousOn_eucPartial2_open hopen hu₁ i))
    refine open_bounded_integral_coord_deriv_eq_zero hopen hbdd i hP_cont hP_zero hdP_deriv
      (hdP_cont.aestronglyMeasurable hopen.measurableSet) ⟨B₁ * M₂ + B₂ * M₁, fun x hx => ?_⟩
    have hu₁_at : ContDiffAt ℝ 2 u₁ x := (hu₁.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have hu₂_at : ContDiffAt ℝ 2 u₂ x := (hu₂.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have hp1 : |eucPartial2 i u₁ x| ≤ M₁ :=
      le_trans (abs_eucPartial2_le_iteratedFDeriv hu₁_at i) (hM₁ x hx)
    have hp2 : |eucPartial2 i u₂ x| ≤ M₂ :=
      le_trans (abs_eucPartial2_le_iteratedFDeriv hu₂_at i) (hM₂ x hx)
    calc
      |(u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x|
          ≤ |(u₁ x - 1) * eucPartial2 i u₂ x| + |(u₂ x - 1) * eucPartial2 i u₁ x| := abs_sub _ _
      _ = |u₁ x - 1| * |eucPartial2 i u₂ x| + |u₂ x - 1| * |eucPartial2 i u₁ x| := by
            rw [abs_mul, abs_mul]
      _ ≤ B₁ * M₂ + B₂ * M₁ :=
            add_le_add (mul_le_mul (hB₁ x (subset_closure hx)) hp2 (abs_nonneg _) hB₁_nn)
              (mul_le_mul (hB₂ x (subset_closure hx)) hp1 (abs_nonneg _) hB₂_nn)
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hbdd.measure_lt_top⟩
  have hcoord_int : ∀ i : Fin d,
      IntegrableOn (fun x => (u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x)
        Ω volume := by
    intro i
    have hcont : ContinuousOn
        (fun x => (u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x) Ω :=
      (((hu₁.continuousOn.mono subset_closure).sub continuousOn_const).mul
        (continuousOn_eucPartial2_open hopen hu₂ i)).sub
        (((hu₂.continuousOn.mono subset_closure).sub continuousOn_const).mul
          (continuousOn_eucPartial2_open hopen hu₁ i))
    refine (integrable_const (B₁ * M₂ + B₂ * M₁)).mono'
      (hcont.aestronglyMeasurable hopen.measurableSet) ?_
    rw [ae_restrict_iff' hopen.measurableSet]
    exact Eventually.of_forall fun x hx => by
      have hu₁_at : ContDiffAt ℝ 2 u₁ x := (hu₁.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
      have hu₂_at : ContDiffAt ℝ 2 u₂ x := (hu₂.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
      have hp1 : |eucPartial2 i u₁ x| ≤ M₁ :=
        le_trans (abs_eucPartial2_le_iteratedFDeriv hu₁_at i) (hM₁ x hx)
      have hp2 : |eucPartial2 i u₂ x| ≤ M₂ :=
        le_trans (abs_eucPartial2_le_iteratedFDeriv hu₂_at i) (hM₂ x hx)
      rw [Real.norm_eq_abs]
      calc
        |(u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x|
            ≤ |(u₁ x - 1) * eucPartial2 i u₂ x| + |(u₂ x - 1) * eucPartial2 i u₁ x| := abs_sub _ _
        _ = |u₁ x - 1| * |eucPartial2 i u₂ x| + |u₂ x - 1| * |eucPartial2 i u₁ x| := by
              rw [abs_mul, abs_mul]
        _ ≤ B₁ * M₂ + B₂ * M₁ :=
              add_le_add (mul_le_mul (hB₁ x (subset_closure hx)) hp2 (abs_nonneg _) hB₁_nn)
                (mul_le_mul (hB₂ x (subset_closure hx)) hp1 (abs_nonneg _) hB₂_nn)
  have hsum_zero :
      ∫ x in Ω, (∑ i : Fin d,
        ((u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x)) = 0 := by
    rw [integral_finset_sum Finset.univ fun i _ => hcoord_int i]
    exact Finset.sum_eq_zero fun i _ => hcoord_zero i
  have hcongr :
      ∫ x in Ω, (∑ i : Fin d,
        ((u₁ x - 1) * eucPartial2 i u₂ x - (u₂ x - 1) * eucPartial2 i u₁ x)) =
      ∫ x in Ω, (((μ₁ - μ₂) * (u₁ x * u₂ x) + μ₂ * u₂ x) - μ₁ * u₁ x) := by
    refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (u₁ x - 1) * laplacian u₂ x - (u₂ x - 1) * laplacian u₁ x = _
    have hl₁ : laplacian u₁ x = -μ₁ * u₁ x := by linarith [hpde₁ x hx]
    have hl₂ : laplacian u₂ x = -μ₂ * u₂ x := by linarith [hpde₂ x hx]
    rw [hl₁, hl₂]
    ring
  rw [hcongr] at hsum_zero
  have hint_u₁ : IntegrableOn u₁ Ω volume :=
    (hu₁.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have hint_u₂ : IntegrableOn u₂ Ω volume :=
    (hu₂.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have hint_prod : IntegrableOn (fun x => u₁ x * u₂ x) Ω volume :=
    ((hu₁.continuousOn.mul hu₂.continuousOn).integrableOn_compact hcomp).mono_set subset_closure
  have hint_term1 : IntegrableOn (fun x => (μ₁ - μ₂) * (u₁ x * u₂ x) + μ₂ * u₂ x) Ω volume :=
    (hint_prod.const_mul (μ₁ - μ₂)).add (hint_u₂.const_mul μ₂)
  rw [integral_sub hint_term1 (hint_u₁.const_mul μ₁),
    integral_add (hint_prod.const_mul (μ₁ - μ₂)) (hint_u₂.const_mul μ₂),
    integral_mul_left, integral_mul_left, integral_mul_left,
    hmean₁, hmean₂, mul_zero, mul_zero, add_zero, sub_zero] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_left (sub_ne_zero.mpr hne)

end UniversalSchifferBounds

end PompeiuMathlib
