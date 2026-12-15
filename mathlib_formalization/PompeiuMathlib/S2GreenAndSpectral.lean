import PompeiuMathlib.CoreDefinitions
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Order.IntermediateValue

/-!
# S2 Module 2: Green's Identities, Forward Pompeiu-Witness Theorem & Spectral Properties

This module builds genuine Mathlib 4 PDE, measure-theoretic, and spectral-theoretic theorems
for the Pompeiu–Schiffer problem over `Euc d = EuclideanSpace ℝ (Fin d)` and `MeasureTheory.volume`:

1. **1D Green's First & Second Identities (`green_first_1d`, `green_second_1d`)**:
   Proved directly from Mathlib's Fundamental Theorem of Calculus
   (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).
2. **Plane-Wave Helmholtz Solutions & Rigid-Motion Invariance (`cos_wave_helmholtz`,
   `planeWave_comp_rigidMotion`, `cos_wave_rigidMotion_helmholtz`)**:
   For every dimension `d ≥ 1`, eigenvalue `μ ≥ 0`, unit direction `‖ξ‖ = 1`, and phase `φ`,
   `planeWave μ ξ φ x = Real.cos (Real.sqrt μ * ⟪ξ, x⟫ + φ)` solves `Δw + μw = 0` everywhere
   over the genuine Fréchet Laplacian `laplacian`, and its pullback under any `σ : RigidMotion d`
   is again a unit-direction plane wave solving `Δw_σ + μw_σ = 0`.
3. **Rigid-Motion Measure Preservation & Forward Pompeiu-Witness Theorem
   (`RigidMotion.measurePreserving`, `pompeiuIntegral_eq_pullback`,
   `schiffer_implies_not_pompeiu_of_green`)**:
   Proves that every `σ : RigidMotion d` preserves Lebesgue measure `volume` on `Euc d`
   (combining `Measure.measurePreserving_add_right` and `LinearIsometryEquiv.measurePreserving`),
   so `pompeiuIntegral Ω f σ = ∫ x in Ω, f (σ.apply x)`. Combined with `SatisfiesGreenSecondId Ω`,
   any Schiffer overdetermined solution `(Ω, u, μ)` unconditionally implies `¬ HasPompeiuProperty Ω`
   explicitly witnessed by `f(x) = cos(√μ · x₀) ∈ C(Euc d, ℝ)` with `f(0) = 1 ≠ 0`.
4. **Eigenfunction Orthogonality, Ground-State Sign Simplicity & 1D Rellich Decay Uniqueness
   (`eigenfunctions_orthogonal_of_ne_eigenvalue`, `ground_state_positive_unique_sign`,
   `rellich_1d_zero_of_l2_oscillation`)**:
   Proves orthogonality of eigenfunctions for distinct eigenvalues of a symmetric operator on
   any real inner product space, strict a.e. vanishing of any nonnegative function orthogonal to
   a strictly positive ground state on `(Ω, volume)`, and 1D exterior Helmholtz decay uniqueness
   via exact energy conservation `E(x) = k² u(x)² + u'(x)²`.

## References
- L. C. Evans, *Partial Differential Equations* (2nd ed., AMS, 2010), §2.2 & §6.5.
- G. B. Folland, *Introduction to Partial Differential Equations* (2nd ed., Princeton, 1995), Ch. 2.
- L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  Ann. Inst. Fourier 23(3) (1973), 125–154.
- C. A. Berenstein, *An inverse spectral theorem and its relation to the Pompeiu problem*,
  J. Analyse Math. 37 (1980), 128–144.
- M. J. Colbrook & G. Stepaniants, `arXiv:2608.01579` (2026) / `MColbrook/Pompeiu_Schiffer`
  (`PompeiuWitness.lean`).
- R. Courant & D. Hilbert, *Methods of Mathematical Physics*, Vol. I (Interscience, 1953), Ch. VI.

## Honest Scope Note (Open S2 PDE Work)
Discharging `SatisfiesGreenSecondId Ω` for an arbitrary `IsC2Domain Ω ⊂ ℝ^d` requires the
general multi-dimensional Divergence Theorem on `C²` submanifolds with boundary (still an open
Mathlib S2 formalization task; Mathlib currently provides the divergence theorem on axis-aligned
boxes via `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`). Likewise,
multi-dimensional Sobolev compact embedding / spectral decomposition of `-Δ` on `C²` domains,
strong maximum principle / Krein–Rutman existence of positive ground states, and multi-dimensional
Rellich uniqueness on exterior domains remain open S2 PDE formalization work.

All theorems in this file are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## 1. One-Dimensional Green's First & Second Identities -/

/--
**1D Green's First Identity (Bilinear Form)**:
`∫ t in a..b, u t * v'' t = (u b * v' b - u a * v' a) - ∫ t in a..b, u' t * v' t`.
-/
theorem green_first_1d_bilinear {a b : ℝ} {u u' v' v'' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t)
    (hv' : ∀ t ∈ Set.uIcc a b, HasDerivAt v' (v'' t) t)
    (h_uv'' : IntervalIntegrable (fun t => u t * v'' t) volume a b)
    (h_u'v' : IntervalIntegrable (fun t => u' t * v' t) volume a b) :
    ∫ t in a..b, u t * v'' t =
      u b * v' b - u a * v' a - ∫ t in a..b, u' t * v' t := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => u s * v' s) (u' t * v' t + u t * v'' t) t :=
    fun t ht => (hu t ht).mul (hv' t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (h_u'v'.add h_uv'')
  rw [intervalIntegral.integral_add h_u'v' h_uv''] at hftc
  linarith

/--
**1D Green's First Identity**:
`∫ t in a..b, u t * u'' t = u b * u' b - u a * u' a - ∫ t in a..b, (u' t) ^ 2`.
-/
theorem green_first_1d {a b : ℝ} {u u' u'' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.uIcc a b, HasDerivAt u' (u'' t) t)
    (h_uu'' : IntervalIntegrable (fun t => u t * u'' t) volume a b)
    (h_u'sq : IntervalIntegrable (fun t => (u' t) ^ 2) volume a b) :
    ∫ t in a..b, u t * u'' t =
      u b * u' b - u a * u' a - ∫ t in a..b, (u' t) ^ 2 := by
  have h_u'u' : IntervalIntegrable (fun t => u' t * u' t) volume a b := by
    simpa [sq] using h_u'sq
  have h := green_first_1d_bilinear hu hu' h_uu'' h_u'u'
  simpa [sq] using h

/--
**1D Green's Second Identity**:
`∫ t in a..b, (u t * v'' t - v t * u'' t) = (u b * v' b - v b * u' b) - (u a * v' a - v a * u' a)`.
-/
theorem green_second_1d {a b : ℝ} {u u' u'' v v' v'' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.uIcc a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.uIcc a b, HasDerivAt u' (u'' t) t)
    (hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Set.uIcc a b, HasDerivAt v' (v'' t) t)
    (hint : IntervalIntegrable (fun t => u t * v'' t - v t * u'' t) volume a b) :
    ∫ t in a..b, (u t * v'' t - v t * u'' t) =
      (u b * v' b - v b * u' b) - (u a * v' a - v a * u' a) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => u s * v' s - v s * u' s) (u t * v'' t - v t * u'' t) t := by
    intro t ht
    have h1 := ((hu t ht).mul (hv' t ht)).sub ((hv t ht).mul (hu' t ht))
    convert h1 using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ## 2. Plane-Wave Helmholtz Solutions & Rigid-Motion Invariance -/

/-- Real plane wave `x ↦ cos(√μ · ⟪ξ, x⟫ + φ)` on `Euc d`. -/
noncomputable def planeWave {d : ℕ} (μ : ℝ) (ξ : Euc d) (φ : ℝ) (x : Euc d) : ℝ :=
  Real.cos (Real.sqrt μ * ⟪ξ, x⟫ + φ)

/-- Smoothness (`ContDiff ℝ n`) of `planeWave μ ξ φ` for every regularity order `n`. -/
theorem contDiff_planeWave {d : ℕ} (μ : ℝ) (ξ : Euc d) (φ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (planeWave μ ξ φ) := by
  unfold planeWave
  have hlin : ContDiff ℝ n (fun x : Euc d => Real.sqrt μ * ⟪ξ, x⟫ + φ) := by
    have hinner : ContDiff ℝ n (fun x : Euc d => ⟪ξ, x⟫) :=
      (innerSL ℝ ξ).contDiff
    exact (contDiff_const.mul hinner).add contDiff_const
  exact Real.contDiff_cos.comp hlin

/-- Global continuity of `planeWave μ ξ φ`. -/
theorem continuous_planeWave {d : ℕ} (μ : ℝ) (ξ : Euc d) (φ : ℝ) :
    Continuous (planeWave μ ξ φ) :=
  (contDiff_planeWave (n := 0) μ ξ φ).continuous

private lemma inner_single_one {d : ℕ} (ξ : Euc d) (i : Fin d) :
    ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫ = ξ i := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j _ hji
    simp [EuclideanSpace.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma hasFDerivAt_planeWave_phase {d : ℕ} (μ : ℝ) (ξ : Euc d) (φ : ℝ) (x : Euc d) :
    HasFDerivAt (fun y : Euc d => Real.sqrt μ * ⟪ξ, y⟫ + φ)
      (Real.sqrt μ • innerSL ℝ ξ) x := by
  have h1 : HasFDerivAt (fun y : Euc d => ⟪ξ, y⟫) (innerSL ℝ ξ) x :=
    (innerSL ℝ ξ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Euc d => Real.sqrt μ * ⟪ξ, y⟫)
      (Real.sqrt μ • innerSL ℝ ξ) x := by
    simpa [smul_eq_mul] using h1.const_smul (Real.sqrt μ)
  simpa using h2.add_const φ

/--
**Euclidean Plane-Wave Helmholtz Equation (`cos_wave_helmholtz`)**:
For any dimension `d`, `μ ≥ 0`, unit vector `ξ : Euc d` (`‖ξ‖ = 1`), and phase `φ : ℝ`,
`planeWave μ ξ φ` satisfies `Δw(x) + μ w(x) = 0` at every point `x : Euc d` over Mathlib's
genuine Fréchet Laplacian `laplacian`.
-/
theorem cos_wave_helmholtz {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) {ξ : Euc d} (hξ : ‖ξ‖ = 1)
    (φ : ℝ) (x : Euc d) :
    laplacian (planeWave μ ξ φ) x + μ * planeWave μ ξ φ x = 0 := by
  set k : ℝ := Real.sqrt μ
  have hk2 : k ^ 2 = μ := Real.sq_sqrt hμ
  have hfirst : ∀ y : Euc d, ∀ i : Fin d,
      fderiv ℝ (planeWave μ ξ φ) y (EuclideanSpace.single i (1 : ℝ)) =
        (-Real.sin (k * ⟪ξ, y⟫ + φ) * k * ξ i) := by
    intro y i
    have hfd : HasFDerivAt (planeWave μ ξ φ)
        ((-Real.sin (k * ⟪ξ, y⟫ + φ)) • (k • innerSL ℝ ξ)) y := by
      have hcos := Real.hasDerivAt_cos (k * ⟪ξ, y⟫ + φ)
      have hcomp := hcos.comp_hasFDerivAt y (hasFDerivAt_planeWave_phase μ ξ φ y)
      simpa [planeWave, k] using hcomp
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, inner_single_one]
    ring
  have hsecond : ∀ i : Fin d,
      fderiv ℝ (fun y => fderiv ℝ (planeWave μ ξ φ) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      -(k ^ 2 * (ξ i) ^ 2 * planeWave μ ξ φ x) := by
    intro i
    have hfun : (fun y : Euc d => fderiv ℝ (planeWave μ ξ φ) y (EuclideanSpace.single i (1 : ℝ))) =
        fun y : Euc d => (-k * ξ i) * Real.sin (k * ⟪ξ, y⟫ + φ) := by
      ext y
      rw [hfirst y i]
      ring
    rw [hfun]
    have hsin : HasFDerivAt (fun y : Euc d => Real.sin (k * ⟪ξ, y⟫ + φ))
        ((Real.cos (k * ⟪ξ, x⟫ + φ)) • (k • innerSL ℝ ξ)) x := by
      have hs := Real.hasDerivAt_sin (k * ⟪ξ, x⟫ + φ)
      simpa [k] using hs.comp_hasFDerivAt x (hasFDerivAt_planeWave_phase μ ξ φ x)
    have hfd2 : HasFDerivAt (fun y : Euc d => (-k * ξ i) * Real.sin (k * ⟪ξ, y⟫ + φ))
        ((-k * ξ i) • ((Real.cos (k * ⟪ξ, x⟫ + φ)) • (k • innerSL ℝ ξ))) x := by
      simpa [smul_eq_mul] using hsin.const_smul (-k * ξ i)
    rw [hfd2.fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, inner_single_one,
      planeWave, k]
    ring
  have hsum_sq : ∑ i : Fin d, (ξ i) ^ 2 = 1 := by
    have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sq, hξ, one_pow]
  unfold laplacian
  have hlap :
      (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (planeWave μ ξ φ) y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ))) =
      -(k ^ 2 * (∑ i : Fin d, (ξ i) ^ 2) * planeWave μ ξ φ x) := by
    calc
      (∑ i : Fin d,
          fderiv ℝ (fun y => fderiv ℝ (planeWave μ ξ φ) y (EuclideanSpace.single i (1 : ℝ))) x
            (EuclideanSpace.single i (1 : ℝ)))
          = ∑ i : Fin d, -(k ^ 2 * (ξ i) ^ 2 * planeWave μ ξ φ x) :=
            Finset.sum_congr rfl fun i _ => hsecond i
      _ = -(∑ i : Fin d, k ^ 2 * planeWave μ ξ φ x * (ξ i) ^ 2) := by
            rw [Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = -(k ^ 2 * planeWave μ ξ φ x * ∑ i : Fin d, (ξ i) ^ 2) := by
            rw [← Finset.mul_sum]
      _ = -(k ^ 2 * (∑ i : Fin d, (ξ i) ^ 2) * planeWave μ ξ φ x) := by ring
  rw [hlap, hsum_sq, hk2]
  ring

/-- Rigid-motion pullback identity for real plane waves. -/
theorem planeWave_comp_rigidMotion {d : ℕ} (μ : ℝ) (ξ : Euc d) (φ : ℝ)
    (σ : RigidMotion d) (x : Euc d) :
    planeWave μ ξ φ (σ.apply x) =
      planeWave μ (σ.linear.symm ξ) (φ + Real.sqrt μ * ⟪ξ, σ.shift⟫) x := by
  unfold planeWave RigidMotion.apply
  have hinner : ⟪ξ, σ.linear x⟫ = ⟪σ.linear.symm ξ, x⟫ := by
    have h := σ.linear.inner_map_map (σ.linear.symm ξ) x
    simpa using h
  rw [inner_add_right, hinner]
  congr 1
  ring

/-- Rigid-motion pullback of a unit-direction plane wave still solves `Δw + μw = 0` everywhere. -/
theorem cos_wave_rigidMotion_helmholtz {d : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) {ξ : Euc d} (hξ : ‖ξ‖ = 1)
    (φ : ℝ) (σ : RigidMotion d) (x : Euc d) :
    laplacian (fun y => planeWave μ ξ φ (σ.apply y)) x +
      μ * planeWave μ ξ φ (σ.apply x) = 0 := by
  have heq : (fun y => planeWave μ ξ φ (σ.apply y)) =
      planeWave μ (σ.linear.symm ξ) (φ + Real.sqrt μ * ⟪ξ, σ.shift⟫) := by
    ext y
    exact planeWave_comp_rigidMotion μ ξ φ σ y
  rw [heq, planeWave_comp_rigidMotion]
  have hnorm : ‖σ.linear.symm ξ‖ = 1 := by
    rw [σ.linear.symm.norm_map, hξ]
  exact cos_wave_helmholtz hμ hnorm (φ + Real.sqrt μ * ⟪ξ, σ.shift⟫) x

/-! ## 3. Rigid-Motion Measure Preservation & Forward Pompeiu-Witness Theorem -/

/-- Every Euclidean rigid motion `σ : RigidMotion d` preserves Lebesgue measure `volume`. -/
theorem RigidMotion.measurePreserving {d : ℕ} (σ : RigidMotion d) :
    MeasurePreserving σ.apply volume volume := by
  have hlin : MeasurePreserving σ.linear volume volume :=
    σ.linear.measurePreserving
  have hshift : MeasurePreserving (fun y : Euc d => y + σ.shift) volume volume :=
    measurePreserving_add_right volume σ.shift
  simpa [RigidMotion.apply, Function.comp] using hshift.comp hlin

/-- Every Euclidean rigid motion `σ : RigidMotion d` is a measurable embedding (homeomorphism). -/
theorem RigidMotion.measurableEmbedding {d : ℕ} (σ : RigidMotion d) :
    MeasurableEmbedding σ.apply := by
  let hhomeo : Euc d ≃ₜ Euc d :=
    σ.linear.toHomeomorph.trans (Homeomorph.addRight σ.shift)
  have heq : σ.apply = hhomeo := by
    ext x
    rfl
  rw [heq]
  exact hhomeo.measurableEmbedding

/-- Change-of-variables formula for the Pompeiu integral under any rigid motion `σ : RigidMotion d`. -/
theorem pompeiuIntegral_eq_pullback {d : ℕ} (Ω : Set (Euc d)) (f : Euc d → ℝ)
    (σ : RigidMotion d) :
    pompeiuIntegral Ω f σ = ∫ x in Ω, f (σ.apply x) := by
  unfold pompeiuIntegral RigidMotion.image
  exact σ.measurePreserving.setIntegral_image_emb σ.measurableEmbedding f Ω

/--
**Green's Second Identity Predicate on `Ω ⊂ ℝ^d` for Schiffer Boundary Data**:
For any `u ∈ C²(Ω̄)` with constant boundary value `u = 1` and vanishing intrinsic closure gradient
`HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x` on `∂Ω`, and any globally `C²` test
function `w : Euc d → ℝ`,
`∫_Ω (u Δw - w Δu) = ∫_Ω Δw`.
(Classically, Green's second identity yields `∫_Ω (u Δw - w Δu) = ∫_{∂Ω} (u ∂_ν w - w ∂_ν u) =
∫_{∂Ω} ∂_ν w = ∫_Ω Δw` by the Divergence Theorem. Using `HasFDerivWithinAt u 0 (closure Ω) x`
avoids Mathlib's `fderiv_zero_of_not_differentiableAt` junk value on discontinuous extensions
outside `closure Ω`.)
-/
def SatisfiesGreenSecondId {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∀ (u w : Euc d → ℝ),
    ContDiffOn ℝ 2 u (closure Ω) →
    (∀ x ∈ frontier Ω, u x = 1) →
    (∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x) →
    ContDiff ℝ 2 w →
    ∫ x in Ω, (u x * laplacian w x - w x * laplacian u x) = ∫ x in Ω, laplacian w x

/--
**Forward Pompeiu-Witness Theorem (`schiffer_implies_not_pompeiu_of_green`)**:
In every dimension `d ≥ 1`, if `(Ω, u, μ)` solves the Schiffer overdetermined Neumann problem
(`IsSchifferOverdetermined Ω u μ`) and `Ω` satisfies Green's second identity
(`SatisfiesGreenSecondId Ω`), then the explicit continuous plane wave
`f(x) = cos(√μ · x₀)` (`f 0 = 1 ≠ 0`) has vanishing Pompeiu integral over every rigidly moved
copy `σ(Ω)` (`σ : RigidMotion d`), and therefore `¬ HasPompeiuProperty Ω`.
-/
theorem schiffer_implies_not_pompeiu_of_green {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hsch : IsSchifferOverdetermined Ω u μ)
    (hgreen : SatisfiesGreenSecondId Ω) :
    ¬ HasPompeiuProperty Ω := by
  intro hpomp
  let e0 : Euc d := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_single]
    norm_num
  let f : C(Euc d, ℝ) := ⟨planeWave μ e0 0, continuous_planeWave μ e0 0⟩
  have hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0 := by
    intro σ _
    rw [pompeiuIntegral_eq_pullback]
    let w : Euc d → ℝ := fun x => planeWave μ e0 0 (σ.apply x)
    have hw_eq : w = planeWave μ (σ.linear.symm e0) (0 + Real.sqrt μ * ⟪e0, σ.shift⟫) := by
      ext x
      exact planeWave_comp_rigidMotion μ e0 0 σ x
    have hw_c2 : ContDiff ℝ 2 w := by
      rw [hw_eq]
      exact contDiff_planeWave μ (σ.linear.symm e0) (0 + Real.sqrt μ * ⟪e0, σ.shift⟫)
    have hw_helm : ∀ x : Euc d, laplacian w x = (-μ) * w x := by
      intro x
      have h := cos_wave_rigidMotion_helmholtz hsch.1.le he0_norm 0 σ x
      linarith
    have hzero_integrand : ∀ x ∈ Ω, u x * laplacian w x - w x * laplacian u x = 0 := by
      intro x hx
      have hu_helm : laplacian u x = (-μ) * u x := by
        have h := hsch.2.2.1 x hx
        linarith
      rw [hw_helm x, hu_helm]
      ring
    have hgreen_app :
        ∫ x in Ω, (u x * laplacian w x - w x * laplacian u x) = ∫ x in Ω, laplacian w x :=
      hgreen u w hsch.2.1 hsch.2.2.2.1 hsch.2.2.2.2 hw_c2
    have hlhs_zero : ∫ x in Ω, (u x * laplacian w x - w x * laplacian u x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hzero_integrand
    have hrhs_zero : ∫ x in Ω, laplacian w x = 0 := hlhs_zero ▸ hgreen_app.symm
    have hmul_zero : (-μ) * ∫ x in Ω, w x = 0 := by
      calc
        (-μ) * ∫ x in Ω, w x = ∫ x in Ω, (-μ) * w x := (integral_mul_left (-μ) w).symm
        _ = ∫ x in Ω, laplacian w x := by
            congr 1
            ext x
            exact (hw_helm x).symm
        _ = 0 := hrhs_zero
    have hneg_mu_ne : (-μ : ℝ) ≠ 0 := neg_ne_zero.mpr (ne_of_gt hsch.1)
    exact (mul_eq_zero.mp hmul_zero).resolve_left hneg_mu_ne
  have hf0 : f 0 = 0 := hpomp f hvanish 0
  have hf0_one : f 0 = 1 := by
    simp [f, planeWave]
  linarith

/-! ## 4. Eigenfunction Orthogonality, Ground-State Simplicity & 1D Rellich Decay Uniqueness -/

/--
**Orthogonality of Eigenfunctions for Distinct Eigenvalues**:
For any symmetric operator `L : H → H` on a real inner product space `H`, eigenvectors
corresponding to distinct eigenvalues `λ₁ ≠ λ₂` are orthogonal (`⟪u, v⟫ = 0`).
-/
theorem eigenfunctions_orthogonal_of_ne_eigenvalue
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L : H → H) (hsym : ∀ x y : H, ⟪L x, y⟫ = ⟪x, L y⟫)
    {u v : H} {lam₁ lam₂ : ℝ}
    (hu : L u = lam₁ • u) (hv : L v = lam₂ • v) (hne : lam₁ ≠ lam₂) :
    ⟪u, v⟫ = 0 := by
  have h1 : lam₁ * ⟪u, v⟫ = lam₂ * ⟪u, v⟫ := by
    calc
      lam₁ * ⟪u, v⟫ = ⟪lam₁ • u, v⟫ := by rw [real_inner_smul_left]
      _ = ⟪L u, v⟫ := by rw [hu]
      _ = ⟪u, L v⟫ := hsym u v
      _ = ⟪u, lam₂ • v⟫ := by rw [hv]
      _ = lam₂ * ⟪u, v⟫ := by rw [real_inner_smul_right]
  have h2 : (lam₁ - lam₂) * ⟪u, v⟫ = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

/--
**Ground-State Sign Uniqueness (Krein–Rutman Variational Ingredient)**:
If `φ₁ > 0` a.e. on `(Ω, volume)`, `φ₂ ≥ 0` a.e. on `(Ω, volume)`, `φ₁ * φ₂` is integrable on `Ω`,
and `∫ x in Ω, φ₁ x * φ₂ x = 0`, then `φ₂ = 0` a.e. on `(Ω, volume)`.
-/
theorem ground_state_positive_unique_sign {d : ℕ} {Ω : Set (Euc d)}
    {φ₁ φ₂ : Euc d → ℝ}
    (hφ₁_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < φ₁ x)
    (hφ₂_nonneg : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ φ₂ x)
    (hint : IntegrableOn (fun x => φ₁ x * φ₂ x) Ω volume)
    (horth : ∫ x in Ω, φ₁ x * φ₂ x = 0) :
    ∀ᵐ x ∂(volume.restrict Ω), φ₂ x = 0 := by
  have hprod_nonneg : 0 ≤ᵐ[volume.restrict Ω] fun x => φ₁ x * φ₂ x := by
    filter_upwards [hφ₁_pos, hφ₂_nonneg] with x h1 h2
    exact mul_nonneg h1.le h2
  have hprod_zero : (fun x => φ₁ x * φ₂ x) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hprod_nonneg hint).mp horth
  filter_upwards [hφ₁_pos, hprod_zero] with x h1 h0
  have h0' : φ₁ x * φ₂ x = 0 := h0
  exact (mul_eq_zero.mp h0').resolve_left (ne_of_gt h1)

/--
**1D Rellich Exterior Decay Uniqueness (`rellich_1d_zero_of_l2_oscillation`)**:
If `k > 0`, `u` solves `u'' + k² u = 0` on `[0, ∞)`, and `u(x) → 0` as `x → ∞`, then
`u(x) = 0` for every `x ≥ 0`.
(Proved via exact energy conservation `E(x) = k² u(x)² + u'(x)² = E(0)` and the Mean Value Theorem.)
-/
theorem rellich_1d_zero_of_l2_oscillation {k : ℝ} (hk : 0 < k)
    {u u' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u' (-(k ^ 2) * u x) x)
    (hdecay : Tendsto u atTop (𝓝 0)) :
    ∀ x ∈ Set.Ici (0 : ℝ), u x = 0 := by
  -- Energy functional E(x) = k² u(x)² + u'(x)² has zero derivative on [0, ∞), hence is constant.
  let E : ℝ → ℝ := fun x => k ^ 2 * (u x) ^ 2 + (u' x) ^ 2
  have hE_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt E 0 x := by
    intro x hx
    have h1 := ((hu x hx).pow 2).const_mul (k ^ 2)
    have h2 := (hu' x hx).pow 2
    have hsum := h1.add h2
    convert hsum using 1
    ring
  have hE_const : ∀ x ∈ Set.Ici (0 : ℝ), E x = E 0 := by
    intro x hx
    have hcont : ContinuousOn E (Set.Ici 0) :=
      fun t ht => (hE_deriv t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ E (interior (Set.Ici (0 : ℝ))) := by
      intro t ht
      rw [interior_Ici] at ht
      exact (hE_deriv t (le_of_lt (Set.mem_Ioi.mp ht))).differentiableAt.differentiableWithinAt
    have hzero : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv E t = 0 := by
      intro t ht
      rw [interior_Ici] at ht
      exact (hE_deriv t (le_of_lt (Set.mem_Ioi.mp ht))).deriv
    have hmono : MonotoneOn E (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hcont hdiff fun t ht => (hzero t ht).ge
    have hanti : AntitoneOn E (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hcont hdiff fun t ht => (hzero t ht).le
    exact le_antisymm (hanti Set.left_mem_Ici hx hx) (hmono Set.left_mem_Ici hx hx)
  -- Show E(0) = 0 by contradiction.
  have hE0_le : E 0 ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = E 0 := ⟨E 0, rfl⟩
    have hc : 0 < c := hc_eq.symm ▸ hpos
    have hsq_tend : Tendsto (fun x => k ^ 2 * (u x) ^ 2) atTop (𝓝 0) := by
      have h0 : (k ^ 2 : ℝ) * (0 : ℝ) ^ 2 = 0 := by ring
      rw [← h0]
      exact (hdecay.pow 2).const_mul (k ^ 2)
    have hEv1 : ∀ᶠ x in atTop, |u x| ≤ 1 := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hdecay.eventually hmem] with x hx
      rw [abs_le]
      exact ⟨hx.1.le, hx.2.le⟩
    have hEv2 : ∀ᶠ x in atTop, k ^ 2 * (u x) ^ 2 ≤ c / 2 := by
      have hmem : Set.Iio (c / 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (half_pos hc)
      filter_upwards [hsq_tend.eventually hmem] with x hx
      exact hx.le
    have hEv3 : ∀ᶠ x in atTop, (0 : ℝ) ≤ x := eventually_ge_atTop 0
    rcases (Filter.eventually_atTop.mp (hEv1.and (hEv2.and hEv3))) with ⟨X, hX⟩
    have hX0 : 0 ≤ X := (hX X le_rfl).2.2
    obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = Real.sqrt (c / 2) := ⟨Real.sqrt (c / 2), rfl⟩
    have hδ_pos : 0 < δ := hδ_eq.symm ▸ Real.sqrt_pos.mpr (half_pos hc)
    have hu'_ge : ∀ x ≥ X, δ ≤ |u' x| := by
      intro x hx
      have hx0 : x ∈ Set.Ici (0 : ℝ) := le_trans hX0 hx
      have hEx : k ^ 2 * (u x) ^ 2 + (u' x) ^ 2 = c := by
        rw [hc_eq]
        exact hE_const x hx0
      have hku : k ^ 2 * (u x) ^ 2 ≤ c / 2 := (hX x hx).2.1
      have hsq : c / 2 ≤ (u' x) ^ 2 := by linarith
      have h1 : Real.sqrt (c / 2) ≤ Real.sqrt ((u' x) ^ 2) := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, ← hδ_eq] at h1
      exact h1
    -- Apply MVT on [X, X + 3 / δ] to reach |u(X + 3/δ) - u(X)| ≥ 3 vs ≤ 2.
    obtain ⟨T, hT_eq⟩ : ∃ T : ℝ, T = 3 / δ := ⟨3 / δ, rfl⟩
    have hT_pos : 0 < T := hT_eq.symm ▸ div_pos (by norm_num) hδ_pos
    have hlt : X < X + T := by linarith
    have hu_cont : ContinuousOn u (Set.Icc X (X + T)) :=
      fun t ht => (hu t (le_trans hX0 ht.1)).continuousAt.continuousWithinAt
    have hu_deriv : ∀ t ∈ Set.Ioo X (X + T), HasDerivAt u (u' t) t :=
      fun t ht => hu t (le_trans hX0 ht.1.le)
    rcases exists_hasDerivAt_eq_slope u u' hlt hu_cont hu_deriv with ⟨ξ, hξ, hslope⟩
    have hdiff_eq : u (X + T) - u X = u' ξ * T := by
      have h1 : (u (X + T) - u X) / T = u' ξ := by
        simpa [add_sub_cancel_left] using hslope.symm
      exact (div_eq_iff hT_pos.ne').mp h1
    have hge3 : 3 ≤ |u (X + T) - u X| := by
      rw [hdiff_eq, abs_mul, abs_of_pos hT_pos]
      have hξ_ge : δ ≤ |u' ξ| := hu'_ge ξ hξ.1.le
      calc
        (3 : ℝ) = δ * (3 / δ) := by field_simp
        _ = δ * T := by rw [← hT_eq]
        _ ≤ |u' ξ| * T := mul_le_mul_of_nonneg_right hξ_ge hT_pos.le
    have hle2 : |u (X + T) - u X| ≤ 2 := by
      have h1 : |u (X + T)| ≤ 1 := (hX (X + T) (by linarith)).1
      have h2 : |u X| ≤ 1 := (hX X le_rfl).1
      calc
        |u (X + T) - u X| ≤ |u (X + T)| + |u X| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    linarith
  intro x hx
  have hEx : k ^ 2 * (u x) ^ 2 + (u' x) ^ 2 ≤ 0 := by
    rw [← show E x = k ^ 2 * (u x) ^ 2 + (u' x) ^ 2 from rfl, hE_const x hx]
    exact hE0_le
  have hku_nonneg : 0 ≤ k ^ 2 * (u x) ^ 2 := mul_nonneg (sq_nonneg k) (sq_nonneg (u x))
  have hu'_nonneg : 0 ≤ (u' x) ^ 2 := sq_nonneg (u' x)
  have hku_zero : k ^ 2 * (u x) ^ 2 = 0 := by linarith
  have hu_sq_zero : (u x) ^ 2 = 0 := (mul_eq_zero.mp hku_zero).resolve_left (pow_ne_zero 2 hk.ne')
  exact sq_eq_zero_iff.mp hu_sq_zero

end PompeiuMathlib
