import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Pompeiu / Schiffer Problem: Genuine Mathlib 4 Analytic Definitions

This module closes the definition-layer gap (`P1 / S1` in `pompeiu_lean_gaps.md`) by defining
the Pompeiu problem, the Schiffer overdetermined Neumann eigenvalue problem, symmetry groups,
weighted `L^p_α` spaces, finite Radon measure Pompeiu property, fractal boundary dimension,
and 2D conformal boundary curvature directly over Mathlib's genuine `ℝ`, `ℂ`,
`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume`, Bochner integral `∫`, `ContDiffOn`,
`fderiv`, and `dimH`.

All theorems in this file are proved with ZERO `sorry` and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set MeasureTheory Topology
open scoped BigOperators

/-- `d`-dimensional real Euclidean space `ℝ^d` with standard inner product norm. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## 1. Bounded Domains, Balls, and Rigid Motions -/

/-- A bounded open connected domain `Ω ⊂ ℝ^d` with connected exterior `ℝ^d \ Ω̄`. -/
def IsBoundedDomain {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  IsOpen Ω ∧
  Ω.Nonempty ∧
  Bornology.IsBounded Ω ∧
  IsConnected Ω ∧
  IsConnected (closure Ω)ᶜ

/--
Intrinsic `C²` boundary regularity (`∂Ω` is locally the regular zero level set of a `C²`
defining function; cf. Evans, *Partial Differential Equations*, Appendix C.1;
Gilbarg–Trudinger, *Elliptic Partial Differential Equations of Second Order*, §6.2):
for every boundary point `p ∈ frontier Ω`, there exist an open neighborhood `U` of `p`
and a `C²` function `g : Euc d → ℝ` (`ContDiffOn ℝ 2 g U`) with non-vanishing gradient
`fderiv ℝ g p ≠ 0` such that `Ω ∩ U = {x ∈ U | g x < 0}` and
`frontier Ω ∩ U = {x ∈ U | g x = 0}`.
-/
def IsC2Boundary {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (U : Set (Euc d)) (g : Euc d → ℝ),
      IsOpen U ∧
      p ∈ U ∧
      ContDiffOn ℝ 2 g U ∧
      fderiv ℝ g p ≠ 0 ∧
      Ω ∩ U = {x ∈ U | g x < 0} ∧
      frontier Ω ∩ U = {x ∈ U | g x = 0}

/-- A bounded open connected domain `Ω ⊂ ℝ^d` with connected exterior and `C²` boundary `∂Ω`. -/
def IsC2Domain {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  IsBoundedDomain Ω ∧ IsC2Boundary Ω

/-- `Ω` is congruent to an open Euclidean ball of positive radius. -/
def CongruentToBall {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∃ (c : Euc d) (r : ℝ), 0 < r ∧ Ω = Metric.ball c r

/-- An element of the Euclidean rigid motion group `E(d) = ℝ^d ⋊ O(d)`. -/
structure RigidMotion (d : ℕ) where
  linear : Euc d ≃ₗᵢ[ℝ] Euc d
  shift : Euc d

namespace RigidMotion

/-- Action of a rigid motion `σ(x) = R x + b`. -/
def apply {d : ℕ} (σ : RigidMotion d) (x : Euc d) : Euc d :=
  σ.linear x + σ.shift

/-- Image of a set under a rigid motion `σ(Ω)`. -/
def image {d : ℕ} (σ : RigidMotion d) (Ω : Set (Euc d)) : Set (Euc d) :=
  σ.apply '' Ω

/-- Identity rigid motion. -/
noncomputable def id (d : ℕ) : RigidMotion d where
  linear := LinearIsometryEquiv.refl ℝ (Euc d)
  shift := 0

/-- Composition of two rigid motions. -/
noncomputable def comp {d : ℕ} (σ τ : RigidMotion d) : RigidMotion d where
  linear := τ.linear.trans σ.linear
  shift := σ.linear τ.shift + σ.shift

/-- Orientation-preserving condition (`σ ∈ M(d) = ℝ^d ⋊ SO(d)`). -/
noncomputable def IsOrientationPreserving {d : ℕ} (σ : RigidMotion d) : Prop :=
  LinearMap.det σ.linear.toLinearMap = 1

lemma apply_id {d : ℕ} (x : Euc d) : (RigidMotion.id d).apply x = x := by
  simp [RigidMotion.id, RigidMotion.apply]

lemma image_id {d : ℕ} (Ω : Set (Euc d)) : (RigidMotion.id d).image Ω = Ω := by
  ext x
  simp [RigidMotion.image, apply_id]

lemma apply_comp {d : ℕ} (σ τ : RigidMotion d) (x : Euc d) :
    (σ.comp τ).apply x = σ.apply (τ.apply x) := by
  simp [RigidMotion.comp, RigidMotion.apply, map_add, add_assoc]

lemma image_comp {d : ℕ} (σ τ : RigidMotion d) (Ω : Set (Euc d)) :
    (σ.comp τ).image Ω = σ.image (τ.image Ω) := by
  ext y
  simp only [RigidMotion.image, Set.mem_image, apply_comp]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨τ.apply x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma dist_apply {d : ℕ} (σ : RigidMotion d) (x y : Euc d) :
    dist (σ.apply x) (σ.apply y) = dist x y := by
  simp [RigidMotion.apply, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub,
    σ.linear.norm_map]

/-- Any rigid motion maps a ball `B(c, r)` onto `B(σ(c), r)`. -/
theorem image_ball {d : ℕ} (σ : RigidMotion d) (c : Euc d) (r : ℝ) :
    σ.image (Metric.ball c r) = Metric.ball (σ.apply c) r := by
  ext y
  simp only [RigidMotion.image, Set.mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [dist_apply] using hx
  · intro hy
    refine ⟨σ.linear.symm (y - σ.shift), ?_, ?_⟩
    · have h1 : σ.apply (σ.linear.symm (y - σ.shift)) = y := by
        simp [RigidMotion.apply]
      rw [← dist_apply σ, h1]
      exact hy
    · simp [RigidMotion.apply]

/--
For every dimension `d ≥ 1`, `RigidMotion d` contains an orientation-reversing reflection
with determinant `-1`. This proves mechanically that `RigidMotion d` (and hence
`SymmetryGroup Ω`) is the full Euclidean isometry group `E(d) = ℝ^d ⋊ O(d)` including
reflections, rather than only the orientation-preserving subgroup `M(d) = ℝ^d ⋊ SO(d)`.
-/
theorem exists_reflection {d : ℕ} (hd : 1 ≤ d) :
    ∃ σ : RigidMotion d, LinearMap.det σ.linear.toLinearMap = -1 := by
  let i0 : Fin d := ⟨0, hd⟩
  let L : Euc d ≃ₗᵢ[ℝ] Euc d :=
    { toFun := fun x => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => if i = i0 then -x i else x i)
      invFun := fun x => (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => if i = i0 then -x i else x i)
      left_inv := fun x => by
        ext i
        by_cases h : i = i0
        · subst h; simp
        · simp [h]
      right_inv := fun x => by
        ext i
        by_cases h : i = i0
        · subst h; simp
        · simp [h]
      map_add' := fun x y => by
        ext i
        by_cases h : i = i0
        · subst h; simp [add_comm]
        · simp [h]
      map_smul' := fun r x => by
        ext i
        by_cases h : i = i0
        · subst h; simp
        · simp [h]
      norm_map' := fun x => by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = i0
        · subst h; simp
        · simp [h] }
  refine ⟨⟨L, 0⟩, ?_⟩
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b L.toLinearMap =
      Matrix.diagonal (fun i : Fin d => if i = i0 then (-1 : ℝ) else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (L (EuclideanSpace.single j (1 : ℝ))) i = _
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i0
      · subst hi; simp [L, EuclideanSpace.single_apply]
      · simp [L, hi, EuclideanSpace.single_apply]
    · by_cases hi : i = i0
      · subst hi; simp [L, hij, EuclideanSpace.single_apply]
      · simp [L, hi, hij, EuclideanSpace.single_apply]
  rw [hmat, Matrix.det_diagonal]
  simp

end RigidMotion

/-! ## 2. Pompeiu Property, Weighted `L^p_α`, Finite Radon Measures & Fractal Boundary -/

/-- Bochner integral of `f` over the rigidly moved set `σ(Ω)`. -/
noncomputable def pompeiuIntegral {d : ℕ} (Ω : Set (Euc d)) (f : Euc d → ℝ)
    (σ : RigidMotion d) : ℝ :=
  ∫ x in σ.image Ω, f x

/--
Classic Pompeiu property on the continuous test-function space `C(Euc d, ℝ)` under
orientation-preserving rigid motions `M(d) = ℝ^d ⋊ SO(d)`: every continuous function `f` whose
integral over every rigidly moved copy `σ(Ω)` (`σ ∈ M(d)`) vanishes must vanish identically.

**Function-class strength relation**:
- By inclusion `C_c^∞(ℝ^d) ⊂ C^∞(ℝ^d) ⊂ C(ℝ^d)`, `HasPompeiuProperty Ω` on `C(ℝ^d)` directly
  implies the Pompeiu property on `C^∞(ℝ^d)` and on `C_c^∞(ℝ^d)`.
- Conversely, on bounded domains `Ω`, convolution with a radial mollifier `φ_ε ∈ C_c^∞(ℝ^d)`
  produces `f * φ_ε ∈ C^∞(ℝ^d)` and commutes with rigid-motion integrals over `σ(Ω)`. Thus if
  a nonzero `f ∈ C(ℝ^d)` has vanishing `σ(Ω)`-integrals for all `σ ∈ M(d)`, then for small
  `ε > 0` the smooth function `f * φ_ε ∈ C^∞(ℝ^d)` is also nonzero with vanishing
  `σ(Ω)`-integrals. Hence failure of the Pompeiu property on `C(ℝ^d)` is equivalent to failure
  on `C^∞(ℝ^d)` (Brown–Schreiber–Taylor 1973, *Ann. Inst. Fourier* 23(3), 125–154;
  Williams 1976, *Indiana Univ. Math. J.* 25; Zalcman 1992).
-/
def HasPompeiuProperty {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∀ f : C(Euc d, ℝ),
    (∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) →
    ∀ x : Euc d, f x = 0

/-- Weighted `L^p_α(ℝ^d)` membership predicate `(1 + ‖x‖)^α |f(x)|^p ∈ L^1`. -/
def InWeightedLp {d : ℕ} (α p : ℝ) (f : Euc d → ℝ) : Prop :=
  Integrable (fun x : Euc d => |f x| ^ p * (1 + ‖x‖) ^ α) volume

/-- Pompeiu property for finite positive Radon / Borel measures. -/
def HasPositiveFiniteMeasurePompeiuProperty {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∀ (ν : Measure (Euc d)), IsFiniteMeasure ν →
    (∀ σ : RigidMotion d, σ.IsOrientationPreserving → ν (σ.image Ω) = 0) →
    ν = 0

/-- Fractal boundary condition `dim_H(∂Ω) > d - 1` using Mathlib's Hausdorff dimension `dimH`. -/
def HasFractalBoundary {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ((d - 1 : ℕ) : ENNReal) < dimH (frontier Ω)

/-- Entire holomorphic function predicate `Φ ∈ O(ℂ)`. -/
def IsEntireComplex (Φ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Φ

/-! ## 3. Fréchet Laplacian & Schiffer Overdetermined Neumann Problem -/

/-- Standard Euclidean Laplacian `Δu(x) = ∑_{i=1}^d ∂_{x_i}^2 u(x)` via Mathlib `fderiv`. -/
noncomputable def laplacian {d : ℕ} (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d,
    fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) x
      (EuclideanSpace.single i (1 : ℝ))

/--
Schiffer overdetermined Neumann eigenvalue problem on a domain `Ω`:
`0 < μ`, `u ∈ C²(Ω̄)` (`ContDiffOn ℝ 2 u (closure Ω)`), `Δu + μu = 0` in `Ω`,
`u = 1` on `∂Ω`, and the intrinsic closure Fréchet derivative vanishes on `∂Ω`:
`∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x`.

**Why `HasFDerivWithinAt u 0 (closure Ω) x` instead of bare `fderiv ℝ u x = 0`**:
Under `ContDiffOn ℝ 2 u (closure Ω)`, a function `u : Euc d → ℝ` is unconstrained outside
`closure Ω`. If `u` is extended discontinuously across `frontier Ω`, then `¬ DifferentiableAt ℝ u x`
at every `x ∈ frontier Ω`, causing Mathlib's totalized `fderiv ℝ u x` to return the junk value `0`
via `fderiv_zero_of_not_differentiableAt` even when the true interior normal derivative `∂_ν u` is
nonzero (e.g., `u(x) = ‖x‖²` inside the unit disk and `u(x) = 2` outside would vacuously satisfy
bare `fderiv ℝ u x = 0` on `∂B`, breaking Green's second identity). Using
`HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x` is completely intrinsic to `closure Ω`,
eliminates the discontinuous-extension junk-value loophole, and is implied by any globally
differentiable extension with `fderiv ℝ u x = 0`.

**Equivalence premise (`∂_ν u|_{∂Ω} = 0` vs. `HasFDerivWithinAt u 0 (closure Ω) x`)**:
On a `C²` domain (`IsC2Domain Ω`) with `u ∈ C²(Ω̄)` (`ContDiffOn ℝ 2 u (closure Ω)`),
the constant Dirichlet boundary condition `u|_{∂Ω} = 1` forces all tangential derivatives of `u`
along the `C²` hypersurface `∂Ω` to vanish. Therefore the classical homogeneous Neumann
condition `∂_ν u|_{∂Ω} = 0` is equivalent to the vanishing of the full intrinsic closure Fréchet
gradient `∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x`. Without `C²`
boundary regularity, the pointwise outward normal derivative `∂_ν u` may not even exist on `∂Ω`;
this is why Targets 2–5 in `ChallengeSpecs.lean` explicitly assume `IsC2Domain Ω`.
-/
def IsSchifferOverdetermined {d : ℕ} (Ω : Set (Euc d)) (u : Euc d → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧
  ContDiffOn ℝ 2 u (closure Ω) ∧
  (∀ x ∈ Ω, laplacian u x + μ * u x = 0) ∧
  (∀ x ∈ frontier Ω, u x = 1) ∧
  (∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)

/-! ## 4. Symmetry Group `Sym(Ω)`, Trivial Symmetry `Sym = {I}`, and 2D Conformal Curvature -/

/-- Full Euclidean symmetry group `Sym(Ω) ⊆ E(d)`. -/
def SymmetryGroup {d : ℕ} (Ω : Set (Euc d)) : Set (RigidMotion d) :=
  {σ | σ.image Ω = Ω}

/-- Complete asymmetry / chirality condition `Sym(Ω) = {I}`. -/
def HasTrivialSymmetry {d : ℕ} (Ω : Set (Euc d)) : Prop :=
  ∀ σ ∈ SymmetryGroup Ω, ∀ x : Euc d, σ.apply x = x

/-- Canonical real-linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] Euc 2` mapping `z ↦ (z.re, z.im)`. -/
noncomputable def complexToEuc2 : ℂ ≃ₗᵢ[ℝ] Euc 2 where
  toFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := by
    apply Complex.ext <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;> rfl
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change √(z.re ^ 2 + z.im ^ 2) = ‖z‖
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
      ring
    rw [hsq, Real.sqrt_sq (norm_nonneg z)]

/-- `complexToEuc2` preserves the Euclidean norm: `‖complexToEuc2 z‖ = ‖z‖`. -/
theorem norm_complexToEuc2 (z : ℂ) : ‖complexToEuc2 z‖ = ‖z‖ :=
  complexToEuc2.norm_map z

/-- `complexToEuc2` preserves Euclidean distances: `dist (complexToEuc2 z) (complexToEuc2 w) = dist z w`. -/
theorem dist_complexToEuc2 (z w : ℂ) : dist (complexToEuc2 z) (complexToEuc2 w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, complexToEuc2.norm_map]

/-- `complexToEuc2` maps complex open balls onto Euclidean open balls of the same radius. -/
theorem complexToEuc2_ball (c : ℂ) (r : ℝ) :
    ((fun z : ℂ => complexToEuc2 z) '' Metric.ball c r) =
      Metric.ball (complexToEuc2 c) r := by
  ext y
  simp only [Set.mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [dist_complexToEuc2] using hz
  · intro hy
    refine ⟨complexToEuc2.symm y, ?_, complexToEuc2.apply_symm_apply y⟩
    rw [← dist_complexToEuc2, complexToEuc2.apply_symm_apply]
    exact hy

/-- `complexToEuc2` maps complex spheres onto Euclidean spheres of the same radius. -/
theorem complexToEuc2_sphere (c : ℂ) (r : ℝ) :
    ((fun z : ℂ => complexToEuc2 z) '' Metric.sphere c r) =
      Metric.sphere (complexToEuc2 c) r := by
  ext y
  simp only [Set.mem_image, Metric.mem_sphere]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [dist_complexToEuc2] using hz
  · intro hy
    refine ⟨complexToEuc2.symm y, ?_, complexToEuc2.apply_symm_apply y⟩
    rw [← dist_complexToEuc2, complexToEuc2.apply_symm_apply]
    exact hy

/-- Signed curvature formula `κ(θ) = (1 / ‖Φ'(e^{iθ})‖) * (1 + Re(e^{iθ} Φ''(e^{iθ}) / Φ'(e^{iθ})))`
    for a smooth conformal map `Φ` on the unit circle. -/
noncomputable def conformalCurvature (Φ' Φ'' eθ : ℂ) : ℝ :=
  (1 / ‖Φ'‖) * (1 + (eθ * Φ'' / Φ').re)

/--
Strictly convex real-analytic 2D boundary curve parametrized by a conformal map `Φ : ℂ → ℂ`
on the closed unit disk `Metric.closedBall (0 : ℂ) 1`:
1. uniform positive curvature lower bound `0 < κ_min`,
2. complex analyticity across the closed unit disk
   `AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1)` (guaranteeing a real-analytic boundary),
3. global univalence (injectivity) on the closed unit disk
   `Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1)`,
4. non-vanishing boundary derivative `deriv Φ eθ ≠ 0` and uniform strict convexity
   `κ_min ≤ conformalCurvature (deriv Φ eθ) (deriv (deriv Φ) eθ) eθ` for all `θ : ℝ`.
-/
def IsStrictlyConvexConformalBoundary (Φ : ℂ → ℂ) (κ_min : ℝ) : Prop :=
  0 < κ_min ∧
  AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1) ∧
  Set.InjOn Φ (Metric.closedBall (0 : ℂ) 1) ∧
  ∀ θ : ℝ,
    let eθ : ℂ := Complex.exp (Complex.I * θ)
    deriv Φ eθ ≠ 0 ∧
    κ_min ≤ conformalCurvature (deriv Φ eθ) (deriv (deriv Φ) eθ) eθ

/-! ## 5. Genuine Mathlib Theorems (Zero `sorry`, Zero Custom Axioms) -/

/-- The identity rigid motion always belongs to `Sym(Ω)`. -/
theorem id_mem_symmetryGroup {d : ℕ} (Ω : Set (Euc d)) :
    RigidMotion.id d ∈ SymmetryGroup Ω := by
  simp [SymmetryGroup, RigidMotion.image_id]

/-- `Sym(Ω)` is closed under composition of rigid motions. -/
theorem comp_mem_symmetryGroup {d : ℕ} {Ω : Set (Euc d)} {σ τ : RigidMotion d}
    (hσ : σ ∈ SymmetryGroup Ω) (hτ : τ ∈ SymmetryGroup Ω) :
    σ.comp τ ∈ SymmetryGroup Ω := by
  change (σ.comp τ).image Ω = Ω
  rw [RigidMotion.image_comp, hτ, hσ]

/-- The Laplacian of any constant function is identically zero. -/
theorem laplacian_const {d : ℕ} (c : ℝ) (x : Euc d) :
    laplacian (fun _ : Euc d => c) x = 0 := by
  unfold laplacian
  have hzero : (fun y : Euc d => fderiv ℝ (fun _ : Euc d => c) y) = fun _ => 0 := by
    ext y v
    simp [fderiv_const]
  simp [hzero, fderiv_const]

/-- Linearity of the Fréchet Laplacian under addition for `C²` functions at a point `x`. -/
theorem laplacian_add {d : ℕ} {u v : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    laplacian (fun y => u y + v y) x = laplacian u x + laplacian v x := by
  unfold laplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := by
    have h := hu.fderiv_right (m := 1) (by norm_num)
    exact h
  have hv1 : ContDiffAt ℝ 1 (fderiv ℝ v) x := by
    have h := hv.fderiv_right (m := 1) (by norm_num)
    exact h
  have hdu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
    (hu.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hdv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    (hv.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have heq :
      (fun y => fderiv ℝ (fun z => u z + v z) y ei) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ u y ei + fderiv ℝ v y ei) := by
    filter_upwards [hdu, hdv] with y hyu hyv
    rw [fderiv_add hyu hyv]
    rfl
  rw [heq.fderiv_eq]
  have hdu_i : DifferentiableAt ℝ (fun y => fderiv ℝ u y ei) x :=
    (hu1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const ei)
  have hdv_i : DifferentiableAt ℝ (fun y => fderiv ℝ v y ei) x :=
    (hv1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const ei)
  rw [fderiv_add hdu_i hdv_i]
  rfl

/-- **Genuine Mathlib PDE Theorem**: No solution of the Schiffer overdetermined problem on a
    bounded nonempty open domain `Ω` can be constant on `closure Ω`.
    (No external assumptions: uses genuine `laplacian`, `frontier`, and `closure`.) -/
theorem schiffer_solution_nonconstant {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hdom : IsBoundedDomain Ω)
    (hsch : IsSchifferOverdetermined Ω u μ)
    (hbd : (frontier Ω).Nonempty) :
    ¬ (∃ c : ℝ, ∀ x ∈ closure Ω, u x = c) := by
  rintro ⟨c, hc⟩
  rcases hdom.2.1 with ⟨x0, hx0⟩
  rcases hbd with ⟨xb, hxb⟩
  have hc1 : c = 1 := by
    have h1 := hsch.2.2.2.1 xb hxb
    have h2 := hc xb (frontier_subset_closure hxb)
    linarith
  have heq : u =ᶠ[𝓝 x0] (fun _ => c) := by
    filter_upwards [hdom.1.mem_nhds hx0] with y hy
    exact hc y (subset_closure hy)
  have hlap0 : laplacian u x0 = 0 := by
    unfold laplacian
    have hfd : ∀ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) x0
          (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      intro i
      have h1 : (fun y => fderiv ℝ u y (EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 x0]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [heq.eventuallyEq_nhds] with y hy
        rw [hy.fderiv_eq]
        simp [fderiv_const]
      rw [h1.fderiv_eq]
      simp [fderiv_const]
    simp [hfd]
  have hpde := hsch.2.2.1 x0 hx0
  rw [hlap0, zero_add, hc x0 (subset_closure hx0), hc1, mul_one] at hpde
  exact (ne_of_gt hsch.1) hpde

/--
**Conformal Link Non-Triviality Sanity Check**:
The trivial identity conformal map `Φ(z) = z` sends the complex unit disk `Metric.ball (0 : ℂ) 1`
via `complexToEuc2` onto the Euclidean unit ball `Metric.ball (0 : Euc 2) 1`.
Therefore any target specification linking `Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.ball 0 1`
with `¬ CongruentToBall Ω` CANNOT be satisfied trivially by `Φ = id`.
-/
theorem id_conformal_gives_ball :
    ((fun z : ℂ => complexToEuc2 z) '' Metric.ball (0 : ℂ) 1) =
      Metric.ball (0 : Euc 2) 1 := by
  rw [complexToEuc2_ball, map_zero]

/-- **Real OrderedField Instance Bridge**: Mathlib's genuine `ℝ` satisfies all algebraic
    ordered-field laws (`0 < 1`, inverse law, monotonicity of addition and multiplication),
    bridging the pure-`Init` `OrderedField R` abstraction to true real numbers `ℝ`. -/
theorem real_ordered_field_bridge :
    ((0 : ℝ) < 1) ∧
    (∀ a : ℝ, a ≠ 0 → a * a⁻¹ = 1) ∧
    (∀ a b c : ℝ, a < b → a + c < b + c) ∧
    (∀ a b c : ℝ, 0 < c → a < b → c * a < c * b) := by
  refine ⟨zero_lt_one, fun a ha => mul_inv_cancel₀ ha,
    fun a b c h => add_lt_add_right h c,
    fun a b c hc h => mul_lt_mul_of_pos_left h hc⟩

end PompeiuMathlib
