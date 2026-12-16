import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S4HighDimSpectralAndPohozaev
import PompeiuMathlib.S4Target4ChiralAndSymmetry
import PompeiuMathlib.S4SpectralFloorsD4D5AndD1
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# S4 Module: All-Dimensional Noether Bordered Elimination (Theorem G3.4) and
# Unconditional Exact `Sym(Ω) = D₁` Symmetry Classification via Coprime Complex Moments

This module formalizes two unconditional analytic pillars for the Pompeiu–Schiffer program
over genuine Mathlib 4 `ℝ`, `ℂ`, `Euc d = EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume`,
Bochner integrals `∫`, `Matrix`, and Fréchet derivatives `fderiv` (with ZERO `sorry`, ZERO
`admit`, ZERO `native_decide`, ZERO custom `axiom`s, ZERO `structure` declarations, and ZERO
compiler warnings):

## Pillar 1 — All-Dimensional Theorem G3.4: Exact Pointwise Noether Divergence Identity & Bordered Elimination
For EVERY dimension `d : ℕ`, EVERY infinitesimal Euclidean Killing vector field
`killingField v A x = v + A x` (with skew-symmetric `A : Euc d →L[ℝ] Euc d`,
`∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫`), and its directional derivative
`killingDeriv v A u x = fderiv ℝ u x (v + A x)`:
1. **`killingField_div_eq_zero`**: every Killing field is divergence-free (`div X = 0` pointwise).
2. **`laplacian_killingDeriv_comm`**: for `ContDiffAt ℝ 3 u x`, the Euclidean Laplacian commutes
   identically with every infinitesimal translation and rotation:
   `laplacian (killingDeriv v A u) x = killingDeriv v A (laplacian u) x`.
3. **`noether_pointwise_divergence_identity`** (Monograph Theorem G3.4, eq. (3.6)):
   for `ContDiffAt ℝ 2 u x` and any `μ : ℝ`, defining the Noether flux vector field
   `noetherFlux v A u μ y = (killingDeriv v A u y) • noetherEucGrad u y + ((1 / 2) * (μ * (u y ^ 2 - 1) - ‖fderiv ℝ u y‖ ^ 2)) • (v + A y)`,
   we have the exact pointwise divergence identity:
   `(laplacian u x + μ * u x) * killingDeriv v A u x = ∑ j : Fin d, fderiv ℝ (fun y => noetherFlux v A u μ y j) x (EuclideanSpace.single j 1)`.
4. **`noether_bordered_integral_zero`**: for EVERY open bounded set `Ω ⊆ Euc d` (no convexity,
   no smooth-boundary assumption required!) and every `u ∈ C²(closure Ω)` with `u|_{∂Ω} = 1`
   and vanishing intrinsic closure Fréchet gradient `HasFDerivWithinAt u 0 (closure Ω) x` on
   `frontier Ω`:
   `∫ x in Ω, (laplacian u x + μ * u x) * killingDeriv v A u x = 0`.
5. **`noether_bordered_elimination_allDim`**, **`noether_bordered_1x1_elimination`** (CAP-7($D_1$)),
   and **`noether_bordered_3x3_elimination`** (chiral CAP-7):
   for ANY `m : ℕ`, any `m` Killing fields `(v_ℓ, A_ℓ)`, any `m` border functions `χ_j`, and
   any solution of the `m × m` bordered Schiffer PDE
   `-(laplacian u x) - μ * u x + ∑ j, lam j * χ j x = 0` on `Ω` with Schiffer boundary data and
   `0 < μ`, nonsingularity of the `m × m` Noether–Gram matrix
   `M ℓ j = ∫ x in Ω, χ j x * killingDeriv (v ℓ) (A ℓ) u x` (`Matrix.det M ≠ 0`) forces
   `∀ j, lam j = 0` identically and recovers an exact unperturbed Schiffer solution
   `IsSchifferOverdetermined Ω u μ`.

## Pillar 2 — Unconditional Exact `Sym(Ω) = D₁` Symmetry Classification via Coprime Complex Moments
In `Euc 2`, combining `euc2_linearIsometry_classification`, `symmetryGroup_fixes_centroid`,
and `reflectYLinear`:
1. **`reflectYRigidMotion`**: exact `RigidMotion 2` representing $x$-axis reflection
   `(x₀, x₁) ↦ (x₀, -x₁)`, proved to have exact order `2` (`≠ RigidMotion.id 2`) and determinant
   `-1` (`¬ reflectYRigidMotion.IsOrientationPreserving`).
2. **`symmetryGroup_eq_d1_of_coprime_moments`** & **`symmetryGroup_set_eq_d1_of_coprime_moments`**:
   for ANY bounded `Ω ⊆ Euc 2` with `0 < (volume Ω).toReal`, centered (`complexMoment Ω 1 = 0`),
   reflection-symmetric (`reflectYRigidMotion.image Ω = Ω`), and possessing two coprime nonvanishing
   complex moments (`Nat.Coprime n₁ n₂`, `complexMoment Ω n₁ ≠ 0`, `complexMoment Ω n₂ ≠ 0`),
   we prove unconditionally that `SymmetryGroup Ω = {RigidMotion.id 2, reflectYRigidMotion}` and
   `¬ CongruentToBall Ω`.
3. **`cap7_d1_exact_symmetry_12_17`**: direct specialization to `(n₁, n₂) = (12, 17)` with the
   CAP-7($D_1$) certified moment lower bounds `‖M₁₂‖ ≥ 19651 / 1000000` and
   `‖M₁₇‖ ≥ 10007 / 1000000`.

## References
- E. Noether, *Invariante Variationsprobleme*, Nachr. Ges. Wiss. Göttingen Math.-Phys. Kl.
  (1918), 235–257.
- Monograph Theorem G3.4 (all-dimensional Noether identity & bordered-system multiplier
  elimination) and CAP-7($D_1$) exact symmetry certificate (`Sym(Ω) = D₁`).
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace Matrix

/-! ## Pillar 1: All-Dimensional Theorem G3.4 — Noether Divergence Identity & Bordered Elimination -/

section Pillar1NoetherBordered

/-- Infinitesimal Euclidean Killing vector field `X_{v, A}(x) = v + A x` on `Euc d`. -/
def killingField {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d) (x : Euc d) : Euc d :=
  v + A x

/-- Directional derivative `X_{v, A}(u)(x) = Du(x)(v + A x)` of `u : Euc d → ℝ` along
    `killingField v A`. -/
noncomputable def killingDeriv {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ u x (killingField v A x)

/-- Euclidean gradient vector `∇u(y) ∈ Euc d` whose `j`-th coordinate is
    `fderiv ℝ u y (EuclideanSpace.single j 1)`. -/
noncomputable def noetherEucGrad {d : ℕ} (u : Euc d → ℝ) (y : Euc d) : Euc d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm
    (fun j => fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ)))

/--
All-dimensional Noether flux vector field (Monograph Theorem G3.4, eq. (3.6)):
`noetherFlux v A u μ y = (killingDeriv v A u y) • noetherEucGrad u y + ((1 / 2) * (μ * (u y ^ 2 - 1) - ‖fderiv ℝ u y‖ ^ 2)) • (v + A y)`.
-/
noncomputable def noetherFlux {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (u : Euc d → ℝ) (μ : ℝ) (y : Euc d) : Euc d :=
  (killingDeriv v A u y) • noetherEucGrad u y +
    ((1 / 2 : ℝ) * (μ * ((u y) ^ 2 - 1) - ‖fderiv ℝ u y‖ ^ 2)) • killingField v A y

/-- The `m × m` Noether–Gram matrix `M ℓ j = ∫ x in Ω, χ j x * killingDeriv (v ℓ) (A ℓ) u x`. -/
noncomputable def noetherGramMatrix {d m : ℕ} (Ω : Set (Euc d))
    (v : Fin m → Euc d) (A : Fin m → (Euc d →L[ℝ] Euc d))
    (χ : Fin m → Euc d → ℝ) (u : Euc d → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun ℓ j => ∫ x in Ω, χ j x * killingDeriv (v ℓ) (A ℓ) u x

private lemma inner_single_one_right {d : ℕ} (w : Euc d) (j : Fin d) :
    ⟪w, EuclideanSpace.single j (1 : ℝ)⟫ = w j := by
  rw [PiLp.inner_apply]
  simp [EuclideanSpace.single_apply]

private lemma skewSymm_entry_antisymm {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫) (j k : Fin d) :
    (A (EuclideanSpace.single j (1 : ℝ))) k = -(A (EuclideanSpace.single k (1 : ℝ))) j := by
  have h1 := hA (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
  rw [inner_single_one_right, real_inner_comm, inner_single_one_right] at h1
  exact h1

private lemma skewSymm_entry_diag {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫) (j : Fin d) :
    (A (EuclideanSpace.single j (1 : ℝ))) j = 0 := by
  have h := skewSymm_entry_antisymm hA j j
  linarith

private lemma euc_eq_sum_single {d : ℕ} (w : Euc d) :
    w = ∑ k : Fin d, w k • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  change w j = EuclideanSpace.proj j (∑ k : Fin d, w k • EuclideanSpace.single k (1 : ℝ))
  rw [map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  change w j = ∑ k : Fin d, w k * (EuclideanSpace.single k (1 : ℝ)) j
  simp [EuclideanSpace.single_apply]

private lemma clm_apply_eq_sum_single {d : ℕ} (L : Euc d →L[ℝ] ℝ) (w : Euc d) :
    L w = ∑ k : Fin d, w k * L (EuclideanSpace.single k (1 : ℝ)) := by
  conv_lhs => rw [euc_eq_sum_single w]
  simp [map_sum, _root_.map_smul, smul_eq_mul]

private lemma killingDeriv_eq_sum {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (u : Euc d → ℝ) (x : Euc d) :
    killingDeriv v A u x = ∑ k : Fin d, killingField v A x k * eucPartial1 k u x := by
  unfold killingDeriv eucPartial1
  exact clm_apply_eq_sum_single (fderiv ℝ u x) (killingField v A x)

private lemma hasFDerivAt_killingField_coord {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (k : Fin d) (x : Euc d) :
    HasFDerivAt (fun y : Euc d => killingField v A y k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) x := by
  have hfun : (fun y : Euc d => killingField v A y k) =
      fun y => v k + ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) y := by
    funext y
    rfl
  rw [hfun]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) k).comp A).hasFDerivAt).const_add (v k)

private lemma fderiv_killingField_coord_single {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (k j : Fin d) (x : Euc d) :
    fderiv ℝ (fun y : Euc d => killingField v A y k) x (EuclideanSpace.single j (1 : ℝ)) =
      (A (EuclideanSpace.single j (1 : ℝ))) k := by
  rw [(hasFDerivAt_killingField_coord v A k x).fderiv]
  rfl

private lemma continuous_killingField_coord {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (k : Fin d) : Continuous (fun y : Euc d => killingField v A y k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (continuous_const.add A.continuous)

private lemma eucPartial1_contDiffAt {d : ℕ} {n : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u x) (k : Fin d) :
    ContDiffAt ℝ (n : ℕ) (eucPartial1 k u) x := by
  have h1 : ContDiffAt ℝ (n : ℕ) (fderiv ℝ u) x :=
    hu.fderiv_right (m := (n : ℕ)) (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.contDiffAt.comp
    x h1

private lemma eucPartial12_eq_snd {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    eucPartial12 i j u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  set ej : Euc d := EuclideanSpace.single j (1 : ℝ)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (eucPartial1 j u)
      ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ u) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp x hfd_diff.hasFDerivAt
  rw [eucPartial12, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

private lemma eucPartial12_symm_local {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    eucPartial12 i j u x = eucPartial12 j i u x := by
  rw [eucPartial12_eq_snd hu i j, eucPartial12_eq_snd hu j i]
  exact hu.isSymmSndFDerivAt (by norm_num) _ _

private lemma abs_eucPartial12_le_ifd {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    |eucPartial12 i j u x| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  set ej : Euc d := EuclideanSpace.single j (1 : ℝ)
  have hei : ‖ei‖ = 1 := by rw [EuclideanSpace.norm_single]; norm_num
  have hej : ‖ej‖ = 1 := by rw [EuclideanSpace.norm_single]; norm_num
  rw [eucPartial12_eq_snd hu i j]
  have hrew : fderiv ℝ (fderiv ℝ u) x ei ej = iteratedFDeriv ℝ 2 u x ![ei, ej] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hrew, ← Real.norm_eq_abs]
  have hop := (iteratedFDeriv ℝ 2 u x).le_opNorm ![ei, ej]
  have hprod : (∏ k : Fin 2, ‖(![ei, ej] : Fin 2 → Euc d) k‖) = 1 := by
    simp [Fin.prod_univ_two, hei, hej]
  simpa [hprod] using hop

private lemma continuousOn_eucPartial12_open {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i j : Fin d) :
    ContinuousOn (eucPartial12 i j u) Ω := by
  intro x hx
  have hu_at : ContDiffAt ℝ 2 u x :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have h1 : ContDiffAt ℝ 1 (eucPartial1 j u) x :=
    eucPartial1_contDiffAt (n := 1) hu_at j
  have hfd_cont : ContinuousAt (fderiv ℝ (eucPartial1 j u)) x :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt.comp
    hfd_cont).continuousWithinAt

private lemma skew_double_sum_eq_zero {d : ℕ} {A : Euc d →L[ℝ] Euc d}
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫)
    {S : Fin d → Fin d → ℝ} (hS : ∀ i j : Fin d, S i j = S j i) :
    ∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single i (1 : ℝ))) j * S i j = 0 := by
  have hneg :
      (∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single i (1 : ℝ))) j * S i j) =
      -(∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single i (1 : ℝ))) j * S i j) := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single i (1 : ℝ))) j * S i j)
          = ∑ i : Fin d, ∑ j : Fin d, -((A (EuclideanSpace.single j (1 : ℝ))) i * S j i) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [skewSymm_entry_antisymm hA i j, hS i j]
              ring
      _ = -(∑ i : Fin d, ∑ j : Fin d, (A (EuclideanSpace.single j (1 : ℝ))) i * S j i) := by
              simp [Finset.sum_neg_distrib]
      _ = -(∑ j : Fin d, ∑ i : Fin d, (A (EuclideanSpace.single j (1 : ℝ))) i * S j i) := by
              rw [Finset.sum_comm]
  linarith

private lemma hasFDerivAt_finset_sum_fun {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → Euc d → ℝ} {f' : ι → Euc d →L[ℝ] ℝ} {x : Euc d}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x :=
  HasFDerivAt.sum (u := s) h

private lemma hasFDerivAt_sq {d : ℕ} {f : Euc d → ℝ} {f' : Euc d →L[ℝ] ℝ} {x : Euc d}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y => (f y) ^ 2) ((2 * f x) • f') x := by
  have hfun : (fun y => (f y) ^ 2) = fun y => f y * f y := by
    funext y
    ring
  rw [hfun]
  have hm := hf.mul hf
  convert hm using 1
  ext w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_killingDeriv {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (killingDeriv v A u)
      (∑ k : Fin d,
        (eucPartial1 k u x • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) +
          killingField v A x k • fderiv ℝ (eucPartial1 k u) x)) x := by
  have hrew : killingDeriv v A u = fun y => ∑ k : Fin d, killingField v A y k * eucPartial1 k u y := by
    funext y
    exact killingDeriv_eq_sum v A u y
  rw [hrew]
  refine hasFDerivAt_finset_sum_fun Finset.univ fun k _ => ?_
  have h1 : HasFDerivAt (fun y => killingField v A y k)
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) x :=
    hasFDerivAt_killingField_coord v A k x
  have h2 : HasFDerivAt (eucPartial1 k u) (fderiv ℝ (eucPartial1 k u) x) x :=
    ((eucPartial1_contDiffAt (n := 1) hu k).differentiableAt (by norm_num)).hasFDerivAt
  have hmul := h1.mul h2
  convert hmul using 1
  ext w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma fderiv_killingDeriv_single {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    eucPartial1 i (killingDeriv v A u) x =
      ∑ k : Fin d,
        ((A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial1 k u x +
          killingField v A x k * eucPartial12 i k u x) := by
  unfold eucPartial1
  rw [(hasFDerivAt_killingDeriv v A hu).fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change eucPartial1 k u x * (A (EuclideanSpace.single i (1 : ℝ))) k +
      killingField v A x k * eucPartial12 i k u x =
    (A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial1 k u x +
      killingField v A x k * eucPartial12 i k u x
  ring

/--
**Divergence-Free Killing Vector Fields (`killingField_div_eq_zero`)**:
In EVERY dimension `d : ℕ`, every Euclidean Killing vector field `X(y) = v + A y` with
skew-symmetric `A` (`∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫`) has identically zero divergence:
`∑ j : Fin d, fderiv ℝ (fun y => (v + A y) j) x (EuclideanSpace.single j 1) = 0`.
-/
theorem killingField_div_eq_zero {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫) (x : Euc d) :
    ∑ j : Fin d,
      fderiv ℝ (fun y => killingField v A y j) x (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [fderiv_killingField_coord_single v A j j x, skewSymm_entry_diag hA j]

/--
**Exact Commutation of the Laplacian with Every Euclidean Killing Field (`laplacian_killingDeriv_comm`)**:
In EVERY dimension `d : ℕ`, for every `u : Euc d → ℝ` of class `ContDiffAt ℝ 3 u x` and every
skew-symmetric `A` (`∀ x y, ⟪A x, y⟫ = -⟪x, A y⟫`),
`laplacian (killingDeriv v A u) x = killingDeriv v A (laplacian u) x`.
-/
theorem laplacian_killingDeriv_comm {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫)
    {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 3 u x) :
    laplacian (killingDeriv v A u) x = killingDeriv v A (laplacian u) x := by
  have h2le3 : (2 : WithTop ℕ∞) ≤ 3 :=
    WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by decide : (2 : ℕ) ≤ 3))
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le h2le3
  have hev3 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 u y := hu.eventually (by norm_num)
  have hev2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y :=
    hev3.mono fun y hy => hy.of_le h2le3
  have hp1_c2 : ∀ k : Fin d, ContDiffAt ℝ 2 (eucPartial1 k u) x := fun k =>
    eucPartial1_contDiffAt (n := 2) hu k
  have hp12_c1 : ∀ i k : Fin d, ContDiffAt ℝ 1 (eucPartial12 i k u) x := fun i k =>
    eucPartial1_contDiffAt (n := 1) (hp1_c2 k) i
  have hp2_diff : ∀ i : Fin d, DifferentiableAt ℝ (eucPartial2 i u) x := fun i =>
    (hp12_c1 i i).differentiableAt (by norm_num)
  -- Step 1: Compute `∂_i² (X(u))(x)` for each coordinate `i : Fin d`.
  have hsec : ∀ i : Fin d,
      eucPartial2 i (killingDeriv v A u) x =
        2 * (∑ k : Fin d, (A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial12 i k u x) +
          ∑ k : Fin d, killingField v A x k *
            fderiv ℝ (eucPartial12 i k u) x (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hev_p1 : eucPartial1 i (killingDeriv v A u) =ᶠ[𝓝 x]
        fun y => ∑ k : Fin d,
          ((A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial1 k u y +
            killingField v A y k * eucPartial12 i k u y) := by
      filter_upwards [hev2] with y hy
      exact fderiv_killingDeriv_single v A hy i
    have hfd_sum :
        HasFDerivAt
          (fun y => ∑ k : Fin d,
            ((A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial1 k u y +
              killingField v A y k * eucPartial12 i k u y))
          (∑ k : Fin d,
            (((A (EuclideanSpace.single i (1 : ℝ))) k • fderiv ℝ (eucPartial1 k u) x) +
              (eucPartial12 i k u x • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) +
                killingField v A x k • fderiv ℝ (eucPartial12 i k u) x))) x := by
      refine hasFDerivAt_finset_sum_fun Finset.univ fun k _ => ?_
      have ha : HasFDerivAt
          (fun y => (A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial1 k u y)
          ((A (EuclideanSpace.single i (1 : ℝ))) k • fderiv ℝ (eucPartial1 k u) x) x :=
        (((hp1_c2 k).differentiableAt (by norm_num)).hasFDerivAt).const_mul _
      have hb1 : HasFDerivAt (fun y => killingField v A y k)
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) x :=
        hasFDerivAt_killingField_coord v A k x
      have hb2 : HasFDerivAt (eucPartial12 i k u) (fderiv ℝ (eucPartial12 i k u) x) x :=
        ((hp12_c1 i k).differentiableAt (by norm_num)).hasFDerivAt
      have hb := hb1.mul hb2
      have htot := ha.add hb
      convert htot using 1
      ext w
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    unfold eucPartial2
    rw [hev_p1.fderiv_eq, hfd_sum.fderiv]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial12 i k u x +
        (eucPartial12 i k u x * (A (EuclideanSpace.single i (1 : ℝ))) k +
          killingField v A x k * fderiv ℝ (eucPartial12 i k u) x (EuclideanSpace.single i (1 : ℝ))) = _
    ring
  -- Step 2: Third-order Schwarz symmetry `∂_i (∂_i ∂_k u)(x) = ∂_k (∂_i² u)(x)`.
  have hthird_symm : ∀ i k : Fin d,
      fderiv ℝ (eucPartial12 i k u) x (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (eucPartial2 i u) x (EuclideanSpace.single k (1 : ℝ)) := by
    intro i k
    have hev_ik : eucPartial12 i k u =ᶠ[𝓝 x] eucPartial12 k i u := by
      filter_upwards [hev2] with y hy
      exact eucPartial12_symm_local hy i k
    rw [hev_ik.fderiv_eq]
    have hrew1 : fderiv ℝ (eucPartial12 k i u) x (EuclideanSpace.single i (1 : ℝ)) =
        eucPartial12 i k (eucPartial1 i u) x := rfl
    have hrew2 : eucPartial12 k i (eucPartial1 i u) x =
        fderiv ℝ (eucPartial2 i u) x (EuclideanSpace.single k (1 : ℝ)) := rfl
    rw [hrew1, eucPartial12_symm_local (hp1_c2 i) i k, hrew2]
  -- Step 3: Derivative of `laplacian u` along `e_k`.
  have hlap_fderiv :
      HasFDerivAt (laplacian u) (∑ i : Fin d, fderiv ℝ (eucPartial2 i u) x) x := by
    have hrew : laplacian u = fun y => ∑ i : Fin d, eucPartial2 i u y := rfl
    rw [hrew]
    exact hasFDerivAt_finset_sum_fun Finset.univ fun i _ => (hp2_diff i).hasFDerivAt
  have hlap_p1 : ∀ k : Fin d,
      eucPartial1 k (laplacian u) x =
        ∑ i : Fin d, fderiv ℝ (eucPartial2 i u) x (EuclideanSpace.single k (1 : ℝ)) := by
    intro k
    unfold eucPartial1
    rw [hlap_fderiv.fderiv]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
  -- Step 4: Sum over `i : Fin d`, cancel the skew-symmetric Hessian term, and reassemble.
  have hskew_hess :
      ∑ i : Fin d, ∑ k : Fin d,
        (A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial12 i k u x = 0 :=
    skew_double_sum_eq_zero hA (fun i k => eucPartial12_symm_local hu2 i k)
  calc
    laplacian (killingDeriv v A u) x
        = ∑ i : Fin d, eucPartial2 i (killingDeriv v A u) x := rfl
    _ = ∑ i : Fin d,
          (2 * (∑ k : Fin d, (A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial12 i k u x) +
            ∑ k : Fin d, killingField v A x k *
              fderiv ℝ (eucPartial12 i k u) x (EuclideanSpace.single i (1 : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ => hsec i
    _ = 2 * (∑ i : Fin d, ∑ k : Fin d,
            (A (EuclideanSpace.single i (1 : ℝ))) k * eucPartial12 i k u x) +
          ∑ i : Fin d, ∑ k : Fin d, killingField v A x k *
            fderiv ℝ (eucPartial2 i u) x (EuclideanSpace.single k (1 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hthird_symm i k]
    _ = ∑ k : Fin d, killingField v A x k *
          (∑ i : Fin d, fderiv ℝ (eucPartial2 i u) x (EuclideanSpace.single k (1 : ℝ))) := by
          rw [hskew_hess, mul_zero, zero_add, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ = ∑ k : Fin d, killingField v A x k * eucPartial1 k (laplacian u) x := by
          refine Finset.sum_congr rfl fun k _ => by rw [hlap_p1 k]
    _ = killingDeriv v A (laplacian u) x := (killingDeriv_eq_sum v A (laplacian u) x).symm

private lemma noetherFlux_coord_eq {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (u : Euc d → ℝ) (μ : ℝ) (y : Euc d) (j : Fin d) :
    noetherFlux v A u μ y j =
      killingDeriv v A u y * eucPartial1 j u y +
        (1 / 2 : ℝ) * (μ * ((u y) ^ 2 - 1) - ∑ k : Fin d, (eucPartial1 k u y) ^ 2) *
          killingField v A y j := by
  unfold noetherFlux noetherEucGrad
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.equiv_symm_pi_apply, norm_sq_clm_eq_sum_single (fderiv ℝ u y)]
  rfl

private lemma hasFDerivAt_noetherFlux_coord {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) (μ : ℝ) (j : Fin d) :
    HasFDerivAt (fun y : Euc d => noetherFlux v A u μ y j)
      ((eucPartial1 j u x •
          (∑ k : Fin d,
            (eucPartial1 k u x • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) +
              killingField v A x k • fderiv ℝ (eucPartial1 k u) x)) +
        killingDeriv v A u x • fderiv ℝ (eucPartial1 j u) x) +
      (killingField v A x j •
          ((1 / 2 : ℝ) •
            ((2 * μ * u x) • fderiv ℝ u x -
              ∑ k : Fin d, (2 * eucPartial1 k u x) • fderiv ℝ (eucPartial1 k u) x)) +
        ((1 / 2 : ℝ) * (μ * ((u x) ^ 2 - 1) - ∑ k : Fin d, (eucPartial1 k u x) ^ 2)) •
          ((EuclideanSpace.proj (𝕜 := ℝ) j).comp A))) x := by
  have hfun : (fun y : Euc d => noetherFlux v A u μ y j) =
      fun y => killingDeriv v A u y * eucPartial1 j u y +
        (1 / 2 : ℝ) * (μ * ((u y) ^ 2 - 1) - ∑ k : Fin d, (eucPartial1 k u y) ^ 2) *
          killingField v A y j := by
    funext y
    exact noetherFlux_coord_eq v A u μ y j
  rw [hfun]
  have hu_diff : HasFDerivAt u (fderiv ℝ u x) x :=
    (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hp1_diff : ∀ k : Fin d, HasFDerivAt (eucPartial1 k u) (fderiv ℝ (eucPartial1 k u) x) x :=
    fun k => ((eucPartial1_contDiffAt (n := 1) hu k).differentiableAt (by norm_num)).hasFDerivAt
  have hterm1 :
      HasFDerivAt (fun y => killingDeriv v A u y * eucPartial1 j u y)
        (eucPartial1 j u x •
            (∑ k : Fin d,
              (eucPartial1 k u x • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) +
                killingField v A x k • fderiv ℝ (eucPartial1 k u) x)) +
          killingDeriv v A u x • fderiv ℝ (eucPartial1 j u) x) x := by
    have hm := (hasFDerivAt_killingDeriv v A hu).mul (hp1_diff j)
    convert hm using 1
    ext w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hu2_deriv : HasFDerivAt (fun y => μ * ((u y) ^ 2 - 1)) ((2 * μ * u x) • fderiv ℝ u x) x := by
    have hsq := ((hasFDerivAt_sq hu_diff).sub_const 1).const_mul μ
    convert hsq using 1
    ext w
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hgrad_sq_deriv :
      HasFDerivAt (fun y => ∑ k : Fin d, (eucPartial1 k u y) ^ 2)
        (∑ k : Fin d, (2 * eucPartial1 k u x) • fderiv ℝ (eucPartial1 k u) x) x := by
    refine hasFDerivAt_finset_sum_fun Finset.univ fun k _ => hasFDerivAt_sq (hp1_diff k)
  have hscalar_deriv :
      HasFDerivAt (fun y => (1 / 2 : ℝ) * (μ * ((u y) ^ 2 - 1) - ∑ k : Fin d, (eucPartial1 k u y) ^ 2))
        ((1 / 2 : ℝ) •
          ((2 * μ * u x) • fderiv ℝ u x -
            ∑ k : Fin d, (2 * eucPartial1 k u x) • fderiv ℝ (eucPartial1 k u) x)) x :=
    (hu2_deriv.sub hgrad_sq_deriv).const_mul (1 / 2 : ℝ)
  have hterm2 :
      HasFDerivAt
        (fun y => (1 / 2 : ℝ) * (μ * ((u y) ^ 2 - 1) - ∑ k : Fin d, (eucPartial1 k u y) ^ 2) *
          killingField v A y j)
        (killingField v A x j •
            ((1 / 2 : ℝ) •
              ((2 * μ * u x) • fderiv ℝ u x -
                ∑ k : Fin d, (2 * eucPartial1 k u x) • fderiv ℝ (eucPartial1 k u) x)) +
          ((1 / 2 : ℝ) * (μ * ((u x) ^ 2 - 1) - ∑ k : Fin d, (eucPartial1 k u x) ^ 2)) •
            ((EuclideanSpace.proj (𝕜 := ℝ) j).comp A)) x := by
    have hm := hscalar_deriv.mul (hasFDerivAt_killingField_coord v A j x)
    convert hm using 1
    ext w
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  exact hterm1.add hterm2

private lemma fderiv_noetherFlux_coord_diag {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫)
    {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) (μ : ℝ) (j : Fin d) :
    fderiv ℝ (fun y : Euc d => noetherFlux v A u μ y j) x (EuclideanSpace.single j (1 : ℝ)) =
      eucPartial1 j u x *
        (∑ k : Fin d,
          ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
            killingField v A x k * eucPartial12 j k u x)) +
      killingDeriv v A u x * eucPartial2 j u x +
      μ * u x * killingField v A x j * eucPartial1 j u x -
      killingField v A x j * (∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x) := by
  rw [(hasFDerivAt_noetherFlux_coord v A hu μ j).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply, smul_eq_mul]
  have hdiag : ((EuclideanSpace.proj (𝕜 := ℝ) j).comp A) (EuclideanSpace.single j (1 : ℝ)) = 0 :=
    skewSymm_entry_diag hA j
  rw [hdiag, mul_zero, add_zero]
  have hs1 :
      (∑ k : Fin d,
        (eucPartial1 k u x * ((EuclideanSpace.proj (𝕜 := ℝ) k).comp A) (EuclideanSpace.single j (1 : ℝ)) +
          killingField v A x k * fderiv ℝ (eucPartial1 k u) x (EuclideanSpace.single j (1 : ℝ)))) =
      ∑ k : Fin d,
        ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
          killingField v A x k * eucPartial12 j k u x) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    change eucPartial1 k u x * (A (EuclideanSpace.single j (1 : ℝ))) k +
        killingField v A x k * eucPartial12 j k u x = _
    ring
  have hs2 :
      (∑ k : Fin d,
        2 * eucPartial1 k u x * fderiv ℝ (eucPartial1 k u) x (EuclideanSpace.single j (1 : ℝ))) =
      2 * (∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change 2 * eucPartial1 k u x * eucPartial12 j k u x = _
    ring
  rw [hs1, hs2]
  change eucPartial1 j u x *
      (∑ k : Fin d,
        ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
          killingField v A x k * eucPartial12 j k u x)) +
      killingDeriv v A u x * eucPartial2 j u x +
      killingField v A x j *
        (1 / 2 * (2 * μ * u x * eucPartial1 j u x -
          2 * ∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x)) = _
  ring

/--
**FLAGSHIP MONOGRAPH THEOREM G3.4 (Pointwise Noether Divergence Identity, eq. (3.6), ALL Dimensions)**:
For EVERY dimension `d : ℕ`, EVERY `u : Euc d → ℝ` with `ContDiffAt ℝ 2 u x`, EVERY `μ : ℝ`,
and EVERY Euclidean Killing field `X(y) = v + A y` with skew-symmetric `A`:
`(laplacian u x + μ * u x) * killingDeriv v A u x = ∑ j : Fin d, fderiv ℝ (fun y => noetherFlux v A u μ y j) x (EuclideanSpace.single j 1)`.
-/
theorem noether_pointwise_divergence_identity {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫)
    {u : Euc d → ℝ} {x : Euc d} (hu : ContDiffAt ℝ 2 u x) (μ : ℝ) :
    (laplacian u x + μ * u x) * killingDeriv v A u x =
      ∑ j : Fin d,
        fderiv ℝ (fun y => noetherFlux v A u μ y j) x (EuclideanSpace.single j (1 : ℝ)) := by
  have hterm :
      ∑ j : Fin d,
        fderiv ℝ (fun y => noetherFlux v A u μ y j) x (EuclideanSpace.single j (1 : ℝ)) =
      (∑ j : Fin d, ∑ k : Fin d,
        (A (EuclideanSpace.single j (1 : ℝ))) k * (eucPartial1 j u x * eucPartial1 k u x)) +
      (∑ j : Fin d, ∑ k : Fin d,
        eucPartial1 j u x * killingField v A x k * eucPartial12 j k u x) +
      killingDeriv v A u x * (∑ j : Fin d, eucPartial2 j u x) +
      μ * u x * (∑ j : Fin d, killingField v A x j * eucPartial1 j u x) -
      (∑ j : Fin d, ∑ k : Fin d,
        killingField v A x j * eucPartial1 k u x * eucPartial12 j k u x) := by
    have hstep : ∀ j : Fin d,
        fderiv ℝ (fun y => noetherFlux v A u μ y j) x (EuclideanSpace.single j (1 : ℝ)) =
        (∑ k : Fin d, (A (EuclideanSpace.single j (1 : ℝ))) k *
            (eucPartial1 j u x * eucPartial1 k u x)) +
        (∑ k : Fin d, eucPartial1 j u x * killingField v A x k * eucPartial12 j k u x) +
        killingDeriv v A u x * eucPartial2 j u x +
        μ * u x * (killingField v A x j * eucPartial1 j u x) -
        (∑ k : Fin d, killingField v A x j * eucPartial1 k u x * eucPartial12 j k u x) := by
      intro j
      rw [fderiv_noetherFlux_coord_diag v A hA hu μ j]
      have h1 :
          eucPartial1 j u x *
            (∑ k : Fin d,
              ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
                killingField v A x k * eucPartial12 j k u x)) =
          (∑ k : Fin d, (A (EuclideanSpace.single j (1 : ℝ))) k *
              (eucPartial1 j u x * eucPartial1 k u x)) +
          (∑ k : Fin d, eucPartial1 j u x * killingField v A x k * eucPartial12 j k u x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 :
          killingField v A x j * (∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x) =
          ∑ k : Fin d, killingField v A x j * eucPartial1 k u x * eucPartial12 j k u x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2]
      ring
    simp_rw [hstep]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hskew_grad :
      ∑ j : Fin d, ∑ k : Fin d,
        (A (EuclideanSpace.single j (1 : ℝ))) k * (eucPartial1 j u x * eucPartial1 k u x) = 0 :=
    skew_double_sum_eq_zero hA (fun j k => mul_comm (eucPartial1 j u x) (eucPartial1 k u x))
  have hhess_cancel :
      (∑ j : Fin d, ∑ k : Fin d,
        eucPartial1 j u x * killingField v A x k * eucPartial12 j k u x) =
      ∑ j : Fin d, ∑ k : Fin d,
        killingField v A x j * eucPartial1 k u x * eucPartial12 j k u x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [eucPartial12_symm_local hu k j]
    ring
  rw [hterm, hskew_grad, zero_add, hhess_cancel]
  have hlap : ∑ j : Fin d, eucPartial2 j u x = laplacian u x := rfl
  have hkd : ∑ j : Fin d, killingField v A x j * eucPartial1 j u x = killingDeriv v A u x :=
    (killingDeriv_eq_sum v A u x).symm
  rw [hlap, hkd]
  ring

private lemma bounded_of_continuousOn_closure_local {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ} (hf : ContinuousOn f (closure Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |f x| ≤ C := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  rcases (hcomp.image_of_continuousOn hf).isBounded.subset_closedBall (0 : ℝ) with ⟨C₀, hC₀⟩
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx => ?_⟩
  have hm := hC₀ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
  exact le_trans hm (le_max_left _ _)

private lemma integrableOn_of_continuousOn_abs_le_local {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ}
    (hcont : ContinuousOn f Ω) {M : ℝ} (hM : ∀ x ∈ Ω, |f x| ≤ M) :
    IntegrableOn f Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  refine (integrable_const M).mono' (hcont.aestronglyMeasurable hopen.measurableSet) ?_
  rw [ae_restrict_iff' hopen.measurableSet]
  exact Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hM x hx

private lemma coordLine_self_local {d : ℕ} (i : Fin d) (x : Euc d) :
    coordLine i x (x i) = x := by
  ext j
  change Function.update (x : Fin d → ℝ) i (x i) j = x j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

/--
**All-Dimensional Noether Integral Vanishing (`noether_bordered_integral_zero`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d` (no convexity and no smooth
boundary assumption required), EVERY `u ∈ C²(closure Ω)` satisfying `u|_{∂Ω} = 1` and
`HasFDerivWithinAt u 0 (closure Ω) x` on `frontier Ω`, EVERY `μ : ℝ`, and EVERY Killing field
`X(y) = v + A y` with skew-symmetric `A`:
`∫ x in Ω, (laplacian u x + μ * u x) * killingDeriv v A u x = 0`.
-/
theorem noether_bordered_integral_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫)
    {u : Euc d → ℝ} (μ : ℝ)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_val : ∀ x ∈ frontier Ω, u x = 1)
    (hu_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x) :
    ∫ x in Ω, (laplacian u x + μ * u x) * killingDeriv v A u x = 0 := by
  -- Zero-extended Noether flux components `P j` (continuous on `closure Ω`, vanishing on `frontier Ω`)
  -- and their exact coordinate derivatives `dP j` on `Ω`.
  let P : Fin d → Euc d → ℝ := fun j y =>
    (∑ k : Fin d, killingField v A y k * zeroExtPartial Ω k u y) * zeroExtPartial Ω j u y +
      (1 / 2 : ℝ) * (μ * ((u y) ^ 2 - 1) - ∑ k : Fin d, (zeroExtPartial Ω k u y) ^ 2) *
        killingField v A y j
  let dP : Fin d → Euc d → ℝ := fun j x =>
    fderiv ℝ (fun y => noetherFlux v A u μ y j) x (EuclideanSpace.single j (1 : ℝ))
  have hg_cont : ∀ k : Fin d, ContinuousOn (zeroExtPartial Ω k u) (closure Ω) :=
    continuousOn_zeroExtPartial_closure hopen hbdd hu hu_grad
  have hp1_cont : ∀ k : Fin d, ContinuousOn (eucPartial1 k u) Ω := fun k =>
    ((hg_cont k).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open k u hx).symm
  have hX_cont : ∀ k : Fin d, Continuous (fun y : Euc d => killingField v A y k) :=
    continuous_killingField_coord v A
  -- Uniform bounds on `closure Ω` for `u`, `∂_k u`, `∂_j ∂_k u`, `X_k`, and `(A e_j)_k`.
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hu with ⟨M2, hM2_nn, hM2⟩
  rcases bounded_of_continuousOn_closure_local hbdd hu.continuousOn with ⟨Mu, hMu_nn, hMu⟩
  have hg_bdd : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |zeroExtPartial Ω k u x| ≤ C :=
    fun k => bounded_of_continuousOn_closure_local hbdd (hg_cont k)
  choose Mg hMg_nn hMg using hg_bdd
  set Gmax : ℝ := ∑ k : Fin d, Mg k
  have hGmax_nn : 0 ≤ Gmax := Finset.sum_nonneg fun k _ => hMg_nn k
  have hMg_le : ∀ k : Fin d, Mg k ≤ Gmax := fun k =>
    Finset.single_le_sum (fun m _ => hMg_nn m) (Finset.mem_univ k)
  have hX_bdd : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |killingField v A x k| ≤ C :=
    fun k => bounded_of_continuousOn_closure_local hbdd (hX_cont k).continuousOn
  choose MX hMX_nn hMX using hX_bdd
  set Xmax : ℝ := ∑ k : Fin d, MX k
  have hXmax_nn : 0 ≤ Xmax := Finset.sum_nonneg fun k _ => hMX_nn k
  have hMX_le : ∀ k : Fin d, MX k ≤ Xmax := fun k =>
    Finset.single_le_sum (fun m _ => hMX_nn m) (Finset.mem_univ k)
  set Amax : ℝ := ∑ j : Fin d, ∑ k : Fin d, |(A (EuclideanSpace.single j (1 : ℝ))) k|
  have hAmax_nn : 0 ≤ Amax :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hA_le : ∀ j k : Fin d, |(A (EuclideanSpace.single j (1 : ℝ))) k| ≤ Amax := fun j k => by
    have h1 : |(A (EuclideanSpace.single j (1 : ℝ))) k| ≤
        ∑ m : Fin d, |(A (EuclideanSpace.single j (1 : ℝ))) m| :=
      Finset.single_le_sum (f := fun m : Fin d => |(A (EuclideanSpace.single j (1 : ℝ))) m|)
        (fun m _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : (∑ m : Fin d, |(A (EuclideanSpace.single j (1 : ℝ))) m|) ≤ Amax :=
      Finset.single_le_sum (f := fun i : Fin d => ∑ m : Fin d, |(A (EuclideanSpace.single i (1 : ℝ))) m|)
        (fun i _ => Finset.sum_nonneg fun m _ => abs_nonneg _) (Finset.mem_univ j)
    exact le_trans h1 h2
  -- Closed-form expression for `dP j` on `Ω` from `fderiv_noetherFlux_coord_diag`.
  let dPform : Fin d → Euc d → ℝ := fun j x =>
    eucPartial1 j u x *
      (∑ k : Fin d,
        ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
          killingField v A x k * eucPartial12 j k u x)) +
    (∑ k : Fin d, killingField v A x k * eucPartial1 k u x) * eucPartial2 j u x +
    μ * u x * killingField v A x j * eucPartial1 j u x -
    killingField v A x j * (∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x)
  have hdP_eq_form : ∀ j : Fin d, ∀ x ∈ Ω, dP j x = dPform j x := by
    intro j x hx
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    dsimp only [dP, dPform]
    rw [fderiv_noetherFlux_coord_diag v A hA hu_at μ j, killingDeriv_eq_sum]
  have hdP_cont : ∀ j : Fin d, ContinuousOn (dP j) Ω := by
    intro j
    have hform_cont : ContinuousOn (dPform j) Ω := by
      have h1 : ContinuousOn (fun x => eucPartial1 j u x *
          ∑ k : Fin d, ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
            killingField v A x k * eucPartial12 j k u x)) Ω :=
        (hp1_cont j).mul (continuousOn_finset_sum Finset.univ fun k _ =>
          (continuousOn_const.mul (hp1_cont k)).add
            ((hX_cont k).continuousOn.mul (continuousOn_eucPartial12_open hopen hu j k)))
      have h2 : ContinuousOn (fun x =>
          (∑ k : Fin d, killingField v A x k * eucPartial1 k u x) * eucPartial2 j u x) Ω :=
        (continuousOn_finset_sum Finset.univ fun k _ =>
          (hX_cont k).continuousOn.mul (hp1_cont k)).mul
          (continuousOn_eucPartial12_open hopen hu j j)
      have h3 : ContinuousOn (fun x => μ * u x * killingField v A x j * eucPartial1 j u x) Ω :=
        (((continuousOn_const.mul (hu.continuousOn.mono subset_closure)).mul
          (hX_cont j).continuousOn).mul (hp1_cont j))
      have h4 : ContinuousOn (fun x =>
          killingField v A x j * ∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x) Ω :=
        (hX_cont j).continuousOn.mul (continuousOn_finset_sum Finset.univ fun k _ =>
          (hp1_cont k).mul (continuousOn_eucPartial12_open hopen hu j k))
      exact ((h1.add h2).add h3).sub h4
    exact hform_cont.congr (hdP_eq_form j)
  set B : ℝ :=
    Gmax * ((d : ℝ) * (Amax * Gmax + Xmax * M2)) +
    ((d : ℝ) * (Xmax * Gmax)) * M2 +
    |μ| * Mu * Xmax * Gmax +
    Xmax * ((d : ℝ) * (Gmax * M2))
  have hdP_bdd : ∀ j : Fin d, ∀ x ∈ Ω, |dP j x| ≤ B := by
    intro j x hx
    rw [hdP_eq_form j x hx]
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have hux : |u x| ≤ Mu := hMu x (subset_closure hx)
    have hgx : ∀ k : Fin d, |eucPartial1 k u x| ≤ Gmax := fun k => by
      rw [← zeroExtPartial_eq_on_open k u hx]
      exact le_trans (hMg k x (subset_closure hx)) (hMg_le k)
    have hXx : ∀ k : Fin d, |killingField v A x k| ≤ Xmax := fun k =>
      le_trans (hMX k x (subset_closure hx)) (hMX_le k)
    have h2x : ∀ k : Fin d, |eucPartial12 j k u x| ≤ M2 := fun k =>
      le_trans (abs_eucPartial12_le_ifd hu_at j k) (hM2 x hx)
    have hb1 :
        |eucPartial1 j u x *
          ∑ k : Fin d, ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
            killingField v A x k * eucPartial12 j k u x)| ≤
          Gmax * ((d : ℝ) * (Amax * Gmax + Xmax * M2)) := by
      rw [abs_mul]
      refine mul_le_mul (hgx j) ?_ (abs_nonneg _) hGmax_nn
      calc
        |∑ k : Fin d, ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
            killingField v A x k * eucPartial12 j k u x)|
            ≤ ∑ k : Fin d, |(A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
                killingField v A x k * eucPartial12 j k u x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, (Amax * Gmax + Xmax * M2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              calc
                |(A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
                    killingField v A x k * eucPartial12 j k u x|
                    ≤ |(A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x| +
                        |killingField v A x k * eucPartial12 j k u x| := abs_add_le _ _
                _ = |(A (EuclideanSpace.single j (1 : ℝ))) k| * |eucPartial1 k u x| +
                      |killingField v A x k| * |eucPartial12 j k u x| := by rw [abs_mul, abs_mul]
                _ ≤ Amax * Gmax + Xmax * M2 :=
                      add_le_add
                        (mul_le_mul (hA_le j k) (hgx k) (abs_nonneg _) hAmax_nn)
                        (mul_le_mul (hXx k) (h2x k) (abs_nonneg _) hXmax_nn)
        _ = (d : ℝ) * (Amax * Gmax + Xmax * M2) := by simp; ring
    have hb2 :
        |(∑ k : Fin d, killingField v A x k * eucPartial1 k u x) * eucPartial2 j u x| ≤
          ((d : ℝ) * (Xmax * Gmax)) * M2 := by
      rw [abs_mul]
      refine mul_le_mul ?_ (h2x j) (abs_nonneg _) (by positivity)
      calc
        |∑ k : Fin d, killingField v A x k * eucPartial1 k u x|
            ≤ ∑ k : Fin d, |killingField v A x k * eucPartial1 k u x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, (Xmax * Gmax) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hXx k) (hgx k) (abs_nonneg _) hXmax_nn
        _ = (d : ℝ) * (Xmax * Gmax) := by simp
    have hb3 : |μ * u x * killingField v A x j * eucPartial1 j u x| ≤ |μ| * Mu * Xmax * Gmax := by
      rw [abs_mul, abs_mul, abs_mul]
      have h12 : |μ| * |u x| ≤ |μ| * Mu := mul_le_mul_of_nonneg_left hux (abs_nonneg μ)
      have h123 : |μ| * |u x| * |killingField v A x j| ≤ |μ| * Mu * Xmax :=
        mul_le_mul h12 (hXx j) (abs_nonneg _) (mul_nonneg (abs_nonneg μ) hMu_nn)
      exact mul_le_mul h123 (hgx j) (abs_nonneg _)
        (mul_nonneg (mul_nonneg (abs_nonneg μ) hMu_nn) hXmax_nn)
    have hb4 :
        |killingField v A x j * ∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x| ≤
          Xmax * ((d : ℝ) * (Gmax * M2)) := by
      rw [abs_mul]
      refine mul_le_mul (hXx j) ?_ (abs_nonneg _) hXmax_nn
      calc
        |∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x|
            ≤ ∑ k : Fin d, |eucPartial1 k u x * eucPartial12 j k u x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, (Gmax * M2) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hgx k) (h2x k) (abs_nonneg _) hGmax_nn
        _ = (d : ℝ) * (Gmax * M2) := by simp
    dsimp only [dPform, B]
    have htri1 := abs_sub
      (eucPartial1 j u x *
          (∑ k : Fin d,
            ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
              killingField v A x k * eucPartial12 j k u x)) +
        (∑ k : Fin d, killingField v A x k * eucPartial1 k u x) * eucPartial2 j u x +
        μ * u x * killingField v A x j * eucPartial1 j u x)
      (killingField v A x j * (∑ k : Fin d, eucPartial1 k u x * eucPartial12 j k u x))
    have htri2 := abs_add_le
      (eucPartial1 j u x *
          (∑ k : Fin d,
            ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
              killingField v A x k * eucPartial12 j k u x)) +
        (∑ k : Fin d, killingField v A x k * eucPartial1 k u x) * eucPartial2 j u x)
      (μ * u x * killingField v A x j * eucPartial1 j u x)
    have htri3 := abs_add_le
      (eucPartial1 j u x *
          (∑ k : Fin d,
            ((A (EuclideanSpace.single j (1 : ℝ))) k * eucPartial1 k u x +
              killingField v A x k * eucPartial12 j k u x)))
      ((∑ k : Fin d, killingField v A x k * eucPartial1 k u x) * eucPartial2 j u x)
    linarith
  -- Apply the all-dimensional bounded-open coordinate divergence theorem to each `P j`.
  have hdP_zero : ∀ j : Fin d, ∫ x in Ω, dP j x = 0 := by
    intro j
    have hP_cont : ContinuousOn (P j) (closure Ω) :=
      ((continuousOn_finset_sum Finset.univ fun k _ =>
          (hX_cont k).continuousOn.mul (hg_cont k)).mul (hg_cont j)).add
        ((continuousOn_const.mul
          ((continuousOn_const.mul ((hu.continuousOn.pow 2).sub continuousOn_const)).sub
            (continuousOn_finset_sum Finset.univ fun k _ => (hg_cont k).pow 2))).mul
          (hX_cont j).continuousOn)
    have hP_zero : ∀ x ∈ frontier Ω, P j x = 0 := by
      intro x hx
      have hu1 : u x = 1 := hu_val x hx
      have hg0 : ∀ k : Fin d, zeroExtPartial Ω k u x = 0 := fun k =>
        zeroExtPartial_eq_zero_on_frontier hopen k u hx
      simp [P, hu1, hg0]
    have hP_deriv : ∀ x ∈ Ω, HasDerivAt (fun t => P j (coordLine j x t)) (dP j x) (x j) := by
      intro x hx
      have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
      have hline : coordLine j x (x j) = x := coordLine_self_local j x
      have hfd_flux : HasFDerivAt (fun y => noetherFlux v A u μ y j)
          (fderiv ℝ (fun y => noetherFlux v A u μ y j) x) (coordLine j x (x j)) := by
        rw [hline]
        exact (hasFDerivAt_noetherFlux_coord v A hu_at μ j).differentiableAt.hasFDerivAt
      have hraw : HasDerivAt (fun t => noetherFlux v A u μ (coordLine j x t) j)
          (dP j x) (x j) := by
        simpa [dP] using hfd_flux.comp_hasDerivAt (x j) (hasDerivAt_coordLine j x (x j))
      have hev : (fun t => noetherFlux v A u μ (coordLine j x t) j) =ᶠ[𝓝 (x j)]
          fun t => P j (coordLine j x t) := by
        have hpre : coordLine j x ⁻¹' Ω ∈ 𝓝 (x j) :=
          (hopen.preimage (continuous_coordLine j x)).mem_nhds (by simpa [hline] using hx)
        filter_upwards [hpre] with t ht
        have ht' : coordLine j x t ∈ Ω := ht
        rw [noetherFlux_coord_eq, killingDeriv_eq_sum]
        dsimp only [P]
        simp_rw [zeroExtPartial_eq_on_open _ u ht']
      exact hraw.congr_of_eventuallyEq hev.symm
    exact open_bounded_integral_coord_deriv_eq_zero hopen hbdd j hP_cont hP_zero hP_deriv
      ((hdP_cont j).aestronglyMeasurable hopen.measurableSet) ⟨B, hdP_bdd j⟩
  have hdP_int : ∀ j : Fin d, IntegrableOn (dP j) Ω volume := fun j =>
    integrableOn_of_continuousOn_abs_le_local hopen hbdd (hdP_cont j) (hdP_bdd j)
  have hsum_zero : ∫ x in Ω, (∑ j : Fin d, dP j x) = 0 := by
    rw [integral_finset_sum Finset.univ fun j _ => hdP_int j]
    exact Finset.sum_eq_zero fun j _ => hdP_zero j
  have hcongr :
      ∫ x in Ω, (laplacian u x + μ * u x) * killingDeriv v A u x =
        ∫ x in Ω, (∑ j : Fin d, dP j x) := by
    refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    exact noether_pointwise_divergence_identity v A hA hu_at μ
  rw [hcongr, hsum_zero]

/--
**FULL MONOGRAPH THEOREM G3.4 — All-Dimensional Bordered Multiplier Elimination
(`noether_bordered_elimination_allDim`)**:
For ANY dimension `d : ℕ`, ANY border count `m : ℕ`, ANY open bounded set `Ω ⊆ Euc d`,
ANY `m` Killing fields `(v ℓ, A ℓ)` with skew-symmetric `A ℓ`, ANY `m` border functions
`χ : Fin m → Euc d → ℝ`, and ANY Lagrange multipliers `lam : Fin m → ℝ`:
if `u ∈ C²(closure Ω)` solves the `m × m` bordered Schiffer PDE
`-(laplacian u x) - μ * u x + ∑ j : Fin m, lam j * χ j x = 0` on `Ω` with `0 < μ`,
`u|_{∂Ω} = 1`, `HasFDerivWithinAt u 0 (closure Ω) x` on `frontier Ω`, integrable couplings
`χ j * killingDeriv (v ℓ) (A ℓ) u` on `Ω`, and nonsingular `m × m` Noether–Gram matrix
`Matrix.det (noetherGramMatrix Ω v A χ u) ≠ 0`, then:
1. `∀ j : Fin m, lam j = 0` identically, AND
2. `IsSchifferOverdetermined Ω u μ` (exact unperturbed Schiffer overdetermined solution).
-/
theorem noether_bordered_elimination_allDim {d m : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (v : Fin m → Euc d) (A : Fin m → (Euc d →L[ℝ] Euc d))
    (hA : ∀ ℓ : Fin m, ∀ x y : Euc d, ⟪A ℓ x, y⟫ = -⟪x, A ℓ y⟫)
    (χ : Fin m → Euc d → ℝ) (lam : Fin m → ℝ)
    {u : Euc d → ℝ} {μ : ℝ}
    (hμ : 0 < μ)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hpde : ∀ x ∈ Ω, -(laplacian u x) - μ * u x + ∑ j : Fin m, lam j * χ j x = 0)
    (hu_val : ∀ x ∈ frontier Ω, u x = 1)
    (hu_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (hint : ∀ ℓ j : Fin m,
      IntegrableOn (fun x => χ j x * killingDeriv (v ℓ) (A ℓ) u x) Ω volume)
    (hdet : Matrix.det (noetherGramMatrix Ω v A χ u) ≠ 0) :
    (∀ j : Fin m, lam j = 0) ∧ IsSchifferOverdetermined Ω u μ := by
  set M : Matrix (Fin m) (Fin m) ℝ := noetherGramMatrix Ω v A χ u
  have hMlam : Matrix.mulVec M lam = 0 := by
    ext ℓ
    have hnoeth : ∫ x in Ω, (laplacian u x + μ * u x) * killingDeriv (v ℓ) (A ℓ) u x = 0 :=
      noether_bordered_integral_zero hopen hbdd (v ℓ) (A ℓ) (hA ℓ) μ hu hu_val hu_grad
    have hcongr :
        ∫ x in Ω, (laplacian u x + μ * u x) * killingDeriv (v ℓ) (A ℓ) u x =
          ∫ x in Ω, ∑ j : Fin m, lam j * (χ j x * killingDeriv (v ℓ) (A ℓ) u x) := by
      refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
      have hlin : laplacian u x + μ * u x = ∑ j : Fin m, lam j * χ j x := by
        linarith [hpde x hx]
      rw [hlin, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcongr, integral_finset_sum Finset.univ fun j _ => (hint ℓ j).const_mul (lam j)] at hnoeth
    have hmulvec :
        Matrix.mulVec M lam ℓ =
          ∑ j : Fin m, ∫ x in Ω, lam j * (χ j x * killingDeriv (v ℓ) (A ℓ) u x) := by
      simp only [Matrix.mulVec, dotProduct, M, noetherGramMatrix]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_left, mul_comm]
    rw [hmulvec, hnoeth]
    rfl
  have hlam_zero : ∀ j : Fin m, lam j = 0 := by
    have hadj : M.adjugate * M = M.det • (1 : Matrix (Fin m) (Fin m) ℝ) := Matrix.adjugate_mul M
    have hsmul : M.det • lam = 0 := by
      calc
        M.det • lam = (M.det • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec lam := by
              rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
        _ = (M.adjugate * M).mulVec lam := by rw [hadj]
        _ = M.adjugate.mulVec (M.mulVec lam) := (Matrix.mulVec_mulVec lam M.adjugate M).symm
        _ = M.adjugate.mulVec 0 := by rw [hMlam]
        _ = 0 := Matrix.mulVec_zero _
    intro j
    have hj := congrFun hsmul j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    exact (mul_eq_zero.mp hj).resolve_left hdet
  refine ⟨hlam_zero, hμ, hu, ?_, hu_val, hu_grad⟩
  intro x hx
  have hpx := hpde x hx
  have hsum0 : ∑ j : Fin m, lam j * χ j x = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hlam_zero j, zero_mul]
  linarith

/--
**`1 × 1` Bordered Noether Elimination (`noether_bordered_1x1_elimination` — CAP-7($D_1$))**:
Direct `m = 1` specialization of `noether_bordered_elimination_allDim`: a single Killing field
`(v, A)` with nonvanishing Noether coupling `∫ x in Ω, χ x * killingDeriv v A u x ≠ 0` forces
the scalar border multiplier `lam = 0` and recovers `IsSchifferOverdetermined Ω u μ`.
-/
theorem noether_bordered_1x1_elimination {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (v : Euc d) (A : Euc d →L[ℝ] Euc d)
    (hA : ∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫)
    (χ : Euc d → ℝ) (lam : ℝ)
    {u : Euc d → ℝ} {μ : ℝ}
    (hμ : 0 < μ)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hpde : ∀ x ∈ Ω, -(laplacian u x) - μ * u x + lam * χ x = 0)
    (hu_val : ∀ x ∈ frontier Ω, u x = 1)
    (hu_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (hint : IntegrableOn (fun x => χ x * killingDeriv v A u x) Ω volume)
    (hcoup : ∫ x in Ω, χ x * killingDeriv v A u x ≠ 0) :
    lam = 0 ∧ IsSchifferOverdetermined Ω u μ := by
  have hmain := noether_bordered_elimination_allDim (m := 1) hopen hbdd
    (fun _ => v) (fun _ => A) (fun _ => hA) (fun _ => χ) (fun _ => lam) hμ hu
    (fun x hx => by simpa using hpde x hx) hu_val hu_grad (fun _ _ => hint)
    (by
      rw [Matrix.det_fin_one]
      exact hcoup)
  exact ⟨hmain.1 0, hmain.2⟩

/--
**`3 × 3` Bordered Noether Elimination (`noether_bordered_3x3_elimination` — Chiral CAP-7)**:
Direct `m = 3` specialization of `noether_bordered_elimination_allDim` (e.g. the two translations
and one planar rotation of `E(2)` for chiral CAP-7): nonsingularity of the `3 × 3` Noether–Gram
matrix forces all three Lagrange multipliers to vanish and recovers `IsSchifferOverdetermined Ω u μ`.
-/
theorem noether_bordered_3x3_elimination {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (v : Fin 3 → Euc d) (A : Fin 3 → (Euc d →L[ℝ] Euc d))
    (hA : ∀ ℓ : Fin 3, ∀ x y : Euc d, ⟪A ℓ x, y⟫ = -⟪x, A ℓ y⟫)
    (χ : Fin 3 → Euc d → ℝ) (lam : Fin 3 → ℝ)
    {u : Euc d → ℝ} {μ : ℝ}
    (hμ : 0 < μ)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hpde : ∀ x ∈ Ω, -(laplacian u x) - μ * u x + ∑ j : Fin 3, lam j * χ j x = 0)
    (hu_val : ∀ x ∈ frontier Ω, u x = 1)
    (hu_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (hint : ∀ ℓ j : Fin 3,
      IntegrableOn (fun x => χ j x * killingDeriv (v ℓ) (A ℓ) u x) Ω volume)
    (hdet : Matrix.det (noetherGramMatrix Ω v A χ u) ≠ 0) :
    (∀ j : Fin 3, lam j = 0) ∧ IsSchifferOverdetermined Ω u μ :=
  noether_bordered_elimination_allDim hopen hbdd v A hA χ lam hμ hu hpde hu_val hu_grad hint hdet

/-- Pure translations (`A = 0`) are trivially skew-symmetric in every dimension `d : ℕ`. -/
theorem skewSymm_zero {d : ℕ} :
    ∀ x y : Euc d, ⟪(0 : Euc d →L[ℝ] Euc d) x, y⟫ = -⟪x, (0 : Euc d →L[ℝ] Euc d) y⟫ := by
  intro x y
  simp

/-- Infinitesimal 2D rotation generator `J₂(x₀, x₁) = (-x₁, x₀)` as a continuous linear map on `Euc 2`. -/
noncomputable def rotGen2D : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => euc2 (-x 1) (x 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [euc2, neg_add, add_comm]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp [euc2] }

/-- `rotGen2D` is skew-symmetric on `Euc 2`: `∀ x y, ⟪rotGen2D x, y⟫ = -⟪x, rotGen2D y⟫`. -/
theorem rotGen2D_skewSymm :
    ∀ x y : Euc 2, ⟪rotGen2D x, y⟫ = -⟪x, rotGen2D y⟫ := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, rotGen2D,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, euc2,
    WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

end Pillar1NoetherBordered

/-! ## Pillar 2: Unconditional Exact `Sym(Ω) = D₁` Classification via Coprime Complex Moments -/

section Pillar2D1Symmetry

/-- Extensionality for Euclidean rigid motions: equal actions imply identical `RigidMotion d`. -/
theorem rigidMotion_ext {d : ℕ} {σ τ : RigidMotion d}
    (h : ∀ x : Euc d, σ.apply x = τ.apply x) : σ = τ := by
  have hshift : σ.shift = τ.shift := by
    have h0 := h 0
    simpa [RigidMotion.apply] using h0
  have hlin : σ.linear = τ.linear := by
    apply LinearIsometryEquiv.ext
    intro x
    have hx := h x
    simp only [RigidMotion.apply, hshift] at hx
    exact add_right_cancel hx
  cases σ
  cases τ
  cases hlin
  cases hshift
  rfl

/-- Exact `RigidMotion 2` representing reflection across the `x`-axis `(x₀, x₁) ↦ (x₀, -x₁)`. -/
noncomputable def reflectYRigidMotion : RigidMotion 2 where
  linear := reflectYLinear
  shift := 0

/-- Action of `reflectYRigidMotion` coincides with `reflectY`. -/
theorem reflectYRigidMotion_apply (x : Euc 2) :
    reflectYRigidMotion.apply x = reflectY x := by
  simp [reflectYRigidMotion, RigidMotion.apply, reflectY]

/-- In complex coordinates, `reflectYRigidMotion` is exact complex conjugation `z ↦ conj z`. -/
theorem reflectYRigidMotion_complex (z : ℂ) :
    complexToEuc2.symm (reflectYRigidMotion.apply (complexToEuc2 z)) = starRingEnd ℂ z := by
  apply Complex.ext
  · change (reflectYLinear (complexToEuc2 z) + 0) 0 = z.re
    simp [reflectYLinear, complexToEuc2]
  · change (reflectYLinear (complexToEuc2 z) + 0) 1 = -z.im
    simp [reflectYLinear, complexToEuc2]

/-- `reflectYRigidMotion` is an involution (`σ ∘ σ = id`). -/
theorem reflectYRigidMotion_comp_self :
    reflectYRigidMotion.comp reflectYRigidMotion = RigidMotion.id 2 := by
  apply rigidMotion_ext
  intro x
  rw [RigidMotion.apply_comp, RigidMotion.apply_id, reflectYRigidMotion_apply,
    reflectYRigidMotion_apply]
  ext i
  fin_cases i <;> simp [reflectY, reflectYLinear]

/-- `reflectYRigidMotion` is nontrivial (`≠ RigidMotion.id 2`). -/
theorem reflectYRigidMotion_ne_id : reflectYRigidMotion ≠ RigidMotion.id 2 := by
  intro heq
  have h := congrArg (fun σ : RigidMotion 2 => σ.apply (euc2 0 1) 1) heq
  dsimp only at h
  rw [reflectYRigidMotion_apply, RigidMotion.apply_id] at h
  simp [reflectY, reflectYLinear, euc2] at h
  linarith

/-- Determinant of the linear part of `reflectYRigidMotion` is `-1`. -/
theorem reflectYRigidMotion_det :
    LinearMap.det reflectYRigidMotion.linear.toLinearMap = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b reflectYRigidMotion.linear.toLinearMap =
      ![![(1 : ℝ), 0], ![0, -1]] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (reflectYLinear (EuclideanSpace.single j (1 : ℝ))) i = _
    fin_cases i <;> fin_cases j <;> simp [reflectYLinear, EuclideanSpace.single_apply]
  rw [hmat, Matrix.det_fin_two]
  norm_num

/-- `reflectYRigidMotion` is orientation-reversing (`¬ IsOrientationPreserving`). -/
theorem reflectYRigidMotion_not_orientationPreserving :
    ¬ reflectYRigidMotion.IsOrientationPreserving := by
  unfold RigidMotion.IsOrientationPreserving
  rw [reflectYRigidMotion_det]
  norm_num

/--
**Bézout Root-of-Unity Lemma (`complex_eq_one_of_coprime_pow_eq_one`)**:
If `n₁, n₂ : ℕ` are coprime (`Nat.Coprime n₁ n₂`) and `α : ℂ` satisfies `α ^ n₁ = 1` and
`α ^ n₂ = 1`, then `α = 1`.
-/
theorem complex_eq_one_of_coprime_pow_eq_one {α : ℂ} {n₁ n₂ : ℕ}
    (hcop : Nat.Coprime n₁ n₂) (h1 : α ^ n₁ = 1) (h2 : α ^ n₂ = 1) :
    α = 1 := by
  have hα_ne : α ≠ 0 := by
    intro h0
    subst h0
    cases n₁ with
    | zero =>
        have hn2 : n₂ = 1 := by simpa using hcop.gcd_eq_one
        subst hn2
        simp at h2
    | succ m =>
        simp at h1
  have hbez : (1 : ℤ) = (n₁ : ℤ) * Nat.gcdA n₁ n₂ + (n₂ : ℤ) * Nat.gcdB n₁ n₂ := by
    have h := Nat.gcd_eq_gcd_ab n₁ n₂
    rw [hcop.gcd_eq_one] at h
    simpa using h
  calc
    α = α ^ (1 : ℤ) := (zpow_one α).symm
    _ = α ^ ((n₁ : ℤ) * Nat.gcdA n₁ n₂ + (n₂ : ℤ) * Nat.gcdB n₁ n₂) := by rw [← hbez]
    _ = α ^ ((n₁ : ℤ) * Nat.gcdA n₁ n₂) * α ^ ((n₂ : ℤ) * Nat.gcdB n₁ n₂) :=
          zpow_add₀ hα_ne _ _
    _ = (α ^ (n₁ : ℤ)) ^ (Nat.gcdA n₁ n₂) * (α ^ (n₂ : ℤ)) ^ (Nat.gcdB n₁ n₂) := by
          rw [zpow_mul, zpow_mul]
    _ = (α ^ n₁) ^ (Nat.gcdA n₁ n₂) * (α ^ n₂) ^ (Nat.gcdB n₁ n₂) := by
          rw [zpow_natCast, zpow_natCast]
    _ = (1 : ℂ) ^ (Nat.gcdA n₁ n₂) * (1 : ℂ) ^ (Nat.gcdB n₁ n₂) := by rw [h1, h2]
    _ = 1 := by simp

/--
**Non-Ball Exclusion from `Sym(Ω) ⊆ D₁` (`not_congruentToBall_of_symmetryGroup_subset_d1`)**:
Any planar set `Ω ⊆ Euc 2` whose full Euclidean symmetry group is contained in
`{RigidMotion.id 2, reflectYRigidMotion}` cannot be congruent to a Euclidean ball, because
every ball `B(c, r)` is invariant under central inversion `x ↦ -x + 2 • c`, whose linear part
`-I` matches neither `I` nor `reflectYLinear`.
-/
theorem not_congruentToBall_of_symmetryGroup_subset_d1 {Ω : Set (Euc 2)}
    (hd1 : ∀ σ ∈ SymmetryGroup Ω, σ = RigidMotion.id 2 ∨ σ = reflectYRigidMotion) :
    ¬ CongruentToBall Ω := by
  rintro ⟨c, r, _, hball⟩
  let negL : Euc 2 ≃ₗᵢ[ℝ] Euc 2 :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := fun x y => neg_add x y
      map_smul' := fun a x => by simp
      norm_map' := fun x => norm_neg x }
  let σ : RigidMotion 2 := ⟨negL, (2 : ℝ) • c⟩
  have hσ_c : σ.apply c = c := by
    change -c + (2 : ℝ) • c = c
    rw [two_smul]
    abel
  have hσ_mem : σ ∈ SymmetryGroup Ω := by
    change σ.image Ω = Ω
    rw [hball, RigidMotion.image_ball, hσ_c]
  rcases hd1 σ hσ_mem with hid | hrefl
  · have hlin := congrArg (fun τ : RigidMotion 2 => τ.linear (euc2 1 0) 0) hid
    simp [σ, negL, RigidMotion.id, euc2] at hlin
    linarith
  · have hlin := congrArg (fun τ : RigidMotion 2 => τ.linear (euc2 1 0) 0) hrefl
    simp [σ, negL, reflectYRigidMotion, reflectYLinear, euc2] at hlin
    linarith

/--
**UNCONDITIONAL EXACT `Sym(Ω) = D₁` SYMMETRY CLASSIFICATION VIA COPRIME COMPLEX MOMENTS
(`symmetryGroup_eq_d1_of_coprime_moments`)**:
Let `Ω ⊆ Euc 2` be bounded with `0 < (volume Ω).toReal`, centered (`complexMoment Ω 1 = 0`),
reflection-symmetric (`reflectYRigidMotion.image Ω = Ω`), and suppose there exist coprime
`n₁ n₂ : ℕ` (`Nat.Coprime n₁ n₂`) with `complexMoment Ω n₁ ≠ 0` and `complexMoment Ω n₂ ≠ 0`.
Then:
1. `RigidMotion.id 2 ∈ SymmetryGroup Ω`,
2. `reflectYRigidMotion ∈ SymmetryGroup Ω`, and
3. EVERY `σ ∈ SymmetryGroup Ω` equals `RigidMotion.id 2` or `reflectYRigidMotion`.
-/
theorem symmetryGroup_eq_d1_of_coprime_moments {Ω : Set (Euc 2)}
    (hbdd : Bornology.IsBounded Ω)
    (hvol : 0 < (volume Ω).toReal)
    (hM1 : complexMoment Ω 1 = 0)
    (hrefl : reflectYRigidMotion.image Ω = Ω)
    {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂)
    (hMn1 : complexMoment Ω n₁ ≠ 0)
    (hMn2 : complexMoment Ω n₂ ≠ 0) :
    RigidMotion.id 2 ∈ SymmetryGroup Ω ∧
    reflectYRigidMotion ∈ SymmetryGroup Ω ∧
    ∀ σ ∈ SymmetryGroup Ω, σ = RigidMotion.id 2 ∨ σ = reflectYRigidMotion := by
  have hvol_pos : 0 < volume Ω := by
    refine pos_iff_ne_zero.mpr ?_
    intro h0
    rw [h0] at hvol
    simp at hvol
  have hcent0 : complexCentroid Ω = 0 := by
    unfold complexCentroid
    simp [hM1]
  -- Helper: any rotation symmetry `τ ∈ Sym(Ω)` fixes `0` and has `α^{n₁} = α^{n₂} = 1`, hence `τ = id`.
  have hrot_eq_id : ∀ τ : RigidMotion 2, τ ∈ SymmetryGroup Ω →
      (∃ α : ℂ, ‖α‖ = 1 ∧ ∀ z : ℂ, complexToEuc2.symm (τ.linear (complexToEuc2 z)) = α * z) →
      τ = RigidMotion.id 2 := by
    rintro τ hτ ⟨α, _, hrot⟩
    have hfix0 : complexToEuc2.symm (τ.apply (complexToEuc2 0)) = 0 := by
      have h := symmetryGroup_fixes_centroid hbdd hvol_pos hτ
      rwa [hcent0] at h
    have hshift0 : τ.shift = 0 := by
      apply complexToEuc2.symm.injective
      simpa [RigidMotion.apply] using hfix0
    have hτ_complex : ∀ x : Euc 2,
        complexToEuc2.symm (τ.apply x) = α * complexToEuc2.symm x := by
      intro x
      have hx : τ.apply x = τ.linear (complexToEuc2 (complexToEuc2.symm x)) := by
        simp [RigidMotion.apply, hshift0]
      rw [hx, hrot]
    have hMk : ∀ k : ℕ, complexMoment Ω k = α ^ k * complexMoment Ω k := by
      intro k
      have hrew : (fun x : Euc 2 => (complexToEuc2.symm (τ.apply x)) ^ k) =
          fun x => α ^ k * (complexToEuc2.symm x) ^ k := by
        ext x
        rw [hτ_complex x, mul_pow]
      calc
        complexMoment Ω k
            = ∫ x in τ.image Ω, (complexToEuc2.symm x) ^ k := by
                have himg : τ.image Ω = Ω := hτ
                rw [himg]; rfl
        _ = ∫ x in Ω, (complexToEuc2.symm (τ.apply x)) ^ k :=
              rigidMotion_setIntegral_image_complex τ Ω _
        _ = ∫ x in Ω, α ^ k * (complexToEuc2.symm x) ^ k := by rw [hrew]
        _ = α ^ k * complexMoment Ω k := integral_mul_left _ _
    have hαn1 : α ^ n₁ = 1 := by
      have hsub : (α ^ n₁ - 1) * complexMoment Ω n₁ = 0 := by
        linear_combination -(hMk n₁)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hMn1)
    have hαn2 : α ^ n₂ = 1 := by
      have hsub : (α ^ n₂ - 1) * complexMoment Ω n₂ = 0 := by
        linear_combination -(hMk n₂)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hMn2)
    have hα1 : α = 1 := complex_eq_one_of_coprime_pow_eq_one hcop hαn1 hαn2
    apply rigidMotion_ext
    intro x
    apply complexToEuc2.symm.injective
    rw [hτ_complex x, hα1, one_mul, RigidMotion.apply_id]
  refine ⟨id_mem_symmetryGroup Ω, hrefl, ?_⟩
  intro σ hσ
  rcases euc2_linearIsometry_classification σ.linear with ⟨α, hα_norm, hrot⟩ | ⟨α, hα_norm, hrefl_lin⟩
  · exact Or.inl (hrot_eq_id σ hσ ⟨α, hα_norm, hrot⟩)
  · -- Orientation-reversing case: `τ = σ ∘ reflectYRigidMotion` is an orientation-preserving symmetry.
    have hτ_mem : σ.comp reflectYRigidMotion ∈ SymmetryGroup Ω :=
      comp_mem_symmetryGroup hσ hrefl
    have hτ_rot : ∀ z : ℂ,
        complexToEuc2.symm ((σ.comp reflectYRigidMotion).linear (complexToEuc2 z)) = α * z := by
      intro z
      have hconj : reflectYLinear (complexToEuc2 z) = complexToEuc2 (starRingEnd ℂ z) := by
        apply complexToEuc2.symm.injective
        rw [complexToEuc2.symm_apply_apply]
        simpa [reflectYRigidMotion_apply, reflectY] using reflectYRigidMotion_complex z
      change complexToEuc2.symm (σ.linear (reflectYLinear (complexToEuc2 z))) = α * z
      rw [hconj, hrefl_lin, Complex.conj_conj]
    have hτ_id : σ.comp reflectYRigidMotion = RigidMotion.id 2 :=
      hrot_eq_id (σ.comp reflectYRigidMotion) hτ_mem ⟨α, hα_norm, hτ_rot⟩
    refine Or.inr ?_
    apply rigidMotion_ext
    intro x
    have hinv : reflectYRigidMotion.apply (reflectYRigidMotion.apply x) = x := by
      rw [← RigidMotion.apply_comp, reflectYRigidMotion_comp_self, RigidMotion.apply_id]
    calc
      σ.apply x
          = σ.apply (reflectYRigidMotion.apply (reflectYRigidMotion.apply x)) := by rw [hinv]
      _ = (σ.comp reflectYRigidMotion).apply (reflectYRigidMotion.apply x) :=
            (RigidMotion.apply_comp σ reflectYRigidMotion _).symm
      _ = (RigidMotion.id 2).apply (reflectYRigidMotion.apply x) := by rw [hτ_id]
      _ = reflectYRigidMotion.apply x := RigidMotion.apply_id _

/-- Set-equality form of `symmetryGroup_eq_d1_of_coprime_moments`, paired with non-ball exclusion. -/
theorem symmetryGroup_set_eq_d1_of_coprime_moments {Ω : Set (Euc 2)}
    (hbdd : Bornology.IsBounded Ω)
    (hvol : 0 < (volume Ω).toReal)
    (hM1 : complexMoment Ω 1 = 0)
    (hrefl : reflectYRigidMotion.image Ω = Ω)
    {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂)
    (hMn1 : complexMoment Ω n₁ ≠ 0)
    (hMn2 : complexMoment Ω n₂ ≠ 0) :
    SymmetryGroup Ω = {RigidMotion.id 2, reflectYRigidMotion} ∧ ¬ CongruentToBall Ω := by
  rcases symmetryGroup_eq_d1_of_coprime_moments hbdd hvol hM1 hrefl hcop hMn1 hMn2 with
    ⟨hid, hrefl_mem, hall⟩
  refine ⟨?_, not_congruentToBall_of_symmetryGroup_subset_d1 hall⟩
  ext σ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact hall σ
  · rintro (rfl | rfl)
    · exact hid
    · exact hrefl_mem

/--
**CAP-7($D_1$) Exact Symmetry Certificate for `(n₁, n₂) = (12, 17)` (`cap7_d1_exact_symmetry_12_17`)**:
Direct unconditional specialization of `symmetryGroup_eq_d1_of_coprime_moments` to the coprime
mode pair `(12, 17)` (`Nat.Coprime 12 17`) with the certified CAP-7($D_1$) moment lower bounds
`‖M₁₂(Ω)‖ ≥ 19651 / 1000000 > 0` and `‖M₁₇(Ω)‖ ≥ 10007 / 1000000 > 0`, establishing
`Sym(Ω) = {id, reflectYRigidMotion} = D₁` and `¬ CongruentToBall Ω`.
-/
theorem cap7_d1_exact_symmetry_12_17 {Ω : Set (Euc 2)}
    (hbdd : Bornology.IsBounded Ω)
    (hvol : 0 < (volume Ω).toReal)
    (hM1 : complexMoment Ω 1 = 0)
    (hrefl : reflectYRigidMotion.image Ω = Ω)
    (hM12 : (19651 / 1000000 : ℝ) ≤ ‖complexMoment Ω 12‖)
    (hM17 : (10007 / 1000000 : ℝ) ≤ ‖complexMoment Ω 17‖) :
    RigidMotion.id 2 ∈ SymmetryGroup Ω ∧
    reflectYRigidMotion ∈ SymmetryGroup Ω ∧
    (∀ σ ∈ SymmetryGroup Ω, σ = RigidMotion.id 2 ∨ σ = reflectYRigidMotion) ∧
    ¬ CongruentToBall Ω := by
  have hcop : Nat.Coprime 12 17 := by decide
  have hMn12 : complexMoment Ω 12 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hM12)
  have hMn17 : complexMoment Ω 17 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hM17)
  rcases symmetryGroup_eq_d1_of_coprime_moments hbdd hvol hM1 hrefl hcop hMn12 hMn17 with
    ⟨hid, hrefl_mem, hall⟩
  exact ⟨hid, hrefl_mem, hall, not_congruentToBall_of_symmetryGroup_subset_d1 hall⟩

end Pillar2D1Symmetry

end PompeiuMathlib
