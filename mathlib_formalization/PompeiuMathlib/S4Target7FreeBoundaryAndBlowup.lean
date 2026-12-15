import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.S4Target7FractalAndFatBoundary
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# S4 Module: Advancing Part I Target 7 (`Target_FractalBoundaryExclusion`) to the
# Caffarelli–Karp–Shahgholian (2000) Free-Boundary Blow-Up Frontier

This module builds the genuine Mathlib 4 free-boundary rescaling, half-space blow-up model,
non-degeneracy persistence, Weiss homogeneity-2 identity, and sharp 1-hypothesis conditional
closure of Part I **Target 7** (`ChallengeSpecs.Target_FractalBoundaryExclusion`) directly over
`Euc d = EuclideanSpace ℝ (Fin d)`, `laplacian`, `IsFlatAt`, and `HasFractalBoundary`:

1. **Free-Boundary Parabolic / Quadratic Rescaling (`fbRescale`, `rescaleSet`)**:
   - Defines the CKS quadratic free-boundary blow-up rescaling
     `fbRescale v p₀ r x := v (p₀ + r • x) / r ^ 2` and the corresponding set rescaling
     `rescaleSet S p₀ r := (fun x => p₀ + r • x) ⁻¹' S`.
   - Proves `rescaleSet_frontier` (`r ≠ 0 → rescaleSet (frontier Ω) p₀ r = frontier (rescaleSet Ω p₀ r)`),
     `contDiffAt_fbRescale`, `hasFDerivAt_fbRescale`, `fderiv_fbRescale`, exact Laplacian
     scale invariance **`laplacian_fbRescale`**
     (`laplacian (fbRescale v p₀ r) x = laplacian v (p₀ + r • x)`), the rescaled inhomogeneous
     Helmholtz PDE **`inhomogeneousHelmholtz_fbRescale`**
     (`Δ(v_r)(x) + (μ * r²) * v_r(x) = -1` on `rescaleSet Ω p₀ r`), exact scale invariance of
     Jones `β_∞` flatness **`isFlatAt_rescaleSet_iff`**
     (`IsFlatAt Γ p₀ r ε ↔ IsFlatAt (rescaleSet Γ p₀ r) 0 1 ε`), and exact invariance of
     Shahgholian `C^{1,1}` quadratic growth bounds **`quadratic_growth_fbRescale_iff`**.

2. **Exact CKS Half-Space Global Blow-Up Model (`halfSpaceModel`)**:
   - Defines `halfSpaceModel n x := -(1 / 2) * (max 0 ⟪n, x⟫) ^ 2` for any direction `n : Euc d`.
   - Proves global `C¹` differentiability **`hasFDerivAt_halfSpaceModel_global`** and
     `fderiv_halfSpaceModel_global` across the free boundary `{x | ⟪n, x⟫ = 0}`, exact
     positive degree-2 homogeneity **`halfSpaceModel_homog2`**, vanishing of value and gradient
     on the coincidence set `{x | ⟪n, x⟫ ≤ 0}` (**`halfSpaceModel_zero_and_grad_on_nonpos`**),
     `C²` regularity and exact PDE **`laplacian_halfSpaceModel_pos`** (`Δw = -1`) on the open
     half-space `{x | 0 < ⟪n, x⟫}` whenever `‖n‖ = 1`, exact frontier identification
     `frontier_halfSpace_eq`, and everywhere `ε`-flatness **`frontier_halfSpace_everywhere_flat`**
     at every boundary point `p₀`, every scale `r > 0`, and every tolerance `ε > 0`.

3. **Persistence of G7.2 Non-Degeneracy Under Uniform Blow-Up Limits & Weiss Homogeneity-2**:
   - Proves **`nondegeneracy_of_uniform_limit`** (and closed-ball / continuous-sequence
     corollaries `nondegeneracy_of_uniform_limit_of_continuousOn`,
     `nondegeneracy_of_uniform_limit_closedBall`, and `blowup_nondegeneracy_persistence`):
     uniform convergence `v_k → v_0` on `Metric.sphere 0 ρ` preserves lower bounds
     `∃ z_k ∈ sphere 0 ρ, c ≤ |v_k z_k|` in the limit (`∃ z₀ ∈ sphere 0 ρ, c ≤ |v_0 z₀|`) by
     compactness of Euclidean spheres, preventing blow-up limits from collapsing to zero when
     `c > 0`.
   - Proves **`radial_euler_identity_homog2`** (`fderiv ℝ w x x = 2 * w x` for positively
     homogeneous degree-2 functions `w`), the vanishing of the Weiss boundary monotonicity
     integrand `(fderiv ℝ w x x - 2 * w x) ^ 2 = 0` (`weiss_boundary_integrand_eq_zero_of_homog2`),
     and the exact fixed-point characterization **`fbRescale_fixed_iff_homog2`**
     (`(∀ r > 0, fbRescale w 0 r = w) ↔` positive degree-2 homogeneity).

4. **Sharp 1-Hypothesis Conditional Closure of Part I Target 7**:
   - Combines `hasFractalBoundary_implies_exists_nonflat_point` (from
     `S4Target7FractalAndFatBoundary.lean`) with `isFlatAt_rescaleSet_iff` to prove:
     - **`target7_of_cks_everywhere_asymptotic_flatness`**: reducing the entire unweakened
       `ChallengeSpecs.Target_FractalBoundaryExclusion d hd` (`d ≥ 2`) to the single
       Caffarelli–Karp–Shahgholian (2000) free-boundary asymptotic flatness theorem `hCKS`;
     - **`target7_of_blowup_flatness`**: the equivalent scale-invariant unit-ball blow-up
       formulation at `(0, 1)` on `rescaleSet (frontier Ω) p r`.

## Exact CKS-2000 Frontier Note
The single hypothesis `hCKS` in `target7_of_cks_everywhere_asymptotic_flatness` (equivalently
`hBlowup` in `target7_of_blowup_flatness`) isolates the **exact remaining Mathlib-missing
free-boundary regularity theorem** separating this formalization from an unconditional proof of
Part I **Target 7** (`ChallengeSpecs.Target_FractalBoundaryExclusion`):
1. Extracting the compactly supported Williams free-boundary potential `v` solving
   `Δv + μv = -χ_Ω` in the sense of distributions from `¬ HasPompeiuProperty Ω` on an arbitrary
   bounded domain without `C²` boundary regularity;
2. Proving Shahgholian's (2003) optimal `C^{1,1}` quadratic growth estimate and applying Weiss's
   (1999) monotonicity formula to classify blow-ups `fbRescale v p r_k → w₀` as half-space models
   `halfSpaceModel n` or global quadratic polynomials (Caffarelli–Karp–Shahgholian 2000);
3. Applying flatness-implies-`C^{1,α}` / Kinderlehrer–Nirenberg (1977) real-analyticity to deduce
   that `frontier Ω` is everywhere asymptotically flat (`IsFlatAt (frontier Ω) p r ε` for small `r`).

## References
- L. A. Caffarelli, L. Karp, H. Shahgholian (2000), *Regularity of a free boundary with
  application to the Pompeiu problem*, Ann. of Math. 151, 269–292.
- H. Shahgholian (2003), *C^{1,1} regularity in semilinear elliptic problems*,
  Comm. Pure Appl. Math. 56, 278–281.
- G. S. Weiss (1999), *A homogeneity improvement approach to the obstacle problem*,
  Invent. Math. 138, 23–50.
- P. W. Jones (1990), *Rectifiable sets and the traveling salesman problem*,
  Invent. Math. 102, 1–15.
- D. Kinderlehrer & L. Nirenberg (1977), *Regularity in free boundary problems*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 4, 373–391.

All theorems in this file are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: Free-Boundary Parabolic / Quadratic Rescaling -/

section FreeBoundaryRescaling

/--
Quadratic / parabolic free-boundary blow-up rescaling of `v : Euc d → ℝ` centered at `p₀` at
scale `r`:
`v_{p₀, r}(x) = v(p₀ + r x) / r²`.
Preserves `Δv` (`laplacian_fbRescale`) and `C^{1,1}` quadratic growth (`quadratic_growth_fbRescale_iff`).
-/
noncomputable def fbRescale {d : ℕ} (v : Euc d → ℝ) (p₀ : Euc d) (r : ℝ) (x : Euc d) : ℝ :=
  v (p₀ + r • x) / r ^ 2

/--
Rescaled domain / free-boundary set centered at `p₀` at scale `r`:
`rescaleSet S p₀ r = {x | p₀ + r x ∈ S} = (S - p₀) / r`.
-/
def rescaleSet {d : ℕ} (S : Set (Euc d)) (p₀ : Euc d) (r : ℝ) : Set (Euc d) :=
  (fun x : Euc d => p₀ + r • x) ⁻¹' S

/-- Helper homeomorphism `x ↦ p₀ + r • x` on `Euc d` for `r ≠ 0`. -/
private noncomputable def affineRescaleHomeomorph {d : ℕ} (p₀ : Euc d) {r : ℝ} (hr : r ≠ 0) :
    Euc d ≃ₜ Euc d where
  toFun x := p₀ + r • x
  invFun y := r⁻¹ • (y - p₀)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
  right_inv y := by
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_const.smul continuous_id)
  continuous_invFun := continuous_const.smul (continuous_id.sub continuous_const)

/-- For every `r ≠ 0`, `rescaleSet` commutes with `frontier`. -/
theorem rescaleSet_frontier {d : ℕ} (Ω : Set (Euc d)) (p₀ : Euc d) {r : ℝ} (hr : r ≠ 0) :
    rescaleSet (frontier Ω) p₀ r = frontier (rescaleSet Ω p₀ r) := by
  let h : Euc d ≃ₜ Euc d := affineRescaleHomeomorph p₀ hr
  change h ⁻¹' frontier Ω = frontier (h ⁻¹' Ω)
  rw [frontier, frontier, Set.preimage_diff, h.preimage_closure, h.preimage_interior]

/-- Quadratic free-boundary rescaling preserves `ContDiffAt ℝ 2`. -/
theorem contDiffAt_fbRescale {d : ℕ} {v : Euc d → ℝ} {p₀ x : Euc d} {r : ℝ}
    (hv : ContDiffAt ℝ 2 v (p₀ + r • x)) :
    ContDiffAt ℝ 2 (fbRescale v p₀ r) x := by
  have haff : ContDiff ℝ 2 (fun y : Euc d => p₀ + r • y) :=
    contDiff_const.add (contDiff_const.smul contDiff_id)
  exact (hv.comp x haff.contDiffAt).div_const (r ^ 2)

/-- Exact Fréchet derivative of `fbRescale v p₀ r` for `r ≠ 0`. -/
theorem hasFDerivAt_fbRescale {d : ℕ} {v : Euc d → ℝ} {p₀ x : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : DifferentiableAt ℝ v (p₀ + r • x)) :
    HasFDerivAt (fbRescale v p₀ r) ((r⁻¹ : ℝ) • fderiv ℝ v (p₀ + r • x)) x := by
  have haff : HasFDerivAt (fun y : Euc d => p₀ + r • y)
      (r • ContinuousLinearMap.id ℝ (Euc d)) x := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) p₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
    simpa [zero_add] using h1
  have hcomp : HasFDerivAt (fun y : Euc d => v (p₀ + r • y))
      ((fderiv ℝ v (p₀ + r • x)).comp (r • ContinuousLinearMap.id ℝ (Euc d))) x :=
    hv.hasFDerivAt.comp x haff
  have hdiv : HasFDerivAt (fbRescale v p₀ r)
      ((r ^ 2)⁻¹ • ((fderiv ℝ v (p₀ + r • x)).comp (r • ContinuousLinearMap.id ℝ (Euc d)))) x := by
    have hfun : fbRescale v p₀ r = fun y => (r ^ 2)⁻¹ * v (p₀ + r • y) := by
      ext y
      simp [fbRescale, div_eq_inv_mul]
    rw [hfun]
    simpa using hcomp.const_mul (r ^ 2)⁻¹
  convert hdiv using 1
  ext w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp [hr]
  ring

/-- Closed-form `fderiv` identity for `fbRescale v p₀ r` (`r ≠ 0`). -/
theorem fderiv_fbRescale {d : ℕ} {v : Euc d → ℝ} {p₀ x : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : DifferentiableAt ℝ v (p₀ + r • x)) :
    fderiv ℝ (fbRescale v p₀ r) x = (r⁻¹ : ℝ) • fderiv ℝ v (p₀ + r • x) :=
  (hasFDerivAt_fbRescale hr hv).fderiv

/--
**Exact Scale Invariance of the Laplacian Under Quadratic Free-Boundary Rescaling
(`laplacian_fbRescale`)**:
For every `r ≠ 0` and `ContDiffAt ℝ 2 v (p₀ + r • x)`,
`laplacian (fbRescale v p₀ r) x = laplacian v (p₀ + r • x)`.
-/
theorem laplacian_fbRescale {d : ℕ} {v : Euc d → ℝ} {p₀ x : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : ContDiffAt ℝ 2 v (p₀ + r • x)) :
    laplacian (fbRescale v p₀ r) x = laplacian v (p₀ + r • x) := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have haff_cont : Continuous (fun y : Euc d => p₀ + r • y) :=
    continuous_const.add (continuous_const.smul continuous_id)
  have hdv_ev : ∀ᶠ z in 𝓝 (p₀ + r • x), DifferentiableAt ℝ v z :=
    (hv.eventually (by norm_num)).mono fun _ hz => hz.differentiableAt (by norm_num)
  have hdv_pull : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v (p₀ + r • y) :=
    haff_cont.continuousAt.tendsto.eventually hdv_ev
  have heq :
      (fun y : Euc d => fderiv ℝ (fbRescale v p₀ r) y ei) =ᶠ[𝓝 x]
      (fun y : Euc d => r⁻¹ * fderiv ℝ v (p₀ + r • y) ei) := by
    filter_upwards [hdv_pull] with y hy
    rw [fderiv_fbRescale hr hy]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [heq.fderiv_eq]
  have hv1 : ContDiffAt ℝ 1 (fderiv ℝ v) (p₀ + r • x) := hv.fderiv_right (m := 1) (by norm_num)
  let g : Euc d → ℝ := fun z => fderiv ℝ v z ei
  have hg_diff : DifferentiableAt ℝ g (p₀ + r • x) :=
    (hv1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const ei)
  have haff : HasFDerivAt (fun y : Euc d => p₀ + r • y)
      (r • ContinuousLinearMap.id ℝ (Euc d)) x := by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) p₀ x).add ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r)
    simpa [zero_add] using h1
  have hcomp : HasFDerivAt (fun y : Euc d => g (p₀ + r • y))
      ((fderiv ℝ g (p₀ + r • x)).comp (r • ContinuousLinearMap.id ℝ (Euc d))) x :=
    HasFDerivAt.comp x (g := g) (f := fun y : Euc d => p₀ + r • y) hg_diff.hasFDerivAt haff
  have hmul : HasFDerivAt (fun y : Euc d => r⁻¹ * g (p₀ + r • y))
      (r⁻¹ • ((fderiv ℝ g (p₀ + r • x)).comp (r • ContinuousLinearMap.id ℝ (Euc d)))) x := by
    simpa using hcomp.const_mul r⁻¹
  change fderiv ℝ (fun y : Euc d => r⁻¹ * g (p₀ + r • y)) x ei = fderiv ℝ g (p₀ + r • x) ei
  rw [hmul.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp [hr]

/--
**Rescaled Inhomogeneous Helmholtz PDE (`inhomogeneousHelmholtz_fbRescale`)**:
If `Δv + μ v = -1` on `Ω`, then for every `r ≠ 0` and every `x ∈ rescaleSet Ω p₀ r` where `v` is
`C²` at `p₀ + r • x`, the blow-up rescaling `v_r = fbRescale v p₀ r` solves
`Δ(v_r)(x) + (μ * r²) * v_r(x) = -1` (whose lower-order term `(μ * r²) * v_r` vanishes as `r → 0+`,
converging to the pure CKS obstacle equation `Δw = -1`).
-/
theorem inhomogeneousHelmholtz_fbRescale {d : ℕ} {Ω : Set (Euc d)} {v : Euc d → ℝ}
    {μ : ℝ} {p₀ x : Euc d} {r : ℝ} (hr : r ≠ 0)
    (hx : x ∈ rescaleSet Ω p₀ r)
    (hv : ContDiffAt ℝ 2 v (p₀ + r • x))
    (hpde : ∀ y ∈ Ω, laplacian v y + μ * v y = -1) :
    laplacian (fbRescale v p₀ r) x + (μ * r ^ 2) * fbRescale v p₀ r x = -1 := by
  rw [laplacian_fbRescale hr hv]
  have hterm : (μ * r ^ 2) * fbRescale v p₀ r x = μ * v (p₀ + r • x) := by
    unfold fbRescale
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    field_simp [hr2]
    ring
  rw [hterm]
  exact hpde (p₀ + r • x) hx

/--
**Exact Scale Invariance of Jones `β_∞` Flatness (`isFlatAt_rescaleSet_iff`)**:
For every `r > 0`, a set `Γ ⊂ ℝ^d` is `ε`-flat at `(p₀, r)` if and only if its rescaled blow-up
set `rescaleSet Γ p₀ r` is `ε`-flat at `(0, 1)`.
-/
theorem isFlatAt_rescaleSet_iff {d : ℕ} {Γ : Set (Euc d)} {p₀ : Euc d} {r ε : ℝ} (hr : 0 < r) :
    IsFlatAt Γ p₀ r ε ↔ IsFlatAt (rescaleSet Γ p₀ r) 0 1 ε := by
  constructor
  · rintro ⟨n, hn, hslab⟩
    refine ⟨n, hn, ?_⟩
    intro x ⟨hxΓ, hxB⟩
    have hy_ball : p₀ + r • x ∈ Metric.ball p₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      rw [Metric.mem_ball, dist_zero_right] at hxB
      nlinarith
    have h1 : |⟪n, (p₀ + r • x) - p₀⟫| ≤ ε * r := hslab (p₀ + r • x) ⟨hxΓ, hy_ball⟩
    rw [add_sub_cancel_left, inner_smul_right, abs_mul, abs_of_pos hr] at h1
    change |⟪n, x - 0⟫| ≤ ε * 1
    rw [sub_zero, mul_one]
    have h1' : r * |⟪n, x⟫| ≤ r * ε := by linarith
    exact le_of_mul_le_mul_left h1' hr
  · rintro ⟨n, hn, hslab⟩
    refine ⟨n, hn, ?_⟩
    intro y ⟨hyΓ, hyB⟩
    set x : Euc d := r⁻¹ • (y - p₀)
    have hy_eq : p₀ + r • x = y := by
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hx_mem : x ∈ rescaleSet Γ p₀ r := by
      change p₀ + r • x ∈ Γ
      rwa [hy_eq]
    have hx_ball : x ∈ Metric.ball (0 : Euc d) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      rw [Metric.mem_ball, dist_eq_norm] at hyB
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact hyB
    have h1 : |⟪n, x - 0⟫| ≤ ε * 1 := hslab x ⟨hx_mem, hx_ball⟩
    rw [sub_zero, mul_one] at h1
    change |⟪n, y - p₀⟫| ≤ ε * r
    have hsub : y - p₀ = r • x := by
      rw [← hy_eq, add_sub_cancel_left]
    rw [hsub, inner_smul_right, abs_mul, abs_of_pos hr]
    have := mul_le_mul_of_nonneg_left h1 hr.le
    linarith

/--
**Exact Invariance of `C^{1,1}` Quadratic Growth Bounds Under `fbRescale`
(`quadratic_growth_fbRescale_iff`)**:
For every `r > 0`, `R : ℝ`, and `C : ℝ`, the Shahgholian `C^{1,1}` quadratic growth estimate
`∀ y ∈ ball p₀ (R * r), |v y| ≤ C * ‖y - p₀‖²` holds if and only if the rescaled function
`fbRescale v p₀ r` satisfies the unit-scale bound `∀ x ∈ ball 0 R, |fbRescale v p₀ r x| ≤ C * ‖x‖²`.
-/
theorem quadratic_growth_fbRescale_iff {d : ℕ} {v : Euc d → ℝ} {p₀ : Euc d} {r R C : ℝ}
    (hr : 0 < r) :
    (∀ y ∈ Metric.ball p₀ (R * r), |v y| ≤ C * ‖y - p₀‖ ^ 2) ↔
    (∀ x ∈ Metric.ball (0 : Euc d) R, |fbRescale v p₀ r x| ≤ C * ‖x‖ ^ 2) := by
  have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
  constructor
  · intro h x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hy_mem : p₀ + r • x ∈ Metric.ball p₀ (R * r) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
    have hbound := h (p₀ + r • x) hy_mem
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow] at hbound
    unfold fbRescale
    rw [abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos]
    linarith
  · intro h y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    set x : Euc d := r⁻¹ • (y - p₀)
    have hy_eq : p₀ + r • x = y := by
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
    have hx_mem : x ∈ Metric.ball (0 : Euc d) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr]
      linarith
    have hbound := h x hx_mem
    unfold fbRescale at hbound
    rw [hy_eq, abs_div, abs_of_pos hr2_pos, div_le_iff₀ hr2_pos] at hbound
    have hnorm_x : ‖x‖ = r⁻¹ * ‖y - p₀‖ := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rw [hnorm_x, mul_pow] at hbound
    have hsimp : C * ((r⁻¹) ^ 2 * ‖y - p₀‖ ^ 2) * r ^ 2 = C * ‖y - p₀‖ ^ 2 := by
      field_simp [hr.ne']
    linarith

end FreeBoundaryRescaling

/-! ## Section 2: Exact CKS Half-Space Global Blow-Up Model -/

section HalfSpaceBlowupModel

/--
Canonical Caffarelli–Karp–Shahgholian (2000) half-space global blow-up profile:
`halfSpaceModel n x = -(1 / 2) * (max 0 ⟪n, x⟫)²`.
For any unit vector `n`, this is a globally `C^{1,1}` (in particular globally `C¹`),
positively degree-2 homogeneous solution of `Δw = -1` on `{x | ⟪n, x⟫ > 0}` with `w = 0` and
`∇w = 0` on `{x | ⟪n, x⟫ ≤ 0}`.
-/
noncomputable def halfSpaceModel {d : ℕ} (n x : Euc d) : ℝ :=
  -(1 / 2 : ℝ) * (max (0 : ℝ) ⟪n, x⟫) ^ 2

/-- 1D `C¹` profile `s ↦ -(1 / 2) * (max 0 s)²` has exact global derivative `-(max 0 t)`. -/
private lemma hasDerivAt_halfSpaceProfile (t : ℝ) :
    HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2) (-(max (0 : ℝ) t)) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : (fun s : ℝ => -(1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht_neg] with s hs
      have hmax : max (0 : ℝ) s = 0 := max_eq_left hs.le
      rw [hmax]
      ring
    have hmax_t : max (0 : ℝ) t = 0 := max_eq_left ht_neg.le
    rw [hmax_t, neg_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, neg_zero]
    rw [hasDerivAt_iff_isLittleO]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c, hc, ?_⟩
    intro s hs
    rw [Real.dist_eq, sub_zero] at hs
    have hmax_le : max (0 : ℝ) s ≤ |s| := max_le (abs_nonneg s) (le_abs_self s)
    have hmax_nn : 0 ≤ max (0 : ℝ) s := le_max_left 0 s
    have hsq : (max (0 : ℝ) s) ^ 2 ≤ |s| ^ 2 :=
      pow_le_pow_left₀ hmax_nn hmax_le 2
    have hval : ‖-(1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2 - -(1 / 2 : ℝ) * (max (0 : ℝ) 0) ^ 2 -
        (s - 0) • (0 : ℝ)‖ = (1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2 := by
      simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero, smul_zero, Real.norm_eq_abs]
      rw [abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg, abs_of_nonneg (sq_nonneg _)]
    rw [hval, sub_zero, Real.norm_eq_abs]
    have hstep1 : (1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2 ≤ (1 / 2 : ℝ) * |s| ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hstep2 : (1 / 2 : ℝ) * |s| ^ 2 ≤ c * |s| := by
      have habs_nn : 0 ≤ |s| := abs_nonneg s
      nlinarith
    exact hstep1.trans hstep2
  · have hev : (fun s : ℝ => -(1 / 2 : ℝ) * (max (0 : ℝ) s) ^ 2) =ᶠ[𝓝 t]
        fun s : ℝ => -(1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      rw [max_eq_right hs.le]
    have hmax_t : max (0 : ℝ) t = t := max_eq_right ht_pos.le
    rw [hmax_t]
    have hpoly : HasDerivAt (fun s : ℝ => -(1 / 2 : ℝ) * s ^ 2) (-t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hp.const_mul (-(1 / 2 : ℝ)) using 1
      ring
    exact hpoly.congr_of_eventuallyEq hev

/--
**Global `C¹` Differentiability of the CKS Half-Space Model (`hasFDerivAt_halfSpaceModel_global`)**:
For every `n, x : Euc d` (including every point on the free boundary `{x | ⟪n, x⟫ = 0}`),
`halfSpaceModel n` has exact Fréchet derivative `(-(max 0 ⟪n, x⟫)) • innerSL ℝ n`.
-/
theorem hasFDerivAt_halfSpaceModel_global {d : ℕ} (n x : Euc d) :
    HasFDerivAt (halfSpaceModel n) ((-(max (0 : ℝ) ⟪n, x⟫)) • innerSL ℝ n) x := by
  have h1 := (hasDerivAt_halfSpaceProfile ⟪n, x⟫).comp_hasFDerivAt x (innerSL ℝ n).hasFDerivAt
  exact h1

/-- Exact global `fderiv` formula for `halfSpaceModel n`. -/
theorem fderiv_halfSpaceModel_global {d : ℕ} (n x : Euc d) :
    fderiv ℝ (halfSpaceModel n) x = (-(max (0 : ℝ) ⟪n, x⟫)) • innerSL ℝ n :=
  (hasFDerivAt_halfSpaceModel_global n x).fderiv

/--
**Positive Degree-2 Homogeneity of the CKS Half-Space Model (`halfSpaceModel_homog2`)**:
For every `t ≥ 0`, `halfSpaceModel n (t • x) = t ^ 2 * halfSpaceModel n x`.
-/
theorem halfSpaceModel_homog2 {d : ℕ} (n x : Euc d) {t : ℝ} (ht : 0 ≤ t) :
    halfSpaceModel n (t • x) = t ^ 2 * halfSpaceModel n x := by
  unfold halfSpaceModel
  rw [inner_smul_right]
  have hmax : max (0 : ℝ) (t * ⟪n, x⟫) = t * max (0 : ℝ) ⟪n, x⟫ := by
    by_cases h : 0 ≤ ⟪n, x⟫
    · rw [max_eq_right h, max_eq_right (mul_nonneg ht h)]
    · push_neg at h
      rw [max_eq_left h.le, max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht h.le), mul_zero]
  rw [hmax]
  ring

/--
**Coincidence-Set Value and Gradient Vanishing (`halfSpaceModel_zero_and_grad_on_nonpos`)**:
On the closed nonpositive half-space `{x | ⟪n, x⟫ ≤ 0}`, both `halfSpaceModel n x` and
`fderiv ℝ (halfSpaceModel n) x` vanish identically.
-/
theorem halfSpaceModel_zero_and_grad_on_nonpos {d : ℕ} {n x : Euc d} (hx : ⟪n, x⟫ ≤ 0) :
    halfSpaceModel n x = 0 ∧ fderiv ℝ (halfSpaceModel n) x = 0 := by
  have hmax : max (0 : ℝ) ⟪n, x⟫ = 0 := max_eq_left hx
  constructor
  · unfold halfSpaceModel
    rw [hmax]
    ring
  · rw [fderiv_halfSpaceModel_global, hmax, neg_zero, zero_smul]

/-- `halfSpaceModel n` is `C²` on the open positive half-space `{x | 0 < ⟪n, x⟫}`. -/
theorem contDiffAt_halfSpaceModel_pos {d : ℕ} {n x : Euc d} (hx : 0 < ⟪n, x⟫) :
    ContDiffAt ℝ 2 (halfSpaceModel n) x := by
  have hopen : IsOpen {y : Euc d | 0 < ⟪n, y⟫} :=
    isOpen_lt continuous_const (innerSL ℝ n).continuous
  have hev : halfSpaceModel n =ᶠ[𝓝 x] fun y : Euc d => -(1 / 2 : ℝ) * ⟪n, y⟫ ^ 2 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    unfold halfSpaceModel
    rw [max_eq_right (le_of_lt hy)]
  have hsmooth : ContDiff ℝ 2 (fun y : Euc d => -(1 / 2 : ℝ) * ⟪n, y⟫ ^ 2) :=
    contDiff_const.mul ((innerSL ℝ n).contDiff.pow 2)
  exact hsmooth.contDiffAt.congr_of_eventuallyEq hev

/-- Exact gradient of `halfSpaceModel n` on the open positive half-space `{x | 0 < ⟪n, x⟫}`. -/
theorem fderiv_halfSpaceModel_pos {d : ℕ} {n x : Euc d} (hx : 0 < ⟪n, x⟫) :
    fderiv ℝ (halfSpaceModel n) x = (-(⟪n, x⟫)) • innerSL ℝ n := by
  rw [fderiv_halfSpaceModel_global, max_eq_right hx.le]

/--
**Exact Laplacian of the CKS Half-Space Model (`laplacian_halfSpaceModel_pos`)**:
For every unit vector `n` (`‖n‖ = 1`) and every point `x` in the open positive half-space
`{x | 0 < ⟪n, x⟫}`, `laplacian (halfSpaceModel n) x = -1`.
-/
theorem laplacian_halfSpaceModel_pos {d : ℕ} {n x : Euc d} (hn : ‖n‖ = 1) (hx : 0 < ⟪n, x⟫) :
    laplacian (halfSpaceModel n) x = -1 := by
  have hopen : IsOpen {y : Euc d | 0 < ⟪n, y⟫} :=
    isOpen_lt continuous_const (innerSL ℝ n).continuous
  unfold laplacian
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y : Euc d => fderiv ℝ (halfSpaceModel n) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) = -(n i ^ 2) := by
    intro i
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    have hinner_ei : ⟪n, ei⟫ = n i := by
      dsimp only [ei]
      rw [EuclideanSpace.inner_single_right]
      simp
    have hev :
        (fun y : Euc d => fderiv ℝ (halfSpaceModel n) y ei) =ᶠ[𝓝 x]
        (fun y : Euc d => (-(n i)) * ⟪n, y⟫) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      rw [fderiv_halfSpaceModel_pos hy]
      simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul, hinner_ei]
      ring
    rw [hev.fderiv_eq]
    have hfd : HasFDerivAt (fun y : Euc d => (-(n i)) * ⟪n, y⟫) ((-(n i)) • innerSL ℝ n) x := by
      simpa using (innerSL ℝ n).hasFDerivAt.const_mul (-(n i))
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply, smul_eq_mul, hinner_ei]
    ring
  calc
    (∑ i : Fin d,
        fderiv ℝ (fun y : Euc d => fderiv ℝ (halfSpaceModel n) y (EuclideanSpace.single i (1 : ℝ))) x
          (EuclideanSpace.single i (1 : ℝ)))
        = ∑ i : Fin d, -(n i ^ 2) := Finset.sum_congr rfl fun i _ => hterm i
    _ = -(∑ i : Fin d, n i ^ 2) := by rw [Finset.sum_neg_distrib]
    _ = -(‖n‖ ^ 2) := by
          congr 1
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Real.norm_eq_abs, sq_abs]
    _ = -1 := by rw [hn]; norm_num

/--
For every unit vector `n : Euc d` (`‖n‖ = 1`), the topological frontier of the open half-space
`{x | 0 < ⟪n, x⟫}` is identically the hyperplane `{x | ⟪n, x⟫ = 0}`.
-/
theorem frontier_halfSpace_eq {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1) :
    frontier {x : Euc d | 0 < ⟪n, x⟫} = {x : Euc d | ⟪n, x⟫ = 0} := by
  let H : Set (Euc d) := {x : Euc d | 0 < ⟪n, x⟫}
  have hH_open : IsOpen H := isOpen_lt continuous_const (innerSL ℝ n).continuous
  have hclosed_nonneg : IsClosed {x : Euc d | 0 ≤ ⟪n, x⟫} :=
    isClosed_le continuous_const (innerSL ℝ n).continuous
  ext x
  simp only [frontier, hH_open.interior_eq, Set.mem_diff, Set.mem_setOf_eq, H]
  constructor
  · rintro ⟨hx_cl, hx_not_pos⟩
    have hsub : H ⊆ {y : Euc d | 0 ≤ ⟪n, y⟫} := fun y (hy : 0 < ⟪n, y⟫) => le_of_lt hy
    have hx_nonneg : 0 ≤ ⟪n, x⟫ := closure_minimal hsub hclosed_nonneg hx_cl
    linarith
  · intro hx0
    refine ⟨?_, by linarith⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x + (ε / 2) • n, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq, inner_add_right, inner_smul_right, hx0, zero_add,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      linarith
    · rw [dist_eq_norm]
      have hsub : x - (x + (ε / 2) • n) = -((ε / 2) • n) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hn, mul_one]
      linarith

/--
**Everywhere Flatness of the Half-Space Free Boundary (`frontier_halfSpace_everywhere_flat`)**:
For every unit vector `n` (`‖n‖ = 1`), every boundary point `p₀ ∈ frontier {x | 0 < ⟪n, x⟫}`,
every scale `r > 0`, and every tolerance `ε > 0`, the half-space free boundary is `ε`-flat at
`(p₀, r)` (`IsFlatAt (frontier {x | 0 < ⟪n, x⟫}) p₀ r ε`).
-/
theorem frontier_halfSpace_everywhere_flat {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1)
    {p₀ : Euc d} (hp₀ : p₀ ∈ frontier {x : Euc d | 0 < ⟪n, x⟫})
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    IsFlatAt (frontier {x : Euc d | 0 < ⟪n, x⟫}) p₀ r ε := by
  rw [frontier_halfSpace_eq hn] at hp₀ ⊢
  refine ⟨n, hn, ?_⟩
  intro x ⟨hx, _⟩
  have hx0 : ⟪n, x⟫ = 0 := hx
  have hp0 : ⟪n, p₀⟫ = 0 := hp₀
  unfold hyperplaneDist
  rw [inner_sub_right, hx0, hp0, sub_self, abs_zero]
  exact mul_nonneg hε.le hr.le

end HalfSpaceBlowupModel

/-! ## Section 3: Non-Degeneracy Persistence Under Blow-Up Limits & Weiss Homogeneity-2 -/

section NondegeneracyAndWeissHomogeneity

/--
**Persistence of G7.2 Non-Degeneracy Under Uniform Blow-Up Limits (`nondegeneracy_of_uniform_limit`)**:
If `v_k → v₀` uniformly on `Metric.sphere (0 : Euc d) ρ`, `v₀` is continuous on that sphere, and
each `v_k` achieves `c ≤ |v_k z_k|` at some `z_k ∈ Metric.sphere 0 ρ`, then by compactness of
Euclidean spheres there exists `z₀ ∈ Metric.sphere 0 ρ` with `c ≤ |v₀ z₀|`.
In particular, whenever `c > 0`, the blow-up limit `v₀` is strictly non-trivial (`v₀ z₀ ≠ 0`).
-/
theorem nondegeneracy_of_uniform_limit {d : ℕ} {ρ c : ℝ}
    {v : ℕ → Euc d → ℝ} {v₀ : Euc d → ℝ}
    (hunif : TendstoUniformlyOn v v₀ atTop (Metric.sphere (0 : Euc d) ρ))
    (hv₀_cont : ContinuousOn v₀ (Metric.sphere (0 : Euc d) ρ))
    (hnd : ∀ k : ℕ, ∃ z ∈ Metric.sphere (0 : Euc d) ρ, c ≤ |v k z|) :
    ∃ z₀ ∈ Metric.sphere (0 : Euc d) ρ, c ≤ |v₀ z₀| := by
  choose z hz_mem hz_ge using hnd
  have hcomp : IsCompact (Metric.sphere (0 : Euc d) ρ) := isCompact_sphere 0 ρ
  rcases hcomp.tendsto_subseq hz_mem with ⟨z₀, hz₀_mem, φ, hφ_mono, hφ_tend⟩
  refine ⟨z₀, hz₀_mem, ?_⟩
  have hv₀_tend : Tendsto (fun n : ℕ => |v₀ (z (φ n))|) atTop (𝓝 |v₀ z₀|) := by
    have hwithin : Tendsto (fun n : ℕ => z (φ n)) atTop (𝓝[Metric.sphere (0 : Euc d) ρ] z₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Eventually.of_forall fun n => hz_mem (φ n))
    have hcomp_v₀ : Tendsto (fun n : ℕ => v₀ (z (φ n))) atTop (𝓝 (v₀ z₀)) :=
      (hv₀_cont z₀ hz₀_mem).tendsto.comp hwithin
    exact continuous_abs.continuousAt.tendsto.comp hcomp_v₀
  have hdiff_tend : Tendsto (fun n : ℕ => |v (φ n) (z (φ n)) - v₀ (z (φ n))|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hunif_ε := (Metric.tendstoUniformlyOn_iff.mp hunif) ε hε
    have hpull := hφ_mono.tendsto_atTop.eventually hunif_ε
    filter_upwards [hpull] with n hn
    have hdist := hn (z (φ n)) (hz_mem (φ n))
    rw [Real.dist_eq, abs_sub_comm] at hdist
    rw [Real.dist_eq, sub_zero, abs_abs]
    exact hdist
  have hsum_tend :
      Tendsto (fun n : ℕ => |v₀ (z (φ n))| + |v (φ n) (z (φ n)) - v₀ (z (φ n))|)
        atTop (𝓝 (|v₀ z₀| + 0)) :=
    hv₀_tend.add hdiff_tend
  rw [add_zero] at hsum_tend
  refine ge_of_tendsto hsum_tend (Eventually.of_forall fun n => ?_)
  have htri : |v (φ n) (z (φ n))| ≤ |v₀ (z (φ n))| + |v (φ n) (z (φ n)) - v₀ (z (φ n))| := by
    simpa [add_sub_cancel] using abs_add_le (v₀ (z (φ n))) (v (φ n) (z (φ n)) - v₀ (z (φ n)))
  exact (hz_ge (φ n)).trans htri

/--
Variant of `nondegeneracy_of_uniform_limit` deducing continuity of the limit `v₀` automatically
from continuity of the approximants `v_k` on `Metric.sphere (0 : Euc d) ρ`.
-/
theorem nondegeneracy_of_uniform_limit_of_continuousOn {d : ℕ} {ρ c : ℝ}
    {v : ℕ → Euc d → ℝ} {v₀ : Euc d → ℝ}
    (hunif : TendstoUniformlyOn v v₀ atTop (Metric.sphere (0 : Euc d) ρ))
    (hv_cont : ∀ k : ℕ, ContinuousOn (v k) (Metric.sphere (0 : Euc d) ρ))
    (hnd : ∀ k : ℕ, ∃ z ∈ Metric.sphere (0 : Euc d) ρ, c ≤ |v k z|) :
    ∃ z₀ ∈ Metric.sphere (0 : Euc d) ρ, c ≤ |v₀ z₀| :=
  nondegeneracy_of_uniform_limit hunif
    (hunif.continuousOn (Eventually.of_forall hv_cont)) hnd

/--
Closed-ball variant of `nondegeneracy_of_uniform_limit`: uniform convergence on
`Metric.closedBall (0 : Euc d) ρ` with continuous approximants preserves sphere non-degeneracy
and yields strict non-triviality `v₀ z₀ ≠ 0` whenever `c > 0`.
-/
theorem nondegeneracy_of_uniform_limit_closedBall {d : ℕ} {ρ c : ℝ}
    {v : ℕ → Euc d → ℝ} {v₀ : Euc d → ℝ}
    (hunif : TendstoUniformlyOn v v₀ atTop (Metric.closedBall (0 : Euc d) ρ))
    (hv_cont : ∀ k : ℕ, ContinuousOn (v k) (Metric.closedBall (0 : Euc d) ρ))
    (hnd : ∀ k : ℕ, ∃ z ∈ Metric.sphere (0 : Euc d) ρ, c ≤ |v k z|) :
    ∃ z₀ ∈ Metric.sphere (0 : Euc d) ρ, c ≤ |v₀ z₀| :=
  nondegeneracy_of_uniform_limit_of_continuousOn
    (hunif.mono Metric.sphere_subset_closedBall)
    (fun k => (hv_cont k).mono Metric.sphere_subset_closedBall)
    hnd

/--
**Scale-Invariant Blow-Up Non-Degeneracy Persistence (`blowup_nondegeneracy_persistence`)**:
Combines `fbRescale` with `nondegeneracy_of_uniform_limit`: if a potential `v` satisfies the
quadratic G7.2 lower bound `∃ y_k ∈ sphere p₀ (ρ * r_k), c * (ρ * r_k)² ≤ |v y_k|` along positive
scales `r_k > 0`, and the rescalings `fbRescale v p₀ (r k)` converge uniformly on `sphere 0 ρ` to
a continuous blow-up `w₀`, then `∃ z₀ ∈ sphere 0 ρ, c * ρ² ≤ |w₀ z₀|` (so `w₀` is non-zero
whenever `c > 0` and `ρ > 0`).
-/
theorem blowup_nondegeneracy_persistence {d : ℕ} {v w₀ : Euc d → ℝ} {p₀ : Euc d}
    {r : ℕ → ℝ} {ρ c : ℝ}
    (hr : ∀ k : ℕ, 0 < r k)
    (hunif : TendstoUniformlyOn (fun k => fbRescale v p₀ (r k)) w₀ atTop
      (Metric.sphere (0 : Euc d) ρ))
    (hw₀_cont : ContinuousOn w₀ (Metric.sphere (0 : Euc d) ρ))
    (hnd : ∀ k : ℕ, ∃ y ∈ Metric.sphere p₀ (ρ * r k), c * (ρ * r k) ^ 2 ≤ |v y|) :
    ∃ z₀ ∈ Metric.sphere (0 : Euc d) ρ, c * ρ ^ 2 ≤ |w₀ z₀| := by
  refine nondegeneracy_of_uniform_limit hunif hw₀_cont fun k => ?_
  rcases hnd k with ⟨y, hy_sph, hy_ge⟩
  have hrk : 0 < r k := hr k
  have hrk2 : 0 < (r k) ^ 2 := pow_pos hrk 2
  set z : Euc d := (r k)⁻¹ • (y - p₀)
  have hy_eq : p₀ + r k • z = y := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ hrk.ne', one_smul, add_sub_cancel]
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrk)]
    rw [Metric.mem_sphere, dist_eq_norm] at hy_sph
    rw [hy_sph]
    field_simp [hrk.ne']
  · unfold fbRescale
    rw [hy_eq, abs_div, abs_of_pos hrk2, le_div_iff₀ hrk2]
    have hcalc : c * ρ ^ 2 * (r k) ^ 2 = c * (ρ * r k) ^ 2 := by ring
    linarith

/--
**Radial Euler Identity for Positively Homogeneous Degree-2 Blow-Ups
(`radial_euler_identity_homog2`)**:
If `w : Euc d → ℝ` is positively homogeneous of degree 2 along the ray through `x`
(`∀ t > 0, w (t • x) = t² * w x`) and differentiable at `x`, then
`fderiv ℝ w x x = 2 * w x`.
(Crucially, this requires only positive homogeneity `t > 0`, so it applies to one-sided
half-space blow-ups such as `halfSpaceModel n`.)
-/
theorem radial_euler_identity_homog2 {d : ℕ} {w : Euc d → ℝ} {x : Euc d}
    (hhom : ∀ t : ℝ, 0 < t → w (t • x) = t ^ 2 * w x)
    (hw : DifferentiableAt ℝ w x) :
    fderiv ℝ w x x = 2 * w x := by
  have hray : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => w (t • x)) (fderiv ℝ w x x) 1 := by
    have hfx : HasFDerivAt w (fderiv ℝ w x) ((1 : ℝ) • x) := by
      simpa [one_smul] using hw.hasFDerivAt
    exact hfx.comp_hasDerivAt 1 hray
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * w x) (2 * w x) 1 := by
    have hp := (hasDerivAt_pow 2 (1 : ℝ)).mul_const (w x)
    simpa using hp
  have hev : (fun t : ℝ => w (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ => t ^ 2 * w x := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact hhom t ht
  exact h1.unique (h2.congr_of_eventuallyEq hev)

/--
**Vanishing of the Weiss Boundary Monotonicity Integrand (`weiss_boundary_integrand_eq_zero_of_homog2`)**:
On any positively homogeneous degree-2 blow-up `w` differentiable at `x`, the Weiss (1999)
boundary monotonicity integrand `(x · ∇w(x) - 2 w(x))²` vanishes identically.
-/
theorem weiss_boundary_integrand_eq_zero_of_homog2 {d : ℕ} {w : Euc d → ℝ} {x : Euc d}
    (hhom : ∀ t : ℝ, 0 < t → w (t • x) = t ^ 2 * w x)
    (hw : DifferentiableAt ℝ w x) :
    (fderiv ℝ w x x - 2 * w x) ^ 2 = 0 := by
  rw [radial_euler_identity_homog2 hhom hw, sub_self, sq, mul_zero]

/--
**Fixed-Point Characterization of Degree-2 Homogeneous Blow-Ups (`fbRescale_fixed_iff_homog2`)**:
A function `w : Euc d → ℝ` is invariant under the quadratic free-boundary rescaling at the origin
(`∀ r > 0, fbRescale w 0 r = w`) if and only if `w` is positively homogeneous of degree 2
(`∀ t > 0, ∀ x, w (t • x) = t² * w x`).
-/
theorem fbRescale_fixed_iff_homog2 {d : ℕ} (w : Euc d → ℝ) :
    (∀ r : ℝ, 0 < r → fbRescale w 0 r = w) ↔
    (∀ t : ℝ, 0 < t → ∀ x : Euc d, w (t • x) = t ^ 2 * w x) := by
  constructor
  · intro h t ht x
    have hx := congrFun (h t ht) x
    unfold fbRescale at hx
    rw [zero_add] at hx
    have ht2 : t ^ 2 ≠ 0 := (pow_pos ht 2).ne'
    have hmul := (div_eq_iff ht2).mp hx
    linarith
  · intro h r hr
    ext x
    unfold fbRescale
    rw [zero_add, h r hr x]
    have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
    field_simp [hr2]

end NondegeneracyAndWeissHomogeneity

/-! ## Section 4: Sharp 1-Hypothesis Conditional Closure of Part I Target 7 -/

section ConditionalTarget7Closure

/--
**Sharp 1-Hypothesis Conditional Closure of Part I Target 7
(`target7_of_cks_everywhere_asymptotic_flatness`)**:
Combining `hasFractalBoundary_implies_exists_nonflat_point` (Theorem G7.3a in
`S4Target7FractalAndFatBoundary.lean`) with the single Caffarelli–Karp–Shahgholian (2000)
everywhere-asymptotic-flatness theorem `hCKS` for bounded non-Pompeiu domains immediately yields
the full, unweakened Part I **Target 7** (`ChallengeSpecs.Target_FractalBoundaryExclusion d hd`)
for every dimension `d ≥ 2`.
-/
theorem target7_of_cks_everywhere_asymptotic_flatness {d : ℕ} (hd : 2 ≤ d)
    (hCKS : ∀ Ω : Set (Euc d), IsBoundedDomain Ω → ¬ HasPompeiuProperty Ω →
      ∀ p ∈ frontier Ω, ∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        IsFlatAt (frontier Ω) p r ε) :
    ChallengeSpecs.Target_FractalBoundaryExclusion d hd := by
  intro Ω hdom hfrac
  by_contra hnotP
  have hflat := hCKS Ω hdom hnotP
  rcases hasFractalBoundary_implies_exists_nonflat_point hd hfrac with
    ⟨p₀, hp₀, ε₀, hε₀, hfail⟩
  rcases hflat p₀ hp₀ ε₀ hε₀ with ⟨r₀, hr₀, hr_flat⟩
  rcases hfail r₀ hr₀ with ⟨r, hr, hnot_flat⟩
  exact hnot_flat (hr_flat r hr)

/--
**Scale-Invariant Blow-Up Conditional Closure of Part I Target 7 (`target7_of_blowup_flatness`)**:
Equivalent unit-scale blow-up form of `target7_of_cks_everywhere_asymptotic_flatness`: if every
bounded non-Pompeiu domain `Ω ⊂ ℝ^d` (`d ≥ 2`) satisfies at every boundary point `p ∈ frontier Ω`
that the rescaled free boundary `rescaleSet (frontier Ω) p r` becomes `ε`-flat at `(0, 1)` for all
sufficiently small `r > 0`, then `ChallengeSpecs.Target_FractalBoundaryExclusion d hd` holds.
-/
theorem target7_of_blowup_flatness {d : ℕ} (hd : 2 ≤ d)
    (hBlowup : ∀ Ω : Set (Euc d), IsBoundedDomain Ω → ¬ HasPompeiuProperty Ω →
      ∀ p ∈ frontier Ω, ∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        IsFlatAt (rescaleSet (frontier Ω) p r) 0 1 ε) :
    ChallengeSpecs.Target_FractalBoundaryExclusion d hd := by
  refine target7_of_cks_everywhere_asymptotic_flatness hd ?_
  intro Ω hdom hnotP p hp ε hε
  rcases hBlowup Ω hdom hnotP p hp ε hε with ⟨r₀, hr₀, hr_bu⟩
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  exact (isFlatAt_rescaleSet_iff hr.1).mpr (hr_bu r hr)

end ConditionalTarget7Closure

end PompeiuMathlib
