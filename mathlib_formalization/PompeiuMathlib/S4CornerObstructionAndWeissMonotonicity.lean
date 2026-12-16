import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S4Target7FreeBoundaryAndBlowup
import PompeiuMathlib.S4Target7C2FlatnessAndLiouville
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# S4 Module: All-Dimensional Williams–Sakai Corner & Polytope Obstruction and
# Weiss Free-Boundary Monotonicity & 2-Homogeneous Classification

This module establishes two unconditional Mathlib 4 pillars directly over
`Euc d = EuclideanSpace ℝ (Fin d)`, `IsSchifferOverdetermined`, `fderiv`, `laplacian`,
`fbRescale`, `halfSpaceModel`, `MeasureTheory.volume`, and Hausdorff surface measure `μH`:

## Pillar 1 — All-Dimensional Williams–Sakai Corner & Polytope Non-Existence
- `fderiv_eq_zero_of_hasFDerivWithinAt_zero`: intrinsic derivation of `fderiv ℝ u x = 0` from
  `HasFDerivWithinAt u 0 S x` and `UniqueDiffWithinAt ℝ S x`.
- `second_fderiv_vanishes_along_frontier_curve`, `second_fderiv_vanishes_along_frontier_ray`,
  `second_fderiv_vanishes_along_frontier_curve_of_uniqueDiff`,
  `second_fderiv_vanishes_along_frontier_ray_of_uniqueDiff`: differentiating the vanishing
  boundary gradient along any `C¹` curve or ray in `frontier Ω` starting at `p` forces
  `fderiv ℝ (fderiv ℝ u) p v = 0`.
- `laplacian_eq_sum_second_fderiv`, `continuousAt_laplacian_of_contDiffAt`,
  `schiffer_laplacian_frontier_eq_neg_mu`, `no_schiffer_at_full_rank_corner_of_fderiv_zero`,
  `no_schiffer_at_full_rank_corner`, `no_schiffer_at_full_rank_ray_corner`:
  in every dimension `d`, `d` linearly independent boundary curves/rays at a `C²` boundary point
  `p` force `fderiv ℝ (fderiv ℝ u) p = 0`, hence `laplacian u p = 0`, contradicting
  `laplacian u p = -μ < 0`.
- Unconditional geometric corollaries (`convex_uniqueDiffWithinAt_closure`,
  `schiffer_fderiv_eq_zero_on_frontier_of_convex`, `no_schiffer_convex_with_corner`,
  `no_schiffer_2d_convex_corner`, `openSimplex`, `simplex_no_schiffer_smooth_at_vertex`,
  `openPolytope`, `halfSpace_corner_no_schiffer_polytope_cap`, `simple_polytope_vertex_no_schiffer`).

## Pillar 2 — Weiss Boundary-Adjusted Energy, Radial Derivative Identity & CKS Rigidity
- `eucGrad`, `eucDiv`, `weissBulkEnergy`, `weissBoundaryEnergy`, `weissEnergy`:
  all-dimensional Weiss functional `W(v, p₀, r)` via quadratic blow-up rescaling `fbRescale`.
- `weissBulkEnergy_eq_scaled_ball`, `weissBulkEnergy_scale_invariance_homog2`,
  `weissBulkEnergy_halfSpaceModel_exact`: exact scaling equivalence, constantness for all
  positively 2-homogeneous functions, and exact positive value on `halfSpaceModel n`.
- `hasDerivAt_fbRescale_radius`, `weiss_radial_derivative_identity`,
  `weiss_radial_deriv_zero_iff_homog2`, `deriv_fderiv_fbRescale_eq_fderiv_radialDeriv`,
  `weiss_bulk_deriv_eq_divergence_sub_pde`, `weiss_pointwise_monotonicity_integrand`:
  exact radial derivative formula, Euler-defect characterization of 2-homogeneity, Schwarz
  commutation `∂_r ∇ = ∇ ∂_r` under `ContDiffAt ℝ 2`, and exact nonnegative pointwise Weiss
  monotonicity integrand `2 r (∂_r v_r)² = (2 / r) (y · ∇v_r - 2 v_r)² ≥ 0` for `Δv = -1`.
- `cks_2homog_halfSpace_classification` (all dimensions `d`) and
  `cks_2homog_halfSpace_classification_2d` (unconditional 2D polar-ODE classification without
  assuming tangential translation invariance).

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom `axiom`s, and ZERO `structure` definitions.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Pillar 1: All-Dimensional Williams–Sakai Corner & Polytope Non-Existence -/

section CornerObstruction

/--
**Intrinsic Boundary-Gradient Vanishing (`fderiv_eq_zero_of_hasFDerivWithinAt_zero`)**:
At any point `x` where `u` is differentiable, `HasFDerivWithinAt u 0 S x`, and
`UniqueDiffWithinAt ℝ S x`, the full unconstrained Fréchet derivative vanishes: `fderiv ℝ u x = 0`.
-/
theorem fderiv_eq_zero_of_hasFDerivWithinAt_zero {d : ℕ} {S : Set (Euc d)}
    {u : Euc d → ℝ} {x : Euc d}
    (hu : DifferentiableAt ℝ u x)
    (hwithin : HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) S x)
    (huniq : UniqueDiffWithinAt ℝ S x) :
    fderiv ℝ u x = 0 :=
  huniq.eq hu.hasFDerivAt.hasFDerivWithinAt hwithin

/--
**Second-Derivative Vanishing Along a Frontier Curve (`second_fderiv_vanishes_along_frontier_curve`)**:
If `p ∈ frontier Ω`, `ContDiffAt ℝ 2 u p`, `fderiv ℝ u` vanishes on `frontier Ω`, and `γ : ℝ → Euc d`
is a curve starting at `γ 0 = p` with velocity `HasDerivAt γ v 0` that stays in `frontier Ω` for
small positive times `t ∈ 𝓝[>] 0`, then `fderiv ℝ (fderiv ℝ u) p v = 0`.
-/
theorem second_fderiv_vanishes_along_frontier_curve {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {p v : Euc d} {γ : ℝ → Euc d}
    (hp : p ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u p)
    (hgrad : ∀ x ∈ frontier Ω, fderiv ℝ u x = 0)
    (hγ0 : γ 0 = p)
    (hγd : HasDerivAt γ v 0)
    (hγ_fr : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ frontier Ω) :
    fderiv ℝ (fderiv ℝ u) p v = 0 := by
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) p := hu1.differentiableAt (by norm_num)
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ u (γ t)) (fderiv ℝ (fderiv ℝ u) p v) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) (γ 0) := by
      rw [hγ0]
      exact hfd_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγd
  have h1_within : HasDerivWithinAt (fun t : ℝ => fderiv ℝ u (γ t))
      (fderiv ℝ (fderiv ℝ u) p v) (Set.Ioi (0 : ℝ)) 0 :=
    hcomp.hasDerivWithinAt
  have hev : (fun t : ℝ => fderiv ℝ u (γ t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ : ℝ => (0 : Euc d →L[ℝ] ℝ) :=
    hγ_fr.mono fun t ht => hgrad (γ t) ht
  have h0_eq : fderiv ℝ u (γ 0) = 0 := by
    rw [hγ0]
    exact hgrad p hp
  have h2_within : HasDerivWithinAt (fun t : ℝ => fderiv ℝ u (γ t))
      (0 : Euc d →L[ℝ] ℝ) (Set.Ioi (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (0 : Euc d →L[ℝ] ℝ)).congr_of_eventuallyEq
      hev h0_eq
  exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h1_within h2_within

/--
**Second-Derivative Vanishing Along a Frontier Ray (`second_fderiv_vanishes_along_frontier_ray`)**:
Specialization of `second_fderiv_vanishes_along_frontier_curve` to a straight boundary ray
`t ↦ p + t • v` (`t ∈ 𝓝[>] 0`).
-/
theorem second_fderiv_vanishes_along_frontier_ray {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {p v : Euc d}
    (hp : p ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u p)
    (hgrad : ∀ x ∈ frontier Ω, fderiv ℝ u x = 0)
    (hray : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ frontier Ω) :
    fderiv ℝ (fderiv ℝ u) p v = 0 := by
  have hγd : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact second_fderiv_vanishes_along_frontier_curve hp hu hgrad (by simp) hγd hray

/--
**Intrinsic `UniqueDiffWithinAt` Second-Derivative Vanishing Along a Frontier Curve
(`second_fderiv_vanishes_along_frontier_curve_of_uniqueDiff`)**:
Derives `fderiv ℝ (fderiv ℝ u) p v = 0` directly from the intrinsic closure derivative condition
`∀ x ∈ frontier Ω, HasFDerivWithinAt u 0 (closure Ω) x` and local `UniqueDiffWithinAt` of
`closure Ω` along `frontier Ω` near `p`.
-/
theorem second_fderiv_vanishes_along_frontier_curve_of_uniqueDiff {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {p v : Euc d} {γ : ℝ → Euc d}
    (hp : p ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u p)
    (hwithin : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (huniq : ∀ᶠ x in 𝓝 p, x ∈ frontier Ω → UniqueDiffWithinAt ℝ (closure Ω) x)
    (hγ0 : γ 0 = p)
    (hγd : HasDerivAt γ v 0)
    (hγ_fr : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ frontier Ω) :
    fderiv ℝ (fderiv ℝ u) p v = 0 := by
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) p := hu1.differentiableAt (by norm_num)
  have hdiff_ev : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ u x :=
    (hu.eventually (by norm_num)).mono fun _ hx => hx.differentiableAt (by norm_num)
  have hgrad_ev : ∀ᶠ x in 𝓝 p, x ∈ frontier Ω → fderiv ℝ u x = 0 := by
    filter_upwards [hdiff_ev, huniq] with x hx_diff hx_uniq hx_fr
    exact fderiv_eq_zero_of_hasFDerivWithinAt_zero hx_diff (hwithin x hx_fr) (hx_uniq hx_fr)
  have hγ_tendsto : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    have hcont : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 p) := by
      rw [← hγ0]
      exact hγd.continuousAt.tendsto
    exact hcont.mono_left nhdsWithin_le_nhds
  have hpull : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ frontier Ω → fderiv ℝ u (γ t) = 0 :=
    hγ_tendsto.eventually hgrad_ev
  have hev : (fun t : ℝ => fderiv ℝ u (γ t)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ : ℝ => (0 : Euc d →L[ℝ] ℝ) := by
    filter_upwards [hγ_fr, hpull] with t ht_fr ht_imp
    exact ht_imp ht_fr
  have h0_eq : fderiv ℝ u (γ 0) = 0 := by
    rw [hγ0]
    exact hgrad_ev.self_of_nhds hp
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ u (γ t)) (fderiv ℝ (fderiv ℝ u) p v) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) (γ 0) := by
      rw [hγ0]
      exact hfd_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγd
  have h2_within : HasDerivWithinAt (fun t : ℝ => fderiv ℝ u (γ t))
      (0 : Euc d →L[ℝ] ℝ) (Set.Ioi (0 : ℝ)) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ioi (0 : ℝ)) (0 : Euc d →L[ℝ] ℝ)).congr_of_eventuallyEq
      hev h0_eq
  exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ hcomp.hasDerivWithinAt h2_within

/--
**Intrinsic `UniqueDiffWithinAt` Second-Derivative Vanishing Along a Frontier Ray
(`second_fderiv_vanishes_along_frontier_ray_of_uniqueDiff`)**:
Ray specialization of `second_fderiv_vanishes_along_frontier_curve_of_uniqueDiff`.
-/
theorem second_fderiv_vanishes_along_frontier_ray_of_uniqueDiff {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {p v : Euc d}
    (hp : p ∈ frontier Ω)
    (hu : ContDiffAt ℝ 2 u p)
    (hwithin : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (huniq : ∀ᶠ x in 𝓝 p, x ∈ frontier Ω → UniqueDiffWithinAt ℝ (closure Ω) x)
    (hray : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ frontier Ω) :
    fderiv ℝ (fderiv ℝ u) p v = 0 := by
  have hγd : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  exact second_fderiv_vanishes_along_frontier_curve_of_uniqueDiff hp hu hwithin huniq
    (by simp) hγd hray

/--
For any `u : Euc d → ℝ` with `ContDiffAt ℝ 2 u p`, the Fréchet Laplacian equals the coordinate
trace of the second Fréchet derivative `fderiv ℝ (fderiv ℝ u) p`.
-/
theorem laplacian_eq_sum_second_fderiv {d : ℕ} {u : Euc d → ℝ} {p : Euc d}
    (hu : ContDiffAt ℝ 2 u p) :
    laplacian u p =
      ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ u) p (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu.fderiv_right (m := 1) (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    (hu1.differentiableAt (by norm_num)).hasFDerivAt
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have hcomp : HasFDerivAt (fun y : Euc d => fderiv ℝ u y ei)
      ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ u) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp p hD2
  rw [hcomp.fderiv]
  rfl

/--
If `ContDiffAt ℝ 2 u p`, then `laplacian u` is continuous at `p`.
-/
theorem continuousAt_laplacian_of_contDiffAt {d : ℕ} {u : Euc d → ℝ} {p : Euc d}
    (hu : ContDiffAt ℝ 2 u p) :
    ContinuousAt (laplacian u) p := by
  have hev_c2 : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 u y := hu.eventually (by norm_num)
  have heq : laplacian u =ᶠ[𝓝 p]
      fun y : Euc d =>
        ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) :=
    hev_c2.mono fun _ hy => laplacian_eq_sum_second_fderiv hy
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) p := hu.fderiv_right (m := 1) (by norm_num)
  have hu2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) p :=
    (hu1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hsum_cont : ContinuousAt
      (fun y : Euc d =>
        ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ))) p := by
    have hterm : ∀ i : Fin d, ContinuousAt
        (fun y : Euc d =>
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ))) p := by
      intro i
      set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
      have h1 : ContinuousAt (fun y : Euc d => fderiv ℝ (fderiv ℝ u) y ei) p :=
        (ContinuousLinearMap.apply ℝ (Euc d →L[ℝ] ℝ) ei).continuous.continuousAt.comp hu2_cont
      exact (ContinuousLinearMap.apply ℝ ℝ ei).continuous.continuousAt.comp h1
    have hgen : ∀ s : Finset (Fin d), ContinuousAt
        (fun y : Euc d =>
          ∑ i ∈ s,
            fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ))) p := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (continuousAt_const (y := (0 : ℝ)) (x := p))
      | @insert a s ha ih =>
          have hfun :
              (fun y : Euc d =>
                ∑ i ∈ insert a s,
                  fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
                    (EuclideanSpace.single i (1 : ℝ))) =
              fun y : Euc d =>
                fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single a (1 : ℝ))
                  (EuclideanSpace.single a (1 : ℝ)) +
                ∑ i ∈ s,
                  fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
                    (EuclideanSpace.single i (1 : ℝ)) := by
            ext y
            exact Finset.sum_insert ha
          rw [hfun]
          exact (hterm a).add ih
    exact hgen Finset.univ
  exact hsum_cont.congr heq.symm

/--
**Boundary PDE Limit for Schiffer Solutions (`schiffer_laplacian_frontier_eq_neg_mu`)**:
At any boundary point `p ∈ frontier Ω` where a Schiffer solution `(Ω, u, μ)` satisfies
`ContDiffAt ℝ 2 u p`, continuity from `Ω` forces `laplacian u p = -μ`.
-/
theorem schiffer_laplacian_frontier_eq_neg_mu {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hsch : IsSchifferOverdetermined Ω u μ) {p : Euc d}
    (hp : p ∈ frontier Ω) (hu : ContDiffAt ℝ 2 u p) :
    laplacian u p = -μ := by
  have hcont : ContinuousAt (fun y : Euc d => laplacian u y + μ * u y) p :=
    (continuousAt_laplacian_of_contDiffAt hu).add
      (continuousAt_const.mul hu.continuousAt)
  have hpde_p : laplacian u p + μ * u p = 0 := by
    by_contra hne
    have hnhds : {y : Euc d | laplacian u y + μ * u y ≠ 0} ∈ 𝓝 p :=
      hcont.eventually_ne hne
    rcases mem_closure_iff_nhds.mp hp.1 _ hnhds with ⟨y, hy_ne, hyΩ⟩
    exact hy_ne (hsch.2.2.1 y hyΩ)
  rw [hsch.2.2.2.1 p hp, mul_one] at hpde_p
  linarith

/--
If a continuous linear map `L : Euc d →L[ℝ] F` vanishes on `d` linearly independent vectors
`v : Fin d → Euc d`, then `L = 0`.
-/
theorem clm_eq_zero_of_linearIndependent_vanish {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : Euc d →L[ℝ] F} {v : Fin d → Euc d}
    (hv : LinearIndependent ℝ v) (hzero : ∀ i : Fin d, L (v i) = 0) :
    L = 0 := by
  ext x
  rw [ContinuousLinearMap.zero_apply]
  by_cases hd : d = 0
  · subst hd
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, map_zero]
  · haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    have hcard : Fintype.card (Fin d) = Module.finrank ℝ (Euc d) := by
      simp [finrank_euclideanSpace_fin]
    have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
      hv.span_eq_top_of_card_eq_finrank hcard
    have hx_mem : x ∈ Submodule.span ℝ (Set.range v) := by
      rw [hspan]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx_mem
    · rintro _ ⟨i, rfl⟩
      exact hzero i
    · exact map_zero L
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro c a _ ha
      rw [_root_.map_smul, ha, smul_zero]

/--
**All-Dimensional Williams–Sakai Full-Rank Corner Obstruction (Global-Gradient Form)
(`no_schiffer_at_full_rank_corner_of_fderiv_zero`)**:
If `(Ω, u, μ)` solves `IsSchifferOverdetermined Ω u μ`, `p ∈ frontier Ω`, `ContDiffAt ℝ 2 u p`,
`∀ x ∈ frontier Ω, fderiv ℝ u x = 0`, and `d` boundary curves `γ_i` in `frontier Ω` issue from `p`
with linearly independent initial velocities `v_i`, then `False`.
-/
theorem no_schiffer_at_full_rank_corner_of_fderiv_zero {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {μ : ℝ}
    (hsch : IsSchifferOverdetermined Ω u μ) {p : Euc d}
    (hp : p ∈ frontier Ω) (hu : ContDiffAt ℝ 2 u p)
    (hgrad : ∀ x ∈ frontier Ω, fderiv ℝ u x = 0)
    {v : Fin d → Euc d} (hv : LinearIndependent ℝ v)
    (hcurves : ∀ i : Fin d, ∃ γ : ℝ → Euc d,
      γ 0 = p ∧ HasDerivAt γ (v i) 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ frontier Ω) :
    False := by
  have hD2_dir : ∀ i : Fin d, fderiv ℝ (fderiv ℝ u) p (v i) = 0 := by
    intro i
    rcases hcurves i with ⟨γ, hγ0, hγd, hγ_fr⟩
    exact second_fderiv_vanishes_along_frontier_curve hp hu hgrad hγ0 hγd hγ_fr
  have hD2_zero : fderiv ℝ (fderiv ℝ u) p = 0 :=
    clm_eq_zero_of_linearIndependent_vanish hv hD2_dir
  have hlap_zero : laplacian u p = 0 := by
    rw [laplacian_eq_sum_second_fderiv hu, hD2_zero]
    simp
  have hlap_neg : laplacian u p = -μ := schiffer_laplacian_frontier_eq_neg_mu hsch hp hu
  linarith [hsch.1]

/--
**All-Dimensional Williams–Sakai Full-Rank Corner Obstruction (Intrinsic `UniqueDiffWithinAt` Form)
(`no_schiffer_at_full_rank_corner`)**:
If `(Ω, u, μ)` solves `IsSchifferOverdetermined Ω u μ`, `p ∈ frontier Ω`, `ContDiffAt ℝ 2 u p`,
`closure Ω` has `UniqueDiffWithinAt` on `frontier Ω` near `p`, and `d` boundary curves `γ_i` in
`frontier Ω` issue from `p` with linearly independent initial velocities `v_i`, then:
`fderiv ℝ (fderiv ℝ u) p = 0`, `laplacian u p = 0`, contradicting `laplacian u p = -μ < 0`!
-/
theorem no_schiffer_at_full_rank_corner {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {μ : ℝ}
    (hsch : IsSchifferOverdetermined Ω u μ) {p : Euc d}
    (hp : p ∈ frontier Ω) (hu : ContDiffAt ℝ 2 u p)
    (huniq : ∀ᶠ x in 𝓝 p, x ∈ frontier Ω → UniqueDiffWithinAt ℝ (closure Ω) x)
    {v : Fin d → Euc d} (hv : LinearIndependent ℝ v)
    (hcurves : ∀ i : Fin d, ∃ γ : ℝ → Euc d,
      γ 0 = p ∧ HasDerivAt γ (v i) 0 ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ frontier Ω) :
    False := by
  have hD2_dir : ∀ i : Fin d, fderiv ℝ (fderiv ℝ u) p (v i) = 0 := by
    intro i
    rcases hcurves i with ⟨γ, hγ0, hγd, hγ_fr⟩
    exact second_fderiv_vanishes_along_frontier_curve_of_uniqueDiff hp hu hsch.2.2.2.2 huniq
      hγ0 hγd hγ_fr
  have hD2_zero : fderiv ℝ (fderiv ℝ u) p = 0 :=
    clm_eq_zero_of_linearIndependent_vanish hv hD2_dir
  have hlap_zero : laplacian u p = 0 := by
    rw [laplacian_eq_sum_second_fderiv hu, hD2_zero]
    simp
  have hlap_neg : laplacian u p = -μ := schiffer_laplacian_frontier_eq_neg_mu hsch hp hu
  linarith [hsch.1]

/--
Ray specialization of `no_schiffer_at_full_rank_corner`: `d` linearly independent straight boundary
rays `t ↦ p + t • v_i` (`t ∈ 𝓝[>] 0`) inside `frontier Ω` rule out any `C²`-at-`p` Schiffer solution.
-/
theorem no_schiffer_at_full_rank_ray_corner {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {μ : ℝ}
    (hsch : IsSchifferOverdetermined Ω u μ) {p : Euc d}
    (hp : p ∈ frontier Ω) (hu : ContDiffAt ℝ 2 u p)
    (huniq : ∀ᶠ x in 𝓝 p, x ∈ frontier Ω → UniqueDiffWithinAt ℝ (closure Ω) x)
    {v : Fin d → Euc d} (hv : LinearIndependent ℝ v)
    (hrays : ∀ i : Fin d, ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v i ∈ frontier Ω) :
    False := by
  refine no_schiffer_at_full_rank_corner hsch hp hu huniq hv fun i => ?_
  refine ⟨fun t => p + t • v i, by simp, ?_, hrays i⟩
  simpa using (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const (v i))

/-! ### Unconditional Geometric Corollaries: Convex Domains, 2D Corners, Simplices & Polytopes -/

/--
**Every Open Nonempty Convex Domain Has `UniqueDiffWithinAt` on Its Closure
(`convex_uniqueDiffWithinAt_closure`)**:
For any open nonempty convex set `Ω ⊆ Euc d`, `UniqueDiffWithinAt ℝ (closure Ω) x` holds at EVERY
point `x ∈ closure Ω`.
-/
theorem convex_uniqueDiffWithinAt_closure {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω) :
    ∀ x ∈ closure Ω, UniqueDiffWithinAt ℝ (closure Ω) x := by
  have hint : (interior (closure Ω)).Nonempty :=
    hne.mono (interior_maximal subset_closure hopen)
  exact uniqueDiffOn_convex hconv.closure hint

/--
For any open nonempty convex domain `Ω ⊆ Euc d` and any `IsSchifferOverdetermined Ω u μ`, the full
unconstrained Fréchet derivative `fderiv ℝ u x` automatically vanishes at every boundary point
`x ∈ frontier Ω` where `u` is differentiable.
-/
theorem schiffer_fderiv_eq_zero_on_frontier_of_convex {d : ℕ} {Ω : Set (Euc d)}
    {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) {x : Euc d}
    (hx : x ∈ frontier Ω) (hdiff : DifferentiableAt ℝ u x) :
    fderiv ℝ u x = 0 :=
  fderiv_eq_zero_of_hasFDerivWithinAt_zero hdiff (hsch.2.2.2.2 x hx)
    (convex_uniqueDiffWithinAt_closure hopen hne hconv x (frontier_subset_closure hx))

/--
**Unconditional Convex Corner Non-Existence (`no_schiffer_convex_with_corner`)**:
NO open nonempty convex domain `Ω ⊆ Euc d` having a boundary point `p ∈ frontier Ω` from which
`d` linearly independent segments `p + t • v_i` (`t ∈ (0, δ)`) lie in `frontier Ω` can admit a
Schiffer overdetermined eigenfunction `u` satisfying `ContDiffAt ℝ 2 u p`.
-/
theorem no_schiffer_convex_with_corner {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    {p : Euc d} (hp : p ∈ frontier Ω)
    {δ : ℝ} (hδ : 0 < δ)
    {v : Fin d → Euc d} (hv : LinearIndependent ℝ v)
    (hrays : ∀ i : Fin d, ∀ t ∈ Set.Ioo (0 : ℝ) δ, p + t • v i ∈ frontier Ω) :
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ ∧ ContDiffAt ℝ 2 u p := by
  rintro ⟨u, μ, hsch, hu⟩
  have huniq : ∀ᶠ x in 𝓝 p, x ∈ frontier Ω → UniqueDiffWithinAt ℝ (closure Ω) x :=
    Eventually.of_forall fun x hx =>
      convex_uniqueDiffWithinAt_closure hopen hne hconv x (frontier_subset_closure hx)
  have hray_ev : ∀ i : Fin d, ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v i ∈ frontier Ω := fun i =>
    Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => hrays i t ht
  exact no_schiffer_at_full_rank_ray_corner hsch hp hu huniq hv hray_ev

/--
Two vectors `v₁ v₂ : Euc 2` satisfying strict Cauchy–Schwarz `|⟪v₁, v₂⟫| < ‖v₁‖ * ‖v₂‖`
(opening angle strictly in `(0, π)`) are linearly independent.
-/
theorem linearIndependent_pair_of_abs_inner_lt {v₁ v₂ : Euc 2}
    (hangle : |⟪v₁, v₂⟫| < ‖v₁‖ * ‖v₂‖) :
    LinearIndependent ℝ ![v₁, v₂] := by
  have hprod_pos : 0 < ‖v₁‖ * ‖v₂‖ := lt_of_le_of_lt (abs_nonneg _) hangle
  have h1_pos : 0 < ‖v₁‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖v₁‖ = 0 := le_antisymm h (norm_nonneg v₁)
    rw [h0, zero_mul] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  have h2_pos : 0 < ‖v₂‖ := by
    by_contra h
    push_neg at h
    have h0 : ‖v₂‖ = 0 := le_antisymm h (norm_nonneg v₂)
    rw [h0, mul_zero] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc
  have hdot1 : c 0 * ‖v₁‖ ^ 2 + c 1 * ⟪v₁, v₂⟫ = 0 := by
    have h0 := congrArg (fun w : Euc 2 => ⟪v₁, w⟫) hc
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at h0
    exact h0
  have hdot2 : c 0 * ⟪v₁, v₂⟫ + c 1 * ‖v₂‖ ^ 2 = 0 := by
    have h0 := congrArg (fun w : Euc 2 => ⟪v₂, w⟫) hc
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at h0
    rw [← real_inner_comm v₁ v₂]
    exact h0
  have hdet_pos : 0 < ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫ ^ 2 := by
    have hsq : ⟪v₁, v₂⟫ ^ 2 < (‖v₁‖ * ‖v₂‖) ^ 2 := by
      rw [← sq_abs ⟪v₁, v₂⟫]
      exact sq_lt_sq' (by linarith [abs_nonneg ⟪v₁, v₂⟫]) hangle
    nlinarith
  have hc0 : c 0 = 0 := by
    have helim : c 0 * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫ ^ 2) = 0 := by
      calc
        c 0 * (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁, v₂⟫ ^ 2)
            = (c 0 * ‖v₁‖ ^ 2 + c 1 * ⟪v₁, v₂⟫) * ‖v₂‖ ^ 2 -
              (c 0 * ⟪v₁, v₂⟫ + c 1 * ‖v₂‖ ^ 2) * ⟪v₁, v₂⟫ := by ring
        _ = 0 * ‖v₂‖ ^ 2 - 0 * ⟪v₁, v₂⟫ := by rw [hdot1, hdot2]
        _ = 0 := by ring
    exact (mul_eq_zero.mp helim).resolve_right hdet_pos.ne'
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_mul, zero_add] at hdot2
    exact (mul_eq_zero.mp hdot2).resolve_right (pow_pos h2_pos 2).ne'
  intro i
  fin_cases i
  · exact hc0
  · exact hc1

/--
**2D Convex Corner Non-Existence (`no_schiffer_2d_convex_corner`)**:
In `Euc 2`, NO open nonempty convex domain having a corner `p ∈ frontier Ω` with opening angle
strictly between `0` and `π` (`|⟪v₁, v₂⟫| < ‖v₁‖ * ‖v₂‖`, two non-collinear boundary rays from `p`)
admits a Schiffer eigenfunction `C²` at `p`.
-/
theorem no_schiffer_2d_convex_corner {Ω : Set (Euc 2)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hconv : Convex ℝ Ω)
    {p : Euc 2} (hp : p ∈ frontier Ω)
    {δ : ℝ} (hδ : 0 < δ)
    {v₁ v₂ : Euc 2} (hangle : |⟪v₁, v₂⟫| < ‖v₁‖ * ‖v₂‖)
    (hrays : ∀ t ∈ Set.Ioo (0 : ℝ) δ, p + t • v₁ ∈ frontier Ω ∧ p + t • v₂ ∈ frontier Ω) :
    ¬ ∃ (u : Euc 2 → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ ∧ ContDiffAt ℝ 2 u p := by
  refine no_schiffer_convex_with_corner hopen hne hconv hp hδ
    (linearIndependent_pair_of_abs_inner_lt hangle) fun i t ht => ?_
  fin_cases i
  · exact (hrays t ht).1
  · exact (hrays t ht).2

/-- Standard open `d`-simplex `{x : Euc d | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}`. -/
def openSimplex (d : ℕ) : Set (Euc d) :=
  {x : Euc d | (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1}

/-- The standard open `d`-simplex is open in `Euc d`. -/
theorem openSimplex_isOpen (d : ℕ) : IsOpen (openSimplex d) := by
  have heq : openSimplex d =
      (⋂ i : Fin d, (fun x : Euc d => x i) ⁻¹' Set.Ioi (0 : ℝ)) ∩
      (fun x : Euc d => ∑ i : Fin d, x i) ⁻¹' Set.Iio (1 : ℝ) := by
    ext x
    simp [openSimplex]
  rw [heq]
  refine (isOpen_iInter_of_finite fun i =>
    isOpen_Ioi.preimage (EuclideanSpace.proj i).continuous).inter ?_
  exact isOpen_Iio.preimage (continuous_finset_sum Finset.univ fun i _ =>
    (EuclideanSpace.proj i).continuous)

/-- The standard open `d`-simplex is bounded (contained in the unit ball `Metric.ball 0 1`). -/
theorem openSimplex_isBounded (d : ℕ) : Bornology.IsBounded (openSimplex d) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Euc d)]
  refine ⟨1, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hle : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ i : Fin d, x i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hpos : 0 < x i := hx.1 i
      have hlt1 : x i < 1 := lt_of_le_of_lt
        (Finset.single_le_sum (fun j _ => (hx.1 j).le) (Finset.mem_univ i)) hx.2
      rw [Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith
    linarith [hx.2]
  nlinarith [norm_nonneg x]

/-- The standard open `d`-simplex is convex. -/
theorem openSimplex_convex (d : ℕ) : Convex ℝ (openSimplex d) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · change 0 < a * x i + b * y i
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]
      exact hy.1 i
    · nlinarith [hx.1 i, hy.1 i]
  · have hsum : (∑ i : Fin d, (a • x + b • y) i) =
        a * (∑ i : Fin d, x i) + b * (∑ i : Fin d, y i) := by
      calc
        (∑ i : Fin d, (a • x + b • y) i)
            = ∑ i : Fin d, (a * x i + b * y i) := Finset.sum_congr rfl fun _ _ => rfl
        _ = (∑ i : Fin d, a * x i) + ∑ i : Fin d, b * y i := Finset.sum_add_distrib
        _ = a * (∑ i : Fin d, x i) + b * (∑ i : Fin d, y i) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, one_mul, zero_add]
      exact hy.2
    · nlinarith [hx.2, hy.2]

/-- The standard open `d`-simplex is nonempty for every `d : ℕ`. -/
theorem openSimplex_nonempty (d : ℕ) : (openSimplex d).Nonempty := by
  refine ⟨(WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => (1 : ℝ) / ((d : ℝ) + 1)), ?_, ?_⟩
  · intro i
    change 0 < (1 : ℝ) / ((d : ℝ) + 1)
    positivity
  · have hsum : (∑ _i : Fin d, (1 : ℝ) / ((d : ℝ) + 1)) = (d : ℝ) / ((d : ℝ) + 1) := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    change (∑ _i : Fin d, (1 : ℝ) / ((d : ℝ) + 1)) < 1
    rw [hsum, div_lt_one (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
    linarith

/-- The origin `0` belongs to `frontier (openSimplex d)` for every `d ≥ 1`. -/
theorem zero_mem_frontier_openSimplex {d : ℕ} (hd : 1 ≤ d) :
    (0 : Euc d) ∈ frontier (openSimplex d) := by
  rw [frontier, (openSimplex_isOpen d).interior_eq]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set c : ℝ := min (ε / (2 * ((d : ℝ) + 1))) (1 / ((d : ℝ) + 1))
    have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
    let y : Euc d := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun _ => c)
    refine ⟨y, ⟨fun _ => hc_pos, ?_⟩, ?_⟩
    · change (∑ _i : Fin d, c) < 1
      have hsum : (∑ _i : Fin d, c) = (d : ℝ) * c := by simp [Finset.sum_const]
      rw [hsum]
      have hc_le : c ≤ 1 / ((d : ℝ) + 1) := min_le_right _ _
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      calc
        (d : ℝ) * c ≤ (d : ℝ) * (1 / ((d : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hc_le (Nat.cast_nonneg d)
        _ = (d : ℝ) / ((d : ℝ) + 1) := by ring
        _ < 1 := (div_lt_one hd1_pos).mpr (by linarith)
    · rw [dist_eq_norm, zero_sub, norm_neg, EuclideanSpace.norm_eq]
      have hsum_sq : ∑ i : Fin d, ‖y i‖ ^ 2 = (d : ℝ) * c ^ 2 := by
        simp [y, Real.norm_eq_abs, sq_abs, Finset.sum_const]
      rw [hsum_sq]
      have hle_sq : (d : ℝ) * c ^ 2 ≤ ((d : ℝ) * c) ^ 2 := by
        have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith [sq_nonneg c]
      have hsqrt_le : Real.sqrt ((d : ℝ) * c ^ 2) ≤ (d : ℝ) * c := by
        calc
          Real.sqrt ((d : ℝ) * c ^ 2) ≤ Real.sqrt (((d : ℝ) * c) ^ 2) := Real.sqrt_le_sqrt hle_sq
          _ = (d : ℝ) * c := Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg d) hc_pos.le)
      have hc_le_eps : c ≤ ε / (2 * ((d : ℝ) + 1)) := min_le_left _ _
      have hd_lt : (d : ℝ) < (d : ℝ) + 1 := by linarith
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hbound : (d : ℝ) * c < ε := by
        calc
          (d : ℝ) * c ≤ (d : ℝ) * (ε / (2 * ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hc_le_eps (Nat.cast_nonneg d)
          _ ≤ ((d : ℝ) + 1) * (ε / (2 * ((d : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hd_lt.le (by positivity)
          _ = ε / 2 := by field_simp [hd1_pos.ne']; ring
          _ < ε := half_lt_self hε
      exact lt_of_le_of_lt hsqrt_le hbound
  · intro h0
    have hlt := h0.1 ⟨0, hd⟩
    simp at hlt

/--
Every coordinate edge ray `t • e_i` (`0 < t < 1`) belongs to `frontier (openSimplex d)` for `d ≥ 2`.
-/
theorem basisRay_mem_frontier_openSimplex {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t • EuclideanSpace.single i (1 : ℝ) ∈ frontier (openSimplex d) := by
  set p : Euc d := t • EuclideanSpace.single i (1 : ℝ)
  rw [frontier, (openSimplex_isOpen d).interior_eq]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hd)
    set δ : ℝ := min ((1 - t) / (2 * (d : ℝ))) (ε / (2 * (d : ℝ)))
    have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr ht.2) (by positivity))
      (div_pos hε (by positivity))
    let y : Euc d := (WithLp.equiv 2 (Fin d → ℝ)).symm (fun k => p k + δ)
    refine ⟨y, ⟨fun k => ?_, ?_⟩, ?_⟩
    · change 0 < p k + δ
      have hpk_nn : 0 ≤ p k := by
        change 0 ≤ t * (EuclideanSpace.single i (1 : ℝ)) k
        by_cases hki : k = i
        · subst hki; simp [EuclideanSpace.single_apply, ht.1.le]
        · simp [EuclideanSpace.single_apply, hki]
      linarith
    · change (∑ k : Fin d, (p k + δ)) < 1
      have hp_sum : (∑ k : Fin d, p k) = t := by
        rw [Finset.sum_eq_single i]
        · change t * (EuclideanSpace.single i (1 : ℝ)) i = t
          simp [EuclideanSpace.single_apply]
        · intro k _ hki
          change t * (EuclideanSpace.single i (1 : ℝ)) k = 0
          simp [EuclideanSpace.single_apply, hki]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [Finset.sum_add_distrib, hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hδ_le : δ ≤ (1 - t) / (2 * (d : ℝ)) := min_le_left _ _
      have hprod : (d : ℝ) * δ ≤ (1 - t) / 2 := by
        calc
          (d : ℝ) * δ ≤ (d : ℝ) * ((1 - t) / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_le hd_pos.le
          _ = (1 - t) / 2 := by field_simp [hd_pos.ne']; ring
      linarith [ht.2]
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hdiff_sq : ∑ k : Fin d, ‖(p - y) k‖ ^ 2 = (d : ℝ) * δ ^ 2 := by
        have hterm : ∀ k : Fin d, ‖(p - y) k‖ ^ 2 = δ ^ 2 := fun k => by
          have hk : (p - y) k = -δ := by
            change p k - (p k + δ) = -δ
            ring
          rw [hk, Real.norm_eq_abs, abs_neg, sq_abs]
        simp_rw [hterm]
        simp [Finset.sum_const]
      rw [hdiff_sq]
      have hle_sq : (d : ℝ) * δ ^ 2 ≤ ((d : ℝ) * δ) ^ 2 := by
        have hd_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_trans (by norm_num) hd)
        nlinarith [sq_nonneg δ]
      have hsqrt_le : Real.sqrt ((d : ℝ) * δ ^ 2) ≤ (d : ℝ) * δ := by
        calc
          Real.sqrt ((d : ℝ) * δ ^ 2) ≤ Real.sqrt (((d : ℝ) * δ) ^ 2) := Real.sqrt_le_sqrt hle_sq
          _ = (d : ℝ) * δ := Real.sqrt_sq (mul_nonneg hd_pos.le hδ_pos.le)
      have hδ_le_eps : δ ≤ ε / (2 * (d : ℝ)) := min_le_right _ _
      have hprod : (d : ℝ) * δ ≤ ε / 2 := by
        calc
          (d : ℝ) * δ ≤ (d : ℝ) * (ε / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hδ_le_eps hd_pos.le
          _ = ε / 2 := by field_simp [hd_pos.ne']; ring
      linarith
  · intro hp_in
    -- Pick a coordinate `j ≠ i` (possible since `d ≥ 2`); then `p j = 0`, contradicting `0 < p j`.
    have hex_j : ∃ j : Fin d, j ≠ i := by
      by_cases hi0 : i.val = 0
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have hv : (1 : ℕ) = i.val := congrArg Fin.val h
        omega
      · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
        have hv : (0 : ℕ) = i.val := congrArg Fin.val h
        omega
    rcases hex_j with ⟨j, hji⟩
    have hpos := hp_in.1 j
    change 0 < t * (EuclideanSpace.single i (1 : ℝ)) j at hpos
    simp [EuclideanSpace.single_apply, hji] at hpos

/--
**Standard `d`-Simplex Non-Existence at the Vertex (`simplex_no_schiffer_smooth_at_vertex`)**:
For EVERY dimension `d ≥ 2`, the standard open `d`-simplex `openSimplex d` admits NO
`IsSchifferOverdetermined` eigenfunction `u` with `ContDiffAt ℝ 2 u 0`.
-/
theorem simplex_no_schiffer_smooth_at_vertex {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ),
      IsSchifferOverdetermined (openSimplex d) u μ ∧ ContDiffAt ℝ 2 u 0 := by
  have hv : LinearIndependent ℝ (fun i : Fin d => EuclideanSpace.single i (1 : ℝ)) := by
    have h : LinearIndependent ℝ ⇑(EuclideanSpace.basisFun (Fin d) ℝ) := by
      simpa [OrthonormalBasis.coe_toBasis] using
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent
    have heq : ⇑(EuclideanSpace.basisFun (Fin d) ℝ) =
        fun i : Fin d => EuclideanSpace.single i (1 : ℝ) :=
      funext (EuclideanSpace.basisFun_apply (Fin d) ℝ)
    rwa [heq] at h
  refine no_schiffer_convex_with_corner (openSimplex_isOpen d) (openSimplex_nonempty d)
    (openSimplex_convex d) (zero_mem_frontier_openSimplex (by omega)) zero_lt_one hv
    fun i t ht => ?_
  simpa [zero_add] using basisRay_mem_frontier_openSimplex hd i ht

/-- General finite intersection of open half-spaces (`openPolytope a b`). -/
def openPolytope {d m : ℕ} (a : Fin m → Euc d) (b : Fin m → ℝ) : Set (Euc d) :=
  {x : Euc d | ∀ k : Fin m, ⟪a k, x⟫ < b k}

/-- Every `openPolytope a b` is open in `Euc d`. -/
theorem openPolytope_isOpen {d m : ℕ} (a : Fin m → Euc d) (b : Fin m → ℝ) :
    IsOpen (openPolytope a b) := by
  have heq : openPolytope a b =
      ⋂ k : Fin m, (fun x : Euc d => ⟪a k, x⟫) ⁻¹' Set.Iio (b k) := by
    ext x
    simp [openPolytope]
  rw [heq]
  exact isOpen_iInter_of_finite fun k => isOpen_Iio.preimage (innerSL ℝ (a k)).continuous

/-- Every `openPolytope a b` is convex in `Euc d`. -/
theorem openPolytope_convex {d m : ℕ} (a : Fin m → Euc d) (b : Fin m → ℝ) :
    Convex ℝ (openPolytope a b) := by
  intro x hx y hy s t hs ht hst k
  change ⟪a k, s • x + t • y⟫ < b k
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ht1 : t = 1 := by linarith
    rw [ht1, zero_mul, one_mul, zero_add]
    exact hy k
  · have h1 := mul_lt_mul_of_pos_left (hx k) hs_pos
    have h2 := mul_le_mul_of_nonneg_left (hy k).le ht
    have hsb : s * b k + t * b k = b k := by rw [← add_mul, hst, one_mul]
    linarith

/--
Any point `q` satisfying all closed half-space inequalities `∀ k, ⟪a k, q⟫ ≤ b k` with at least one
active facet `∃ k, ⟪a k, q⟫ = b k` lies on `frontier (openPolytope a b)` whenever
`(openPolytope a b).Nonempty`.
-/
theorem mem_frontier_openPolytope_of_active {d m : ℕ} {a : Fin m → Euc d} {b : Fin m → ℝ}
    (hne : (openPolytope a b).Nonempty) {q : Euc d}
    (hle : ∀ k : Fin m, ⟪a k, q⟫ ≤ b k) (hact : ∃ k : Fin m, ⟪a k, q⟫ = b k) :
    q ∈ frontier (openPolytope a b) := by
  rw [frontier, (openPolytope_isOpen a b).interior_eq]
  refine ⟨?_, ?_⟩
  · rcases hne with ⟨x₀, hx₀⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set s : ℝ := min (1 / 2) (ε / (2 * (‖x₀ - q‖ + 1)))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε (by positivity))
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let y : Euc d := (1 - s) • q + s • x₀
    refine ⟨y, fun k => ?_, ?_⟩
    · change ⟪a k, (1 - s) • q + s • x₀⟫ < b k
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1s : 0 < 1 - s := sub_pos.mpr hs_lt1
      have h1 : (1 - s) * ⟪a k, q⟫ ≤ (1 - s) * b k := mul_le_mul_of_nonneg_left (hle k) h1s.le
      have h2 : s * ⟪a k, x₀⟫ < s * b k := mul_lt_mul_of_pos_left (hx₀ k) hs_pos
      linarith
    · rw [dist_eq_norm]
      have hsub : q - y = -(s • (x₀ - q)) := by
        dsimp only [y]
        module
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      have hs_le : s ≤ ε / (2 * (‖x₀ - q‖ + 1)) := min_le_right _ _
      have hden_pos : 0 < ‖x₀ - q‖ + 1 := by positivity
      calc
        s * ‖x₀ - q‖ ≤ (ε / (2 * (‖x₀ - q‖ + 1))) * ‖x₀ - q‖ :=
          mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
        _ ≤ (ε / (2 * (‖x₀ - q‖ + 1))) * (‖x₀ - q‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hden_pos.ne']; ring
        _ < ε := half_lt_self hε
  · intro hq_in
    rcases hact with ⟨k, hk⟩
    linarith [hq_in k]

/--
**Polytope Vertex Corner Non-Existence (`halfSpace_corner_no_schiffer_polytope_cap`)**:
For any nonempty finite intersection of open half-spaces `openPolytope a b ⊆ Euc d` with a boundary
vertex `p` (`∀ k, ⟪a k, p⟫ ≤ b k`, `∃ k₀, ⟪a k₀, p⟫ = b k₀`) where `d` linearly independent edge
directions `v : Fin d → Euc d` each stay on an active facet (`∃ k_i, ⟪a k_i, p⟫ = b k_i ∧
⟪a k_i, v i⟫ = 0`) and point weakly inward on all active facets (`∀ k, ⟪a k, p⟫ = b k →
⟪a k, v i⟫ ≤ 0`), there exists NO `IsSchifferOverdetermined (openPolytope a b) u μ` with
`ContDiffAt ℝ 2 u p`.
-/
theorem halfSpace_corner_no_schiffer_polytope_cap {d m : ℕ}
    {a : Fin m → Euc d} {b : Fin m → ℝ}
    (hne : (openPolytope a b).Nonempty)
    {p : Euc d} (hp_le : ∀ k : Fin m, ⟪a k, p⟫ ≤ b k)
    (hp_act : ∃ k : Fin m, ⟪a k, p⟫ = b k)
    {v : Fin d → Euc d} (hv : LinearIndependent ℝ v)
    (hedge_act : ∀ i : Fin d, ∃ k : Fin m, ⟪a k, p⟫ = b k ∧ ⟪a k, v i⟫ = 0)
    (hedge_in : ∀ i : Fin d, ∀ k : Fin m, ⟪a k, p⟫ = b k → ⟪a k, v i⟫ ≤ 0) :
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ),
      IsSchifferOverdetermined (openPolytope a b) u μ ∧ ContDiffAt ℝ 2 u p := by
  have hp_fr : p ∈ frontier (openPolytope a b) :=
    mem_frontier_openPolytope_of_active hne hp_le hp_act
  -- Choose a uniform positive step `δ > 0` keeping every edge ray inside all inactive half-spaces.
  have hδ_each : ∀ i : Fin d, ∀ k : Fin m, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) δ, ⟪a k, p + t • v i⟫ ≤ b k := by
    intro i k
    rcases eq_or_lt_of_le (hp_le k) with heq | hlt
    · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
      rw [inner_add_right, inner_smul_right, heq]
      have := mul_nonpos_of_nonneg_of_nonpos ht.1.le (hedge_in i k heq)
      linarith
    · refine ⟨(b k - ⟪a k, p⟫) / (|⟪a k, v i⟫| + 1),
        div_pos (sub_pos.mpr hlt) (by positivity), fun t ht => ?_⟩
      rw [inner_add_right, inner_smul_right]
      have hden : 0 < |⟪a k, v i⟫| + 1 := by positivity
      have h1 : t * ⟪a k, v i⟫ ≤ t * (|⟪a k, v i⟫| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self ⟪a k, v i⟫]) ht.1.le
      have h2 : t * (|⟪a k, v i⟫| + 1) ≤ b k - ⟪a k, p⟫ := by
        have hm := mul_le_mul_of_nonneg_right ht.2.le hden.le
        rwa [div_mul_cancel₀ _ hden.ne'] at hm
      linarith
  have hray_ev : ∀ i : Fin d, ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v i ∈ frontier (openPolytope a b) := by
    intro i
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : Fin m, ⟪a k, p + t • v i⟫ ≤ b k := by
      rw [Filter.eventually_all]
      intro k
      rcases hδ_each i k with ⟨δ, hδ, hprop⟩
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => hprop t ht
    filter_upwards [hall] with t ht
    rcases hedge_act i with ⟨k_i, hk_eq, hk_zero⟩
    refine mem_frontier_openPolytope_of_active hne ht ⟨k_i, ?_⟩
    rw [inner_add_right, inner_smul_right, hk_eq, hk_zero, mul_zero, add_zero]
  rintro ⟨u, μ, hsch, hu⟩
  have huniq : ∀ᶠ x in 𝓝 p, x ∈ frontier (openPolytope a b) →
      UniqueDiffWithinAt ℝ (closure (openPolytope a b)) x :=
    Eventually.of_forall fun x hx =>
      convex_uniqueDiffWithinAt_closure (openPolytope_isOpen a b) hne (openPolytope_convex a b)
        x (frontier_subset_closure hx)
  exact no_schiffer_at_full_rank_ray_corner hsch hp_fr hu huniq hv hray_ev

/--
**Simple Polytope Vertex Non-Existence (`simple_polytope_vertex_no_schiffer`)**:
In EVERY dimension `d ≥ 2`, if `p` is a simple vertex of a half-space intersection
`openPolytope a b`—meaning `d` active facet normals `a (idx j)` (`j : Fin d`) are linearly
independent with `⟪a (idx j), p⟫ = b (idx j)` and every other constraint is strict at `p`—then
`openPolytope a b` is automatically nonempty and admits NO `IsSchifferOverdetermined` eigenfunction
with `ContDiffAt ℝ 2 u p`.
-/
theorem simple_polytope_vertex_no_schiffer {d m : ℕ} (hd : 2 ≤ d)
    {a : Fin m → Euc d} {b : Fin m → ℝ} {p : Euc d}
    {idx : Fin d → Fin m}
    (hli : LinearIndependent ℝ (fun j : Fin d => a (idx j)))
    (hact : ∀ j : Fin d, ⟪a (idx j), p⟫ = b (idx j))
    (hstrict : ∀ k : Fin m, (∀ j : Fin d, k ≠ idx j) → ⟪a k, p⟫ < b k) :
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ),
      IsSchifferOverdetermined (openPolytope a b) u μ ∧ ContDiffAt ℝ 2 u p := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hcard : Fintype.card (Fin d) = Module.finrank ℝ (Euc d) := by
    simp [finrank_euclideanSpace_fin]
  have hspan : Submodule.span ℝ (Set.range (fun j : Fin d => a (idx j))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  -- Construct the linear isomorphism `T : Euc d ≃ₗ[ℝ] (Fin d → ℝ)` given by `(T x) j = ⟪a (idx j), x⟫`.
  let Tlin : Euc d →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x j => ⟪a (idx j), x⟫
      map_add' := fun x y => by ext j; exact inner_add_right _ _ _
      map_smul' := fun c x => by ext j; exact inner_smul_right _ _ _ }
  have hT_inj : Function.Injective Tlin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have horth : ∀ y : Euc d, ⟪y, x⟫ = 0 := by
      intro y
      have hy : y ∈ Submodule.span ℝ (Set.range (fun j : Fin d => a (idx j))) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        exact congrFun hx j
      · exact inner_zero_left x
      · intro u w _ _ hu hw
        rw [inner_add_left, hu, hw, add_zero]
      · intro c u _ hu
        rw [real_inner_smul_left, hu, mul_zero]
    exact inner_self_eq_zero.mp (horth x)
  have hfin_eq : Module.finrank ℝ (Euc d) = Module.finrank ℝ (Fin d → ℝ) := by
    simp [finrank_euclideanSpace_fin]
  have hT_bij : Function.Bijective Tlin :=
    ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hT_inj⟩
  let T : Euc d ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofBijective Tlin hT_bij
  -- Dual inward edge rays: `⟪a (idx j), v i⟫ = if j = i then -1 else 0`.
  let e_neg : Fin d → (Fin d → ℝ) := fun i j => if j = i then (-1 : ℝ) else 0
  let v : Fin d → Euc d := fun i => T.symm (e_neg i)
  have hv_inner : ∀ i j : Fin d, ⟪a (idx j), v i⟫ = if j = i then (-1 : ℝ) else 0 := by
    intro i j
    have h := congrFun (T.apply_symm_apply (e_neg i)) j
    exact h
  have hv_li : LinearIndependent ℝ v := by
    have he_li : LinearIndependent ℝ e_neg := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e_neg] at hi
      rw [Finset.sum_eq_single i] at hi
      · simp at hi; exact hi
      · intro k _ hki
        simp [hki.symm]
      · intro hi_mem
        exact absurd (Finset.mem_univ i) hi_mem
    exact (he_li.map' T.symm.toLinearMap T.symm.ker)
  have hp_le : ∀ k : Fin m, ⟪a k, p⟫ ≤ b k := by
    intro k
    by_cases hex : ∃ j : Fin d, k = idx j
    · rcases hex with ⟨j, rfl⟩
      exact (hact j).le
    · push_neg at hex
      exact (hstrict k hex).le
  -- Prove nonemptiness of `openPolytope a b` by stepping along `w := ∑ i, v i`.
  have hne : (openPolytope a b).Nonempty := by
    let w : Euc d := ∑ i : Fin d, v i
    have hw_act : ∀ j : Fin d, ⟪a (idx j), w⟫ = -1 := by
      intro j
      dsimp only [w]
      rw [inner_sum]
      rw [Finset.sum_eq_single j]
      · simp [hv_inner]
      · intro i _ hij
        simp [hv_inner, hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hstep : ∀ k : Fin m, ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) δ, ⟪a k, p + t • w⟫ < b k := by
      intro k
      by_cases hex : ∃ j : Fin d, k = idx j
      · rcases hex with ⟨j, rfl⟩
        refine ⟨1, zero_lt_one, fun t ht => ?_⟩
        rw [inner_add_right, inner_smul_right, hact j, hw_act j]
        linarith [ht.1]
      · push_neg at hex
        have hlt := hstrict k hex
        refine ⟨(b k - ⟪a k, p⟫) / (|⟪a k, w⟫| + 1),
          div_pos (sub_pos.mpr hlt) (by positivity), fun t ht => ?_⟩
        rw [inner_add_right, inner_smul_right]
        have hden : 0 < |⟪a k, w⟫| + 1 := by positivity
        have h1 : t * ⟪a k, w⟫ ≤ t * (|⟪a k, w⟫| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [le_abs_self ⟪a k, w⟫]) ht.1.le
        have h2 : t * (|⟪a k, w⟫| + 1) < b k - ⟪a k, p⟫ := by
          have hm := mul_lt_mul_of_pos_right ht.2 hden
          rwa [div_mul_cancel₀ _ hden.ne'] at hm
        linarith
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k : Fin m, ⟪a k, p + t • w⟫ < b k := by
      rw [Filter.eventually_all]
      intro k
      rcases hstep k with ⟨δ, hδ, hprop⟩
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => hprop t ht
    haveI : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    rcases hall.exists with ⟨t, ht⟩
    exact ⟨p + t • w, ht⟩
  refine halfSpace_corner_no_schiffer_polytope_cap hne hp_le
    ⟨idx ⟨0, by omega⟩, hact ⟨0, by omega⟩⟩ hv_li ?_ ?_
  · intro i
    have hex_j : ∃ j : Fin d, j ≠ i := by
      by_cases hi0 : i.val = 0
      · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
        have hv : (1 : ℕ) = i.val := congrArg Fin.val h
        omega
      · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
        have hv : (0 : ℕ) = i.val := congrArg Fin.val h
        omega
    rcases hex_j with ⟨j, hji⟩
    refine ⟨idx j, hact j, ?_⟩
    rw [hv_inner i j, if_neg hji]
  · intro i k hk
    have hex : ∃ j : Fin d, k = idx j := by
      by_contra hno
      push_neg at hno
      linarith [hstrict k hno]
    rcases hex with ⟨j, rfl⟩
    rw [hv_inner i j]
    split_ifs <;> norm_num

end CornerObstruction

/-! ## Pillar 2: Weiss Free-Boundary Monotonicity & 2-Homogeneous CKS Classification -/

section WeissMonotonicityAndCKS

/-! ### Vector Calculus Helpers (`eucGrad`, `eucDiv`) -/

/-- Riesz Euclidean gradient vector `∇v(x) ∈ Euc d` representing `fderiv ℝ v x`. -/
noncomputable def eucGrad {d : ℕ} (v : Euc d → ℝ) (x : Euc d) : Euc d :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ v x)

/-- Euclidean divergence `div F(x) = ∑ i, ⟪DF(x)(e_i), e_i⟫` for `F : Euc d → Euc d`. -/
noncomputable def eucDiv {d : ℕ} (F : Euc d → Euc d) (x : Euc d) : ℝ :=
  ∑ i : Fin d, ⟪fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)),
    EuclideanSpace.single i (1 : ℝ)⟫

/-- Fundamental Riesz identity `⟪eucGrad v x, w⟫ = fderiv ℝ v x w`. -/
@[simp]
theorem inner_eucGrad {d : ℕ} (v : Euc d → ℝ) (x w : Euc d) :
    ⟪eucGrad v x, w⟫ = fderiv ℝ v x w :=
  InnerProductSpace.toDual_symm_apply

/-- Operator norm of `fderiv ℝ v x` equals the Euclidean norm of `eucGrad v x`. -/
theorem norm_eucGrad {d : ℕ} (v : Euc d → ℝ) (x : Euc d) :
    ‖eucGrad v x‖ = ‖fderiv ℝ v x‖ :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map (fderiv ℝ v x)

/-- Coordinate components of `eucGrad v x` are the standard directional derivatives. -/
theorem eucGrad_apply {d : ℕ} (v : Euc d → ℝ) (x : Euc d) (i : Fin d) :
    eucGrad v x i = fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ)) := by
  have h : ⟪eucGrad v x, EuclideanSpace.single i (1 : ℝ)⟫ = eucGrad v x i := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← h, inner_eucGrad]

/-- Coordinate sum formula for the squared gradient norm: `‖fderiv ℝ v x‖² = ∑ i, (∂_i v(x))²`. -/
theorem norm_sq_fderiv_eq_sum {d : ℕ} (v : Euc d → ℝ) (x : Euc d) :
    ‖fderiv ℝ v x‖ ^ 2 = ∑ i : Fin d, (fderiv ℝ v x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  rw [← norm_eucGrad, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eucGrad_apply, Real.norm_eq_abs, sq_abs]

/-- Operator norm scaling for continuous linear functionals on `Euc d`. -/
private lemma norm_smul_clm {d : ℕ} (c : ℝ) (L : Euc d →L[ℝ] ℝ) :
    ‖c • L‖ = |c| * ‖L‖ := by
  have h1 := (InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map (c • L)
  have h2 := (InnerProductSpace.toDual ℝ (Euc d)).symm.norm_map L
  rw [← h1, _root_.map_smul, norm_smul, Real.norm_eq_abs, h2]

/-- Expansion of any vector `w : Euc d` in the standard coordinate basis. -/
private lemma euc_sum_basis {d : ℕ} (w : Euc d) :
    w = ∑ i : Fin d, (w i) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  have heval : (∑ i : Fin d, (w i) • EuclideanSpace.single i (1 : ℝ)) j =
      ∑ i : Fin d, w i * (EuclideanSpace.single i (1 : ℝ)) j := by
    change (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)
      (∑ i : Fin d, (w i) • EuclideanSpace.single i (1 : ℝ)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [heval, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single_apply]
  · intro i _ hij
    simp [EuclideanSpace.single_apply, hij.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For `ContDiffAt ℝ 2 v x`, `eucGrad v` is differentiable at `x` and `div (∇v) = Δv`. -/
theorem eucDiv_eucGrad_eq_laplacian {d : ℕ} {v : Euc d → ℝ} {x : Euc d}
    (hv : ContDiffAt ℝ 2 v x) :
    eucDiv (eucGrad v) x = laplacian v x := by
  let Φ : (Euc d →L[ℝ] ℝ) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap
  have hv1 : ContDiffAt ℝ 1 (fderiv ℝ v) x := hv.fderiv_right (m := 1) (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    (hv1.differentiableAt (by norm_num)).hasFDerivAt
  have hgrad_fd : HasFDerivAt (eucGrad v) (Φ.comp (fderiv ℝ (fderiv ℝ v) x)) x :=
    Φ.hasFDerivAt.comp x hD2
  rw [laplacian_eq_sum_second_fderiv hv]
  unfold eucDiv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgrad_fd.fderiv]
  change ⟪(InnerProductSpace.toDual ℝ (Euc d)).symm
      (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i (1 : ℝ))),
      EuclideanSpace.single i (1 : ℝ)⟫ = _
  exact InnerProductSpace.toDual_symm_apply

/-- Divergence product rule: `div (f • F) = df(F) + f * div F`. -/
theorem eucDiv_smul {d : ℕ} {f : Euc d → ℝ} {F : Euc d → Euc d} {x : Euc d}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    eucDiv (fun y => f y • F y) x = fderiv ℝ f x (F x) + f x * eucDiv F x := by
  have hsmul := hf.hasFDerivAt.smul hF.hasFDerivAt
  unfold eucDiv
  have hterm : ∀ i : Fin d,
      ⟪fderiv ℝ (fun y => f y • F y) x (EuclideanSpace.single i (1 : ℝ)),
          EuclideanSpace.single i (1 : ℝ)⟫ =
        F x i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) +
        f x * ⟪fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)),
          EuclideanSpace.single i (1 : ℝ)⟫ := by
    intro i
    rw [hsmul.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, inner_add_left, real_inner_smul_left]
    have hi : ⟪F x, EuclideanSpace.single i (1 : ℝ)⟫ = F x i := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hi]
    ring
  have hFx : fderiv ℝ f x (F x) =
      ∑ i : Fin d, F x i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := by
    conv_lhs => rw [euc_sum_basis (F x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.map_smul, smul_eq_mul]
  calc
    (∑ i : Fin d, ⟪fderiv ℝ (fun y => f y • F y) x (EuclideanSpace.single i (1 : ℝ)),
        EuclideanSpace.single i (1 : ℝ)⟫)
        = ∑ i : Fin d, (F x i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) +
            f x * ⟪fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)),
              EuclideanSpace.single i (1 : ℝ)⟫) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i : Fin d, F x i * fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) +
          ∑ i : Fin d, f x * ⟪fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single i (1 : ℝ)⟫ := Finset.sum_add_distrib
    _ = fderiv ℝ f x (F x) + f x * ∑ i : Fin d, ⟪fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)),
          EuclideanSpace.single i (1 : ℝ)⟫ := by
          rw [← hFx, ← Finset.mul_sum]

/-! ### Weiss Boundary-Adjusted Energy Functional -/

/--
Scale-normalized Weiss bulk energy integral on the unit ball `B_1`:
`weissBulkEnergy v p₀ r = ∫_{B_1} (‖∇v_r(y)‖² - 2 v_r(y)) dy`
where `v_r = fbRescale v p₀ r`. Equivalently `r^{-(d+2)} ∫_{B_r(p₀)} (‖∇v‖² - 2 v) dx`.
-/
noncomputable def weissBulkEnergy {d : ℕ} (v : Euc d → ℝ) (p₀ : Euc d) (r : ℝ) : ℝ :=
  ∫ y in Metric.ball (0 : Euc d) 1,
    (‖fderiv ℝ (fbRescale v p₀ r) y‖ ^ 2 - 2 * fbRescale v p₀ r y)

/--
Scale-normalized Weiss boundary energy integral on the unit sphere `S^{d-1}` with respect to
`(d - 1)`-dimensional Hausdorff surface measure:
`weissBoundaryEnergy v p₀ r = ∫_{S^{d-1}} (v_r(y))² dσ(y)`.
-/
noncomputable def weissBoundaryEnergy {d : ℕ} (v : Euc d → ℝ) (p₀ : Euc d) (r : ℝ) : ℝ :=
  ∫ y in Metric.sphere (0 : Euc d) 1,
    (fbRescale v p₀ r y) ^ 2 ∂(MeasureTheory.Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ))

/--
Exact all-dimensional Weiss boundary-adjusted energy functional:
`W(v, p₀, r) = ∫_{B_1} (‖∇v_r‖² - 2 v_r) dy - 2 ∫_{S^{d-1}} v_r² dσ`.
-/
noncomputable def weissEnergy {d : ℕ} (v : Euc d → ℝ) (p₀ : Euc d) (r : ℝ) : ℝ :=
  weissBulkEnergy v p₀ r - 2 * weissBoundaryEnergy v p₀ r

/--
**Change-of-Variables Scaling Equivalence (`weissBulkEnergy_eq_scaled_ball`)**:
For every `r > 0` and every `v` differentiable on `Metric.ball p₀ r`,
`weissBulkEnergy v p₀ r = (r ^ (d + 2))⁻¹ * ∫ x in Metric.ball p₀ r, (‖fderiv ℝ v x‖² - 2 v x)`.
-/
theorem weissBulkEnergy_eq_scaled_ball {d : ℕ} {v : Euc d → ℝ} {p₀ : Euc d} {r : ℝ}
    (hr : 0 < r) (hdiff : ∀ x ∈ Metric.ball p₀ r, DifferentiableAt ℝ v x) :
    weissBulkEnergy v p₀ r =
      (r ^ (d + 2))⁻¹ * ∫ x in Metric.ball p₀ r, (‖fderiv ℝ v x‖ ^ 2 - 2 * v x) := by
  let φ : Euc d → Euc d := fun y => p₀ + r • y
  let L : Euc d →L[ℝ] Euc d := r • ContinuousLinearMap.id ℝ (Euc d)
  have hφ_img : φ '' Metric.ball (0 : Euc d) 1 = Metric.ball p₀ r := by
    ext x
    simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero, φ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    · intro hx
      refine ⟨r⁻¹ • (x - p₀), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
        exact hx
      · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hφ_inj : Set.InjOn φ (Metric.ball (0 : Euc d) 1) := by
    intro y₁ _ y₂ _ h
    dsimp only [φ] at h
    have h1 : r • y₁ = r • y₂ := add_left_cancel h
    exact smul_right_injective (Euc d) hr.ne' h1
  have hφ_fd : ∀ y ∈ Metric.ball (0 : Euc d) 1, HasFDerivWithinAt φ L (Metric.ball (0 : Euc d) 1) y := by
    intro y _
    have h1 : HasFDerivAt φ L y := by
      have ha := (hasFDerivAt_const (𝕜 := ℝ) p₀ y).add ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r)
      simpa [φ, L, zero_add] using ha
    exact h1.hasFDerivWithinAt
  have hdet : L.det = r ^ d := by
    change LinearMap.det (r • (LinearMap.id : Euc d →ₗ[ℝ] Euc d)) = r ^ d
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (Euc d)))
    (f := φ) (f' := fun _ => L) (s := Metric.ball (0 : Euc d) 1)
    measurableSet_ball hφ_fd hφ_inj (fun x : Euc d => ‖fderiv ℝ v x‖ ^ 2 - 2 * v x)
  rw [hφ_img] at hchg
  have hball_eq :
      ∫ x in Metric.ball p₀ r, (‖fderiv ℝ v x‖ ^ 2 - 2 * v x) =
        r ^ d * ∫ y in Metric.ball (0 : Euc d) 1,
          (‖fderiv ℝ v (p₀ + r • y)‖ ^ 2 - 2 * v (p₀ + r • y)) := by
    rw [hchg]
    have hrew : (fun y : Euc d => |L.det| • (‖fderiv ℝ v (φ y)‖ ^ 2 - 2 * v (φ y))) =
        fun y : Euc d => r ^ d * (‖fderiv ℝ v (p₀ + r • y)‖ ^ 2 - 2 * v (p₀ + r • y)) := by
      ext y
      rw [hdet, abs_of_pos (pow_pos hr d), smul_eq_mul]
    rw [hrew, integral_mul_left]
  have hbulk_eq :
      weissBulkEnergy v p₀ r =
        (r ^ 2)⁻¹ * ∫ y in Metric.ball (0 : Euc d) 1,
          (‖fderiv ℝ v (p₀ + r • y)‖ ^ 2 - 2 * v (p₀ + r • y)) := by
    unfold weissBulkEnergy
    have hcongr :
        ∫ y in Metric.ball (0 : Euc d) 1,
          (‖fderiv ℝ (fbRescale v p₀ r) y‖ ^ 2 - 2 * fbRescale v p₀ r y) =
        ∫ y in Metric.ball (0 : Euc d) 1,
          (r ^ 2)⁻¹ * (‖fderiv ℝ v (p₀ + r • y)‖ ^ 2 - 2 * v (p₀ + r • y)) := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have hφy : p₀ + r • y ∈ Metric.ball p₀ r := by
        rw [← hφ_img]
        exact ⟨y, hy, rfl⟩
      rw [fderiv_fbRescale hr.ne' (hdiff _ hφy), norm_smul_clm,
        abs_of_pos (inv_pos.mpr hr)]
      unfold fbRescale
      field_simp [hr.ne']
    rw [hcongr, integral_mul_left]
  rw [hbulk_eq, hball_eq]
  have hr_ne : r ≠ 0 := hr.ne'
  have hr_pow : r ^ (d + 2) = r ^ d * r ^ 2 := pow_add r d 2
  rw [hr_pow]
  field_simp [hr_ne]
  ring

/--
**Scale Invariance of Weiss Energy for Positively 2-Homogeneous Functions
(`weissBulkEnergy_scale_invariance_homog2`)**:
For ANY positively degree-2 homogeneous function `w : Euc d → ℝ` (`∀ t > 0, ∀ x, w (t • x) = t² * w x`)
and ANY radius `r > 0`, `fbRescale w 0 r = w`, and therefore `weissBulkEnergy w 0 r`,
`weissBoundaryEnergy w 0 r`, and `weissEnergy w 0 r` are ALL identically constant in `r > 0`.
-/
theorem weissBulkEnergy_scale_invariance_homog2 {d : ℕ} {w : Euc d → ℝ}
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : Euc d, w (t • x) = t ^ 2 * w x)
    {r : ℝ} (hr : 0 < r) :
    weissBulkEnergy w 0 r = weissBulkEnergy w 0 1 ∧
    weissBoundaryEnergy w 0 r = weissBoundaryEnergy w 0 1 ∧
    weissEnergy w 0 r = weissEnergy w 0 1 := by
  have hfix := (fbRescale_fixed_iff_homog2 w).mpr hhom
  have hr_eq : fbRescale w 0 r = fbRescale w 0 1 := by
    rw [hfix r hr, hfix 1 zero_lt_one]
  refine ⟨?_, ?_, ?_⟩
  · unfold weissBulkEnergy
    rw [hr_eq]
  · unfold weissBoundaryEnergy
    rw [hr_eq]
  · unfold weissEnergy weissBulkEnergy weissBoundaryEnergy
    rw [hr_eq]

/--
**Exact Value and Positivity of `weissBulkEnergy` on the CKS Half-Space Model
(`weissBulkEnergy_halfSpaceModel_exact`)**:
For EVERY unit vector `n : Euc d` (`‖n‖ = 1`) and EVERY scale `r > 0`:
1. `weissBulkEnergy (halfSpaceModel n) 0 r = 2 * ∫_{B_1} (max 0 ⟪n, y⟫)² dy`,
2. `weissBulkEnergy (halfSpaceModel n) 0 r = ∫_{B_1} ⟪n, y⟫² dy`,
3. `(d : ℝ) * weissBulkEnergy (halfSpaceModel n) 0 r = ∫_{B_1} ‖y‖² dy`,
4. `0 < weissBulkEnergy (halfSpaceModel n) 0 r`.
-/
theorem weissBulkEnergy_halfSpaceModel_exact {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    weissBulkEnergy (halfSpaceModel n) 0 r =
      2 * ∫ y in Metric.ball (0 : Euc d) 1, (max (0 : ℝ) ⟪n, y⟫) ^ 2 ∧
    weissBulkEnergy (halfSpaceModel n) 0 r =
      ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 ∧
    (d : ℝ) * weissBulkEnergy (halfSpaceModel n) 0 r =
      ∫ y in Metric.ball (0 : Euc d) 1, ‖y‖ ^ 2 ∧
    0 < weissBulkEnergy (halfSpaceModel n) 0 r := by
  have hfix : fbRescale (halfSpaceModel n) 0 r = halfSpaceModel n :=
    (fbRescale_fixed_iff_homog2 (halfSpaceModel n)).mpr
      (fun t ht x => halfSpaceModel_homog2 n x ht.le) r hr
  have hform1 : weissBulkEnergy (halfSpaceModel n) 0 r =
      2 * ∫ y in Metric.ball (0 : Euc d) 1, (max (0 : ℝ) ⟪n, y⟫) ^ 2 := by
    unfold weissBulkEnergy
    rw [hfix]
    have hpt : ∀ y : Euc d,
        ‖fderiv ℝ (halfSpaceModel n) y‖ ^ 2 - 2 * halfSpaceModel n y =
          2 * (max (0 : ℝ) ⟪n, y⟫) ^ 2 := by
      intro y
      rw [fderiv_halfSpaceModel_global, norm_smul_clm, innerSL_apply_norm, hn, mul_one,
        abs_neg, abs_of_nonneg (le_max_left 0 _)]
      unfold halfSpaceModel
      ring
    simp_rw [hpt]
    rw [integral_mul_left]
  -- Antipodal symmetry `y ↦ -y` on `Metric.ball 0 1` shows `2 ∫ (max 0 ⟪n, y⟫)² = ∫ ⟪n, y⟫²`.
  let negIso : Euc d ≃ₗᵢ[ℝ] Euc d :=
    { toFun := fun y => -y
      invFun := fun y => -y
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun c y => (smul_neg c y).symm
      norm_map' := norm_neg }
  have hneg_ball : negIso '' Metric.ball (0 : Euc d) 1 = Metric.ball (0 : Euc d) 1 := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [negIso.norm_map] using hx
    · intro hy
      refine ⟨-y, ?_, neg_neg y⟩
      simpa [norm_neg] using hy
  have hint_pos : IntegrableOn (fun y : Euc d => (max (0 : ℝ) ⟪n, y⟫) ^ 2)
      (Metric.ball (0 : Euc d) 1) volume :=
    (((continuous_const.max (innerSL ℝ n).continuous).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc d) 1)).mono_set Metric.ball_subset_closedBall
  have hint_neg : IntegrableOn (fun y : Euc d => (max (0 : ℝ) ⟪n, -y⟫) ^ 2)
      (Metric.ball (0 : Euc d) 1) volume :=
    (((continuous_const.max ((innerSL ℝ n).continuous.comp continuous_neg)).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Euc d) 1)).mono_set Metric.ball_subset_closedBall
  have hsymm_int :
      ∫ y in Metric.ball (0 : Euc d) 1, (max (0 : ℝ) ⟪n, -y⟫) ^ 2 =
      ∫ y in Metric.ball (0 : Euc d) 1, (max (0 : ℝ) ⟪n, y⟫) ^ 2 := by
    have hpull := negIso.measurePreserving.setIntegral_image_emb
      negIso.toHomeomorph.measurableEmbedding
      (fun y : Euc d => (max (0 : ℝ) ⟪n, y⟫) ^ 2) (Metric.ball (0 : Euc d) 1)
    rw [hneg_ball] at hpull
    exact hpull.symm
  have hform2 : weissBulkEnergy (halfSpaceModel n) 0 r =
      ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 := by
    rw [hform1]
    have hadd : (fun y : Euc d => (max (0 : ℝ) ⟪n, y⟫) ^ 2 + (max (0 : ℝ) ⟪n, -y⟫) ^ 2) =
        fun y : Euc d => ⟪n, y⟫ ^ 2 := by
      ext y
      rw [inner_neg_right]
      rcases le_total 0 ⟪n, y⟫ with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
    have hsum_int :
        (∫ y in Metric.ball (0 : Euc d) 1, (max (0 : ℝ) ⟪n, y⟫) ^ 2) +
        (∫ y in Metric.ball (0 : Euc d) 1, (max (0 : ℝ) ⟪n, -y⟫) ^ 2) =
        ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 := by
      rw [← integral_add hint_pos hint_neg, hadd]
    linarith [hsymm_int, hsum_int]
  -- Orthogonal invariance of `Metric.ball 0 1` equates `∫ ⟪n, y⟫²` with `∫ (y i)²` for every `i`.
  have hcoord_eq : ∀ i : Fin d,
      ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 =
      ∫ y in Metric.ball (0 : Euc d) 1, (y i) ^ 2 := by
    intro i
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    have hei_norm : ‖ei‖ = 1 := by
      dsimp only [ei]
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_one]
    have hei_inner : ∀ y : Euc d, ⟪ei, y⟫ = y i := fun y => by
      dsimp only [ei]
      rw [real_inner_comm, EuclideanSpace.inner_single_right]
      simp
    have hinner_eq : ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 =
        ∫ y in Metric.ball (0 : Euc d) 1, ⟪ei, y⟫ ^ 2 := by
      by_cases hne : n = ei
      · rw [hne]
      · set w : Euc d := ‖n - ei‖⁻¹ • (n - ei)
        have hdiff_pos : 0 < ‖n - ei‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hw_norm : ‖w‖ = 1 := by
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdiff_pos),
            inv_mul_cancel₀ hdiff_pos.ne']
        let R : Euc d ≃ₗᵢ[ℝ] Euc d := hyperplaneReflection w hw_norm
        have hRn : R n = ei := by
          change n - (2 * ⟪w, n⟫) • w = ei
          have hsq : ‖n - ei‖ ^ 2 = 2 * (1 - ⟪n, ei⟫) := by
            rw [norm_sub_sq_real, hn, hei_norm]
            ring
          have hwn : 2 * ⟪w, n⟫ = ‖n - ei‖ := by
            dsimp only [w]
            rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hn, one_pow,
              real_inner_comm n ei]
            have h1 : 2 * (‖n - ei‖⁻¹ * (1 - ⟪n, ei⟫)) = ‖n - ei‖⁻¹ * (2 * (1 - ⟪n, ei⟫)) := by ring
            rw [h1, ← hsq, sq]
            field_simp [hdiff_pos.ne']
          rw [hwn]
          dsimp only [w]
          rw [smul_smul, mul_inv_cancel₀ hdiff_pos.ne', one_smul]
          abel
        have hR_ball : R '' Metric.ball (0 : Euc d) 1 = Metric.ball (0 : Euc d) 1 := by
          ext y
          simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
          constructor
          · rintro ⟨x, hx, rfl⟩
            simpa [R.norm_map] using hx
          · intro hy
            refine ⟨R.symm y, ?_, R.apply_symm_apply y⟩
            simpa [R.symm.norm_map] using hy
        have hpull := R.measurePreserving.setIntegral_image_emb
          R.toHomeomorph.measurableEmbedding
          (fun y : Euc d => ⟪ei, y⟫ ^ 2) (Metric.ball (0 : Euc d) 1)
        rw [hR_ball] at hpull
        rw [hpull]
        refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
        have hi : ⟪ei, R y⟫ = ⟪n, y⟫ := by
          rw [← hRn, R.inner_map_map]
        rw [hi]
    rw [hinner_eq]
    refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
    rw [hei_inner y]
  have hform3 : (d : ℝ) * weissBulkEnergy (halfSpaceModel n) 0 r =
      ∫ y in Metric.ball (0 : Euc d) 1, ‖y‖ ^ 2 := by
    rw [hform2]
    have hsum_const : (d : ℝ) * ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 =
        ∑ i : Fin d, ∫ y in Metric.ball (0 : Euc d) 1, (y i) ^ 2 := by
      have h1 : ∑ i : Fin d, ∫ y in Metric.ball (0 : Euc d) 1, (y i) ^ 2 =
          ∑ _i : Fin d, ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 :=
        Finset.sum_congr rfl fun i _ => (hcoord_eq i).symm
      rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_const, ← integral_finset_sum]
    · refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    · intro i _
      exact (((EuclideanSpace.proj i).continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Euc d) 1)).mono_set Metric.ball_subset_closedBall
  -- Strict positivity from the subball `Metric.ball ((1/2) • n) (1/4) ⊆ Metric.ball 0 1`.
  have hpos : 0 < weissBulkEnergy (halfSpaceModel n) 0 r := by
    rw [hform2]
    set Bsub : Set (Euc d) := Metric.ball ((1 / 2 : ℝ) • n) (1 / 4)
    have hsub : Bsub ⊆ Metric.ball (0 : Euc d) 1 := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖y‖ ≤ ‖y - (1 / 2 : ℝ) • n‖ + ‖(1 / 2 : ℝ) • n‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - (1 / 2 : ℝ) • n) ((1 / 2 : ℝ) • n)
      have hhalf : ‖(1 / 2 : ℝ) • n‖ = 1 / 2 := by
        rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
        norm_num
      linarith
    have hlow : ∀ y ∈ Bsub, (1 / 16 : ℝ) ≤ ⟪n, y⟫ ^ 2 := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hsplit : ⟪n, y⟫ = 1 / 2 + ⟪n, y - (1 / 2 : ℝ) • n⟫ := by
        have h1 : y = (1 / 2 : ℝ) • n + (y - (1 / 2 : ℝ) • n) := by abel
        conv_lhs => rw [h1]
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
        ring
      have hcs : |⟪n, y - (1 / 2 : ℝ) • n⟫| ≤ 1 / 4 := by
        have h1 := abs_real_inner_le_norm n (y - (1 / 2 : ℝ) • n)
        rw [hn, one_mul] at h1
        linarith
      have hge : (1 / 4 : ℝ) ≤ ⟪n, y⟫ := by
        linarith [(abs_le.mp hcs).1]
      nlinarith
    have hint_inner : IntegrableOn (fun y : Euc d => ⟪n, y⟫ ^ 2)
        (Metric.ball (0 : Euc d) 1) volume :=
      (((innerSL ℝ n).continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Euc d) 1)).mono_set Metric.ball_subset_closedBall
    have hvol_pos : 0 < (volume Bsub).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
        measure_ball_lt_top.ne
    have hmono1 : ∫ y in Bsub, (1 / 16 : ℝ) ≤ ∫ y in Bsub, ⟪n, y⟫ ^ 2 :=
      setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_ball_lt_top))
        (hint_inner.mono_set hsub) measurableSet_ball hlow
    have hmono2 : ∫ y in Bsub, ⟪n, y⟫ ^ 2 ≤ ∫ y in Metric.ball (0 : Euc d) 1, ⟪n, y⟫ ^ 2 :=
      setIntegral_mono_set hint_inner (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)
    have hconst_val : ∫ _y in Bsub, (1 / 16 : ℝ) = (volume Bsub).toReal * (1 / 16 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul]
    have hstrict : 0 < (volume Bsub).toReal * (1 / 16 : ℝ) := by positivity
    linarith
  exact ⟨hform1, hform2, hform3, hpos⟩

/-! ### Exact Radial Derivative Identity, Euler Defect & Pointwise Weiss Monotonicity Integrand -/

/--
Pointwise radial derivative of the quadratic free-boundary rescaling `fbRescale v p₀ r`:
`fbRadialDeriv v p₀ r y = (fderiv ℝ (fbRescale v p₀ r) y y - 2 * fbRescale v p₀ r y) / r`.
-/
noncomputable def fbRadialDeriv {d : ℕ} (v : Euc d → ℝ) (p₀ : Euc d) (r : ℝ) (y : Euc d) : ℝ :=
  (fderiv ℝ (fbRescale v p₀ r) y y - 2 * fbRescale v p₀ r y) / r

/--
Exact radial `HasDerivAt` of `s ↦ fbRescale v p₀ s y` at any `r ≠ 0` where `v` is differentiable
at `p₀ + r • y`.
-/
theorem hasDerivAt_fbRescale_radius {d : ℕ} {v : Euc d → ℝ} {p₀ y : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : DifferentiableAt ℝ v (p₀ + r • y)) :
    HasDerivAt (fun s : ℝ => fbRescale v p₀ s y) (fbRadialDeriv v p₀ r y) r := by
  have hline : HasDerivAt (fun s : ℝ => p₀ + s • y) y r := by
    simpa using (hasDerivAt_const r p₀).add ((hasDerivAt_id r).smul_const y)
  have hcomp : HasDerivAt (fun s : ℝ => v (p₀ + s • y)) (fderiv ℝ v (p₀ + r • y) y) r :=
    hv.hasFDerivAt.comp_hasDerivAt r hline
  have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hquot := hcomp.div hpow (pow_ne_zero 2 hr)
  convert hquot using 1
  unfold fbRadialDeriv
  rw [fderiv_fbRescale hr hv]
  unfold fbRescale
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hr]
  ring

/--
**Exact Weiss Radial Derivative & Euler-Defect Identity (`weiss_radial_derivative_identity`)**:
At any `r ≠ 0` and `y : Euc d` with `DifferentiableAt ℝ v (r • y)`:
1. `deriv (fun s => fbRescale v 0 s y) r = (fderiv ℝ (fbRescale v 0 r) y y - 2 * fbRescale v 0 r y) / r`,
2. `deriv (fun s => fbRescale v 0 s y) r = 0 ↔ fderiv ℝ v (r • y) (r • y) = 2 * v (r • y)`.
-/
theorem weiss_radial_derivative_identity {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : DifferentiableAt ℝ v (r • y)) :
    deriv (fun s : ℝ => fbRescale v 0 s y) r =
      (fderiv ℝ (fbRescale v 0 r) y y - 2 * fbRescale v 0 r y) / r ∧
    (deriv (fun s : ℝ => fbRescale v 0 s y) r = 0 ↔
      fderiv ℝ v (r • y) (r • y) = 2 * v (r • y)) := by
  have hv0 : DifferentiableAt ℝ v ((0 : Euc d) + r • y) := by simpa using hv
  have hderiv : deriv (fun s : ℝ => fbRescale v 0 s y) r =
      (fderiv ℝ (fbRescale v 0 r) y y - 2 * fbRescale v 0 r y) / r :=
    (hasDerivAt_fbRescale_radius hr hv0).deriv
  refine ⟨hderiv, ?_⟩
  rw [hderiv, div_eq_zero_iff]
  simp only [hr, or_false, sub_eq_zero]
  rw [fderiv_fbRescale hr hv0]
  unfold fbRescale
  simp only [zero_add, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hmap : fderiv ℝ v (r • y) (r • y) = r * fderiv ℝ v (r • y) y := by
    rw [_root_.map_smul, smul_eq_mul]
  rw [hmap]
  constructor
  · intro h
    have hmul := congrArg (fun z : ℝ => r ^ 2 * z) h
    dsimp only at hmul
    have hlhs : r ^ 2 * (r⁻¹ * fderiv ℝ v (r • y) y) = r * fderiv ℝ v (r • y) y := by
      field_simp [hr]
      ring
    have hrhs : r ^ 2 * (2 * (v (r • y) / r ^ 2)) = 2 * v (r • y) := by
      field_simp [hr]
    linarith
  · intro h
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    field_simp [hr, hr2]
    calc
      fderiv ℝ v (r • y) y * r ^ 2 = (r * fderiv ℝ v (r • y) y) * r := by ring
      _ = (2 * v (r • y)) * r := by rw [h]
      _ = 2 * v (r • y) * r := by ring

/-- Helper: a function continuous on `[a, b]` (`a < b`) with zero derivative on `(a, b)` satisfies `g b = g a`. -/
private lemma eq_of_hasDerivAt_zero_Ioo_ab {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt g 0 s) :
    g b = g a := by
  rcases exists_hasDerivAt_eq_slope g (fun _ => 0) hab hcont hderiv with ⟨ξ, _, hslope⟩
  have hzero : (g b - g a) / (b - a) = 0 := hslope.symm
  have hsub : g b - g a = 0 := (div_eq_zero_iff.mp hzero).resolve_right (sub_ne_zero.mpr hab.ne')
  linarith

/--
**Exact Equivalence Between Vanishing Radial Derivative and Positive 2-Homogeneity
(`weiss_radial_deriv_zero_iff_homog2`)**:
Along any ray `{t • y | 0 < t}` on which `v` is differentiable,
`∀ r > 0, deriv (fun s => fbRescale v 0 s y) r = 0` holds if and only if
`∀ t > 0, v (t • y) = t² * v y`.
-/
theorem weiss_radial_deriv_zero_iff_homog2 {d : ℕ} {v : Euc d → ℝ} {y : Euc d}
    (hv : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ v (t • y)) :
    (∀ r : ℝ, 0 < r → deriv (fun s : ℝ => fbRescale v 0 s y) r = 0) ↔
    (∀ t : ℝ, 0 < t → v (t • y) = t ^ 2 * v y) := by
  let g : ℝ → ℝ := fun s => fbRescale v 0 s y
  constructor
  · intro hzero t ht
    have hg_deriv : ∀ s : ℝ, 0 < s → HasDerivAt g 0 s := by
      intro s hs
      have h1 : HasDerivAt g (fbRadialDeriv v 0 s y) s :=
        hasDerivAt_fbRescale_radius (p₀ := 0) hs.ne' (by simpa using hv s hs)
      have hval : fbRadialDeriv v 0 s y = 0 := by
        rw [← h1.deriv]
        exact hzero s hs
      rwa [hval] at h1
    have hgt_eq : g t = g 1 := by
      rcases lt_trichotomy t 1 with hlt | rfl | hgt
      · have hcont : ContinuousOn g (Set.Icc t 1) := fun s hs =>
          (hg_deriv s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
        exact (eq_of_hasDerivAt_zero_Ioo_ab hlt hcont fun s hs =>
          hg_deriv s (lt_trans ht hs.1)).symm
      · rfl
      · have hcont : ContinuousOn g (Set.Icc 1 t) := fun s hs =>
          (hg_deriv s (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt
        exact eq_of_hasDerivAt_zero_Ioo_ab hgt hcont fun s hs =>
          hg_deriv s (lt_trans zero_lt_one hs.1)
    dsimp only [g, fbRescale] at hgt_eq
    simp only [zero_add, one_smul, one_pow, div_one] at hgt_eq
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    have hmul := (div_eq_iff ht2).mp hgt_eq
    linarith
  · intro hhom r hr
    have hev : g =ᶠ[𝓝 r] fun _ : ℝ => v y := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      dsimp only [g, fbRescale]
      rw [zero_add, hhom s hs]
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
      field_simp [hs2]
    exact ((hasDerivAt_const r (v y)).congr_of_eventuallyEq hev).deriv

/--
Exact second Fréchet derivative scaling invariance of `fbRescale v 0 r`:
for `r ≠ 0` and `ContDiffAt ℝ 2 v (r • y)`,
`fderiv ℝ (fderiv ℝ (fbRescale v 0 r)) y = fderiv ℝ (fderiv ℝ v) (r • y)`.
-/
private lemma second_fderiv_fbRescale {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : ContDiffAt ℝ 2 v (r • y)) :
    fderiv ℝ (fderiv ℝ (fbRescale v 0 r)) y = fderiv ℝ (fderiv ℝ v) (r • y) := by
  have hscale_cont : Continuous (fun z : Euc d => r • z) :=
    continuous_const.smul continuous_id
  have hdv_ev : ∀ᶠ x in 𝓝 (r • y), DifferentiableAt ℝ v x :=
    (hv.eventually (by norm_num)).mono fun _ hx => hx.differentiableAt (by norm_num)
  have hdv_pull : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ v (r • z) :=
    hscale_cont.continuousAt.tendsto.eventually hdv_ev
  have heq : fderiv ℝ (fbRescale v 0 r) =ᶠ[𝓝 y] fun z : Euc d => r⁻¹ • fderiv ℝ v (r • z) := by
    filter_upwards [hdv_pull] with z hz
    simpa using fderiv_fbRescale (p₀ := 0) hr (by simpa using hz)
  rw [heq.fderiv_eq]
  have hv1 : ContDiffAt ℝ 1 (fderiv ℝ v) (r • y) := hv.fderiv_right (m := 1) (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) (r • y)) (r • y) :=
    (hv1.differentiableAt (by norm_num)).hasFDerivAt
  have hlin : HasFDerivAt (fun z : Euc d => r • z) (r • ContinuousLinearMap.id ℝ (Euc d)) y := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) y).const_smul r
  have hcomp : HasFDerivAt (fun z : Euc d => r⁻¹ • fderiv ℝ v (r • z))
      (r⁻¹ • ((fderiv ℝ (fderiv ℝ v) (r • y)).comp (r • ContinuousLinearMap.id ℝ (Euc d)))) y :=
    (hD2.comp y hlin).const_smul r⁻¹
  rw [hcomp.fderiv]
  ext w u
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, _root_.map_smul, smul_eq_mul]
  field_simp [hr]

/--
Exact spatial Fréchet derivative of `fbRadialDeriv v 0 r` at `y` under `ContDiffAt ℝ 2 v (r • y)`.
-/
theorem hasFDerivAt_fbRadialDeriv {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}
    (hv : ContDiffAt ℝ 2 v (r • y)) :
    let v_r : Euc d → ℝ := fbRescale v 0 r
    HasFDerivAt (fbRadialDeriv v 0 r)
      (r⁻¹ • ((fderiv ℝ (fderiv ℝ v_r) y).flip y - fderiv ℝ v_r y)) y := by
  intro v_r
  have hv_r_c2 : ContDiffAt ℝ 2 v_r y := contDiffAt_fbRescale (by simpa using hv)
  have hv_r_diff : DifferentiableAt ℝ v_r y := hv_r_c2.differentiableAt (by norm_num)
  have hv_r_1 : ContDiffAt ℝ 1 (fderiv ℝ v_r) y := hv_r_c2.fderiv_right (m := 1) (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ v_r) (fderiv ℝ (fderiv ℝ v_r) y) y :=
    (hv_r_1.differentiableAt (by norm_num)).hasFDerivAt
  have hclm := hD2.clm_apply (hasFDerivAt_id (𝕜 := ℝ) y)
  have hsub := hclm.sub (hv_r_diff.hasFDerivAt.const_mul 2)
  have hdiv := hsub.const_mul r⁻¹
  have hfun : fbRadialDeriv v 0 r = fun z => r⁻¹ * (fderiv ℝ v_r z z - 2 * v_r z) := by
    ext z
    unfold fbRadialDeriv
    rw [div_eq_inv_mul]
  rw [hfun]
  convert hdiv using 1
  ext w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq]
  ring

/--
**Exact Commutation `∂_r (∇v_r) = ∇(∂_r v_r)` Under Only `ContDiffAt ℝ 2`
(`deriv_fderiv_fbRescale_eq_fderiv_radialDeriv`)**:
Using Schwarz symmetry of the second Fréchet derivative (`ContDiffAt.isSymmSndFDerivAt`),
for every `r ≠ 0`, `ContDiffAt ℝ 2 v (r • y)`, and every direction `w : Euc d`,
`HasDerivAt (fun s => fderiv ℝ (fbRescale v 0 s) y w) (fderiv ℝ (fbRadialDeriv v 0 r) y w) r`.
-/
theorem deriv_fderiv_fbRescale_eq_fderiv_radialDeriv {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : ContDiffAt ℝ 2 v (r • y)) (w : Euc d) :
    HasDerivAt (fun s : ℝ => fderiv ℝ (fbRescale v 0 s) y w)
      (fderiv ℝ (fbRadialDeriv v 0 r) y w) r := by
  have hv_diff_ev : ∀ᶠ x in 𝓝 (r • y), DifferentiableAt ℝ v x :=
    (hv.eventually (by norm_num)).mono fun _ hx => hx.differentiableAt (by norm_num)
  have hray_cont : Continuous (fun s : ℝ => s • y) := continuous_id.smul continuous_const
  have hpull : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ v (s • y) :=
    hray_cont.continuousAt.tendsto.eventually hv_diff_ev
  have hne_ev : ∀ᶠ s in 𝓝 r, s ≠ 0 := isOpen_ne.mem_nhds hr
  have heq : (fun s : ℝ => fderiv ℝ (fbRescale v 0 s) y w) =ᶠ[𝓝 r]
      fun s : ℝ => s⁻¹ * fderiv ℝ v (s • y) w := by
    filter_upwards [hpull, hne_ev] with s hs_diff hs_ne
    rw [fderiv_fbRescale hs_ne (by simpa using hs_diff)]
    simp only [zero_add, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hv1 : ContDiffAt ℝ 1 (fderiv ℝ v) (r • y) := hv.fderiv_right (m := 1) (by norm_num)
  have hD2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) (r • y)) (r • y) :=
    (hv1.differentiableAt (by norm_num)).hasFDerivAt
  have hray_d : HasDerivAt (fun s : ℝ => s • y) y r := by
    simpa using (hasDerivAt_id r).smul_const y
  have hcomp_fd : HasDerivAt (fun s : ℝ => fderiv ℝ v (s • y) w)
      (fderiv ℝ (fderiv ℝ v) (r • y) y w) r := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (r • y) hD2
    exact h1.comp_hasDerivAt r hray_d
  have hinv_d : HasDerivAt (fun s : ℝ => s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have hprod := hinv_d.mul hcomp_fd
  have hsymm : fderiv ℝ (fderiv ℝ v) (r • y) y w = fderiv ℝ (fderiv ℝ v) (r • y) w y :=
    (hv.isSymmSndFDerivAt (by norm_num)).eq y w
  have hval : -(r ^ 2)⁻¹ * fderiv ℝ v (r • y) w + r⁻¹ * fderiv ℝ (fderiv ℝ v) (r • y) y w =
      fderiv ℝ (fbRadialDeriv v 0 r) y w := by
    rw [(hasFDerivAt_fbRadialDeriv hv).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [second_fderiv_fbRescale hr hv, fderiv_fbRescale hr (by simpa using hv.differentiableAt (by norm_num))]
    simp only [zero_add, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hsymm]
    field_simp [hr]
    ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq heq

/--
**Pointwise Weiss Bulk-Energy Radial Derivative = Divergence Minus PDE Residual
(`weiss_bulk_deriv_eq_divergence_sub_pde`)**:
For EVERY `r ≠ 0` and EVERY `v` with `ContDiffAt ℝ 2 v (r • y)`, letting `v_r := fbRescale v 0 r`
and `u_r := fbRadialDeriv v 0 r`:
`HasDerivAt (fun s => ‖fderiv ℝ (fbRescale v 0 s) y‖² - 2 * fbRescale v 0 s y) (2 * eucDiv (fun z => u_r z • eucGrad v_r z) y - 2 * u_r y * (laplacian v_r y + 1)) r`.
-/
theorem weiss_bulk_deriv_eq_divergence_sub_pde {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}
    (hr : r ≠ 0) (hv : ContDiffAt ℝ 2 v (r • y)) :
    let v_r : Euc d → ℝ := fbRescale v 0 r
    let u_r : Euc d → ℝ := fbRadialDeriv v 0 r
    HasDerivAt (fun s : ℝ => ‖fderiv ℝ (fbRescale v 0 s) y‖ ^ 2 - 2 * fbRescale v 0 s y)
      (2 * eucDiv (fun z => u_r z • eucGrad v_r z) y - 2 * u_r y * (laplacian v_r y + 1)) r := by
  intro v_r u_r
  have hv_r_c2 : ContDiffAt ℝ 2 v_r y := contDiffAt_fbRescale (by simpa using hv)
  have hu_r_diff : DifferentiableAt ℝ u_r y := (hasFDerivAt_fbRadialDeriv hv).differentiableAt
  have hgrad_diff : DifferentiableAt ℝ (eucGrad v_r) y := by
    let Φ : (Euc d →L[ℝ] ℝ) →L[ℝ] Euc d :=
      (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap
    have hv_r_1 : ContDiffAt ℝ 1 (fderiv ℝ v_r) y := hv_r_c2.fderiv_right (m := 1) (by norm_num)
    exact Φ.differentiableAt.comp y (hv_r_1.differentiableAt (by norm_num))
  -- Differentiate `s ↦ ‖fderiv ℝ (fbRescale v 0 s) y‖² = ∑ i, (fderiv ℝ (fbRescale v 0 s) y e_i)²`.
  have hterm_d : ∀ i : Fin d,
      HasDerivAt (fun s : ℝ => (fderiv ℝ (fbRescale v 0 s) y (EuclideanSpace.single i (1 : ℝ))) ^ 2)
        (2 * fderiv ℝ v_r y (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ u_r y (EuclideanSpace.single i (1 : ℝ))) r := by
    intro i
    have h1 := deriv_fderiv_fbRescale_eq_fderiv_radialDeriv hr hv (EuclideanSpace.single i (1 : ℝ))
    have hsq := h1.pow 2
    convert hsq using 1
    ring
  have hnorm_d : HasDerivAt (fun s : ℝ => ‖fderiv ℝ (fbRescale v 0 s) y‖ ^ 2)
      (∑ i : Fin d, 2 * fderiv ℝ v_r y (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ u_r y (EuclideanSpace.single i (1 : ℝ))) r := by
    have hfun : (fun s : ℝ => ‖fderiv ℝ (fbRescale v 0 s) y‖ ^ 2) =
        fun s : ℝ => ∑ i : Fin d,
          (fderiv ℝ (fbRescale v 0 s) y (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
      ext s
      exact norm_sq_fderiv_eq_sum (fbRescale v 0 s) y
    rw [hfun]
    exact HasDerivAt.sum fun i _ => hterm_d i
  have hval_d : HasDerivAt (fun s : ℝ => 2 * fbRescale v 0 s y) (2 * u_r y) r :=
    (hasDerivAt_fbRescale_radius hr (by simpa using hv.differentiableAt (by norm_num))).const_mul 2
  have hsub := hnorm_d.sub hval_d
  convert hsub using 1
  -- Rewrite `∑ i, 2 * ∂_i v_r * ∂_i u_r = 2 * fderiv ℝ u_r y (eucGrad v_r y)`.
  have hdot : (∑ i : Fin d, 2 * fderiv ℝ v_r y (EuclideanSpace.single i (1 : ℝ)) *
        fderiv ℝ u_r y (EuclideanSpace.single i (1 : ℝ))) =
      2 * fderiv ℝ u_r y (eucGrad v_r y) := by
    have hgrad_exp : fderiv ℝ u_r y (eucGrad v_r y) =
        ∑ i : Fin d, fderiv ℝ v_r y (EuclideanSpace.single i (1 : ℝ)) *
          fderiv ℝ u_r y (EuclideanSpace.single i (1 : ℝ)) := by
      conv_lhs => rw [euc_sum_basis (eucGrad v_r y)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_smul, smul_eq_mul, eucGrad_apply]
    rw [hgrad_exp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdot, eucDiv_smul hu_r_diff hgrad_diff, eucDiv_eucGrad_eq_laplacian hv_r_c2]
  ring

/--
**Exact All-Dimensional Pointwise Weiss Monotonicity Integrand
(`weiss_pointwise_monotonicity_integrand`)**:
For ANY `r > 0`, `y : Euc d`, and `v` solving `laplacian v (r • y) = -1` with
`ContDiffAt ℝ 2 v (r • y)`, letting `v_r := fbRescale v 0 r` and `u_r := fbRadialDeriv v 0 r`:
1. The radial derivative of the bulk Weiss density equals an exact divergence:
   `deriv (fun s => ‖fderiv ℝ (fbRescale v 0 s) y‖² - 2 * fbRescale v 0 s y) r = 2 * eucDiv (fun z => u_r z • eucGrad v_r z) y`,
2. Combining the corresponding radial boundary flux `2 ⟪u_r y • eucGrad v_r y, y⟫` with the
   radial derivative of the Weiss boundary penalty `2 v_r(y)²` yields the exact nonnegative
   monotonicity integrand:
   `2 * ⟪u_r y • eucGrad v_r y, y⟫ - deriv (fun s => 2 * (fbRescale v 0 s y)²) r = 2 * r * (u_r y)² = (2 / r) * (fderiv ℝ v_r y y - 2 * v_r y)² ≥ 0`!
-/
theorem weiss_pointwise_monotonicity_integrand {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}
    (hr : 0 < r) (hv : ContDiffAt ℝ 2 v (r • y)) (hlap : laplacian v (r • y) = -1) :
    let v_r : Euc d → ℝ := fbRescale v 0 r
    let u_r : Euc d → ℝ := fbRadialDeriv v 0 r
    deriv (fun s : ℝ => ‖fderiv ℝ (fbRescale v 0 s) y‖ ^ 2 - 2 * fbRescale v 0 s y) r =
      2 * eucDiv (fun z => u_r z • eucGrad v_r z) y ∧
    2 * ⟪u_r y • eucGrad v_r y, y⟫ - deriv (fun s : ℝ => 2 * (fbRescale v 0 s y) ^ 2) r =
      2 * r * (u_r y) ^ 2 ∧
    2 * r * (u_r y) ^ 2 = (2 / r) * (fderiv ℝ v_r y y - 2 * v_r y) ^ 2 ∧
    0 ≤ 2 * r * (u_r y) ^ 2 := by
  intro v_r u_r
  have hbulk := (weiss_bulk_deriv_eq_divergence_sub_pde hr.ne' hv).deriv
  have hlap_vr : laplacian v_r y = -1 := by
    dsimp only [v_r]
    rw [laplacian_fbRescale hr.ne' (by simpa using hv), zero_add, hlap]
  have h1 : deriv (fun s : ℝ => ‖fderiv ℝ (fbRescale v 0 s) y‖ ^ 2 - 2 * fbRescale v 0 s y) r =
      2 * eucDiv (fun z => u_r z • eucGrad v_r z) y := by
    rw [hbulk, hlap_vr]
    ring
  have hbd_deriv : deriv (fun s : ℝ => 2 * (fbRescale v 0 s y) ^ 2) r = 4 * v_r y * u_r y := by
    have hrad : HasDerivAt (fun s : ℝ => fbRescale v 0 s y) (u_r y) r :=
      hasDerivAt_fbRescale_radius (p₀ := 0) hr.ne' (by simpa using hv.differentiableAt (by norm_num))
    have hsq := (hrad.pow 2).const_mul 2
    rw [hsq.deriv]
    dsimp only [v_r, u_r]
    ring
  have hflux : ⟪u_r y • eucGrad v_r y, y⟫ = u_r y * fderiv ℝ v_r y y := by
    rw [real_inner_smul_left, inner_eucGrad]
  have h2 : 2 * ⟪u_r y • eucGrad v_r y, y⟫ - deriv (fun s : ℝ => 2 * (fbRescale v 0 s y) ^ 2) r =
      2 * r * (u_r y) ^ 2 := by
    rw [hflux, hbd_deriv]
    dsimp only [u_r, fbRadialDeriv, v_r]
    field_simp [hr.ne']
    ring
  have h3 : 2 * r * (u_r y) ^ 2 = (2 / r) * (fderiv ℝ v_r y y - 2 * v_r y) ^ 2 := by
    dsimp only [u_r, fbRadialDeriv, v_r]
    field_simp [hr.ne']
    ring
  have h4 : 0 ≤ 2 * r * (u_r y) ^ 2 := by positivity
  exact ⟨h1, h2, h3, h4⟩

/-! ### CKS 2-Homogeneous Half-Space Classification (All Dimensions & Unconditional 2D) -/

/--
**All-Dimensional CKS 2-Homogeneous Half-Space Classification
(`cks_2homog_halfSpace_classification`)**:
Extending `cks_halfSpace_uniqueness` (`S4Target7C2FlatnessAndLiouville.lean`):
for EVERY dimension `d : ℕ` and unit vector `n : Euc d` (`‖n‖ = 1`), if `v : Euc d → ℝ` is
positively degree-2 homogeneous (`∀ t > 0, ∀ x, v (t • x) = t² * v x`), vanishes on the
closed nonpositive half-space `{x | ⟪n, x⟫ ≤ 0}`, satisfies `laplacian v x = -1` on
`{x | 0 < ⟪n, x⟫}`, and is invariant under translations parallel to `nᗮ`
(`∀ x w, ⟪n, w⟫ = 0 → v (x + w) = v x`), then `v = halfSpaceModel n` EVERYWHERE on `Euc d`!
(Note: global `C¹`, `C²` on `{0 < ⟪n, x⟫}`, and `v ≤ 0` are NOT even needed as assumptions and
follow automatically from `v = halfSpaceModel n`.)
-/
theorem cks_2homog_halfSpace_classification {d : ℕ} {n : Euc d} (hn : ‖n‖ = 1)
    {v : Euc d → ℝ}
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : Euc d, v (t • x) = t ^ 2 * v x)
    (hv_nonpos : ∀ x : Euc d, ⟪n, x⟫ ≤ 0 → v x = 0)
    (hlap : ∀ x : Euc d, 0 < ⟪n, x⟫ → laplacian v x = -1)
    (htang : ∀ x w : Euc d, ⟪n, w⟫ = 0 → v (x + w) = v x) :
    v = halfSpaceModel n := by
  have hpos_val : ∀ x : Euc d, 0 < ⟪n, x⟫ → v x = (-2 * v n) * halfSpaceModel n x := by
    intro x hx
    set w : Euc d := x - ⟪n, x⟫ • n
    have hw_orth : ⟪n, w⟫ = 0 := by
      dsimp only [w]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
        sub_self]
    have hx_split : ⟪n, x⟫ • n + w = x := by dsimp only [w]; abel
    have h1 := htang (⟪n, x⟫ • n) w hw_orth
    rw [hx_split] at h1
    rw [h1, hhom ⟪n, x⟫ hx n]
    unfold halfSpaceModel
    rw [max_eq_right hx.le]
    ring
  have hnn_pos : 0 < ⟪n, n⟫ := by
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hopen : IsOpen {y : Euc d | 0 < ⟪n, y⟫} :=
    isOpen_lt continuous_const (innerSL ℝ n).continuous
  have hev : v =ᶠ[𝓝 n] fun y : Euc d => (-2 * v n) * halfSpaceModel n y := by
    filter_upwards [hopen.mem_nhds hnn_pos] with y hy
    exact hpos_val y hy
  have hlap_eq : laplacian v n = laplacian (fun y : Euc d => (-2 * v n) * halfSpaceModel n y) n := by
    unfold laplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
    have h1 : (fun y : Euc d => fderiv ℝ v y ei) =ᶠ[𝓝 n]
        (fun y : Euc d => fderiv ℝ (fun z => (-2 * v n) * halfSpaceModel n z) y ei) := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]
    rw [h1.fderiv_eq]
  have hlap_n : laplacian v n = -1 := hlap n hnn_pos
  have hlap_calc : laplacian v n = 2 * v n := by
    rw [hlap_eq, laplacian_const_mul (-2 * v n) (contDiffAt_halfSpaceModel_pos hnn_pos),
      laplacian_halfSpaceModel_pos hn hnn_pos]
    ring
  have hvn : v n = -(1 / 2 : ℝ) := by linarith
  ext x
  rcases le_or_gt ⟪n, x⟫ 0 with hle | hgt
  · rw [hv_nonpos x hle, (halfSpaceModel_zero_and_grad_on_nonpos hle).1]
  · rw [hpos_val x hgt, hvn]
    ring

/--
Second directional derivative equals the iterated 1D slice derivative for `ContDiffAt ℝ 2 g x`.
-/
private lemma second_directional_fderiv_eq_iterated_deriv {d : ℕ} {g : Euc d → ℝ} {x w : Euc d}
    (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fun y : Euc d => fderiv ℝ g y w) x w =
      deriv (deriv (fun s : ℝ => g (x + s • w))) 0 := by
  have hline_cont : Continuous (fun s : ℝ => x + s • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg_diff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  have hpull : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (x + s • w) := by
    have htend : Tendsto (fun s : ℝ => x + s • w) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have h1 : Tendsto (fun s : ℝ => x + s • w) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • w)) :=
        hline_cont.continuousAt.tendsto
      simpa using h1
    exact htend.eventually hg_diff_ev
  have hderiv1 : (deriv (fun s : ℝ => g (x + s • w))) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => fderiv ℝ g (x + s • w) w := by
    filter_upwards [hpull] with s hs
    have hline_d : HasDerivAt (fun t : ℝ => x + t • w) w s := by
      simpa using (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const w)
    exact (hs.hasFDerivAt.comp_hasDerivAt s hline_d).deriv
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (m := 1) (by norm_num)
  have hfd_w : DifferentiableAt ℝ (fun y : Euc d => fderiv ℝ g y w) x :=
    (hg1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const w)
  have hline_d0 : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
  have hcomp0 : HasDerivAt (fun s : ℝ => fderiv ℝ g (x + s • w) w)
      (fderiv ℝ (fun y : Euc d => fderiv ℝ g y w) x w) 0 := by
    have h1 : HasFDerivAt (fun y : Euc d => fderiv ℝ g y w)
        (fderiv ℝ (fun y : Euc d => fderiv ℝ g y w) x) (x + (0 : ℝ) • w) := by
      simpa using hfd_w.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline_d0
  exact (hcomp0.congr_of_eventuallyEq hderiv1).deriv.symm

/-- Helper: orthogonal frame rotation in `Euc 2` mapping `(e_0, e_1) ↦ (a, b)` for orthonormal `a, b`. -/
private noncomputable def frameIso2d (a b : Euc 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : ⟪a, b⟫ = 0) : Euc 2 ≃ₗᵢ[ℝ] Euc 2 where
  toFun x := (x 0) • a + (x 1) • b
  invFun y := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![⟪a, y⟫, ⟪b, y⟫]
  left_inv x := by
    ext i
    fin_cases i
    · change ⟪a, (x 0) • a + (x 1) • b⟫ = x 0
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        ha, hab]
      ring
    · change ⟪b, (x 0) • a + (x 1) • b⟫ = x 1
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm a b,
        hab, real_inner_self_eq_norm_sq, hb]
      ring
  right_inv y := by
    dsimp only
    change ⟪a, y⟫ • a + ⟪b, y⟫ • b = y
    set z : Euc 2 := ⟪a, y⟫ • a + ⟪b, y⟫ • b - y
    have hza : ⟪a, z⟫ = 0 := by
      dsimp only [z]
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, ha, hab]
      ring
    have hzb : ⟪b, z⟫ = 0 := by
      dsimp only [z]
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm a b, hab, real_inner_self_eq_norm_sq, hb]
      ring
    -- Since `{a, b}` is orthonormal in 2D, `z ⊥ a, b` forces `z = 0`.
    have hli : LinearIndependent ℝ ![a, b] := by
      refine linearIndependent_pair_of_abs_inner_lt ?_
      rw [hab, abs_zero, ha, hb, mul_one]
      exact zero_lt_one
    have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (Euc 2) := by
      simp [finrank_euclideanSpace_fin]
    have hspan : Submodule.span ℝ (Set.range ![a, b]) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank hcard
    have horth : ∀ w : Euc 2, ⟪w, z⟫ = 0 := by
      intro w
      have hw_mem : w ∈ Submodule.span ℝ (Set.range ![a, b]) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_mem
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hza
        · exact hzb
      · exact inner_zero_left z
      · intro u v _ _ hu hv
        rw [inner_add_left, hu, hv, add_zero]
      · intro c u _ hu
        rw [real_inner_smul_left, hu, mul_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth z))
  map_add' x y := by
    change (x 0 + y 0) • a + (x 1 + y 1) • b = ((x 0) • a + (x 1) • b) + ((y 0) • a + (y 1) • b)
    rw [add_smul, add_smul]
    abel
  map_smul' c x := by
    change (c * x 0) • a + (c * x 1) • b = c • ((x 0) • a + (x 1) • b)
    rw [smul_add, smul_smul, smul_smul]
  norm_map' x := by
    change ‖(x 0) • a + (x 1) • b‖ = ‖x‖
    have hsq : ‖(x 0) • a + (x 1) • b‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, ha, hb, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        inner_smul_right, hab, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg ((x 0) • a + (x 1) • b), norm_nonneg x]

/--
Helper: polar Laplacian ODE identity `laplacian v (u θ) = 4 * f θ + deriv (deriv f) θ` for
a positively 2-homogeneous `C¹` function `v : Euc 2 → ℝ` which is `C²` at `u θ`.
-/
private lemma polar_laplacian_2d_homog2 {tvec n : Euc 2}
    (htvec_norm : ‖tvec‖ = 1) (hn : ‖n‖ = 1) (htn_orth : ⟪tvec, n⟫ = 0)
    {v : Euc 2 → ℝ} (hv_c1 : ContDiff ℝ 1 v)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : Euc 2, v (t • x) = t ^ 2 * v x)
    {θ : ℝ}
    (hv_c2_at : ContDiffAt ℝ 2 v (Real.cos θ • tvec + Real.sin θ • n))
    (hf'_diff : DifferentiableAt ℝ (deriv (fun s : ℝ => v (Real.cos s • tvec + Real.sin s • n))) θ) :
    laplacian v (Real.cos θ • tvec + Real.sin θ • n) =
      4 * v (Real.cos θ • tvec + Real.sin θ • n) +
      deriv (deriv (fun s : ℝ => v (Real.cos s • tvec + Real.sin s • n))) θ := by
  let u : ℝ → Euc 2 := fun s => Real.cos s • tvec + Real.sin s • n
  let u' : ℝ → Euc 2 := fun s => (-Real.sin s) • tvec + Real.cos s • n
  let f : ℝ → ℝ := fun s => v (u s)
  have hnt_orth : ⟪n, tvec⟫ = 0 := by rw [real_inner_comm, htn_orth]
  have hu_norm : ‖u θ‖ = 1 := by
    have hsq : ‖u θ‖ ^ 2 = 1 := by
      dsimp only [u]
      rw [norm_add_sq_real, norm_smul, norm_smul, htvec_norm, hn, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        inner_smul_right, htn_orth]
      have htrig := Real.cos_sq_add_sin_sq θ
      linarith
    nlinarith [norm_nonneg (u θ)]
  have hu'_norm : ‖u' θ‖ = 1 := by
    have hsq : ‖u' θ‖ ^ 2 = 1 := by
      dsimp only [u']
      rw [norm_add_sq_real, norm_smul, norm_smul, htvec_norm, hn, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, sq_abs, sq_abs, real_inner_smul_left,
        inner_smul_right, htn_orth]
      have htrig := Real.cos_sq_add_sin_sq θ
      linarith
    nlinarith [norm_nonneg (u' θ)]
  have huu'_orth : ⟪u θ, u' θ⟫ = 0 := by
    dsimp only [u, u']
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, htvec_norm, hn, htn_orth, hnt_orth]
    ring
  have hf_c1 : ContDiff ℝ 1 f :=
    hv_c1.comp ((Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const))
  let U : Euc 2 ≃ₗᵢ[ℝ] Euc 2 := frameIso2d (u θ) (u' θ) hu_norm hu'_norm huu'_orth
  set e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  set e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hUe0 : U e0 = u θ := by
    change (e0 0) • u θ + (e0 1) • u' θ = u θ
    simp [e0, EuclideanSpace.single_apply]
  have hUe1 : U e1 = u' θ := by
    change (e1 0) • u θ + (e1 1) • u' θ = u' θ
    simp [e1, EuclideanSpace.single_apply]
  have hcomp_c2 : ContDiffAt ℝ 2 (fun y : Euc 2 => v (U y)) e0 := by
    have h1 : ContDiffAt ℝ 2 v (U e0) := by rwa [hUe0]
    exact h1.comp e0 U.toContinuousLinearMap.contDiff.contDiffAt
  have hlap_rot : laplacian v (u θ) =
      deriv (deriv (fun s : ℝ => v (U (e0 + s • e0)))) 0 +
      deriv (deriv (fun s : ℝ => v (U (e0 + s • e1)))) 0 := by
    rw [← hUe0, ← laplacian_comp_linearIsometryEquiv U (by rwa [hUe0])]
    unfold laplacian
    rw [Fin.sum_univ_two]
    rw [second_directional_fderiv_eq_iterated_deriv hcomp_c2,
      second_directional_fderiv_eq_iterated_deriv hcomp_c2]
  have hslice0 : deriv (deriv (fun s : ℝ => v (U (e0 + s • e0)))) 0 = 2 * f θ := by
    have hev : (fun s : ℝ => v (U (e0 + s • e0))) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => (1 + s) ^ 2 * f θ := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs
      have hs' : (-1 : ℝ) < s := hs
      have hpos : 0 < 1 + s := by linarith
      have harg : U (e0 + s • e0) = (1 + s) • u θ := by
        rw [map_add, _root_.map_smul, hUe0, add_smul, one_smul]
      rw [harg, hhom (1 + s) hpos (u θ)]
    have hderiv1 : deriv (fun s : ℝ => v (U (e0 + s • e0))) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => 2 * (1 + s) * f θ := by
      filter_upwards [hev.eventuallyEq_nhds] with s hs
      have hp : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * f θ) (2 * (1 + s) * f θ) s := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 s := by
          simpa using (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
        have h2 := (h1.pow 2).mul_const (f θ)
        convert h2 using 1
        ring
      exact (hp.congr_of_eventuallyEq hs).deriv
    have hderiv2 : HasDerivAt (fun s : ℝ => 2 * (1 + s) * f θ) (2 * f θ) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
      have h2 := (h1.const_mul 2).mul_const (f θ)
      convert h2 using 1
      ring
    exact (hderiv2.congr_of_eventuallyEq hderiv1).deriv
  have hslice1 : deriv (deriv (fun s : ℝ => v (U (e0 + s • e1)))) 0 =
      2 * f θ + deriv (deriv f) θ := by
    have htrig_id : ∀ s : ℝ, U (e0 + s • e1) =
        Real.sqrt (1 + s ^ 2) • u (θ + Real.arctan s) := by
      intro s
      have hpos : 0 < 1 + s ^ 2 := by positivity
      have hsqrt_ne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [map_add, _root_.map_smul, hUe0, hUe1]
      dsimp only [u, u']
      rw [Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan,
        smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      have h1 : Real.sqrt (1 + s ^ 2) *
          (Real.cos θ * (1 / Real.sqrt (1 + s ^ 2)) - Real.sin θ * (s / Real.sqrt (1 + s ^ 2))) =
          Real.cos θ + s * (-Real.sin θ) := by
        field_simp [hsqrt_ne]
        ring
      have h2 : Real.sqrt (1 + s ^ 2) *
          (Real.sin θ * (1 / Real.sqrt (1 + s ^ 2)) + Real.cos θ * (s / Real.sqrt (1 + s ^ 2))) =
          Real.sin θ + s * Real.cos θ := by
        field_simp [hsqrt_ne]
        ring
      rw [h1, h2, add_smul, add_smul]
      abel
    have hfun_eq : (fun s : ℝ => v (U (e0 + s • e1))) =
        fun s : ℝ => (1 + s ^ 2) * f (θ + Real.arctan s) := by
      ext s
      have hpos : 0 < 1 + s ^ 2 := by positivity
      rw [htrig_id s, hhom (Real.sqrt (1 + s ^ 2)) (Real.sqrt_pos.mpr hpos),
        Real.sq_sqrt hpos.le]
    have hderiv1 : deriv (fun s : ℝ => v (U (e0 + s • e1))) =
        fun s : ℝ => 2 * s * f (θ + Real.arctan s) + deriv f (θ + Real.arctan s) := by
      ext s
      rw [hfun_eq]
      have hpos : 0 < 1 + s ^ 2 := by positivity
      have hpoly : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * s) s := by
        have h1 := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)
        convert h1 using 1
        ring
      have harg : HasDerivAt (fun t : ℝ => θ + Real.arctan t) (1 / (1 + s ^ 2)) s := by
        simpa using (hasDerivAt_const s θ).add (Real.hasDerivAt_arctan s)
      have hf_d : HasDerivAt f (deriv f (θ + Real.arctan s)) (θ + Real.arctan s) :=
        (hf_c1.differentiable le_rfl (θ + Real.arctan s)).hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => f (θ + Real.arctan t))
          (deriv f (θ + Real.arctan s) * (1 / (1 + s ^ 2))) s := by
        simpa [Function.comp_def] using hf_d.comp s harg
      have hmul := hpoly.mul hcomp
      rw [hmul.deriv]
      field_simp [hpos.ne']
    rw [hderiv1]
    have harg0 : HasDerivAt (fun s : ℝ => θ + Real.arctan s) 1 0 := by
      have h := (hasDerivAt_const (0 : ℝ) θ).add (Real.hasDerivAt_arctan 0)
      simpa using h
    have harg_val0 : θ + Real.arctan 0 = θ := by simp
    have hterm1 : HasDerivAt (fun s : ℝ => 2 * s * f (θ + Real.arctan s)) (2 * f θ) 0 := by
      have h2s : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
      have hfc : HasDerivAt (fun s : ℝ => f (θ + Real.arctan s)) (deriv f θ * 1) 0 := by
        have hfd0 : HasDerivAt f (deriv f θ) (θ + Real.arctan 0) := by
          rw [harg_val0]
          exact (hf_c1.differentiable le_rfl θ).hasDerivAt
        exact hfd0.comp 0 harg0
      have hm := h2s.mul hfc
      convert hm using 1
      rw [harg_val0]
      ring
    have hterm2 : HasDerivAt (fun s : ℝ => deriv f (θ + Real.arctan s)) (deriv (deriv f) θ) 0 := by
      have hfd0 : HasDerivAt (deriv f) (deriv (deriv f) θ) (θ + Real.arctan 0) := by
        rw [harg_val0]
        exact hf'_diff.hasDerivAt
      simpa using hfd0.comp 0 harg0
    exact (hterm1.add hterm2).deriv
  linarith [hlap_rot, hslice0, hslice1]

/--
**Unconditional 2D CKS 2-Homogeneous Half-Space Classification Without Tangential Invariance
(`cks_2homog_halfSpace_classification_2d`)**:
In `Euc 2`, for EVERY unit vector `n` (`‖n‖ = 1`), if `v : Euc 2 → ℝ` is globally `C¹`,
positively degree-2 homogeneous (`∀ t > 0, ∀ x, v (t • x) = t² * v x`), vanishes on
`{x | ⟪n, x⟫ ≤ 0}`, and is `C²` solving `laplacian v x = -1` on `{x | 0 < ⟪n, x⟫}`
(with **NO** tangential translation-invariance assumption and **NO** sign assumption `v ≤ 0`),
then `v = halfSpaceModel n` EVERYWHERE on `Euc 2`!
Proved via the exact polar ODE `f''(θ) + 4 f(θ) = -1` with Cauchy data `f(0) = f'(0) = 0`.
-/
theorem cks_2homog_halfSpace_classification_2d {n : Euc 2} (hn : ‖n‖ = 1)
    {v : Euc 2 → ℝ}
    (hv_c1 : ContDiff ℝ 1 v)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : Euc 2, v (t • x) = t ^ 2 * v x)
    (hv_nonpos : ∀ x : Euc 2, ⟪n, x⟫ ≤ 0 → v x = 0)
    (hv_c2_pos : ContDiffOn ℝ 2 v {x : Euc 2 | 0 < ⟪n, x⟫})
    (hlap : ∀ x : Euc 2, 0 < ⟪n, x⟫ → laplacian v x = -1) :
    v = halfSpaceModel n := by
  let tvec : Euc 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(n 1), n 0]
  have ht0 : tvec 0 = -(n 1) := rfl
  have ht1 : tvec 1 = n 0 := rfl
  have hn_sq : (n 0) ^ 2 + (n 1) ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = (n 0) ^ 2 + (n 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hn, one_pow] at h1
    exact h1.symm
  have htvec_norm : ‖tvec‖ = 1 := by
    have hsq : ‖tvec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_two, ht0, ht1]
      simp only [Real.norm_eq_abs, abs_neg, sq_abs]
      linarith
    nlinarith [norm_nonneg tvec]
  have hnt_orth : ⟪n, tvec⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, ht0, ht1]
    ring
  have htn_orth : ⟪tvec, n⟫ = 0 := by rw [real_inner_comm, hnt_orth]
  let u : ℝ → Euc 2 := fun θ => Real.cos θ • tvec + Real.sin θ • n
  have hu_inner_n : ∀ θ : ℝ, ⟪n, u θ⟫ = Real.sin θ := fun θ => by
    dsimp only [u]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hnt_orth,
      real_inner_self_eq_norm_sq, hn]
    ring
  let f : ℝ → ℝ := fun θ => v (u θ)
  have hu_c2 : ContDiff ℝ 2 u :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hf_c1 : ContDiff ℝ 1 f := hv_c1.comp (hu_c2.of_le (by norm_num))
  have hHpos_open : IsOpen {x : Euc 2 | 0 < ⟪n, x⟫} :=
    isOpen_lt continuous_const (innerSL ℝ n).continuous
  have hf_c2_pos : ContDiffOn ℝ 2 f (Set.Ioo (0 : ℝ) Real.pi) := by
    refine hv_c2_pos.comp hu_c2.contDiffOn fun θ hθ => ?_
    change 0 < ⟪n, u θ⟫
    rw [hu_inner_n]
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hf_nonpos : ∀ θ ∈ Set.Icc (-Real.pi) (0 : ℝ), f θ = 0 := by
    intro θ hθ
    refine hv_nonpos (u θ) ?_
    rw [hu_inner_n]
    have hneg : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
      (by linarith [hθ.1])
    rw [Real.sin_neg] at hneg
    linarith
  have hf0 : f 0 = 0 := hf_nonpos 0 ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hf'0 : deriv f 0 = 0 := by
    have h1 : HasDerivWithinAt f (deriv f 0) (Set.Icc (-Real.pi) (0 : ℝ)) 0 :=
      (hf_c1.differentiable le_rfl 0).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt f 0 (Set.Icc (-Real.pi) (0 : ℝ)) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-Real.pi) (0 : ℝ)) (0 : ℝ)).congr
        hf_nonpos hf0
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (-Real.pi) (0 : ℝ)) 0 :=
      uniqueDiffOn_Icc (by linarith [Real.pi_pos]) 0 ⟨by linarith [Real.pi_pos], le_rfl⟩
    rw [← h1.derivWithin huniq, h2.derivWithin huniq]
  have hode : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt (deriv f) (-1 - 4 * f θ) θ := by
    intro θ hθ
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hu_in : 0 < ⟪n, u θ⟫ := by rwa [hu_inner_n]
    have hv_c2_at : ContDiffAt ℝ 2 v (u θ) := hv_c2_pos.contDiffAt (hHpos_open.mem_nhds hu_in)
    have hf_c2_at : ContDiffAt ℝ 2 f θ := hf_c2_pos.contDiffAt (isOpen_Ioo.mem_nhds hθ)
    have hf'_diff : DifferentiableAt ℝ (deriv f) θ := by
      have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ f) θ := hf_c2_at.fderiv_right (m := 1) (by norm_num)
      have heq : deriv f = fun s => fderiv ℝ f s 1 := by
        ext s; exact (fderiv_deriv (f := f) (x := s)).symm
      rw [heq]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp θ hfd1).differentiableAt
        (by norm_num)
    have hpolar := polar_laplacian_2d_homog2 htvec_norm hn htn_orth hv_c1 hhom hv_c2_at hf'_diff
    have hlap_val : laplacian v (u θ) = -1 := hlap (u θ) hu_in
    have hode_eq : deriv (deriv f) θ = -1 - 4 * f θ := by
      linarith [hpolar, hlap_val]
    exact hode_eq ▸ hf'_diff.hasDerivAt
  let g : ℝ → ℝ := fun θ => f θ + (1 / 2 : ℝ) * (Real.sin θ) ^ 2
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (deriv f θ + Real.sin θ * Real.cos θ) θ := by
    intro θ
    have hf_d := (hf_c1.differentiable le_rfl θ).hasDerivAt
    have hsin2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * (Real.sin s) ^ 2)
        (Real.sin θ * Real.cos θ) θ := by
      have h1 := ((Real.hasDerivAt_sin θ).pow 2).const_mul (1 / 2 : ℝ)
      convert h1 using 1
      ring
    exact hf_d.add hsin2
  let g' : ℝ → ℝ := fun θ => deriv f θ + Real.sin θ * Real.cos θ
  have hg'_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt g' (-4 * g θ) θ := by
    intro θ hθ
    have h1 := hode θ hθ
    have h2 : HasDerivAt (fun s : ℝ => Real.sin s * Real.cos s)
        (Real.cos θ ^ 2 - Real.sin θ ^ 2) θ := by
      have hm := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
      convert hm using 1
      ring
    have hsum := h1.add h2
    convert hsum using 1
    dsimp only [g]
    have htrig := Real.cos_sq_add_sin_sq θ
    linarith
  let E : ℝ → ℝ := fun θ => (g' θ) ^ 2 + 4 * (g θ) ^ 2
  have hE0 : E 0 = 0 := by
    dsimp only [E, g, g']
    rw [hf0, hf'0, Real.sin_zero]
    ring
  have hf_eq_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, f θ = -(1 / 2 : ℝ) * (Real.sin θ) ^ 2 := by
    intro θ hθ
    have hE_cont : ContinuousOn E (Set.Icc 0 θ) := by
      have hgc : Continuous g := hf_c1.continuous.add (continuous_const.mul (Real.continuous_sin.pow 2))
      have hg'c : Continuous g' :=
        (hf_c1.continuous_deriv le_rfl).add (Real.continuous_sin.mul Real.continuous_cos)
      exact ((hg'c.pow 2).add (continuous_const.mul (hgc.pow 2))).continuousOn
    have hE_deriv : ∀ s ∈ Set.Ioo 0 θ, HasDerivAt E 0 s := by
      intro s hs
      have hs_pi : s ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hs.1, lt_trans hs.2 hθ.2⟩
      have h1 := (hg'_deriv s hs_pi).pow 2
      have h2 := ((hg_deriv s).pow 2).const_mul 4
      have hsum := h1.add h2
      convert hsum using 1
      dsimp only [g']
      ring
    have hE_eq : E θ = 0 := by
      have h := eq_of_hasDerivAt_zero_Ioo_ab hθ.1 hE_cont hE_deriv
      rwa [hE0] at h
    have hg_sq : 4 * (g θ) ^ 2 ≤ 0 := by
      dsimp only [E] at hE_eq
      nlinarith [sq_nonneg (g' θ)]
    have hg_zero : g θ = 0 := by nlinarith [sq_nonneg (g θ)]
    dsimp only [g] at hg_zero
    linarith
  ext x
  rcases le_or_gt ⟪n, x⟫ 0 with hle | hgt
  · rw [hv_nonpos x hle, (halfSpaceModel_zero_and_grad_on_nonpos hle).1]
  · set r : ℝ := ‖x‖
    have hr_pos : 0 < r := by
      refine norm_pos_iff.mpr fun hx0 => ?_
      rw [hx0, inner_zero_right] at hgt
      exact lt_irrefl 0 hgt
    set a : ℝ := ⟪tvec, x⟫ / r
    set b : ℝ := ⟪n, x⟫ / r
    have hb_pos : 0 < b := div_pos hgt hr_pos
    have hx_decomp : x = ⟪tvec, x⟫ • tvec + ⟪n, x⟫ • n := by
      have hri := (frameIso2d tvec n htvec_norm hn htn_orth).right_inv x
      change ⟪tvec, x⟫ • tvec + ⟪n, x⟫ • n = x at hri
      exact hri.symm
    have hab_sq : a ^ 2 + b ^ 2 = 1 := by
      have hnorm_sq : ⟪tvec, x⟫ ^ 2 + ⟪n, x⟫ ^ 2 = r ^ 2 := by
        have h1 : ‖x‖ ^ 2 = ‖⟪tvec, x⟫ • tvec + ⟪n, x⟫ • n‖ ^ 2 := by
          conv_lhs => rw [hx_decomp]
        rw [norm_add_sq_real, norm_smul, norm_smul, htvec_norm, hn, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
          inner_smul_right, htn_orth] at h1
        dsimp only [r]
        linarith
      calc
        a ^ 2 + b ^ 2 = (⟪tvec, x⟫ ^ 2 + ⟪n, x⟫ ^ 2) / r ^ 2 := by
          dsimp only [a, b]
          ring
        _ = r ^ 2 / r ^ 2 := by rw [hnorm_sq]
        _ = 1 := div_self (pow_ne_zero 2 hr_pos.ne')
    have ha_le : -1 ≤ a ∧ a ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg b]
    set θ : ℝ := Real.arccos a
    have hcos_θ : Real.cos θ = a := Real.cos_arccos ha_le.1 ha_le.2
    have hsin_θ : Real.sin θ = b := by
      dsimp only [θ]
      rw [Real.sin_arccos]
      have h1 : 1 - a ^ 2 = b ^ 2 := by linarith
      rw [h1, Real.sqrt_sq hb_pos.le]
    have hθ_ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
      have hnn : 0 ≤ θ := Real.arccos_nonneg a
      have hle_pi : θ ≤ Real.pi := Real.arccos_le_pi a
      refine ⟨lt_of_le_of_ne hnn ?_, lt_of_le_of_ne hle_pi ?_⟩
      · intro h0
        rw [← h0, Real.sin_zero] at hsin_θ
        linarith
      · intro hpi
        rw [hpi, Real.sin_pi] at hsin_θ
        linarith
    have hx_polar : x = r • u θ := by
      dsimp only [u]
      rw [hcos_θ, hsin_θ, smul_add, smul_smul, smul_smul]
      have hra : r * a = ⟪tvec, x⟫ := mul_div_cancel₀ _ hr_pos.ne'
      have hrb : r * b = ⟪n, x⟫ := mul_div_cancel₀ _ hr_pos.ne'
      rw [hra, hrb]
      exact hx_decomp
    rw [hx_polar, hhom r hr_pos (u θ)]
    have hfθ := hf_eq_pos θ hθ_ioo
    dsimp only [f] at hfθ
    rw [hfθ, hsin_θ]
    unfold halfSpaceModel
    rw [← hx_polar, max_eq_right hgt.le]
    have hrb : r * b = ⟪n, x⟫ := mul_div_cancel₀ _ hr_pos.ne'
    calc
      r ^ 2 * (-(1 / 2 : ℝ) * b ^ 2) = -(1 / 2 : ℝ) * (r * b) ^ 2 := by ring
      _ = -(1 / 2 : ℝ) * ⟪n, x⟫ ^ 2 := by rw [hrb]

end WeissMonotonicityAndCKS

end PompeiuMathlib
