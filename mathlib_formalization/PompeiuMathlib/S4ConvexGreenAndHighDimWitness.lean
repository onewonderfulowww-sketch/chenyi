import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# S4 Module: All-Dimensional Convex-Domain Green's Second Identity, Forward Target 5 (`∀ d ≥ 1`),
# and Unconditional 3D Unit-Ball Schiffer & Non-Pompeiu Witness

This module establishes two major high-dimensional pillars for the Pompeiu–Schiffer formalization
program in Mathlib 4 (with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, and ZERO custom
`axiom`s):

## Part I: All-Dimensional Convex-Domain Green's Second Identity & Forward Target 5 (`∀ d ≥ 1`)
Using Fubini's theorem (`MeasureTheory.volume_preserving_piFinSuccAbove` + `integral_prod_symm`)
and 1D convex open-interval slicing, we prove Green's second identity for **every** open, bounded,
convex domain `Ω ⊂ ℝ^d` in **every** dimension `d : ℕ` without requiring a general smooth-manifold
Stokes / Divergence Theorem:
1. **1D Convex Open Bounded Slice Lemma** (`open_bounded_convex_real_eq_Ioo`,
   `open_bounded_convex_real_empty_or_Ioo`): every nonempty open, bounded, convex set `S ⊆ ℝ`
   equals `Set.Ioo (sInf S) (sSup S)` with `sInf S < sSup S`, endpoints in `frontier S`, and
   `Set.Icc (sInf S) (sSup S) ⊆ closure S`.
2. **Coordinate-Line Slicing** (`coordLine`, `sliceSet`, `sliceSet_isOpen`, `sliceSet_isBounded`,
   `sliceSet_convex`, `coordLine_mem_frontier_of_mem_frontier_sliceSet`,
   `coordLine_mem_closure_of_mem_closure_sliceSet`): every axis-aligned 1D slice of an open,
   bounded, convex set `Ω ⊆ Euc d` is open, bounded, and convex in `ℝ`, with slice endpoints
   mapping into `frontier Ω` and closed chord intervals mapping into `closure Ω`.
3. **1D Green's Second Identity on `[a, b]` for `C⁰([a, b]) ∩ C²((a, b))`**
   (`green_second_1d_Ioo`) and **Coordinate-Wise Vanishing** (`convex_coord_green_second_zero`):
   combining the intrinsic closure gradient condition `HasFDerivWithinAt u 0 (closure Ω) x` on
   `frontier Ω` with `UniqueDiffOn ℝ (closure Ω)` and Fubini's theorem yields
   `∫ x in Ω, ((u x - 1) * ∂_i² w x - w x * ∂_i² u x) = 0` for every coordinate `i : Fin d`.
4. **All-Dimensional Main Theorems**:
   - `convex_satisfiesGreenSecondId`: every open, bounded, convex set `Ω ⊆ Euc d` satisfies
     `SatisfiesGreenSecondId Ω`.
   - `ball_satisfiesGreenSecondId`: immediate 1-line corollary for every Euclidean ball
     `Metric.ball c r ⊆ Euc d`.
   - `target5_forward_convex`: for every dimension `d ≥ 1` and every open, bounded, convex domain
     `Ω ⊆ Euc d` (including all Euclidean balls in all dimensions and all convex counterexample
     domains in dimensions `d = 2, …, 21`), existence of a Schiffer overdetermined solution
     `(u, μ)` unconditionally implies `¬ HasPompeiuProperty Ω`.

## Part II: Complete Unconditional 3D Unit-Ball Schiffer & Non-Pompeiu Witness (`d = 3`)
We construct an explicit smooth 3D radial spherical-Bessel Schiffer eigenfunction on the unit ball
`Metric.ball (0 : Euc 3) 1`, proving non-vacuity of `IsC2Domain`, `IsSchifferOverdetermined`, and
`¬ HasPompeiuProperty` in dimension `d = 3`:
1. **Entire 3D Spherical-Bessel Power Series** `sincSq t = ∑' m, (-1)^m / (2m + 1)! * t^m`:
   - `contDiff_sincSq : ContDiff ℝ ⊤ sincSq` (no `1/r` singularity at the origin),
   - `sincSq_sq (r : ℝ) : r * sincSq (r ^ 2) = Real.sin r`,
   - `deriv_sincSq_sq_eq_zero_iff`: for `r ≠ 0`, `deriv sincSq (r ^ 2) = 0 ↔ Real.sin r = r * Real.cos r`,
   - `sincSq_ode`: exact algebraic 3D radial Helmholtz ODE
     `4 * t * deriv (deriv sincSq) t + 6 * deriv sincSq t + sincSq t = 0` for all `t : ℝ`.
2. **Exact `d`-Dimensional & 3D Radial Laplacian** (`laplacian_radial_sq_euc`,
   `laplacian_radial_sq_euc3`, `laplacian_sincSq_radial`, `fderiv_sincSq_radial_eq_zero`):
   proves `Δ[sincSq (k^2 * ‖·‖^2)](x) + k^2 * sincSq (k^2 * ‖x‖^2) = 0` everywhere on `Euc 3`
   and vanishing full gradient on `Metric.sphere 0 1` whenever `Real.sin k = k * Real.cos k`.
3. **Certified First Positive Root of `tan k = k`** (`exists_tan_eq_self_root`):
   using a rigorously bounded Taylor truncation of `k * cos k - sin k` at `k = 449/100` and
   `k = 450/100` together with the Intermediate Value Theorem and `π < 4.49 < 4.50 < 2π`, proves
   `∃ k ∈ Set.Ioo (449 / 100) (450 / 100), Real.sin k = k * Real.cos k ∧ sincSq (k ^ 2) ≠ 0`.
4. **Unconditional 3D Unit-Ball Witnesses**:
   - `unitBall_isC2Domain` (for every `d ≥ 2`) and `unitBall3D_isC2Domain`,
   - `unitBall3D_isSchifferOverdetermined`,
   - `unitBall3D_not_pompeiu` (via `target5_forward_convex` + `unitBall3D_isSchifferOverdetermined`).

## References
- L. C. Evans, *Partial Differential Equations* (2nd ed., AMS, 2010), §2.2.
- G. B. Folland, *Introduction to Partial Differential Equations* (2nd ed., Princeton, 1995).
- L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  Ann. Inst. Fourier 23(3) (1973), 125–154.
- C. A. Berenstein, *An inverse spectral theorem and its relation to the Pompeiu problem*,
  J. Analyse Math. 37 (1980), 128–144.
- J. Guo, *Convex counterexamples to the Schiffer and Pompeiu conjectures in dimensions two to
  eighteen*, `arXiv:2609.35419` (Sep 2026).
- D. Pompeiu, *Sur certains systèmes d'équations linéaires et sur une propriété intégrale des
  fonctions de plusieurs variables*, C. R. Acad. Sci. Paris 188 (1929), 1138–1139.
- L. Chakalov, *Sur un problème de D. Pompeiu*, Annuaire Univ. Sofia Fac. Phys.-Math. 40 (1944),
  1–14.

All theorems in this module are proved with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
and ZERO custom `axiom`s.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Part I: All-Dimensional Convex-Domain Green's Second Identity & Target 5 Forward (`∀ d ≥ 1`) -/

section ConvexSlice1D

/--
**1D Convex Open Bounded Slice Lemma (`open_bounded_convex_real_eq_Ioo`)**:
Any nonempty open, bounded, convex set `S : Set ℝ` equals the open interval
`Set.Ioo (sInf S) (sSup S)` with `sInf S < sSup S`, endpoints `sInf S, sSup S ∈ frontier S`,
and closed interval `Set.Icc (sInf S) (sSup S) ⊆ closure S`.
-/
theorem open_bounded_convex_real_eq_Ioo {S : Set ℝ}
    (hopen : IsOpen S) (hbdd : Bornology.IsBounded S) (hconv : Convex ℝ S) (hne : S.Nonempty) :
    sInf S < sSup S ∧
    S = Set.Ioo (sInf S) (sSup S) ∧
    sInf S ∈ frontier S ∧
    sSup S ∈ frontier S ∧
    Set.Icc (sInf S) (sSup S) ⊆ closure S := by
  have hbelow : BddBelow S := hbdd.bddBelow
  have habove : BddAbove S := hbdd.bddAbove
  rcases hne with ⟨t₀, ht₀⟩
  rcases Metric.isOpen_iff.mp hopen t₀ ht₀ with ⟨ε, hε_pos, hε_sub⟩
  have hminus_mem : t₀ - ε / 2 ∈ S := by
    refine hε_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hplus_mem : t₀ + ε / 2 ∈ S := by
    refine hε_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hinf_lt_sup : sInf S < sSup S := by
    have h1 : sInf S ≤ t₀ - ε / 2 := csInf_le hbelow hminus_mem
    have h2 : t₀ + ε / 2 ≤ sSup S := le_csSup habove hplus_mem
    linarith
  have hinf_not_mem : sInf S ∉ S := by
    intro hmem
    rcases Metric.isOpen_iff.mp hopen (sInf S) hmem with ⟨δ, hδ_pos, hδ_sub⟩
    have hlt_mem : sInf S - δ / 2 ∈ S := by
      refine hδ_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hle : sInf S ≤ sInf S - δ / 2 := csInf_le hbelow hlt_mem
    linarith
  have hsup_not_mem : sSup S ∉ S := by
    intro hmem
    rcases Metric.isOpen_iff.mp hopen (sSup S) hmem with ⟨δ, hδ_pos, hδ_sub⟩
    have hgt_mem : sSup S + δ / 2 ∈ S := by
      refine hδ_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hle : sSup S + δ / 2 ≤ sSup S := le_csSup habove hgt_mem
    linarith
  have hSeq : S = Set.Ioo (sInf S) (sSup S) := by
    ext t
    simp only [Set.mem_Ioo]
    constructor
    · intro ht
      have h1 : sInf S ≤ t := csInf_le hbelow ht
      have h2 : t ≤ sSup S := le_csSup habove ht
      refine ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩
      · intro heq; exact hinf_not_mem (heq ▸ ht)
      · intro heq; exact hsup_not_mem (heq ▸ ht)
    · rintro ⟨ht1, ht2⟩
      rcases exists_lt_of_csInf_lt ⟨t₀, ht₀⟩ ht1 with ⟨t₁, ht₁_mem, ht₁_lt⟩
      rcases exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ ht2 with ⟨t₂, ht₂_mem, ht₂_gt⟩
      exact hconv.ordConnected.out ht₁_mem ht₂_mem ⟨ht₁_lt.le, ht₂_gt.le⟩
  have hcl : closure S = Set.Icc (sInf S) (sSup S) := by
    conv_lhs => rw [hSeq]
    exact closure_Ioo (ne_of_lt hinf_lt_sup)
  have hfr_inf : sInf S ∈ frontier S := by
    rw [frontier, hopen.interior_eq, hcl]
    exact ⟨Set.left_mem_Icc.mpr hinf_lt_sup.le, hinf_not_mem⟩
  have hfr_sup : sSup S ∈ frontier S := by
    rw [frontier, hopen.interior_eq, hcl]
    exact ⟨Set.right_mem_Icc.mpr hinf_lt_sup.le, hsup_not_mem⟩
  exact ⟨hinf_lt_sup, hSeq, hfr_inf, hfr_sup, hcl.symm.subset⟩

/--
Dichotomy for any open, bounded, convex set `S : Set ℝ`: either `S = ∅` or
`S = Set.Ioo (sInf S) (sSup S)` with `sInf S < sSup S`, boundary endpoints, and closed interval in
`closure S`.
-/
theorem open_bounded_convex_real_empty_or_Ioo {S : Set ℝ}
    (hopen : IsOpen S) (hbdd : Bornology.IsBounded S) (hconv : Convex ℝ S) :
    S = ∅ ∨
      (sInf S < sSup S ∧
        S = Set.Ioo (sInf S) (sSup S) ∧
        sInf S ∈ frontier S ∧
        sSup S ∈ frontier S ∧
        Set.Icc (sInf S) (sSup S) ⊆ closure S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (open_bounded_convex_real_eq_Ioo hopen hbdd hconv hne)

/-- Axis-aligned line `t ↦ update x' i t` embedded in `Euc d`. -/
noncomputable def coordLine {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) (t : ℝ) : Euc d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (Function.update x' i t)

/-- 1D coordinate slice `{t : ℝ | update x' i t ∈ Ω}` of `Ω ⊆ Euc d` along axis `i`. -/
def sliceSet {d : ℕ} (Ω : Set (Euc d)) (i : Fin d) (x' : Fin d → ℝ) : Set ℝ :=
  {t : ℝ | coordLine i x' t ∈ Ω}

lemma coordLine_eq_add_smul {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) (t : ℝ) :
    coordLine i x' t =
      coordLine i x' 0 + t • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change Function.update x' i t j =
    Function.update x' i 0 j + t * (EuclideanSpace.single i (1 : ℝ)) j
  by_cases hji : j = i
  · subst hji
    simp [EuclideanSpace.single_apply]
  · simp [Function.update_of_ne hji, EuclideanSpace.single_apply, hji]

lemma continuous_coordLine {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) :
    Continuous (coordLine i x') := by
  have hfun : coordLine i x' =
      fun t : ℝ => coordLine i x' 0 + t • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    exact coordLine_eq_add_smul i x' t
  rw [hfun]
  exact continuous_const.add (continuous_id.smul continuous_const)

lemma hasDerivAt_coordLine {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (coordLine i x') (EuclideanSpace.single i (1 : ℝ)) t := by
  have hfun : coordLine i x' =
      fun s : ℝ => coordLine i x' 0 + s • EuclideanSpace.single i (1 : ℝ) := by
    funext s
    exact coordLine_eq_add_smul i x' s
  rw [hfun]
  simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
    (coordLine i x' 0)

/-- Any axis-aligned 1D slice of an open set `Ω ⊆ Euc d` is open in `ℝ`. -/
theorem sliceSet_isOpen {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    (i : Fin d) (x' : Fin d → ℝ) :
    IsOpen (sliceSet Ω i x') :=
  hopen.preimage (continuous_coordLine i x')

private lemma abs_coord_le_norm {d : ℕ} (x : Euc d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    have h1 := Finset.single_le_sum (f := fun j : Fin d => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] at hsqrt

/-- Any axis-aligned 1D slice of a bounded set `Ω ⊆ Euc d` is bounded in `ℝ`. -/
theorem sliceSet_isBounded {d : ℕ} {Ω : Set (Euc d)} (hbdd : Bornology.IsBounded Ω)
    (i : Fin d) (x' : Fin d → ℝ) :
    Bornology.IsBounded (sliceSet Ω i x') := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp hbdd with ⟨R, hR⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨R, fun t ht => ?_⟩
  have hmem : coordLine i x' t ∈ Metric.closedBall (0 : Euc d) R := hR ht
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  have hcoord : |(coordLine i x' t) i| ≤ ‖coordLine i x' t‖ :=
    abs_coord_le_norm (coordLine i x' t) i
  have hval : (coordLine i x' t) i = t := by
    change Function.update x' i t i = t
    simp
  rw [hval] at hcoord
  rw [Real.norm_eq_abs]
  exact le_trans hcoord hmem

/-- Any axis-aligned 1D slice of a convex set `Ω ⊆ Euc d` is convex in `ℝ`. -/
theorem sliceSet_convex {d : ℕ} {Ω : Set (Euc d)} (hconv : Convex ℝ Ω)
    (i : Fin d) (x' : Fin d → ℝ) :
    Convex ℝ (sliceSet Ω i x') := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  change coordLine i x' (a * t₁ + b * t₂) ∈ Ω
  have haff : coordLine i x' (a * t₁ + b * t₂) =
      a • coordLine i x' t₁ + b • coordLine i x' t₂ := by
    ext j
    change Function.update x' i (a * t₁ + b * t₂) j =
      a * Function.update x' i t₁ j + b * Function.update x' i t₂ j
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]
      calc
        x' j = (a + b) * x' j := by rw [hab, one_mul]
        _ = a * x' j + b * x' j := by ring
  rw [haff]
  exact hconv ht₁ ht₂ ha hb hab

/-- Slice closure points map into `closure Ω` along `coordLine i x'`. -/
theorem coordLine_mem_closure_of_mem_closure_sliceSet {d : ℕ} {Ω : Set (Euc d)}
    (i : Fin d) (x' : Fin d → ℝ) {t : ℝ} (ht : t ∈ closure (sliceSet Ω i x')) :
    coordLine i x' t ∈ closure Ω := by
  have h1 : coordLine i x' t ∈ closure (coordLine i x' '' sliceSet Ω i x') :=
    image_closure_subset_closure_image (continuous_coordLine i x') ⟨t, ht, rfl⟩
  have hsub : coordLine i x' '' sliceSet Ω i x' ⊆ Ω := by
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  exact closure_mono hsub h1

/-- Slice boundary points map into `frontier Ω` along `coordLine i x'` whenever `Ω` is open. -/
theorem coordLine_mem_frontier_of_mem_frontier_sliceSet {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (i : Fin d) (x' : Fin d → ℝ) {t : ℝ}
    (ht : t ∈ frontier (sliceSet Ω i x')) :
    coordLine i x' t ∈ frontier Ω := by
  rw [frontier, hopen.interior_eq]
  rw [frontier, (sliceSet_isOpen hopen i x').interior_eq] at ht
  exact ⟨coordLine_mem_closure_of_mem_closure_sliceSet i x' ht.1, ht.2⟩

/--
**1D Green's Second Identity on `[a, b]` for `C⁰([a, b]) ∩ C²((a, b))` (`green_second_1d_Ioo`)**:
Extends `green_second_1d` to functions that are only `C²` on the open interval `(a, b)` with
continuous values and first derivatives up to the closed interval `[a, b]` (handling functions
defined via `ContDiffOn ℝ 2 u (closure Ω)` without requiring differentiability outside `[a, b]`).
-/
theorem green_second_1d_Ioo {a b : ℝ} (hab : a ≤ b) {u u' u'' v v' v'' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu'_cont : ContinuousOn u' (Set.Icc a b))
    (hv_cont : ContinuousOn v (Set.Icc a b))
    (hv'_cont : ContinuousOn v' (Set.Icc a b))
    (hu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Set.Ioo a b, HasDerivAt u' (u'' t) t)
    (hv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ Set.Ioo a b, HasDerivAt v' (v'' t) t)
    (hint : IntervalIntegrable (fun t => u t * v'' t - v t * u'' t) volume a b) :
    ∫ t in a..b, (u t * v'' t - v t * u'' t) =
      (u b * v' b - v b * u' b) - (u a * v' a - v a * u' a) := by
  have hG_cont : ContinuousOn (fun s => u s * v' s - v s * u' s) (Set.Icc a b) :=
    (hu_cont.mul hv'_cont).sub (hv_cont.mul hu'_cont)
  have hG_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => u s * v' s - v s * u' s) (u t * v'' t - v t * u'' t) t := by
    intro t ht
    have h1 := ((hu t ht).mul (hv' t ht)).sub ((hv t ht).mul (hu' t ht))
    convert h1 using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hG_cont hG_deriv hint

end ConvexSlice1D

section AllDimConvexGreen

/-- First partial derivative `∂_{x_i} f(x)` on `Euc d` via Mathlib `fderiv`. -/
noncomputable def eucPartial1 {d : ℕ} (i : Fin d) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Second partial derivative `∂_{x_i}^2 f(x)` on `Euc d` via Mathlib `fderiv`. -/
noncomputable def eucPartial2 {d : ℕ} (i : Fin d) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ (eucPartial1 i f) x (EuclideanSpace.single i (1 : ℝ))

private lemma contDiff_eucPartial1 {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    ContDiff ℝ 1 (eucPartial1 i f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd

private lemma continuous_eucPartial2 {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (eucPartial2 i f) := by
  have h1 : ContDiff ℝ 1 (eucPartial1 i f) := contDiff_eucPartial1 hf i
  have hfd : Continuous (fderiv ℝ (eucPartial1 i f)) := h1.continuous_fderiv (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp hfd

private lemma continuous_laplacian_euc {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) := by
  have heq : laplacian f = fun x => ∑ i : Fin d, eucPartial2 i f x := by
    ext x
    rfl
  rw [heq]
  exact continuous_finset_sum Finset.univ fun i _ => continuous_eucPartial2 hf i

private lemma integrableOn_of_continuousOn_closure {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {F : Euc d → ℝ}
    (hF : ContinuousOn F (closure Ω)) :
    IntegrableOn F Ω volume := by
  have hcomp : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  exact (hF.integrableOn_compact hcomp).mono_set subset_closure

private noncomputable def eucSplitEquiv {n : ℕ} (i : Fin (n + 1)) :
    Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin (n + 1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

private lemma measurePreserving_eucSplitEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (eucSplitEquiv i) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin (n + 1))) volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (n + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  exact h2.comp h1

private lemma eucSplitEquiv_symm_eq_coordLine {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    (eucSplitEquiv i).symm (t, y) =
      coordLine i (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) t := by
  ext j
  change (i.insertNth (α := fun _ => ℝ) t y) j =
    Function.update (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) i t j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp
  · intro k
    simp [Function.update_of_ne (i.succAbove_ne k)]

private lemma setIntegral_eq_prod_indicator_split {n : ℕ} (i : Fin (n + 1))
    {Ω : Set (Euc (n + 1))} (hopen : IsOpen Ω) (F : Euc (n + 1) → ℝ) :
    ∫ x in Ω, F x =
      ∫ p : ℝ × (Fin n → ℝ),
        ((eucSplitEquiv i).symm ⁻¹' Ω).indicator (fun q => F ((eucSplitEquiv i).symm q)) p
        ∂(volume.prod volume) := by
  let e := eucSplitEquiv i
  have hmp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_eucSplitEquiv i
  have hpre_meas : MeasurableSet (e.symm ⁻¹' Ω) := e.symm.measurable hopen.measurableSet
  have himg_eq : e '' Ω = e.symm ⁻¹' Ω := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [e.symm_apply_apply] using hx
    · intro hp
      exact ⟨e.symm p, hp, e.apply_symm_apply p⟩
  have hpull :
      ∫ p in e.symm ⁻¹' Ω, F (e.symm p) ∂(volume.prod volume) = ∫ x in Ω, F x := by
    rw [← himg_eq]
    have h := hmp.setIntegral_image_emb e.measurableEmbedding (fun p => F (e.symm p)) Ω
    simpa [e.symm_apply_apply] using h
  rw [← hpull, integral_indicator hpre_meas]

private lemma integrable_prod_indicator_split {n : ℕ} (i : Fin (n + 1))
    {Ω : Set (Euc (n + 1))} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {F : Euc (n + 1) → ℝ} (hF : ContinuousOn F (closure Ω)) :
    Integrable
      (((eucSplitEquiv i).symm ⁻¹' Ω).indicator (fun q => F ((eucSplitEquiv i).symm q)))
      (volume.prod volume) := by
  let e := eucSplitEquiv i
  have hmp_inv : MeasurePreserving e.symm (volume.prod volume) volume :=
    (measurePreserving_eucSplitEquiv i).symm e
  have hpre_meas : MeasurableSet (e.symm ⁻¹' Ω) := e.symm.measurable hopen.measurableSet
  rw [integrable_indicator_iff hpre_meas]
  exact (hmp_inv.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
    (integrableOn_of_continuousOn_closure hbdd hF)

/--
**Coordinate-Wise Convex Green's Second Identity (`convex_coord_green_second_zero`)**:
For any open, bounded, convex domain `Ω ⊆ Euc d`, any `u ∈ C²(closure Ω)` satisfying `u = 1` and
`HasFDerivWithinAt u 0 (closure Ω) x` on `frontier Ω`, any globally `C²` test function
`w : Euc d → ℝ`, and every coordinate axis `i : Fin d`:
`∫ x in Ω, ((u x - 1) * ∂_i² w x - w x * ∂_i² u x) = 0`.
-/
theorem convex_coord_green_second_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (u w : Euc d → ℝ)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_val : ∀ x ∈ frontier Ω, u x = 1)
    (hu_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (hw : ContDiff ℝ 2 w)
    (i : Fin d) :
    ∫ x in Ω, ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    let S : Set (Euc (n + 1)) := closure Ω
    have hS_uniq : UniqueDiffOn ℝ S :=
      uniqueDiffOn_convex hconv.closure ⟨x₀, interior_maximal subset_closure hopen hx₀⟩
    let p1W : Euc (n + 1) → ℝ :=
      fun x => fderivWithin ℝ u S x (EuclideanSpace.single i (1 : ℝ))
    let p2W : Euc (n + 1) → ℝ :=
      fun x => fderivWithin ℝ p1W S x (EuclideanSpace.single i (1 : ℝ))
    have hp1W_c1 : ContDiffOn ℝ 1 p1W S := by
      have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ u S) S :=
        hu.fderivWithin hS_uniq (m := 1) (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
        hfd
    have hp2W_cont : ContinuousOn p2W S := by
      have hfd : ContinuousOn (fderivWithin ℝ p1W S) S :=
        hp1W_c1.continuousOn_fderivWithin hS_uniq (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        hfd
    have hp1W_eq_open : ∀ x ∈ Ω, p1W x = eucPartial1 i u x := by
      intro x hx
      have hmem : S ∈ 𝓝 x := Filter.mem_of_superset (hopen.mem_nhds hx) subset_closure
      simp only [p1W, eucPartial1, fderivWithin_of_mem_nhds hmem]
    have hp2W_eq_open : ∀ x ∈ Ω, p2W x = eucPartial2 i u x := by
      intro x hx
      have hmem : S ∈ 𝓝 x := Filter.mem_of_superset (hopen.mem_nhds hx) subset_closure
      have hev : p1W =ᶠ[𝓝 x] eucPartial1 i u := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact hp1W_eq_open y hy
      simp only [p2W, eucPartial2, fderivWithin_of_mem_nhds hmem, hev.fderiv_eq]
    have hu_diff_open : ∀ x ∈ Ω, DifferentiableAt ℝ u x := by
      intro x hx
      have hmem : S ∈ 𝓝 x := Filter.mem_of_superset (hopen.mem_nhds hx) subset_closure
      exact (hu.differentiableOn (by norm_num) x (subset_closure hx)).differentiableAt hmem
    have hp1W_diff_open : ∀ x ∈ Ω, DifferentiableAt ℝ p1W x := by
      intro x hx
      have hmem : S ∈ 𝓝 x := Filter.mem_of_superset (hopen.mem_nhds hx) subset_closure
      exact (hp1W_c1.differentiableOn (by norm_num) x (subset_closure hx)).differentiableAt hmem
    let F : Euc (n + 1) → ℝ := fun x => (u x - 1) * eucPartial2 i w x - w x * p2W x
    have hF_cont : ContinuousOn F S :=
      ((hu.continuousOn.sub continuousOn_const).mul (continuous_eucPartial2 hw i).continuousOn).sub
        (hw.continuous.continuousOn.mul hp2W_cont)
    have hcongr_F :
        ∫ x in Ω, ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) =
          ∫ x in Ω, F x := by
      refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
      dsimp only [F]
      rw [hp2W_eq_open x hx]
    rw [hcongr_F, setIntegral_eq_prod_indicator_split i hopen F]
    rw [MeasureTheory.integral_prod_symm _ (integrable_prod_indicator_split i hopen hbdd hF_cont)]
    have hslice : ∀ y : Fin n → ℝ,
        ∫ t : ℝ,
          ((eucSplitEquiv i).symm ⁻¹' Ω).indicator
            (fun q => F ((eucSplitEquiv i).symm q)) (t, y) = 0 := by
      intro y
      set x' : Fin (n + 1) → ℝ := i.insertNth (α := fun _ => ℝ) (0 : ℝ) y with hx'_def
      set sl : Set ℝ := sliceSet Ω i x' with hsl_def
      have hind_eq :
          (fun t : ℝ =>
            ((eucSplitEquiv i).symm ⁻¹' Ω).indicator
              (fun q => F ((eucSplitEquiv i).symm q)) (t, y)) =
          sl.indicator (fun t : ℝ => F (coordLine i x' t)) := by
        ext t
        have hmem_iff : (t, y) ∈ (eucSplitEquiv i).symm ⁻¹' Ω ↔ t ∈ sl := by
          simp only [Set.mem_preimage, hsl_def, sliceSet, Set.mem_setOf_eq,
            eucSplitEquiv_symm_eq_coordLine, ← hx'_def]
        by_cases ht : t ∈ sl
        · have ht' : (t, y) ∈ (eucSplitEquiv i).symm ⁻¹' Ω := hmem_iff.mpr ht
          simp only [Set.indicator, ht, ht', ↓reduceIte, eucSplitEquiv_symm_eq_coordLine, ← hx'_def]
        · have ht' : (t, y) ∉ (eucSplitEquiv i).symm ⁻¹' Ω := mt hmem_iff.mp ht
          simp only [Set.indicator, ht, ht', ↓reduceIte]
      rw [hind_eq]
      rcases open_bounded_convex_real_empty_or_Ioo
          (sliceSet_isOpen hopen i x') (sliceSet_isBounded hbdd i x') (sliceSet_convex hconv i x')
        with hsl_empty | ⟨hab, hsl_ioo, ha_fr, hb_fr, hIcc_sub⟩
      · rw [hsl_def, hsl_empty]
        simp
      · set a : ℝ := sInf sl
        set b : ℝ := sSup sl
        rw [hsl_def, hsl_ioo, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hab.le]
        have hmaps : Set.MapsTo (coordLine i x') (Set.Icc a b) S := fun t ht =>
          coordLine_mem_closure_of_mem_closure_sliceSet i x' (hIcc_sub ht)
        have hline_cont : Continuous (coordLine i x') := continuous_coordLine i x'
        let us : ℝ → ℝ := fun t => u (coordLine i x' t) - 1
        let us' : ℝ → ℝ := fun t => p1W (coordLine i x' t)
        let us'' : ℝ → ℝ := fun t => p2W (coordLine i x' t)
        let ws : ℝ → ℝ := fun t => w (coordLine i x' t)
        let ws' : ℝ → ℝ := fun t => eucPartial1 i w (coordLine i x' t)
        let ws'' : ℝ → ℝ := fun t => eucPartial2 i w (coordLine i x' t)
        have hus_cont : ContinuousOn us (Set.Icc a b) :=
          (hu.continuousOn.comp hline_cont.continuousOn hmaps).sub continuousOn_const
        have hus'_cont : ContinuousOn us' (Set.Icc a b) :=
          hp1W_c1.continuousOn.comp hline_cont.continuousOn hmaps
        have hws_cont : ContinuousOn ws (Set.Icc a b) :=
          (hw.continuous.comp hline_cont).continuousOn
        have hws'_cont : ContinuousOn ws' (Set.Icc a b) :=
          ((contDiff_eucPartial1 hw i).continuous.comp hline_cont).continuousOn
        have hus_d : ∀ t ∈ Set.Ioo a b, HasDerivAt us (us' t) t := by
          intro t ht
          have hmem_Ω : coordLine i x' t ∈ Ω := by
            have : t ∈ sliceSet Ω i x' := hsl_ioo.symm ▸ ht
            exact this
          have h1 := ((hu_diff_open _ hmem_Ω).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_coordLine i x' t)).sub_const 1
          simpa [us, us', hp1W_eq_open _ hmem_Ω, eucPartial1] using h1
        have hus'_d : ∀ t ∈ Set.Ioo a b, HasDerivAt us' (us'' t) t := by
          intro t ht
          have hmem_Ω : coordLine i x' t ∈ Ω := by
            have : t ∈ sliceSet Ω i x' := hsl_ioo.symm ▸ ht
            exact this
          have hmem_S : S ∈ 𝓝 (coordLine i x' t) :=
            Filter.mem_of_superset (hopen.mem_nhds hmem_Ω) subset_closure
          have h1 := (hp1W_diff_open _ hmem_Ω).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_coordLine i x' t)
          simpa [us', us'', p2W, fderivWithin_of_mem_nhds hmem_S] using h1
        have hws_d : ∀ t ∈ Set.Ioo a b, HasDerivAt ws (ws' t) t := fun t _ =>
          (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_coordLine i x' t)
        have hws'_d : ∀ t ∈ Set.Ioo a b, HasDerivAt ws' (ws'' t) t := fun t _ =>
          ((contDiff_eucPartial1 hw i).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
            (hasDerivAt_coordLine i x' t)
        have hint_1d : IntervalIntegrable (fun t => us t * ws'' t - ws t * us'' t) volume a b := by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le hab.le]
          exact hF_cont.comp hline_cont.continuousOn hmaps
        have hgreen1d := green_second_1d_Ioo hab.le hus_cont hus'_cont hws_cont hws'_cont
          hus_d hus'_d hws_d hws'_d hint_1d
        have hpa_fr : coordLine i x' a ∈ frontier Ω :=
          coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i x' ha_fr
        have hpb_fr : coordLine i x' b ∈ frontier Ω :=
          coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i x' hb_fr
        have hus_a : us a = 0 := by simp [us, hu_val _ hpa_fr]
        have hus_b : us b = 0 := by simp [us, hu_val _ hpb_fr]
        have hus'_a : us' a = 0 := by
          have hfd := (hu_grad _ hpa_fr).fderivWithin (hS_uniq _ (frontier_subset_closure hpa_fr))
          simp [us', p1W, S, hfd]
        have hus'_b : us' b = 0 := by
          have hfd := (hu_grad _ hpb_fr).fderivWithin (hS_uniq _ (frontier_subset_closure hpb_fr))
          simp [us', p1W, S, hfd]
        change ∫ t in a..b, (us t * ws'' t - ws t * us'' t) = 0
        rw [hgreen1d, hus_a, hus_b, hus'_a, hus'_b]
        ring
    simp [hslice]

/--
**All-Dimensional Convex-Domain Green's Second Identity (`convex_satisfiesGreenSecondId`)**:
Every open, bounded, convex set `Ω ⊆ Euc d` in any dimension `d : ℕ` satisfies
`SatisfiesGreenSecondId Ω`:
for all `u ∈ C²(closure Ω)` with `u = 1` and `HasFDerivWithinAt u 0 (closure Ω) x` on `frontier Ω`
and all `w ∈ C²(Euc d)`,
`∫ x in Ω, (u x * laplacian w x - w x * laplacian u x) = ∫ x in Ω, laplacian w x`.
-/
theorem convex_satisfiesGreenSecondId {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) :
    SatisfiesGreenSecondId Ω := by
  intro u w hu hu_val hu_grad hw
  cases d with
  | zero =>
    have hlap : ∀ (f : Euc 0 → ℝ) (x : Euc 0), laplacian f x = 0 := fun f x => by
      simp [laplacian]
    simp [hlap]
  | succ n =>
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    let S : Set (Euc (n + 1)) := closure Ω
    have hS_uniq : UniqueDiffOn ℝ S :=
      uniqueDiffOn_convex hconv.closure ⟨x₀, interior_maximal subset_closure hopen hx₀⟩
    let p1W : Fin (n + 1) → Euc (n + 1) → ℝ :=
      fun i x => fderivWithin ℝ u S x (EuclideanSpace.single i (1 : ℝ))
    let p2W : Fin (n + 1) → Euc (n + 1) → ℝ :=
      fun i x => fderivWithin ℝ (p1W i) S x (EuclideanSpace.single i (1 : ℝ))
    have hp1W_c1 : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 (p1W i) S := fun i => by
      have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ u S) S :=
        hu.fderivWithin hS_uniq (m := 1) (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
        hfd
    have hp2W_cont : ∀ i : Fin (n + 1), ContinuousOn (p2W i) S := fun i => by
      have hfd : ContinuousOn (fderivWithin ℝ (p1W i) S) S :=
        (hp1W_c1 i).continuousOn_fderivWithin hS_uniq (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp_continuousOn
        hfd
    have hp1W_eq_open : ∀ i : Fin (n + 1), ∀ x ∈ Ω, p1W i x = eucPartial1 i u x := fun i x hx => by
      have hmem : S ∈ 𝓝 x := Filter.mem_of_superset (hopen.mem_nhds hx) subset_closure
      simp only [p1W, eucPartial1, fderivWithin_of_mem_nhds hmem]
    have hp2W_eq_open : ∀ i : Fin (n + 1), ∀ x ∈ Ω, p2W i x = eucPartial2 i u x := fun i x hx => by
      have hmem : S ∈ 𝓝 x := Filter.mem_of_superset (hopen.mem_nhds hx) subset_closure
      have hev : p1W i =ᶠ[𝓝 x] eucPartial1 i u := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact hp1W_eq_open i y hy
      simp only [p2W, eucPartial2, fderivWithin_of_mem_nhds hmem, hev.fderiv_eq]
    have hcoord_int : ∀ i : Fin (n + 1),
        IntegrableOn (fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) Ω volume := by
      intro i
      have hcontW : ContinuousOn (fun x => (u x - 1) * eucPartial2 i w x - w x * p2W i x) S :=
        ((hu.continuousOn.sub continuousOn_const).mul (continuous_eucPartial2 hw i).continuousOn).sub
          (hw.continuous.continuousOn.mul (hp2W_cont i))
      refine (integrableOn_of_continuousOn_closure hbdd hcontW).congr_fun (fun x hx => ?_)
        hopen.measurableSet
      rw [hp2W_eq_open i x hx]
    have hsum_zero :
        ∫ x in Ω, (∑ i : Fin (n + 1),
          ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x)) = 0 := by
      rw [integral_finset_sum Finset.univ fun i _ => hcoord_int i]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact convex_coord_green_second_zero hopen hbdd hconv u w hu hu_val hu_grad hw i
    have hcongr :
        ∫ x in Ω, (∑ i : Fin (n + 1),
          ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x)) =
        ∫ x in Ω, ((u x * laplacian w x - w x * laplacian u x) - laplacian w x) := by
      refine setIntegral_congr_fun hopen.measurableSet fun x _ => ?_
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (u x - 1) * laplacian w x - w x * laplacian u x = _
      ring
    rw [hcongr] at hsum_zero
    have hint_lhs : IntegrableOn (fun x => u x * laplacian w x - w x * laplacian u x) Ω volume := by
      have hcontW : ContinuousOn
          (fun x => u x * laplacian w x - w x * ∑ i : Fin (n + 1), p2W i x) S :=
        (hu.continuousOn.mul (continuous_laplacian_euc hw).continuousOn).sub
          (hw.continuous.continuousOn.mul (continuousOn_finset_sum Finset.univ fun i _ => hp2W_cont i))
      refine (integrableOn_of_continuousOn_closure hbdd hcontW).congr_fun (fun x hx => ?_)
        hopen.measurableSet
      have hlap_u : laplacian u x = ∑ i : Fin (n + 1), p2W i x := by
        unfold laplacian
        refine Finset.sum_congr rfl fun i _ => (hp2W_eq_open i x hx).symm
      rw [hlap_u]
    have hint_rhs : IntegrableOn (fun x => laplacian w x) Ω volume :=
      integrableOn_of_continuousOn_closure hbdd (continuous_laplacian_euc hw).continuousOn
    rw [integral_sub hint_lhs hint_rhs] at hsum_zero
    linarith

/--
**All-Dimensional Euclidean Ball Green's Second Identity (`ball_satisfiesGreenSecondId`)**:
Every open Euclidean ball `Metric.ball c r ⊆ Euc d` in any dimension `d : ℕ` satisfies
`SatisfiesGreenSecondId (Metric.ball c r)`.
-/
theorem ball_satisfiesGreenSecondId {d : ℕ} (c : Euc d) (r : ℝ) :
    SatisfiesGreenSecondId (Metric.ball c r) :=
  convex_satisfiesGreenSecondId Metric.isOpen_ball Metric.isBounded_ball (convex_ball c r)

/--
**Target 5 Forward Direction on Every Convex Domain in Every Dimension `d ≥ 1`
(`target5_forward_convex`)**:
For every dimension `d ≥ 1` and every open, bounded, convex set `Ω ⊆ Euc d`, if `Ω` admits a
solution `(u, μ)` to the Schiffer overdetermined Neumann problem (`IsSchifferOverdetermined Ω u μ`),
then `Ω` unconditionally fails the Pompeiu property (`¬ HasPompeiuProperty Ω`).
-/
theorem target5_forward_convex {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) :
    (∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ) →
      ¬ HasPompeiuProperty Ω := by
  rintro ⟨u, μ, hsch⟩
  exact schiffer_implies_not_pompeiu_of_green hd hsch
    (convex_satisfiesGreenSecondId hopen hbdd hconv)

end AllDimConvexGreen

/-! ## Part II: Complete Unconditional 3D Unit-Ball Schiffer & Non-Pompeiu Witness (`d = 3`) -/

section EntireSphericalBesselSeries

private lemma norm_ofScalars_real_le' (c : ℕ → ℝ) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℝ c n‖ ≤ ‖c n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (c n)) fun m => ?_
  change ‖c n • (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ m)‖ ≤ ‖c n‖ * ∏ i : Fin n, ‖m i‖
  rw [norm_smul, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have hprod : ‖∏ i : Fin n, m i‖ = ∏ i : Fin n, ‖m i‖ := norm_prod _ _
  rw [hprod]

private lemma summable_real_power_of_dom' (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m)) (t : ℝ) :
    Summable (fun m : ℕ => c m * t ^ m) := by
  refine Summable.of_norm ?_
  refine (hc ‖t‖ (norm_nonneg t)).congr fun m => ?_
  rw [norm_mul, norm_pow]

private lemma contDiff_real_power_series' (c : ℕ → ℝ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable (fun m : ℕ => ‖c m‖ * R ^ m)) :
    ContDiff ℝ ⊤ (fun t : ℝ => ∑' m : ℕ, c m * t ^ m) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    refine p.le_radius_of_summable ?_
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg m))
      (fun m => mul_le_mul_of_nonneg_right (norm_ofScalars_real_le' c m) (pow_nonneg r.coe_nonneg m))
      (hc r r.coe_nonneg)
  have hfps : HasFPowerSeriesOnBall (fun t : ℝ => ∑' m : ℕ, c m * t ^ m) p 0 ⊤ :=
    { r_le := hrad.symm.le
      r_pos := ENNReal.zero_lt_top
      hasSum := fun {y} _ => by
        have hs : HasSum (fun m : ℕ => c m * y ^ m) (∑' m : ℕ, c m * y ^ m) :=
          (summable_real_power_of_dom' c hc y).hasSum
        rw [zero_add]
        refine hs.congr_fun fun m => ?_
        simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hball_univ : EMetric.ball (0 : ℝ) ⊤ = Set.univ := by
    ext y
    simp [EMetric.mem_ball, edist_lt_top]
  have hanal : AnalyticOnNhd ℝ (fun t : ℝ => ∑' m : ℕ, c m * t ^ m) Set.univ := by
    simpa [hball_univ] using hfps.analyticOnNhd
  exact hanal.contDiff

private lemma hasDerivAt_real_power_series' (c : ℕ → ℝ)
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
      (summable_real_power_of_dom' c hc t).hasSum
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
      summable_real_power_of_dom' (fun m => ((m + 1 : ℕ) : ℝ) * c (m + 1)) hc' t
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

/-- Coefficient `(-1)^m / (2m + 1)!` of the entire 3D spherical-Bessel power series `sincSq`. -/
noncomputable def sincSqCoeff (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)

/--
Entire 3D spherical-Bessel radial profile
`sincSq t = ∑' m : ℕ, ((-1 : ℝ) ^ m / ((2 * m + 1).factorial : ℝ)) * t ^ m`,
satisfying `r * sincSq (r ^ 2) = Real.sin r` everywhere without singularity at `r = 0`.
-/
noncomputable def sincSq (t : ℝ) : ℝ :=
  ∑' m : ℕ, sincSqCoeff m * t ^ m

private noncomputable def sincSqDerivCoeff (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * sincSqCoeff (m + 1)

private lemma abs_sincSqCoeff_le (m : ℕ) :
    ‖sincSqCoeff m‖ ≤ 1 / (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_le : (m.factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hden_pos : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) := lt_of_lt_of_le hm_pos hfac_le
  rw [sincSqCoeff, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left zero_le_one hm_pos hfac_le

private lemma abs_sincSqDerivCoeff_le (m : ℕ) :
    ‖sincSqDerivCoeff m‖ ≤ 1 / (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hfac_nat : (m + 1) * m.factorial ≤ (2 * (m + 1) + 1).factorial := by
    have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : m.factorial ≤ (2 * m + 1).factorial := Nat.factorial_le (by omega)
    have h3 : (m + 1) * m.factorial ≤ (2 * m + 2) * (2 * m + 1).factorial :=
      Nat.mul_le_mul (by omega) h2
    calc
      (m + 1) * m.factorial ≤ (2 * m + 2) * (2 * m + 1).factorial := h3
      _ ≤ (2 * m + 2 + 1) * ((2 * m + 2) * (2 * m + 1).factorial) :=
          Nat.le_mul_of_pos_left _ (by omega)
  have hfac_real : ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) ≤ ((2 * (m + 1) + 1).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hden_pos : (0 : ℝ) < ((2 * (m + 1) + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [sincSqDerivCoeff, sincSqCoeff, Real.norm_eq_abs, abs_mul, abs_of_pos hm1_pos, abs_div,
    abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos, mul_one_div,
    div_le_div_iff₀ hden_pos hm_pos]
  linarith

private lemma abs_sincSqDeriv2Coeff_le (m : ℕ) :
    ‖((m + 1 : ℕ) : ℝ) * sincSqDerivCoeff (m + 1)‖ ≤ 1 / (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hfac_nat : (m + 1) * (m + 2) * m.factorial ≤ (2 * (m + 2) + 1).factorial := by
    have h1 : 2 * (m + 2) + 1 = (2 * m + 4) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    have h2 : m.factorial ≤ (2 * m + 3).factorial := Nat.factorial_le (by omega)
    have h3 : (m + 1) * (m + 2) ≤ (2 * m + 4 + 1) * (2 * m + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc
      (m + 1) * (m + 2) * m.factorial
          ≤ (2 * m + 4 + 1) * (2 * m + 4) * (2 * m + 3).factorial := Nat.mul_le_mul h3 h2
      _ = (2 * m + 4 + 1) * ((2 * m + 4) * (2 * m + 3).factorial) := by ring
  have hfac_real :
      ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * (m.factorial : ℝ) ≤
        ((2 * (m + 2) + 1).factorial : ℝ) := by
    exact_mod_cast hfac_nat
  have hden_pos : (0 : ℝ) < ((2 * (m + 2) + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hidx : m + 1 + 1 = m + 2 := rfl
  rw [sincSqDerivCoeff, sincSqCoeff, hidx, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos hm1_pos, abs_of_pos hm2_pos, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hden_pos, ← mul_assoc, mul_one_div, div_le_div_iff₀ hden_pos hm_pos]
  linarith

private lemma summable_sincSqCoeff_dom (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => ‖sincSqCoeff m‖ * R ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR m))
    (fun m => ?_) (Real.summable_pow_div_factorial R)
  have h := mul_le_mul_of_nonneg_right (abs_sincSqCoeff_le m) (pow_nonneg hR m)
  simpa [one_div, div_eq_inv_mul] using h

private lemma summable_sincSqDerivCoeff_dom (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => ‖sincSqDerivCoeff m‖ * R ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR m))
    (fun m => ?_) (Real.summable_pow_div_factorial R)
  have h := mul_le_mul_of_nonneg_right (abs_sincSqDerivCoeff_le m) (pow_nonneg hR m)
  simpa [one_div, div_eq_inv_mul] using h

private lemma summable_sincSqDeriv2Coeff_dom (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ => ‖((m + 1 : ℕ) : ℝ) * sincSqDerivCoeff (m + 1)‖ * R ^ m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (pow_nonneg hR m))
    (fun m => ?_) (Real.summable_pow_div_factorial R)
  have h := mul_le_mul_of_nonneg_right (abs_sincSqDeriv2Coeff_le m) (pow_nonneg hR m)
  simpa [one_div, div_eq_inv_mul] using h

/-- `sincSq` is infinitely differentiable (`ContDiff ℝ ⊤`) on all of `ℝ`. -/
theorem contDiff_sincSq : ContDiff ℝ ⊤ sincSq :=
  contDiff_real_power_series' sincSqCoeff summable_sincSqCoeff_dom

/-- Exact evaluation identity `r * sincSq (r ^ 2) = Real.sin r` for all `r : ℝ`. -/
theorem sincSq_sq (r : ℝ) : r * sincSq (r ^ 2) = Real.sin r := by
  rw [sincSq, ← tsum_mul_left, Real.sin_eq_tsum]
  refine tsum_congr fun m => ?_
  unfold sincSqCoeff
  rw [← pow_mul, pow_succ]
  ring

/--
Exact boundary derivative equivalence for `sincSq`:
for every `r ≠ 0`, `deriv sincSq (r ^ 2) = 0 ↔ Real.sin r = r * Real.cos r`.
-/
theorem deriv_sincSq_sq_eq_zero_iff {r : ℝ} (hr : r ≠ 0) :
    deriv sincSq (r ^ 2) = 0 ↔ Real.sin r = r * Real.cos r := by
  have hfun : (fun x : ℝ => x * sincSq (x ^ 2)) = Real.sin := by
    ext x
    exact sincSq_sq x
  have h1 : HasDerivAt (fun x : ℝ => x * sincSq (x ^ 2))
      (1 * sincSq (r ^ 2) + r * (deriv sincSq (r ^ 2) * (2 * r))) r := by
    have hsinc : HasDerivAt sincSq (deriv sincSq (r ^ 2)) (r ^ 2) :=
      (contDiff_sincSq.differentiable le_top (r ^ 2)).hasDerivAt
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hcomp : HasDerivAt (fun x : ℝ => sincSq (x ^ 2)) (deriv sincSq (r ^ 2) * (2 * r)) r :=
      HasDerivAt.comp (h := fun x : ℝ => x ^ 2) r hsinc hsq
    exact (hasDerivAt_id r).mul hcomp
  have h2 : HasDerivAt Real.sin (Real.cos r) r := Real.hasDerivAt_sin r
  rw [hfun] at h1
  have heq : 1 * sincSq (r ^ 2) + r * (deriv sincSq (r ^ 2) * (2 * r)) = Real.cos r :=
    h1.unique h2
  have hmul : r * sincSq (r ^ 2) + 2 * r ^ 3 * deriv sincSq (r ^ 2) = r * Real.cos r := by
    linear_combination r * heq
  rw [sincSq_sq r] at hmul
  have hcoeff : (2 * r ^ 3 : ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hr)
  constructor
  · intro hd
    rw [hd, mul_zero, add_zero] at hmul
    exact hmul
  · intro htan
    have hzero : 2 * r ^ 3 * deriv sincSq (r ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left hcoeff

/--
**Exact Algebraic 3D Radial Helmholtz ODE (`sincSq_ode`)**:
`∀ t : ℝ, 4 * t * deriv (deriv sincSq) t + 6 * deriv sincSq t + sincSq t = 0`.
Holds globally on `ℝ` including at the origin `t = 0` with no `1/r` singularity.
-/
theorem sincSq_ode (t : ℝ) :
    4 * t * deriv (deriv sincSq) t + 6 * deriv sincSq t + sincSq t = 0 := by
  have hd1 : deriv sincSq = fun s : ℝ => ∑' m : ℕ, sincSqDerivCoeff m * s ^ m := by
    ext s
    exact (hasDerivAt_real_power_series' sincSqCoeff summable_sincSqCoeff_dom
      summable_sincSqDerivCoeff_dom s).deriv
  have hd2 : deriv (deriv sincSq) t =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * sincSqDerivCoeff (m + 1) * t ^ m := by
    rw [hd1]
    exact (hasDerivAt_real_power_series' sincSqDerivCoeff summable_sincSqDerivCoeff_dom
      summable_sincSqDeriv2Coeff_dom t).deriv
  have hsum_0 : Summable (fun m : ℕ => sincSqCoeff m * t ^ m) :=
    summable_real_power_of_dom' sincSqCoeff summable_sincSqCoeff_dom t
  have hsum_1 : Summable (fun m : ℕ => sincSqDerivCoeff m * t ^ m) :=
    summable_real_power_of_dom' sincSqDerivCoeff summable_sincSqDerivCoeff_dom t
  have hsum_2 : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * sincSqDerivCoeff (m + 1) * t ^ m) :=
    summable_real_power_of_dom' (fun m => ((m + 1 : ℕ) : ℝ) * sincSqDerivCoeff (m + 1))
      summable_sincSqDeriv2Coeff_dom t
  have hsum_term1 : Summable (fun m : ℕ => 4 * (m : ℝ) * sincSqDerivCoeff m * t ^ m) := by
    rw [← summable_nat_add_iff 1]
    have h := hsum_2.mul_left (4 * t)
    refine h.congr fun m => ?_
    rw [pow_succ]
    ring
  have hterm1 :
      4 * t * deriv (deriv sincSq) t =
        ∑' m : ℕ, 4 * (m : ℝ) * sincSqDerivCoeff m * t ^ m := by
    rw [hd2, ← tsum_mul_left]
    have h1 :
        (∑' m : ℕ, 4 * t * (((m + 1 : ℕ) : ℝ) * sincSqDerivCoeff (m + 1) * t ^ m)) =
        ∑' m : ℕ, 4 * ((m + 1 : ℕ) : ℝ) * sincSqDerivCoeff (m + 1) * t ^ (m + 1) := by
      refine tsum_congr fun m => ?_
      rw [pow_succ]
      ring
    rw [h1, tsum_eq_zero_add hsum_term1]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  have hterm2 : 6 * deriv sincSq t = ∑' m : ℕ, 6 * (sincSqDerivCoeff m * t ^ m) := by
    rw [hd1, ← tsum_mul_left]
  rw [hterm1, hterm2, sincSq, ← tsum_add hsum_term1 (hsum_1.mul_left 6),
    ← tsum_add (hsum_term1.add (hsum_1.mul_left 6)) hsum_0]
  have hzero : ∀ m : ℕ,
      4 * (m : ℝ) * sincSqDerivCoeff m * t ^ m + 6 * (sincSqDerivCoeff m * t ^ m) +
        sincSqCoeff m * t ^ m = 0 := by
    intro m
    unfold sincSqDerivCoeff sincSqCoeff
    have hfac : ((2 * (m + 1) + 1).factorial : ℝ) =
        ((2 * m + 3 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
      have hnat : (2 * (m + 1) + 1).factorial =
          (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
        have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
        rw [h1, Nat.factorial_succ, Nat.factorial_succ]
        ring
      exact_mod_cast hnat
    have hpos1 : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos2 : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by positivity
    have hpos3 : (0 : ℝ) < ((2 * m + 3 : ℕ) : ℝ) := by positivity
    rw [pow_succ (-1 : ℝ), hfac]
    push_cast
    field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
    ring
  simp [hzero]

end EntireSphericalBesselSeries

section RadialLaplacianHighDim

private lemma norm_sq_euc {d : ℕ} (x : Euc d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma inner_single_euc {d : ℕ} (x : Euc d) (i : Fin d) :
    ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [EuclideanSpace.single_apply]
  · intro j _ hji
    simp [EuclideanSpace.single_apply, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma contDiff_norm_sq_euc {d : ℕ} :
    ContDiff ℝ ⊤ (fun x : Euc d => ‖x‖ ^ 2) := by
  have heq : (fun x : Euc d => ‖x‖ ^ 2) = fun x : Euc d => ∑ i : Fin d, (x i) ^ 2 := by
    ext x
    exact norm_sq_euc x
  rw [heq]
  exact ContDiff.sum fun i _ => (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).contDiff.pow 2

private lemma hasFDerivAt_norm_sq_euc {d : ℕ} (x : Euc d) :
    HasFDerivAt (fun y : Euc d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have hfun : (fun y : Euc d => ‖y‖ ^ 2) = fun y : Euc d => ⟪y, y⟫ := by
    ext y
    exact (real_inner_self_eq_norm_sq y).symm
  rw [hfun]
  have hprod := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  convert hprod using 1
  ext v
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply, real_inner_comm v x,
    smul_eq_mul, id_eq]
  ring

private lemma hasFDerivAt_radial_sq_euc {d : ℕ} {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (k : ℝ) (x : Euc d) :
    HasFDerivAt (fun y : Euc d => g (k ^ 2 * ‖y‖ ^ 2))
      ((2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have harg : HasFDerivAt (fun y : Euc d => k ^ 2 * ‖y‖ ^ 2)
      ((2 * k ^ 2) • innerSL ℝ x) x := by
    have h := (hasFDerivAt_norm_sq_euc x).const_mul (k ^ 2)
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
**Exact `d`-Dimensional Laplacian of Radial Functions (`laplacian_radial_sq_euc`)**:
For every dimension `d : ℕ`, any `C²` profile `g : ℝ → ℝ`, any `k : ℝ`, and every `x : Euc d`
(including `x = 0`),
`laplacian (fun y => g (k^2 * ‖y‖^2)) x = k^2 * (4 * (k^2 * ‖x‖^2) * g''(k^2 * ‖x‖^2) + 2d * g'(k^2 * ‖x‖^2))`.
-/
theorem laplacian_radial_sq_euc {d : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (k : ℝ) (x : Euc d) :
    laplacian (fun y : Euc d => g (k ^ 2 * ‖y‖ ^ 2)) x =
      k ^ 2 * (4 * (k ^ 2 * ‖x‖ ^ 2) * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        (2 * (d : ℝ)) * deriv g (k ^ 2 * ‖x‖ ^ 2)) := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : ContDiff ℝ ((1 : ℕ) + 1) g := hg
  have hg'_c1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg2).2.2
  have hg'_diff : Differentiable ℝ (deriv g) := hg'_c1.differentiable (by norm_num)
  have hfirst : ∀ (i : Fin d) (y : Euc d),
      fderiv ℝ (fun z : Euc d => g (k ^ 2 * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ)) =
        (2 * k ^ 2) * (deriv g (k ^ 2 * ‖y‖ ^ 2) * y i) := by
    intro i y
    rw [(hasFDerivAt_radial_sq_euc hg_diff k y).fderiv]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply, inner_single_euc]
    ring
  have hsecond : ∀ i : Fin d,
      fderiv ℝ (fun y : Euc d =>
          fderiv ℝ (fun z : Euc d => g (k ^ 2 * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) x
        (EuclideanSpace.single i (1 : ℝ)) =
      4 * k ^ 4 * (x i) ^ 2 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2) := by
    intro i
    have hfun :
        (fun y : Euc d =>
          fderiv ℝ (fun z : Euc d => g (k ^ 2 * ‖z‖ ^ 2)) y (EuclideanSpace.single i (1 : ℝ))) =
        fun y : Euc d => (2 * k ^ 2) * (deriv g (k ^ 2 * ‖y‖ ^ 2) * y i) := by
      ext y
      exact hfirst i y
    rw [hfun]
    have hdg : HasFDerivAt (fun y : Euc d => deriv g (k ^ 2 * ‖y‖ ^ 2))
        ((2 * k ^ 2 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2)) • innerSL ℝ x) x :=
      hasFDerivAt_radial_sq_euc hg'_diff k x
    have hproj : HasFDerivAt (fun y : Euc d => y i)
        (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).hasFDerivAt
    have hprod := (hdg.mul hproj).const_mul (2 * k ^ 2)
    rw [hprod.fderiv]
    have hproj_val : (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)) i = 1
      simp [EuclideanSpace.single_apply]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul,
      innerSL_apply, inner_single_euc, hproj_val]
    ring
  unfold laplacian
  calc
    (∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ (fun z : Euc d => g (k ^ 2 * ‖z‖ ^ 2)) y
            (EuclideanSpace.single i (1 : ℝ))) x (EuclideanSpace.single i (1 : ℝ)))
        = ∑ i : Fin d,
            (4 * k ^ 4 * (x i) ^ 2 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
              2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2)) :=
          Finset.sum_congr rfl fun i _ => hsecond i
    _ = (∑ i : Fin d, 4 * k ^ 4 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) * (x i) ^ 2) +
          ∑ _i : Fin d, (2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = 4 * k ^ 4 * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) * (∑ i : Fin d, (x i) ^ 2) +
          (d : ℝ) * (2 * k ^ 2 * deriv g (k ^ 2 * ‖x‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = k ^ 2 * (4 * (k ^ 2 * ‖x‖ ^ 2) * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
          (2 * (d : ℝ)) * deriv g (k ^ 2 * ‖x‖ ^ 2)) := by
          rw [← norm_sq_euc x]
          ring

/-- Exact 3D Laplacian formula for radial functions `y ↦ g (k ^ 2 * ‖y‖ ^ 2)` on `Euc 3`. -/
theorem laplacian_radial_sq_euc3 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (k : ℝ) (x : Euc 3) :
    laplacian (fun y : Euc 3 => g (k ^ 2 * ‖y‖ ^ 2)) x =
      k ^ 2 * (4 * (k ^ 2 * ‖x‖ ^ 2) * deriv (deriv g) (k ^ 2 * ‖x‖ ^ 2) +
        6 * deriv g (k ^ 2 * ‖x‖ ^ 2)) := by
  have h := laplacian_radial_sq_euc (d := 3) hg k x
  norm_num at h
  exact h

/-- Smoothness (`ContDiff ℝ ⊤`) of the 3D radial spherical-Bessel function
    `x ↦ sincSq (k^2 * ‖x‖^2)`. -/
theorem contDiff_sincSq_radial (k : ℝ) :
    ContDiff ℝ ⊤ (fun x : Euc 3 => sincSq (k ^ 2 * ‖x‖ ^ 2)) :=
  contDiff_sincSq.comp (contDiff_const.mul contDiff_norm_sq_euc)

/--
**3D Radial Spherical-Bessel Helmholtz Equation (`laplacian_sincSq_radial`)**:
For every wavenumber `k : ℝ` and every point `x : Euc 3` (including `x = 0`),
`Δ[sincSq (k^2 * ‖·‖^2)](x) + k^2 * sincSq (k^2 * ‖x‖^2) = 0`.
-/
theorem laplacian_sincSq_radial (k : ℝ) (x : Euc 3) :
    laplacian (fun y : Euc 3 => sincSq (k ^ 2 * ‖y‖ ^ 2)) x +
      k ^ 2 * sincSq (k ^ 2 * ‖x‖ ^ 2) = 0 := by
  rw [laplacian_radial_sq_euc3 (contDiff_sincSq.of_le le_top) k x]
  have hode := sincSq_ode (k ^ 2 * ‖x‖ ^ 2)
  linear_combination k ^ 2 * hode

/--
Vanishing of the full Fréchet gradient of `y ↦ sincSq (k^2 * ‖y‖^2)` on the 3D unit sphere
`‖x‖ = 1` whenever `k ≠ 0` and `Real.sin k = k * Real.cos k`.
-/
theorem fderiv_sincSq_radial_eq_zero {k : ℝ} (hk : k ≠ 0) (htan : Real.sin k = k * Real.cos k)
    {x : Euc 3} (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : Euc 3 => sincSq (k ^ 2 * ‖y‖ ^ 2)) x = 0 := by
  rw [(hasFDerivAt_radial_sq_euc (contDiff_sincSq.differentiable le_top) k x).fderiv]
  have hd : deriv sincSq (k ^ 2) = 0 := (deriv_sincSq_sq_eq_zero_iff hk).mpr htan
  rw [hx, one_pow, mul_one, hd, mul_zero, zero_smul]

end RadialLaplacianHighDim

section CertifiedRootTanEqSelf

private noncomputable def tanSelfTerm (k : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((2 * n : ℕ) : ℝ) / ((2 * n + 1).factorial : ℝ) * k ^ (2 * n + 1)

private noncomputable def tanSelfAbs (k : ℝ) (n : ℕ) : ℝ :=
  ((2 * n : ℕ) : ℝ) / ((2 * n + 1).factorial : ℝ) * |k| ^ (2 * n + 1)

private lemma abs_tanSelfTerm (k : ℝ) (n : ℕ) :
    |tanSelfTerm k n| = tanSelfAbs k n := by
  unfold tanSelfTerm tanSelfAbs
  have hpos : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hnn, abs_of_pos hpos, abs_pow]

private lemma tanSelf_eq_tsum (k : ℝ) :
    k * Real.cos k - Real.sin k = ∑' n : ℕ, tanSelfTerm k n := by
  have hcos : HasSum (fun n : ℕ => k * ((-1 : ℝ) ^ n * k ^ (2 * n) / ((2 * n).factorial : ℝ)))
      (k * Real.cos k) := (Real.hasSum_cos k).mul_left k
  have hsin : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * k ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
      (Real.sin k) := Real.hasSum_sin k
  have hsub := hcos.sub hsin
  rw [← hsub.tsum_eq]
  refine tsum_congr fun n => ?_
  unfold tanSelfTerm
  have hfac : ((2 * n + 1).factorial : ℝ) =
      ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * n)
  have hpos0 : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos1 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  rw [hfac, pow_succ]
  push_cast
  field_simp [hpos0.ne', hpos1.ne']
  ring

private lemma summable_tanSelfAbs (k : ℝ) : Summable (tanSelfAbs k) := by
  have hcos : Summable (fun n : ℕ => |k| * (|k| ^ (2 * n) / ((2 * n).factorial : ℝ))) := by
    have h1 := (Real.summable_pow_div_factorial |k|).comp_injective
      (fun a b (hab : 2 * a = 2 * b) => by omega : Function.Injective (fun n : ℕ => 2 * n))
    exact h1.mul_left |k|
  refine hcos.of_nonneg_of_le (fun n => by unfold tanSelfAbs; positivity) fun n => ?_
  unfold tanSelfAbs
  have hfac : ((2 * n + 1).factorial : ℝ) =
      ((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * n)
  have hpos0 : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos1 : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hle1 : ((2 * n : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpos1]
    exact_mod_cast Nat.le_succ (2 * n)
  rw [hfac, pow_succ]
  have hrw :
      ((2 * n : ℕ) : ℝ) / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n).factorial : ℝ)) * (|k| ^ (2 * n) * |k|) =
      (((2 * n : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) * (|k| * (|k| ^ (2 * n) / ((2 * n).factorial : ℝ))) := by
    ring
  rw [hrw]
  exact mul_le_of_le_one_left (by positivity) hle1

private lemma tanSelfAbs_step_le_half {k : ℝ} (hk : |k| ≤ 9 / 2) {n : ℕ} (hn : 9 ≤ n) :
    tanSelfAbs k (n + 1) ≤ (1 / 2 : ℝ) * tanSelfAbs k n := by
  unfold tanSelfAbs
  have hfac : ((2 * (n + 1) + 1).factorial : ℝ) =
      ((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ) := by
    have hnat : (2 * (n + 1) + 1).factorial =
        (2 * n + 3) * (2 * n + 2) * (2 * n + 1).factorial := by
      have h1 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      ring
    exact_mod_cast hnat
  have hpos1 : (0 : ℝ) < ((2 * n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos2 : (0 : ℝ) < ((2 * n + 2 : ℕ) : ℝ) := by positivity
  have hpos3 : (0 : ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
  have h2n2 : ((2 * (n + 1) : ℕ) : ℝ) = ((2 * n + 2 : ℕ) : ℝ) := by
    push_cast; ring
  have hpow : |k| ^ (2 * (n + 1) + 1) = |k| ^ 2 * |k| ^ (2 * n + 1) := by
    have hexp : 2 * (n + 1) + 1 = 2 + (2 * n + 1) := by omega
    rw [hexp, pow_add]
  rw [hfac, h2n2, hpow]
  have hcancel :
      ((2 * n + 2 : ℕ) : ℝ) /
        (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ)) =
      1 / (((2 * n + 3 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ)) := by
    field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
    ring
  rw [hcancel]
  have hksq : |k| ^ 2 ≤ (n : ℝ) * ((2 * n + 3 : ℕ) : ℝ) := by
    have h1 : |k| ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg k) hk 2
    have hn_r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2n3_r : (21 : ℝ) ≤ ((2 * n + 3 : ℕ) : ℝ) := by
      push_cast; linarith
    nlinarith
  have hbase_nn : (0 : ℝ) ≤ |k| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by positivity
  have hgoal1 :
      |k| ^ 2 / ((2 * n + 3 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((2 * n : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpos3]
    have h2n_eq : (1 / 2 : ℝ) * ((2 * n : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
    rw [h2n_eq]
    exact hksq
  have hmul := mul_le_mul_of_nonneg_right hgoal1 hbase_nn
  convert hmul using 1 <;> ring

private lemma tanSelf_partial_sum_err_9 {k : ℝ} (hk : |k| ≤ 9 / 2) :
    |(k * Real.cos k - Real.sin k) - ∑ n ∈ Finset.range 9, tanSelfTerm k n| ≤
      2 * tanSelfAbs k 9 := by
  have hsum_abs : Summable (tanSelfAbs k) := summable_tanSelfAbs k
  have hsum_term : Summable (tanSelfTerm k) := by
    refine Summable.of_norm ?_
    refine hsum_abs.congr fun n => ?_
    rw [Real.norm_eq_abs, abs_tanSelfTerm]
  rw [tanSelf_eq_tsum k]
  have hdiff :
      (∑' n : ℕ, tanSelfTerm k n) - ∑ n ∈ Finset.range 9, tanSelfTerm k n =
        ∑' j : ℕ, tanSelfTerm k (j + 9) := by
    linarith [sum_add_tsum_nat_add 9 hsum_term]
  rw [hdiff]
  have hshift_abs : Summable (fun j : ℕ => tanSelfAbs k (j + 9)) :=
    hsum_abs.comp_injective (add_left_injective 9)
  have hshift_norm : Summable (fun j : ℕ => ‖tanSelfTerm k (j + 9)‖) := by
    refine hshift_abs.congr fun j => ?_
    rw [Real.norm_eq_abs, abs_tanSelfTerm]
  have hgeom_bound : ∀ j : ℕ, tanSelfAbs k (j + 9) ≤ (1 / 2 : ℝ) ^ j * tanSelfAbs k 9 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : tanSelfAbs k ((j + 9) + 1) ≤ (1 / 2 : ℝ) * tanSelfAbs k (j + 9) :=
        tanSelfAbs_step_le_half hk (by omega)
      have hidx : j + 1 + 9 = (j + 9) + 1 := by omega
      rw [hidx, pow_succ']
      calc
        tanSelfAbs k ((j + 9) + 1) ≤ (1 / 2 : ℝ) * tanSelfAbs k (j + 9) := hstep
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * tanSelfAbs k 9) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j * tanSelfAbs k 9 := by ring
  have hgeom_sum : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * tanSelfAbs k 9) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (tanSelfAbs k 9)
  have hgeom_val : (∑' j : ℕ, (1 / 2 : ℝ) ^ j * tanSelfAbs k 9) = 2 * tanSelfAbs k 9 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  calc
    |∑' j : ℕ, tanSelfTerm k (j + 9)|
        = ‖∑' j : ℕ, tanSelfTerm k (j + 9)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖tanSelfTerm k (j + 9)‖ := norm_tsum_le_tsum_norm hshift_norm
    _ = ∑' j : ℕ, tanSelfAbs k (j + 9) := by
          refine tsum_congr fun j => ?_
          rw [Real.norm_eq_abs, abs_tanSelfTerm]
    _ ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j * tanSelfAbs k 9 :=
          tsum_le_tsum hgeom_bound hshift_abs hgeom_sum
    _ = 2 * tanSelfAbs k 9 := hgeom_val

private lemma tanSelf_at_449_neg :
    (449 / 100 : ℝ) * Real.cos (449 / 100 : ℝ) - Real.sin (449 / 100 : ℝ) < 0 := by
  have hk : |(449 / 100 : ℝ)| ≤ 9 / 2 := by
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have herr := tanSelf_partial_sum_err_9 hk
  have hnum :
      (∑ n ∈ Finset.range 9, tanSelfTerm (449 / 100 : ℝ) n) +
        2 * tanSelfAbs (449 / 100 : ℝ) 9 < 0 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      tanSelfTerm, tanSelfAbs, Nat.factorial]
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h1 := (abs_sub_le_iff.mp herr).1
  linarith

private lemma tanSelf_at_450_pos :
    0 < (450 / 100 : ℝ) * Real.cos (450 / 100 : ℝ) - Real.sin (450 / 100 : ℝ) := by
  have hk : |(450 / 100 : ℝ)| ≤ 9 / 2 := by
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have herr := tanSelf_partial_sum_err_9 hk
  have hnum :
      0 < (∑ n ∈ Finset.range 9, tanSelfTerm (450 / 100 : ℝ) n) -
        2 * tanSelfAbs (450 / 100 : ℝ) 9 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      tanSelfTerm, tanSelfAbs, Nat.factorial]
    rw [abs_of_nonneg (by norm_num)]
    norm_num
  have h2 := (abs_sub_le_iff.mp herr).2
  linarith

/--
**Certified First Positive Root of `tan k = k` (`exists_tan_eq_self_root`)**:
There exists `k ∈ Set.Ioo (449 / 100 : ℝ) (450 / 100 : ℝ)` (`≈ 4.493409`) satisfying
`Real.sin k = k * Real.cos k` and `sincSq (k ^ 2) ≠ 0`.
-/
theorem exists_tan_eq_self_root :
    ∃ k ∈ Set.Ioo (449 / 100 : ℝ) (450 / 100 : ℝ),
      Real.sin k = k * Real.cos k ∧ sincSq (k ^ 2) ≠ 0 := by
  let h : ℝ → ℝ := fun k => k * Real.cos k - Real.sin k
  have hh_cont : Continuous h := (continuous_id.mul Real.continuous_cos).sub Real.continuous_sin
  have hlo : h (449 / 100 : ℝ) < 0 := tanSelf_at_449_neg
  have hhi : 0 < h (450 / 100 : ℝ) := tanSelf_at_450_pos
  rcases intermediate_value_Icc (by norm_num : (449 / 100 : ℝ) ≤ 450 / 100) hh_cont.continuousOn
      ⟨hlo.le, hhi.le⟩ with ⟨k, hk_icc, hk_zero⟩
  have hk_ioo : k ∈ Set.Ioo (449 / 100 : ℝ) (450 / 100 : ℝ) := by
    refine ⟨lt_of_le_of_ne hk_icc.1 ?_, lt_of_le_of_ne hk_icc.2 ?_⟩
    · intro heq
      rw [heq, hk_zero] at hlo
      exact lt_irrefl 0 hlo
    · intro heq
      rw [← heq, hk_zero] at hhi
      exact lt_irrefl 0 hhi
  have htan : Real.sin k = k * Real.cos k := by
    dsimp only [h] at hk_zero
    linarith
  have hsin_neg : Real.sin k < 0 := by
    have h1 : 0 < k - Real.pi := by linarith [hk_ioo.1, Real.pi_lt_four]
    have h2 : k - Real.pi < Real.pi := by linarith [hk_ioo.2, Real.pi_gt_three]
    have hpos : 0 < Real.sin (k - Real.pi) := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Real.sin_sub_pi] at hpos
    linarith
  have hsinc_ne : sincSq (k ^ 2) ≠ 0 := by
    intro h0
    have hsin0 : Real.sin k = 0 := by
      rw [← sincSq_sq k, h0, mul_zero]
    linarith
  exact ⟨k, hk_ioo, htan, hsinc_ne⟩

end CertifiedRootTanEqSelf

section UnitBall3DWitness

/--
**All-Dimensional Unit Ball `C²` Domain Theorem (`unitBall_isC2Domain`)**:
For every dimension `d ≥ 2`, the open unit ball `Metric.ball (0 : Euc d) 1` is a genuine bounded
open connected domain with connected exterior and `C²` boundary (defined globally by
`g(x) = ‖x‖^2 - 1`).
-/
theorem unitBall_isC2Domain {d : ℕ} (hd : 2 ≤ d) :
    IsC2Domain (Metric.ball (0 : Euc d) 1) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro heq
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  let e0 : Euc d := EuclideanSpace.single i0 (1 : ℝ)
  let e1 : Euc d := EuclideanSpace.single i1 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hne : (Metric.ball (0 : Euc d) 1).Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hcl : closure (Metric.ball (0 : Euc d) 1) = Metric.closedBall (0 : Euc d) 1 :=
    closure_ball (0 : Euc d) one_ne_zero
  have hfr : frontier (Metric.ball (0 : Euc d) 1) = Metric.sphere (0 : Euc d) 1 :=
    frontier_ball (0 : Euc d) one_ne_zero
  -- Exterior connectedness in every dimension d ≥ 2 via two closed half-spaces meeting at 2 • e1.
  let Spos : Set (Euc d) := {x : Euc d | 1 < ‖x‖ ∧ 0 ≤ x i0}
  let Sneg : Set (Euc d) := {x : Euc d | 1 < ‖x‖ ∧ x i0 ≤ 0}
  have hp0_mem : (2 : ℝ) • e0 ∈ Spos := by
    refine ⟨?_, ?_⟩
    · simp only [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
      norm_num
    · change 0 ≤ 2 * (EuclideanSpace.single i0 (1 : ℝ)) i0
      simp [EuclideanSpace.single_apply]
  have hSpos_pre : IsPreconnected Spos := by
    let seg1 : Euc d → ℝ → Euc d := fun x t => x + (2 * t) • e0
    let seg2 : Euc d → ℝ → Euc d := fun x t => (1 - t) • x + (2 : ℝ) • e0
    let P : Euc d → Set (Euc d) := fun x =>
      seg1 x '' Set.Icc (0 : ℝ) 1 ∪ seg2 x '' Set.Icc (0 : ℝ) 1
    have hUnion : (⋃ x ∈ Spos, P x) = Spos := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image, Set.mem_Icc, P]
      constructor
      · rintro ⟨x, hx, ⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩⟩
        · refine ⟨?_, ?_⟩
          · have hsq : ‖x‖ ^ 2 ≤ ‖seg1 x t‖ ^ 2 := by
              rw [norm_sq_euc, norm_sq_euc]
              refine Finset.sum_le_sum fun j _ => ?_
              change (x j) ^ 2 ≤ (x j + (2 * t) * (EuclideanSpace.single i0 (1 : ℝ)) j) ^ 2
              by_cases hji : j = i0
              · subst hji
                simp only [EuclideanSpace.single_apply, ↓reduceIte, mul_one]
                nlinarith [hx.2, ht0]
              · simp [EuclideanSpace.single_apply, hji]
            nlinarith [hx.1, norm_nonneg x, norm_nonneg (seg1 x t)]
          · change 0 ≤ x i0 + (2 * t) * (EuclideanSpace.single i0 (1 : ℝ)) i0
            simp only [EuclideanSpace.single_apply, ↓reduceIte, mul_one]
            linarith [hx.2, ht0]
        · have hcoord : 2 ≤ (seg2 x t) i0 := by
            change 2 ≤ (1 - t) * x i0 + 2 * (EuclideanSpace.single i0 (1 : ℝ)) i0
            simp only [EuclideanSpace.single_apply, ↓reduceIte, mul_one]
            nlinarith [hx.2, ht1]
          refine ⟨?_, by linarith⟩
          have hle : |(seg2 x t) i0| ≤ ‖seg2 x t‖ := abs_coord_le_norm (seg2 x t) i0
          rw [abs_of_nonneg (by linarith)] at hle
          linarith
      · intro hy
        refine ⟨y, hy, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
        simp [seg1]
    rw [← hUnion, ← Set.sUnion_image]
    refine isPreconnected_sUnion ((2 : ℝ) • e0) (P '' Spos) ?_ ?_
    · rintro _ ⟨x, _, rfl⟩
      refine Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp [seg2]
    · rintro _ ⟨x, _, rfl⟩
      have h1_cont : Continuous (seg1 x) :=
        continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
      have h2_cont : Continuous (seg2 x) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add continuous_const
      have h1_pre : IsPreconnected (seg1 x '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image (seg1 x) h1_cont.continuousOn
      have h2_pre : IsPreconnected (seg2 x '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image (seg2 x) h2_cont.continuousOn
      refine h1_pre.union (x + (2 : ℝ) • e0) ?_ ?_ h2_pre
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [seg1]⟩
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg2]⟩
  have hSneg_eq : (fun x : Euc d => -x) '' Spos = Sneg := by
    ext y
    simp only [Set.mem_image, Spos, Sneg, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨by simpa using hx1, ?_⟩
      change -(x i0) ≤ 0
      linarith
    · rintro ⟨hy1, hy2⟩
      refine ⟨-y, ⟨by simpa using hy1, ?_⟩, neg_neg y⟩
      change 0 ≤ -(y i0)
      linarith
  have hSneg_pre : IsPreconnected Sneg := by
    rw [← hSneg_eq]
    exact hSpos_pre.image (fun x : Euc d => -x) continuous_neg.continuousOn
  have hp1_pos : (2 : ℝ) • e1 ∈ Spos := by
    refine ⟨?_, ?_⟩
    · simp only [norm_smul, Real.norm_eq_abs, he1_norm, mul_one]
      norm_num
    · change 0 ≤ 2 * (EuclideanSpace.single i1 (1 : ℝ)) i0
      simp [EuclideanSpace.single_apply, hi01]
  have hp1_neg : (2 : ℝ) • e1 ∈ Sneg := by
    refine ⟨?_, ?_⟩
    · simp only [norm_smul, Real.norm_eq_abs, he1_norm, mul_one]
      norm_num
    · change 2 * (EuclideanSpace.single i1 (1 : ℝ)) i0 ≤ 0
      simp [EuclideanSpace.single_apply, hi01]
  have hext_eq : (Metric.closedBall (0 : Euc d) 1)ᶜ = Spos ∪ Sneg := by
    ext x
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le,
      Set.mem_union, Spos, Sneg, Set.mem_setOf_eq]
    constructor
    · intro hx
      rcases le_total 0 (x i0) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hext_conn : IsConnected (closure (Metric.ball (0 : Euc d) 1))ᶜ := by
    rw [hcl, hext_eq]
    exact ⟨⟨(2 : ℝ) • e1, Or.inl hp1_pos⟩, hSpos_pre.union ((2 : ℝ) • e1) hp1_pos hp1_neg hSneg_pre⟩
  refine ⟨⟨Metric.isOpen_ball, hne, Metric.isBounded_ball,
      (convex_ball (0 : Euc d) 1).isConnected hne, hext_conn⟩, ?_⟩
  intro p hp
  rw [hfr, Metric.mem_sphere, dist_zero_right] at hp
  refine ⟨Set.univ, fun x : Euc d => ‖x‖ ^ 2 - 1, isOpen_univ, Set.mem_univ p, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_norm_sq_euc.sub contDiff_const).contDiffOn.of_le le_top
  · intro hzero
    have hfd : HasFDerivAt (fun x : Euc d => ‖x‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ p) p :=
      (hasFDerivAt_norm_sq_euc p).sub_const 1
    have hval : fderiv ℝ (fun x : Euc d => ‖x‖ ^ 2 - 1) p p = 2 := by
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply,
        real_inner_self_eq_norm_sq, hp, one_pow, mul_one]
    rw [hzero] at hval
    simp at hval
  · ext x
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_univ, and_true,
      Set.mem_setOf_eq, true_and, sub_neg]
    constructor <;> intro h <;> nlinarith [norm_nonneg x]
  · ext x
    simp only [Set.mem_inter_iff, hfr, Metric.mem_sphere, dist_zero_right, Set.mem_univ, and_true,
      Set.mem_setOf_eq, true_and, sub_eq_zero]
    constructor
    · intro hx; rw [hx, one_pow]
    · intro hsq; nlinarith [norm_nonneg x]

/--
**3D Unit Ball `C²` Domain Witness (`unitBall3D_isC2Domain`)**:
The 3D open unit ball `Metric.ball (0 : Euc 3) 1` is a genuine `C²` bounded domain with connected
exterior (`IsC2Domain`).
-/
theorem unitBall3D_isC2Domain : IsC2Domain (Metric.ball (0 : Euc 3) 1) :=
  unitBall_isC2Domain (by norm_num)

/--
**Smooth 3D Unit-Ball Schiffer Witness (`unitBall3D_isSchifferOverdetermined_smooth`)**:
There exist a globally smooth (`ContDiff ℝ ⊤`) radial spherical-Bessel eigenfunction
`u : Euc 3 → ℝ` and eigenvalue `μ = k₃^2 > 0` (`k₃ ∈ (4.49, 4.50)`, `tan k₃ = k₃`) satisfying
`IsSchifferOverdetermined (Metric.ball (0 : Euc 3) 1) u μ`.
-/
theorem unitBall3D_isSchifferOverdetermined_smooth :
    ∃ (u : Euc 3 → ℝ) (μ : ℝ),
      ContDiff ℝ ⊤ u ∧ IsSchifferOverdetermined (Metric.ball (0 : Euc 3) 1) u μ := by
  rcases exists_tan_eq_self_root with ⟨k, hk, htan, hsinc_ne⟩
  have hk_pos : 0 < k := lt_trans (by norm_num) hk.1
  let c : ℝ := (sincSq (k ^ 2))⁻¹
  let g : ℝ → ℝ := fun t => c * sincSq t
  let u : Euc 3 → ℝ := fun x => g (k ^ 2 * ‖x‖ ^ 2)
  have hu_smooth : ContDiff ℝ ⊤ u := contDiff_const.mul (contDiff_sincSq_radial k)
  have hg_c2 : ContDiff ℝ 2 g := (contDiff_const.mul contDiff_sincSq).of_le le_top
  refine ⟨u, k ^ 2, hu_smooth, pow_pos hk_pos 2, hu_smooth.contDiffOn.of_le le_top, ?_, ?_, ?_⟩
  · intro x _
    change laplacian (fun y : Euc 3 => g (k ^ 2 * ‖y‖ ^ 2)) x + k ^ 2 * g (k ^ 2 * ‖x‖ ^ 2) = 0
    rw [laplacian_radial_sq_euc3 hg_c2 k x]
    have hd1 : deriv g = fun t => c * deriv sincSq t := by
      ext t
      exact ((contDiff_sincSq.differentiable le_top t).hasDerivAt.const_mul c).deriv
    have hd2 : ∀ t : ℝ, deriv (deriv g) t = c * deriv (deriv sincSq) t := by
      intro t
      rw [hd1]
      have hsinc'_diff : Differentiable ℝ (deriv sincSq) := by
        have hc2 : ContDiff ℝ ((1 : ℕ) + 1) sincSq := contDiff_sincSq.of_le le_top
        exact (contDiff_succ_iff_deriv.mp hc2).2.2.differentiable (by norm_num)
      exact ((hsinc'_diff t).hasDerivAt.const_mul c).deriv
    set t : ℝ := k ^ 2 * ‖x‖ ^ 2
    rw [hd2 t, hd1]
    dsimp only [g]
    have hode := sincSq_ode t
    linear_combination (k ^ 2 * c) * hode
  · intro x hx
    rw [frontier_ball (0 : Euc 3) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    dsimp only [u, g, c]
    rw [hx, one_pow, mul_one, inv_mul_cancel₀ hsinc_ne]
  · intro x hx
    rw [frontier_ball (0 : Euc 3) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    have hfd : HasFDerivAt u (c • fderiv ℝ (fun y : Euc 3 => sincSq (k ^ 2 * ‖y‖ ^ 2)) x) x := by
      have h1 : HasFDerivAt (fun y : Euc 3 => sincSq (k ^ 2 * ‖y‖ ^ 2))
          (fderiv ℝ (fun y : Euc 3 => sincSq (k ^ 2 * ‖y‖ ^ 2)) x) x :=
        ((contDiff_sincSq_radial k).differentiable le_top x).hasFDerivAt
      simpa [u, g, smul_eq_mul] using h1.const_smul c
    rw [fderiv_sincSq_radial_eq_zero hk_pos.ne' htan hx, smul_zero] at hfd
    exact hfd.hasFDerivWithinAt

/--
**Unconditional 3D Unit-Ball Schiffer Witness (`unitBall3D_isSchifferOverdetermined`)**:
There exist `u : Euc 3 → ℝ` and `μ : ℝ` solving the Schiffer overdetermined Neumann eigenvalue
problem on the 3D Euclidean unit ball `Metric.ball (0 : Euc 3) 1`.
-/
theorem unitBall3D_isSchifferOverdetermined :
    ∃ (u : Euc 3 → ℝ) (μ : ℝ), IsSchifferOverdetermined (Metric.ball (0 : Euc 3) 1) u μ := by
  rcases unitBall3D_isSchifferOverdetermined_smooth with ⟨u, μ, _, hsch⟩
  exact ⟨u, μ, hsch⟩

/--
**Unconditional 3D Unit-Ball Non-Pompeiu Theorem (`unitBall3D_not_pompeiu`)**:
The 3D Euclidean unit ball `Metric.ball (0 : Euc 3) 1` fails the Pompeiu property
(`¬ HasPompeiuProperty (Metric.ball (0 : Euc 3) 1)`), proved directly by combining our
all-dimensional convex forward theorem `target5_forward_convex` with the explicit 3D spherical-Bessel
Schiffer witness `unitBall3D_isSchifferOverdetermined`.
-/
theorem unitBall3D_not_pompeiu : ¬ HasPompeiuProperty (Metric.ball (0 : Euc 3) 1) :=
  target5_forward_convex (by norm_num) Metric.isOpen_ball Metric.isBounded_ball
    (convex_ball (0 : Euc 3) 1) unitBall3D_isSchifferOverdetermined

end UnitBall3DWitness

end PompeiuMathlib
