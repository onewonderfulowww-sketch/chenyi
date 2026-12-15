import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S4ConvexGreenAndHighDimWitness
import PompeiuMathlib.S4Target5FourierAndSmoothEquiv
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# S4 Module: General Open-Bounded Green's Second Identity in Every Dimension,
# Unconditional Forward Target 5 (`∀ d ≥ 1`), and `Target 4 → Target 2 → Target 1`

This module eliminates **all** geometric restrictions (`Convex`, `HasFiniteIntervalSlices`,
`IsC2Boundary`, conformal parametrization) from Green's second identity for Schiffer overdetermined
eigenfunctions, proving `SatisfiesGreenSecondId Ω` unconditionally for **every** bounded open set
`Ω ⊆ Euc d` in **every** dimension `d : ℕ` (with ZERO `sorry`, ZERO `admit`, ZERO
`native_decide`, ZERO custom `axiom`s, and ZERO compiler warnings).

## Main Results

1. **1D Open Bounded Countable Disjoint Interval Decomposition
   (`connectedComponentIn_open_bounded_real_eq_Ioo`,
   `open_bounded_real_eq_countable_disjoint_Ioo`)**:
   - Every connected component `C = connectedComponentIn U x` (`x ∈ U`) of an open bounded set
     `U ⊆ ℝ` is a nonempty bounded open interval `Set.Ioo (sInf C) (sSup C)` with
     `sInf C < sSup C`, endpoints `sInf C, sSup C ∈ frontier U`, and
     `Set.Icc (sInf C) (sSup C) ⊆ closure U`.
   - Using the countability and density of `ℚ` in `ℝ` (`exists_surjective_nat ℚ`,
     `exists_rat_btwn`, and least-index deduplication via `Nat.find`), every open bounded set
     `U ⊆ ℝ` decomposes as a countable pairwise-disjoint union `U = ⋃ n : ℕ, C n` where each
     `C n` is either `∅` or an open interval `Set.Ioo a b` with `a < b`, `a, b ∈ frontier U`,
     and `Set.Icc a b ⊆ closure U`.

2. **Unconditional Green's Second Identity for Every Bounded Open Set in Every Dimension
   (`open_bounded_coord_green_second_zero`, `open_bounded_satisfiesGreenSecondId`,
   `isC2Domain_satisfiesGreenSecondId`)**:
   - For any bounded open set `Ω ⊆ Euc d`, any `u ∈ C²(closure Ω)` satisfying `u = 1` and
     `HasFDerivWithinAt u 0 (closure Ω) x` on `frontier Ω`, and any `w ∈ C²(Euc d)`, the
     coordinate-wise Green integrand
     `F(x) = (u(x) - 1) ∂_i² w(x) - w(x) ∂_i² u(x)` is continuous and uniformly bounded on `Ω`
     (via `S4Target5FourierAndSmoothEquiv.continuousOn_and_bounded_eucPartial2_of_contDiffOn_closure`).
   - On every 1D axis-aligned slice `sliceSet Ω i x'` (which is open and bounded in `ℝ`), `F` is
     integrable on the slice, and on every connected-component interval `(a, b)` of the slice,
     1D Green's second identity (`green_second_1d_Ioo`) using `UniqueDiffOn ℝ (Set.Icc a b)` and
     the boundary data on `frontier Ω` gives `∫ t in Set.Ioo a b, F (coordLine i x' t) = 0`.
   - Summing over the countable pairwise-disjoint components via `MeasureTheory.integral_iUnion`
     and applying Fubini's theorem (`MeasureTheory.integral_prod_symm`) yields
     `open_bounded_coord_green_second_zero`, `open_bounded_satisfiesGreenSecondId`, and
     `isC2Domain_satisfiesGreenSecondId`.

3. **Unconditional Forward Half of Part I Target 5, Fourier-Sphere Vanishing, and Target Reductions
   (`target5_forward_all_open_bounded`, `target5_forward_isC2Domain`,
   `open_bounded_schiffer_implies_fourierChar_sphere_zero`,
   `target2_implies_target1`, `target4_implies_target2_and_target1`)**:
   - Unconditionally closes the **entire forward direction of Part I Target 5**
     (`Target_SchifferPompeiuEquivalence`): for every `d ≥ 1` and every bounded open set
     `Ω ⊆ Euc d` (in particular for every `d ≥ 2` and every `IsC2Domain Ω`),
     `(∃ u μ, IsSchifferOverdetermined Ω u μ) → ¬ HasPompeiuProperty Ω`.
   - Unconditionally proves `open_bounded_schiffer_implies_fourierChar_sphere_zero`: for every
     bounded open `Ω ⊆ Euc d`, any Schiffer solution `(u, μ)` forces `fourierChar Ω ξ = 0` on
     the entire frequency sphere `‖ξ‖ ^ 2 = μ`.
   - Unconditionally proves the exact Part I target implications:
     - `target2_implies_target1`:
       `Target_MainSchifferOverdetermined2D → Target_MainPompeiuCounterexample2D`,
     - `target4_implies_target2_and_target1`:
       `Target_ChiralAsymmetric2D → Target_MainSchifferOverdetermined2D ∧ Target_MainPompeiuCounterexample2D`.

## References
- L. Brown, B. M. Schreiber, B. A. Taylor (1973), *Spectral synthesis and the Pompeiu problem*,
  *Ann. Inst. Fourier* 23(3), 125–154.
- S. A. Williams (1976), *A partial solution of the Pompeiu problem*,
  *Indiana Univ. Math. J.* 25, 183–190.
- L. C. Evans (2010), *Partial Differential Equations* (2nd ed., AMS), §2.2.

## Honest Scope Note (Remaining Reverse Half of Target 5)
While the **entire forward half** of Part I Target 5 (`Schiffer ⇒ ¬Pompeiu` and
`Schiffer ⇒ fourierChar = 0` on `‖ξ‖² = μ`) is now unconditionally proved for every bounded open
set (and hence every `IsC2Domain`) in all dimensions without any convexity, finite-slice, or
conformal-map restriction, the **reverse direction** of Target 5 (`¬Pompeiu ⇒ Schiffer`) for
general `IsC2Domain Ω` still requires formalizing Mathlib's missing distributional
Paley–Wiener–Schwartz spectral synthesis / entire-function division theorem together with
Calderón–Zygmund `W^{2,p}` and Schauder elliptic regularity upgrading the resulting distributional
solution of `Δv + μv = -χ_Ω` to classical `C²(closure Ω)` regularity.
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace

/-! ## Section 1: 1D Open Bounded Countable Disjoint Interval Decomposition -/

section OpenBoundedRealDecomposition

private lemma convex_of_ordConnected {S : Set ℝ} (hord : S.OrdConnected) : Convex ℝ S := by
  intro x hx y hy a b ha hb hab
  change a * x + b * y ∈ S
  have h1 : x = a * x + b * x := by
    calc
      x = (a + b) * x := by rw [hab, one_mul]
      _ = a * x + b * x := by ring
  have h2 : y = a * y + b * y := by
    calc
      y = (a + b) * y := by rw [hab, one_mul]
      _ = a * y + b * y := by ring
  rcases le_total x y with hxy | hyx
  · refine hord.out hx hy ⟨?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hxy hb]
    · linarith [mul_le_mul_of_nonneg_left hxy ha]
  · refine hord.out hy hx ⟨?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hyx ha]
    · linarith [mul_le_mul_of_nonneg_left hyx hb]

/--
Every connected component `C = connectedComponentIn U x` (`x ∈ U`) of an open bounded set `U ⊆ ℝ`
is a nonempty bounded open interval `Set.Ioo (sInf C) (sSup C)` with `sInf C < sSup C`, both
endpoints in `frontier U`, and `Set.Icc (sInf C) (sSup C) ⊆ closure U`.
-/
theorem connectedComponentIn_open_bounded_real_eq_Ioo {U : Set ℝ}
    (hopen : IsOpen U) (hbdd : Bornology.IsBounded U) {x : ℝ} (hx : x ∈ U) :
    let C : Set ℝ := connectedComponentIn U x
    sInf C < sSup C ∧
    C = Set.Ioo (sInf C) (sSup C) ∧
    sInf C ∈ frontier U ∧
    sSup C ∈ frontier U ∧
    Set.Icc (sInf C) (sSup C) ⊆ closure U := by
  dsimp only
  set C : Set ℝ := connectedComponentIn U x
  have hC_sub : C ⊆ U := connectedComponentIn_subset U x
  have hC_ne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hC_open : IsOpen C := by
    rw [Metric.isOpen_iff]
    intro y hy
    have hyU : y ∈ U := hC_sub hy
    rcases Metric.isOpen_iff.mp hopen y hyU with ⟨ε, hε_pos, hε_sub⟩
    refine ⟨ε, hε_pos, ?_⟩
    have hball_pre : IsPreconnected (Metric.ball y ε) := (convex_ball y ε).isPreconnected
    have hball_sub_y : Metric.ball y ε ⊆ connectedComponentIn U y :=
      hball_pre.subset_connectedComponentIn (Metric.mem_ball_self hε_pos) hε_sub
    have hcc_eq : connectedComponentIn U y = C := (connectedComponentIn_eq hy).symm
    rwa [hcc_eq] at hball_sub_y
  have hC_bdd : Bornology.IsBounded C := hbdd.subset hC_sub
  have hC_conv : Convex ℝ C :=
    convex_of_ordConnected (isPreconnected_connectedComponentIn.ordConnected)
  rcases open_bounded_convex_real_eq_Ioo hC_open hC_bdd hC_conv hC_ne with
    ⟨hab, hC_eq, _, _, hIcc_clC⟩
  set a : ℝ := sInf C
  set b : ℝ := sSup C
  have hIcc_clU : Set.Icc a b ⊆ closure U :=
    hIcc_clC.trans (closure_mono hC_sub)
  have ha_not_mem : a ∉ U := by
    intro haU
    rcases Metric.isOpen_iff.mp hopen a haU with ⟨ε, hε_pos, hε_sub⟩
    set δ : ℝ := min (b - a) ε / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.mpr hab) hε_pos)
    have hδ_lt_len : δ < b - a := by
      have h1 : min (b - a) ε ≤ b - a := min_le_left _ _
      dsimp only [δ]
      linarith
    have hδ_lt_eps : δ < ε := by
      have h1 : min (b - a) ε ≤ ε := min_le_right _ _
      dsimp only [δ]
      linarith
    set t : ℝ := a + δ
    have htC : t ∈ C := by
      rw [hC_eq]
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have ht_ball : t ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : t - a = δ := by dsimp only [t]; ring
      rw [hsub, abs_of_pos hδ_pos]
      exact hδ_lt_eps
    have hball_sub : Metric.ball a ε ⊆ C := by
      have h1 : Metric.ball a ε ⊆ connectedComponentIn U t :=
        (convex_ball a ε).isPreconnected.subset_connectedComponentIn ht_ball hε_sub
      have hcc_eq : connectedComponentIn U t = C := (connectedComponentIn_eq htC).symm
      rwa [hcc_eq] at h1
    have haC : a ∈ C := hball_sub (Metric.mem_ball_self hε_pos)
    have haIoo : a ∈ Set.Ioo a b := hC_eq ▸ haC
    exact lt_irrefl a haIoo.1
  have hb_not_mem : b ∉ U := by
    intro hbU
    rcases Metric.isOpen_iff.mp hopen b hbU with ⟨ε, hε_pos, hε_sub⟩
    set δ : ℝ := min (b - a) ε / 2
    have hδ_pos : 0 < δ := half_pos (lt_min (sub_pos.mpr hab) hε_pos)
    have hδ_lt_len : δ < b - a := by
      have h1 : min (b - a) ε ≤ b - a := min_le_left _ _
      dsimp only [δ]
      linarith
    have hδ_lt_eps : δ < ε := by
      have h1 : min (b - a) ε ≤ ε := min_le_right _ _
      dsimp only [δ]
      linarith
    set t : ℝ := b - δ
    have htC : t ∈ C := by
      rw [hC_eq]
      exact ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    have ht_ball : t ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : t - b = -δ := by dsimp only [t]; ring
      rw [hsub, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_eps
    have hball_sub : Metric.ball b ε ⊆ C := by
      have h1 : Metric.ball b ε ⊆ connectedComponentIn U t :=
        (convex_ball b ε).isPreconnected.subset_connectedComponentIn ht_ball hε_sub
      have hcc_eq : connectedComponentIn U t = C := (connectedComponentIn_eq htC).symm
      rwa [hcc_eq] at h1
    have hbC : b ∈ C := hball_sub (Metric.mem_ball_self hε_pos)
    have hbIoo : b ∈ Set.Ioo a b := hC_eq ▸ hbC
    exact lt_irrefl b hbIoo.2
  have ha_frU : a ∈ frontier U := by
    rw [frontier, hopen.interior_eq]
    exact ⟨hIcc_clU (Set.left_mem_Icc.mpr hab.le), ha_not_mem⟩
  have hb_frU : b ∈ frontier U := by
    rw [frontier, hopen.interior_eq]
    exact ⟨hIcc_clU (Set.right_mem_Icc.mpr hab.le), hb_not_mem⟩
  exact ⟨hab, hC_eq, ha_frU, hb_frU, hIcc_clU⟩

/--
**1D Open Bounded Countable Disjoint Interval Decomposition
(`open_bounded_real_eq_countable_disjoint_Ioo`)**:
Every open bounded set `U : Set ℝ` decomposes as a countable pairwise-disjoint union
`U = ⋃ n : ℕ, C n`, where each `C n` is either `∅` or a nonempty bounded open interval
`Set.Ioo a b` with `a < b`, `a, b ∈ frontier U`, and `Set.Icc a b ⊆ closure U`.
-/
theorem open_bounded_real_eq_countable_disjoint_Ioo {U : Set ℝ}
    (hopen : IsOpen U) (hbdd : Bornology.IsBounded U) :
    ∃ C : ℕ → Set ℝ,
      (∀ n : ℕ, C n = ∅ ∨
        ∃ a b : ℝ, a < b ∧ C n = Set.Ioo a b ∧
          a ∈ frontier U ∧ b ∈ frontier U ∧ Set.Icc a b ⊆ closure U) ∧
      Pairwise (Function.onFun Disjoint C) ∧
      U = ⋃ n : ℕ, C n := by
  classical
  rcases exists_surjective_nat ℚ with ⟨q, hq_surj⟩
  let P : ℕ → Prop := fun n =>
    (q n : ℝ) ∈ U ∧ ∀ m < n, (q n : ℝ) ∉ connectedComponentIn U (q m)
  let C : ℕ → Set ℝ := fun n => if P n then connectedComponentIn U (q n) else ∅
  refine ⟨C, ?_, ?_, ?_⟩
  · intro n
    by_cases hPn : P n
    · right
      have hCn : C n = connectedComponentIn U (q n) := if_pos hPn
      rcases connectedComponentIn_open_bounded_real_eq_Ioo hopen hbdd hPn.1 with
        ⟨hab, hIoo, ha_fr, hb_fr, hIcc⟩
      exact ⟨sInf (connectedComponentIn U (q n)), sSup (connectedComponentIn U (q n)),
        hab, hCn.trans hIoo, ha_fr, hb_fr, hIcc⟩
    · left
      exact if_neg hPn
  · intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro t htm htn
    have hPm : P m := by
      by_contra hnot
      rw [show C m = ∅ from if_neg hnot] at htm
      exact htm
    have hPn : P n := by
      by_contra hnot
      rw [show C n = ∅ from if_neg hnot] at htn
      exact htn
    rw [show C m = connectedComponentIn U (q m) from if_pos hPm] at htm
    rw [show C n = connectedComponentIn U (q n) from if_pos hPn] at htn
    have heq_cc : connectedComponentIn U (q m) = connectedComponentIn U (q n) :=
      (connectedComponentIn_eq htm).trans (connectedComponentIn_eq htn).symm
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · have hmem : (q n : ℝ) ∈ connectedComponentIn U (q m) := by
        rw [heq_cc]
        exact mem_connectedComponentIn hPn.1
      exact hPn.2 m hmn hmem
    · have hmem : (q m : ℝ) ∈ connectedComponentIn U (q n) := by
        rw [← heq_cc]
        exact mem_connectedComponentIn hPm.1
      exact hPm.2 n hnm hmem
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      rcases connectedComponentIn_open_bounded_real_eq_Ioo hopen hbdd hx with
        ⟨hab, hIoo, _, _, _⟩
      rcases exists_rat_btwn hab with ⟨r, hr1, hr2⟩
      rcases hq_surj r with ⟨k, hqk⟩
      have hex : ∃ j : ℕ, (q j : ℝ) ∈ connectedComponentIn U x := by
        refine ⟨k, ?_⟩
        rw [hIoo, hqk]
        exact ⟨hr1, hr2⟩
      let n : ℕ := Nat.find hex
      have hn_mem : (q n : ℝ) ∈ connectedComponentIn U x := Nat.find_spec hex
      have hn_min : ∀ m < n, (q m : ℝ) ∉ connectedComponentIn U x := fun m hm =>
        Nat.find_min hex hm
      have hqnU : (q n : ℝ) ∈ U := connectedComponentIn_subset U x hn_mem
      have hcc_nx : connectedComponentIn U (q n) = connectedComponentIn U x :=
        (connectedComponentIn_eq hn_mem).symm
      have hPn : P n := by
        refine ⟨hqnU, fun m hm hmem_m => ?_⟩
        have hqmU : (q m : ℝ) ∈ U := by
          by_contra hnot
          rw [connectedComponentIn_eq_empty hnot] at hmem_m
          exact hmem_m
        have hcc_nm : connectedComponentIn U (q n) = connectedComponentIn U (q m) :=
          (connectedComponentIn_eq hmem_m).symm
        have hqm_in_x : (q m : ℝ) ∈ connectedComponentIn U x := by
          rw [← hcc_nx, hcc_nm]
          exact mem_connectedComponentIn hqmU
        exact hn_min m hm hqm_in_x
      refine ⟨n, ?_⟩
      rw [show C n = connectedComponentIn U (q n) from if_pos hPn, hcc_nx]
      exact mem_connectedComponentIn hx
    · rintro ⟨n, hxn⟩
      by_cases hPn : P n
      · rw [show C n = connectedComponentIn U (q n) from if_pos hPn] at hxn
        exact connectedComponentIn_subset U (q n) hxn
      · rw [show C n = ∅ from if_neg hPn] at hxn
        exact False.elim hxn

end OpenBoundedRealDecomposition

/-! ## Section 2: General Open-Bounded Green's Second Identity in Every Dimension -/

section GeneralOpenBoundedGreen

private lemma contDiff_eucPartial1'' {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    ContDiff ℝ 1 (eucPartial1 i f) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hfd

private lemma continuous_eucPartial2'' {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (eucPartial2 i f) := by
  have h1 : ContDiff ℝ 1 (eucPartial1 i f) := contDiff_eucPartial1'' hf i
  have hfd : Continuous (fderiv ℝ (eucPartial1 i f)) := h1.continuous_fderiv (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp hfd

private lemma continuous_laplacian_euc'' {d : ℕ} {f : Euc d → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian f) := by
  have heq : laplacian f = fun x => ∑ i : Fin d, eucPartial2 i f x := by
    ext x; rfl
  rw [heq]
  exact continuous_finset_sum Finset.univ fun i _ => continuous_eucPartial2'' hf i

private lemma contDiff_coordLine'' {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) :
    ContDiff ℝ 2 (coordLine i x') := by
  have hfun : coordLine i x' =
      fun t : ℝ => coordLine i x' 0 + t • EuclideanSpace.single i (1 : ℝ) := by
    funext t
    exact coordLine_eq_add_smul i x' t
  rw [hfun]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma continuousOn_and_bounded_coord_green_integrand {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u w : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (hw : ContDiff ℝ 2 w) (i : Fin d) :
    ContinuousOn (fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) Ω ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Ω, ‖(u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x‖ ≤ C := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  rcases continuousOn_and_bounded_eucPartial2_of_contDiffOn_closure hopen hbdd hu i with
    ⟨hp2_cont, M2, hM2_nn, hM2⟩
  have hu_bdd : Bornology.IsBounded ((fun x => u x - 1) '' closure Ω) :=
    (hcomp.image_of_continuousOn (hu.continuousOn.sub continuousOn_const)).isBounded
  rcases hu_bdd.subset_closedBall (0 : ℝ) with ⟨Mu, hMu⟩
  have hw_bdd : Bornology.IsBounded (w '' closure Ω) :=
    (hcomp.image hw.continuous).isBounded
  rcases hw_bdd.subset_closedBall (0 : ℝ) with ⟨Mw, hMw⟩
  have hw2_bdd : Bornology.IsBounded (eucPartial2 i w '' closure Ω) :=
    (hcomp.image (continuous_eucPartial2'' hw i)).isBounded
  rcases hw2_bdd.subset_closedBall (0 : ℝ) with ⟨Mw2, hMw2⟩
  set C : ℝ := max Mu 0 * max Mw2 0 + max Mw 0 * M2
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (mul_nonneg (le_max_right Mu 0) (le_max_right Mw2 0))
      (mul_nonneg (le_max_right Mw 0) hM2_nn)
  have hcont : ContinuousOn (fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) Ω :=
    (((hu.continuousOn.mono subset_closure).sub continuousOn_const).mul
      (continuous_eucPartial2'' hw i).continuousOn).sub
      (hw.continuous.continuousOn.mul hp2_cont)
  refine ⟨hcont, C, hC_nn, fun x hx => ?_⟩
  have h1 : ‖u x - 1‖ ≤ max Mu 0 := by
    have hm := hMu ⟨x, subset_closure hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact le_trans hm (le_max_left Mu 0)
  have h2 : ‖eucPartial2 i w x‖ ≤ max Mw2 0 := by
    have hm := hMw2 ⟨x, subset_closure hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact le_trans hm (le_max_left Mw2 0)
  have h3 : ‖w x‖ ≤ max Mw 0 := by
    have hm := hMw ⟨x, subset_closure hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact le_trans hm (le_max_left Mw 0)
  have h4 : ‖eucPartial2 i u x‖ ≤ M2 := hM2 x hx
  calc
    ‖(u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x‖
        ≤ ‖(u x - 1) * eucPartial2 i w x‖ + ‖w x * eucPartial2 i u x‖ := norm_sub_le _ _
    _ = ‖u x - 1‖ * ‖eucPartial2 i w x‖ + ‖w x‖ * ‖eucPartial2 i u x‖ := by
          rw [norm_mul, norm_mul]
    _ ≤ max Mu 0 * max Mw2 0 + max Mw 0 * M2 :=
          add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right Mu 0))
            (mul_le_mul h3 h4 (norm_nonneg _) (le_max_right Mw 0))

private lemma integrableOn_of_continuousOn_bounded'' {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {F : Euc d → ℝ}
    (hcont : ContinuousOn F Ω) {M : ℝ} (hbound : ∀ x ∈ Ω, ‖F x‖ ≤ M) :
    IntegrableOn F Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  refine (integrable_const M).mono' (hcont.aestronglyMeasurable hopen.measurableSet) ?_
  rw [ae_restrict_iff' hopen.measurableSet]
  exact Eventually.of_forall hbound

private lemma integrableOn_real_of_continuousOn_bounded {U : Set ℝ}
    (hopen : IsOpen U) (hbdd : Bornology.IsBounded U) {G : ℝ → ℝ}
    (hcont : ContinuousOn G U) {M : ℝ} (hbound : ∀ t ∈ U, ‖G t‖ ≤ M) :
    IntegrableOn G U volume := by
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  refine (integrable_const M).mono' (hcont.aestronglyMeasurable hopen.measurableSet) ?_
  rw [ae_restrict_iff' hopen.measurableSet]
  exact Eventually.of_forall hbound

private noncomputable def eucSplitEquiv'' {n : ℕ} (i : Fin (n + 1)) :
    Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin (n + 1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

private lemma measurePreserving_eucSplitEquiv'' {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (eucSplitEquiv'' i) volume (volume.prod volume) := by
  have h1 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin (n + 1))) volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin (n + 1))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
      volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  exact h2.comp h1

private lemma eucSplitEquiv''_symm_eq_coordLine {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    (eucSplitEquiv'' i).symm (t, y) =
      coordLine i (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) t := by
  ext j
  change (i.insertNth (α := fun _ => ℝ) t y) j =
    Function.update (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) i t j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp
  · intro k
    simp [Function.update_of_ne (i.succAbove_ne k)]

private lemma setIntegral_eq_prod_indicator_split'' {n : ℕ} (i : Fin (n + 1))
    {Ω : Set (Euc (n + 1))} (hopen : IsOpen Ω) (F : Euc (n + 1) → ℝ) :
    ∫ x in Ω, F x =
      ∫ p : ℝ × (Fin n → ℝ),
        ((eucSplitEquiv'' i).symm ⁻¹' Ω).indicator (fun q => F ((eucSplitEquiv'' i).symm q)) p
        ∂(volume.prod volume) := by
  let e := eucSplitEquiv'' i
  have hmp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_eucSplitEquiv'' i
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

private lemma integrable_prod_indicator_of_integrableOn'' {n : ℕ} (i : Fin (n + 1))
    {Ω : Set (Euc (n + 1))} (hopen : IsOpen Ω)
    {F : Euc (n + 1) → ℝ} (hF : IntegrableOn F Ω volume) :
    Integrable
      (((eucSplitEquiv'' i).symm ⁻¹' Ω).indicator (fun q => F ((eucSplitEquiv'' i).symm q)))
      (volume.prod volume) := by
  let e := eucSplitEquiv'' i
  have hmp_inv : MeasurePreserving e.symm (volume.prod volume) volume :=
    (measurePreserving_eucSplitEquiv'' i).symm e
  have hpre_meas : MeasurableSet (e.symm ⁻¹' Ω) := e.symm.measurable hopen.measurableSet
  rw [integrable_indicator_iff hpre_meas]
  exact (hmp_inv.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF

private lemma interval_green_second_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω)
    {u w : Euc d → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_val : ∀ x ∈ frontier Ω, u x = 1)
    (hu_grad : ∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x)
    (hw : ContDiff ℝ 2 w)
    (i : Fin d) (x' : Fin d → ℝ)
    {a b : ℝ} (hab : a < b)
    (hIoo_sub : Set.Ioo a b ⊆ sliceSet Ω i x')
    (ha_fr : a ∈ frontier (sliceSet Ω i x'))
    (hb_fr : b ∈ frontier (sliceSet Ω i x'))
    (hIcc_cl : Set.Icc a b ⊆ closure (sliceSet Ω i x')) :
    ∫ t in Set.Ioo a b,
      ((u (coordLine i x' t) - 1) * eucPartial2 i w (coordLine i x' t) -
        w (coordLine i x' t) * eucPartial2 i u (coordLine i x' t)) = 0 := by
  have hmaps : Set.MapsTo (coordLine i x') (Set.Icc a b) (closure Ω) := fun t ht =>
    coordLine_mem_closure_of_mem_closure_sliceSet i x' (hIcc_cl ht)
  have hIcc_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  let us : ℝ → ℝ := fun t => u (coordLine i x' t) - 1
  let us' : ℝ → ℝ := derivWithin us (Set.Icc a b)
  let us'' : ℝ → ℝ := derivWithin us' (Set.Icc a b)
  let ws : ℝ → ℝ := fun t => w (coordLine i x' t)
  let ws' : ℝ → ℝ := fun t => eucPartial1 i w (coordLine i x' t)
  let ws'' : ℝ → ℝ := fun t => eucPartial2 i w (coordLine i x' t)
  have hus_c2 : ContDiffOn ℝ 2 us (Set.Icc a b) :=
    (hu.comp (contDiff_coordLine'' i x').contDiffOn hmaps).sub contDiffOn_const
  have hus'_c1 : ContDiffOn ℝ 1 us' (Set.Icc a b) :=
    hus_c2.derivWithin hIcc_uniq (m := 1) (by norm_num)
  have hus''_cont : ContinuousOn us'' (Set.Icc a b) :=
    hus'_c1.continuousOn_derivWithin hIcc_uniq (by norm_num)
  have hline_cont : Continuous (coordLine i x') := continuous_coordLine i x'
  have hws_cont : ContinuousOn ws (Set.Icc a b) :=
    (hw.continuous.comp hline_cont).continuousOn
  have hws'_cont : ContinuousOn ws' (Set.Icc a b) :=
    ((contDiff_eucPartial1'' hw i).continuous.comp hline_cont).continuousOn
  have hws''_cont : ContinuousOn ws'' (Set.Icc a b) :=
    ((continuous_eucPartial2'' hw i).comp hline_cont).continuousOn
  have hmem_Ω : ∀ t ∈ Set.Ioo a b, coordLine i x' t ∈ Ω := fun t ht => hIoo_sub ht
  have hus_d_open : ∀ t ∈ Set.Ioo a b, HasDerivAt us (eucPartial1 i u (coordLine i x' t)) t := by
    intro t ht
    have hu_at : ContDiffAt ℝ 2 u (coordLine i x' t) :=
      (hu.mono subset_closure).contDiffAt (hopen.mem_nhds (hmem_Ω t ht))
    have h1 := ((hu_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coordLine i x' t)).sub_const 1
    simpa [us, eucPartial1] using h1
  have hus'_eq_open : ∀ t ∈ Set.Ioo a b, us' t = eucPartial1 i u (coordLine i x' t) := by
    intro t ht
    have hnhds : Set.Icc a b ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
    rw [show us' t = derivWithin us (Set.Icc a b) t from rfl,
      derivWithin_of_mem_nhds hnhds, (hus_d_open t ht).deriv]
  have hus'_d_open : ∀ t ∈ Set.Ioo a b, HasDerivAt us' (eucPartial2 i u (coordLine i x' t)) t := by
    intro t ht
    have hu_at : ContDiffAt ℝ 2 u (coordLine i x' t) :=
      (hu.mono subset_closure).contDiffAt (hopen.mem_nhds (hmem_Ω t ht))
    have hp1_at : ContDiffAt ℝ 1 (eucPartial1 i u) (coordLine i x' t) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.contDiffAt.comp
        (coordLine i x' t) (hu_at.fderiv_right (m := 1) (by norm_num))
    have hcomp : HasDerivAt (fun s => eucPartial1 i u (coordLine i x' s))
        (eucPartial2 i u (coordLine i x' t)) t := by
      have h1 := (hp1_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_coordLine i x' t)
      simpa [eucPartial2] using h1
    have hev : us' =ᶠ[𝓝 t] fun s => eucPartial1 i u (coordLine i x' s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hus'_eq_open s hs
    exact hcomp.congr_of_eventuallyEq hev
  have hus''_eq_open : ∀ t ∈ Set.Ioo a b, us'' t = eucPartial2 i u (coordLine i x' t) := by
    intro t ht
    have hnhds : Set.Icc a b ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self
    rw [show us'' t = derivWithin us' (Set.Icc a b) t from rfl,
      derivWithin_of_mem_nhds hnhds, (hus'_d_open t ht).deriv]
  have hG_eq : ∀ t ∈ Set.Ioo a b,
      (u (coordLine i x' t) - 1) * eucPartial2 i w (coordLine i x' t) -
        w (coordLine i x' t) * eucPartial2 i u (coordLine i x' t) =
      us t * ws'' t - ws t * us'' t := by
    intro t ht
    dsimp only [us, ws, ws'']
    rw [hus''_eq_open t ht]
  have hcont_integrand : ContinuousOn (fun t => us t * ws'' t - ws t * us'' t) (Set.Icc a b) :=
    (hus_c2.continuousOn.mul hws''_cont).sub (hws_cont.mul hus''_cont)
  rw [setIntegral_congr_fun measurableSet_Ioo hG_eq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le]
  have hus_d : ∀ t ∈ Set.Ioo a b, HasDerivAt us (us' t) t := fun t ht => by
    rw [hus'_eq_open t ht]
    exact hus_d_open t ht
  have hus'_d : ∀ t ∈ Set.Ioo a b, HasDerivAt us' (us'' t) t := fun t ht => by
    rw [hus''_eq_open t ht]
    exact hus'_d_open t ht
  have hws_d : ∀ t ∈ Set.Ioo a b, HasDerivAt ws (ws' t) t := fun t _ =>
    (hw.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coordLine i x' t)
  have hws'_d : ∀ t ∈ Set.Ioo a b, HasDerivAt ws' (ws'' t) t := fun t _ =>
    ((contDiff_eucPartial1'' hw i).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_coordLine i x' t)
  have hint_1d : IntervalIntegrable (fun t => us t * ws'' t - ws t * us'' t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab.le]
  have hgreen1d := green_second_1d_Ioo hab.le hus_c2.continuousOn hus'_c1.continuousOn
    hws_cont hws'_cont hus_d hus'_d hws_d hws'_d hint_1d
  have hpa_fr : coordLine i x' a ∈ frontier Ω :=
    coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i x' ha_fr
  have hpb_fr : coordLine i x' b ∈ frontier Ω :=
    coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i x' hb_fr
  have hus_a : us a = 0 := by simp [us, hu_val _ hpa_fr]
  have hus_b : us b = 0 := by simp [us, hu_val _ hpb_fr]
  have hus'_a : us' a = 0 := by
    have hd_comp : HasDerivWithinAt (fun t => u (coordLine i x' t)) 0 (Set.Icc a b) a := by
      have h1 := (hu_grad _ hpa_fr).comp_hasDerivWithinAt a
        (hasDerivAt_coordLine i x' a).hasDerivWithinAt hmaps
      simpa using h1
    have hd_us : HasDerivWithinAt us 0 (Set.Icc a b) a := hd_comp.sub_const 1
    exact hd_us.derivWithin (hIcc_uniq a (Set.left_mem_Icc.mpr hab.le))
  have hus'_b : us' b = 0 := by
    have hd_comp : HasDerivWithinAt (fun t => u (coordLine i x' t)) 0 (Set.Icc a b) b := by
      have h1 := (hu_grad _ hpb_fr).comp_hasDerivWithinAt b
        (hasDerivAt_coordLine i x' b).hasDerivWithinAt hmaps
      simpa using h1
    have hd_us : HasDerivWithinAt us 0 (Set.Icc a b) b := hd_comp.sub_const 1
    exact hd_us.derivWithin (hIcc_uniq b (Set.right_mem_Icc.mpr hab.le))
  rw [hgreen1d, hus_a, hus_b, hus'_a, hus'_b]
  ring

/--
**Coordinate-Wise General Open-Bounded Green's Second Identity
(`open_bounded_coord_green_second_zero`)**:
For **every** open bounded set `Ω ⊆ Euc d` in **every** dimension `d : ℕ` (with NO convexity,
finite-slice, or boundary regularity hypothesis), any `u ∈ C²(closure Ω)` satisfying `u = 1` and
`HasFDerivWithinAt u 0 (closure Ω) x` on `frontier Ω`, any globally `C²` test function
`w : Euc d → ℝ`, and every coordinate axis `i : Fin d`:
`∫ x in Ω, ((u x - 1) * ∂_i² w x - w x * ∂_i² u x) = 0`.
-/
theorem open_bounded_coord_green_second_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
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
    let F : Euc (n + 1) → ℝ := fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x
    rcases continuousOn_and_bounded_coord_green_integrand hopen hbdd hu hw i with
      ⟨hF_cont, M, _, hF_bound⟩
    have hF_int : IntegrableOn F Ω volume :=
      integrableOn_of_continuousOn_bounded'' hopen hbdd hF_cont hF_bound
    rw [setIntegral_eq_prod_indicator_split'' i hopen F]
    rw [MeasureTheory.integral_prod_symm _ (integrable_prod_indicator_of_integrableOn'' i hopen hF_int)]
    have hslice : ∀ y : Fin n → ℝ,
        ∫ t : ℝ,
          ((eucSplitEquiv'' i).symm ⁻¹' Ω).indicator
            (fun q => F ((eucSplitEquiv'' i).symm q)) (t, y) = 0 := by
      intro y
      set x' : Fin (n + 1) → ℝ := i.insertNth (α := fun _ => ℝ) (0 : ℝ) y with hx'_def
      set sl : Set ℝ := sliceSet Ω i x' with hsl_def
      let G : ℝ → ℝ := fun t => F (coordLine i x' t)
      have hind_eq :
          (fun t : ℝ =>
            ((eucSplitEquiv'' i).symm ⁻¹' Ω).indicator
              (fun q => F ((eucSplitEquiv'' i).symm q)) (t, y)) =
          sl.indicator G := by
        ext t
        have hmem_iff : (t, y) ∈ (eucSplitEquiv'' i).symm ⁻¹' Ω ↔ t ∈ sl := by
          simp only [Set.mem_preimage, hsl_def, sliceSet, Set.mem_setOf_eq,
            eucSplitEquiv''_symm_eq_coordLine, ← hx'_def]
        by_cases ht : t ∈ sl
        · have ht' : (t, y) ∈ (eucSplitEquiv'' i).symm ⁻¹' Ω := hmem_iff.mpr ht
          simp only [Set.indicator, ht, ht', ↓reduceIte, G, eucSplitEquiv''_symm_eq_coordLine,
            ← hx'_def]
        · have ht' : (t, y) ∉ (eucSplitEquiv'' i).symm ⁻¹' Ω := mt hmem_iff.mp ht
          simp only [Set.indicator, ht, ht', ↓reduceIte]
      have hsl_open : IsOpen sl := sliceSet_isOpen hopen i x'
      have hsl_bdd : Bornology.IsBounded sl := sliceSet_isBounded hbdd i x'
      have hG_cont : ContinuousOn G sl :=
        hF_cont.comp (continuous_coordLine i x').continuousOn fun t ht => ht
      have hG_bound : ∀ t ∈ sl, ‖G t‖ ≤ M := fun t ht => hF_bound _ ht
      have hG_int : IntegrableOn G sl volume :=
        integrableOn_real_of_continuousOn_bounded hsl_open hsl_bdd hG_cont hG_bound
      rw [hind_eq, integral_indicator hsl_open.measurableSet]
      rcases open_bounded_real_eq_countable_disjoint_Ioo hsl_open hsl_bdd with
        ⟨C, hC_dich, hC_disj, hC_eq⟩
      have hC_meas : ∀ k : ℕ, MeasurableSet (C k) := by
        intro k
        rcases hC_dich k with hEmpty | ⟨a, b, _, hIoo, _, _, _⟩
        · rw [hEmpty]; exact MeasurableSet.empty
        · rw [hIoo]; exact measurableSet_Ioo
      have hG_int_union : IntegrableOn G (⋃ k : ℕ, C k) volume := by
        rwa [← hC_eq]
      rw [hC_eq, MeasureTheory.integral_iUnion hC_meas hC_disj hG_int_union]
      have hterm_zero : ∀ k : ℕ, ∫ t in C k, G t = 0 := by
        intro k
        rcases hC_dich k with hEmpty | ⟨a, b, hab, hIoo, ha_fr, hb_fr, hIcc⟩
        · rw [hEmpty, setIntegral_empty]
        · rw [hIoo]
          have hsub : Set.Ioo a b ⊆ sliceSet Ω i x' := by
            rw [← hsl_def, hC_eq, ← hIoo]
            exact Set.subset_iUnion C k
          exact interval_green_second_zero hopen hu hu_val hu_grad hw i x' hab hsub
            ha_fr hb_fr hIcc
      simp [hterm_zero]
    simp [hslice]

/--
**All-Dimensional General Open-Bounded Green's Second Identity
(`open_bounded_satisfiesGreenSecondId`)**:
**Every** open bounded set `Ω ⊆ Euc d` in **every** dimension `d : ℕ` satisfies
`SatisfiesGreenSecondId Ω`, eliminating all convexity, finite-slice, boundary-regularity, and
conformal-map restrictions.
-/
theorem open_bounded_satisfiesGreenSecondId {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    SatisfiesGreenSecondId Ω := by
  intro u w hu hu_val hu_grad hw
  have hcoord_int : ∀ i : Fin d,
      IntegrableOn (fun x => (u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x) Ω volume := by
    intro i
    rcases continuousOn_and_bounded_coord_green_integrand hopen hbdd hu hw i with
      ⟨hcont, M, _, hbound⟩
    exact integrableOn_of_continuousOn_bounded'' hopen hbdd hcont hbound
  have hsum_zero :
      ∫ x in Ω, (∑ i : Fin d,
        ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x)) = 0 := by
    rw [integral_finset_sum Finset.univ fun i _ => hcoord_int i]
    exact Finset.sum_eq_zero fun i _ =>
      open_bounded_coord_green_second_zero hopen hbdd u w hu hu_val hu_grad hw i
  have hcongr :
      ∫ x in Ω, (∑ i : Fin d,
        ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x)) =
      ∫ x in Ω, ((u x * laplacian w x - w x * laplacian u x) - laplacian w x) := by
    refine setIntegral_congr_fun hopen.measurableSet fun x _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (u x - 1) * laplacian w x - w x * laplacian u x = _
    ring
  rw [hcongr] at hsum_zero
  have hint_rhs : IntegrableOn (fun x => laplacian w x) Ω volume := by
    have hcomp : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    exact ((continuous_laplacian_euc'' hw).continuousOn.integrableOn_compact hcomp).mono_set
      subset_closure
  have hint_diff : IntegrableOn
      (fun x => (u x * laplacian w x - w x * laplacian u x) - laplacian w x) Ω volume := by
    have hsum_int : IntegrableOn
        (fun x => ∑ i : Fin d, ((u x - 1) * eucPartial2 i w x - w x * eucPartial2 i u x))
        Ω volume :=
      integrable_finset_sum Finset.univ fun i _ => hcoord_int i
    refine hsum_int.congr_fun (fun x _ => ?_) hopen.measurableSet
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (u x - 1) * laplacian w x - w x * laplacian u x = _
    ring
  have hint_lhs : IntegrableOn (fun x => u x * laplacian w x - w x * laplacian u x) Ω volume := by
    have hEq : (fun x => u x * laplacian w x - w x * laplacian u x) =
        (fun x => (u x * laplacian w x - w x * laplacian u x) - laplacian w x) +
          (fun x => laplacian w x) := by
      ext x; simp
    rw [hEq]
    exact hint_diff.add hint_rhs
  rw [integral_sub hint_lhs hint_rhs] at hsum_zero
  linarith

/--
**All-Dimensional `IsC2Domain` Green's Second Identity (`isC2Domain_satisfiesGreenSecondId`)**:
Every bounded `C²` domain `Ω ⊆ Euc d` in every dimension `d : ℕ` satisfies
`SatisfiesGreenSecondId Ω`.
-/
theorem isC2Domain_satisfiesGreenSecondId {d : ℕ} {Ω : Set (Euc d)}
    (hdom : IsC2Domain Ω) :
    SatisfiesGreenSecondId Ω :=
  open_bounded_satisfiesGreenSecondId hdom.1.1 hdom.1.2.2.1

end GeneralOpenBoundedGreen

/-! ## Section 3: Unconditional Forward Target 5, Fourier-Sphere Vanishing & Target Reductions -/

section ForwardTarget5AndTargetImplications

/--
**Unconditional Forward Target 5 for Every Bounded Open Set in Every Dimension `d ≥ 1`
(`target5_forward_all_open_bounded`)**:
For every dimension `d ≥ 1` and every bounded open set `Ω ⊆ Euc d`, existence of a Schiffer
overdetermined Neumann solution `(u, μ)` unconditionally implies `¬ HasPompeiuProperty Ω`.
-/
theorem target5_forward_all_open_bounded {d : ℕ} (hd : 1 ≤ d) {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    (∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ) →
      ¬ HasPompeiuProperty Ω := by
  rintro ⟨u, μ, hsch⟩
  exact schiffer_implies_not_pompeiu_of_green hd hsch
    (open_bounded_satisfiesGreenSecondId hopen hbdd)

/--
**Unconditional Forward Half of Part I Target 5 (`target5_forward_isC2Domain`)**:
For every dimension `d ≥ 2` and every `IsC2Domain Ω ⊆ Euc d`, existence of a Schiffer
overdetermined Neumann solution `(u, μ)` unconditionally implies `¬ HasPompeiuProperty Ω`.
This completely closes the forward implication of `ChallengeSpecs.Target_SchifferPompeiuEquivalence`.
-/
theorem target5_forward_isC2Domain (d : ℕ) (hd : 2 ≤ d) (Ω : Set (Euc d))
    (hdom : IsC2Domain Ω) :
    (∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ) →
      ¬ HasPompeiuProperty Ω :=
  target5_forward_all_open_bounded (by omega) hdom.1.1 hdom.1.2.2.1

/--
**Unconditional Fourier-Sphere Vanishing for Every Bounded Open Set
(`open_bounded_schiffer_implies_fourierChar_sphere_zero`)**:
For every dimension `d : ℕ` and every bounded open set `Ω ⊆ Euc d`, any Schiffer overdetermined
Neumann solution `(u, μ)` forces `fourierChar Ω ξ = 0` on the entire frequency sphere
`‖ξ‖ ^ 2 = μ`.
-/
theorem open_bounded_schiffer_implies_fourierChar_sphere_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {u : Euc d → ℝ} {μ : ℝ} (hsch : IsSchifferOverdetermined Ω u μ) :
    ∀ ξ : Euc d, ‖ξ‖ ^ 2 = μ → fourierChar Ω ξ = 0 :=
  schiffer_implies_fourierChar_sphere_zero hbdd
    (open_bounded_satisfiesGreenSecondId hopen hbdd) hsch

/--
**Unconditional Part I Target Reduction (`target2_implies_target1`)**:
Existence of a 2D `C²` non-ball Schiffer overdetermined domain
(`ChallengeSpecs.Target_MainSchifferOverdetermined2D`) unconditionally implies existence of a
2D non-ball Pompeiu counterexample (`ChallengeSpecs.Target_MainPompeiuCounterexample2D`).
-/
theorem target2_implies_target1 :
    ChallengeSpecs.Target_MainSchifferOverdetermined2D →
      ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  rintro ⟨Ω, u, μ, hC2, hnotball, hsch⟩
  exact ⟨Ω, hC2.1, hnotball, target5_forward_isC2Domain 2 le_rfl Ω hC2 ⟨u, μ, hsch⟩⟩

/--
**Unconditional Part I Target Reduction (`target4_implies_target2_and_target1`)**:
Existence of a 2D chiral completely asymmetric Schiffer domain
(`ChallengeSpecs.Target_ChiralAsymmetric2D`) unconditionally implies both
`ChallengeSpecs.Target_MainSchifferOverdetermined2D` and
`ChallengeSpecs.Target_MainPompeiuCounterexample2D`.
-/
theorem target4_implies_target2_and_target1 :
    ChallengeSpecs.Target_ChiralAsymmetric2D →
      ChallengeSpecs.Target_MainSchifferOverdetermined2D ∧
      ChallengeSpecs.Target_MainPompeiuCounterexample2D := by
  rintro ⟨Ω, u, μ, hC2, hnotball, hsch, _⟩
  have h2 : ChallengeSpecs.Target_MainSchifferOverdetermined2D :=
    ⟨Ω, u, μ, hC2, hnotball, hsch⟩
  exact ⟨h2, target2_implies_target1 h2⟩

end ForwardTarget5AndTargetImplications

end PompeiuMathlib
