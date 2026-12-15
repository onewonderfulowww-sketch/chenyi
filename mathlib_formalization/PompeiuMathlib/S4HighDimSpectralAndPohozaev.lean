import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S4Target6MeasurePompeiu
import PompeiuMathlib.S4ConvexGreenAndHighDimWitness
import PompeiuMathlib.S4Target5FourierAndSmoothEquiv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.LocallyConnected

/-!
# S4 Module (Segment D): All-Dimensional Coordinate Divergence Theorem, Unconditional Pohozaev
# Mass & Rayleigh Energy Identities (Monograph G1.1), Similarity Scaling Invariance, and
# Weighted `L^p_α(ℝ^d)` Universal Pompeiu Theorem (Monograph B2a.1)

This module proves four unconditional, all-dimensional flagship theorems in Mathlib 4 over
genuine `Euc d = EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume`, Bochner integrals `∫`,
and Fréchet derivatives `fderiv` (with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom `axiom`s, and ZERO compiler warnings):

## 1. General Bounded-Open Coordinate Divergence Theorem (`open_bounded_integral_coord_deriv_eq_zero`)
- Decomposes every open bounded 1D set `U ⊆ ℝ` into its countable pairwise-disjoint family of
  connected components `Ioo a_n b_n` with `a_n, b_n ∈ frontier U` and `Icc a_n b_n ⊆ closure U`
  (`open_bounded_real_integral_deriv_eq_zero`).
- Combines 1D Fundamental Theorem of Calculus, countable disjoint union integration
  (`MeasureTheory.integral_iUnion`), and Fubini's theorem (`volume_preserving_piFinSuccAbove`)
  to prove `∫ x in Ω, dP x = 0` for EVERY open bounded set `Ω ⊆ Euc d` (no convexity, no
  finite-slice assumption, and no boundary smoothness required!) and every `P ∈ C⁰(closure Ω)`
  vanishing on `frontier Ω` with bounded `AEStronglyMeasurable` coordinate derivative `dP` on `Ω`.
- Proves the universal interior-ball gradient distance bound
  `fderiv_le_mul_dist_frontier_of_contDiffOn_closure`: for EVERY open bounded `Ω ⊆ Euc d` and
  every `u ∈ C²(closure Ω)` with `HasFDerivWithinAt u 0 (closure Ω) z` on `frontier Ω`, there is
  `M ≥ 0` with `‖fderiv ℝ u x‖ ≤ M * dist x x₀` for all `x ∈ Ω` and `x₀ ∈ frontier Ω`. Hence
  the zero-extended partial derivatives `zeroExtPartial Ω j u` are `ContinuousOn (closure Ω)`
  and vanish on `frontier Ω`.

## 2. Unconditional All-Dimensional Pohozaev Mass Identity, Zero Mean & Exact Rayleigh Energy
##    (Monograph Theorem G1.1)
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d`, and EVERY Schiffer solution
`IsSchifferOverdetermined Ω u μ`:
- **`schiffer_integral_eq_zero`**: `∫ x in Ω, u x = 0`.
- **`schiffer_dirichlet_energy_sum_eq`** & **`schiffer_dirichlet_energy_eq`**:
  `∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = μ * ∫ x in Ω, (u x) ^ 2`.
- **`schiffer_pohozaev_mass_identity`** (Flagship Monograph Theorem G1.1):
  `∫ x in Ω, (u x) ^ 2 = ((d : ℝ) / 2) * (volume Ω).toReal`,
  proved via the Rellich–Pohozaev vector field
  `P_i(x) = 2 (x · ∇u) ∂_i u - |∇u|² x_i + μ (u² - 1) x_i` and Schwarz symmetry
  (`ContDiffAt.isSymmSndFDerivAt`).
- **`schiffer_exact_rayleigh_energy`** & **`schiffer_exact_rayleigh_norm_energy`**:
  `∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = ((d : ℝ) / 2) * μ * (volume Ω).toReal`.
- **`schiffer_exists_point_sq_ge_half_dim`**: if `Ω.Nonempty`, then
  `∃ x ∈ Ω, ((d : ℝ) / 2) ≤ (u x) ^ 2` (so in every dimension `d ≥ 3`, `|u|` strictly exceeds
  its boundary value `1` somewhere inside `Ω`).

## 3. Exact Similarity Scaling Invariance of Schiffer Solutions & Isospectral Quantity `μ · Vol(Ω)^{2/d}`
- **`scaleDomain`**: homothetic dilation `t • Ω = (fun x => t • x) '' Ω`.
- **`isSchifferOverdetermined_scale`**: for `t > 0`,
  `IsSchifferOverdetermined Ω u μ → IsSchifferOverdetermined (scaleDomain t Ω) (fun y => u (t⁻¹ • y)) (μ / t ^ 2)`.
- **`schiffer_scale_invariant_eigenvalue_volume`**: for `d ≥ 1` and `t > 0`,
  `(μ / t ^ 2) * (volume (scaleDomain t Ω)).toReal ^ ((2 : ℝ) / (d : ℝ)) = μ * (volume Ω).toReal ^ ((2 : ℝ) / (d : ℝ))`.

## 4. All-Dimensional Weighted `L^p_α(ℝ^d)` Universal Pompeiu Theorem (Monograph Theorem B2a.1)
- **`integrable_one_add_norm_rpow_neg`**: for every `d : ℕ` and every `β > d`,
  `(1 + ‖x‖)^(-β) ∈ L¹(Euc d)` via product domination `(1 + ‖x‖)^(-β) ≤ ∏_i (1 + |x_i|)^(-β/d)`.
- **`integrable_of_inWeightedLp_subcritical`**: for every `d : ℕ`, every `p ≥ 1`, and every
  subcritical weight `(p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (p - 1) < α)`,
  `InWeightedLp α p f` (from `CoreDefinitions.lean`: `|f(x)|^p (1 + ‖x‖)^α ∈ L¹`) implies
  `Integrable f volume` via Young's inequality. (Also provides the norm-weighted corollary
  `integrable_of_inWeightedLp_norm_subcritical` for `InWeightedLp (α * p) p f` under
  `α > d * (1 - 1 / p)`.)
- **`weighted_lp_universal_pompeiu_ae`** & **`weighted_lp_continuous_universal_pompeiu`**
  (and norm-weighted counterparts): every subcritical weighted `L^p_α` function with vanishing
  Pompeiu integrals over all orientation-preserving rigid-motion images `σ(Ω)` of any open,
  nonempty, bounded set `Ω ⊆ Euc d` vanishes a.e. (and everywhere when continuous).

## References
- F. Rellich, *Darstellung der Eigenwerte von `Δu + λu = 0` durch ein Randintegral*,
  Math. Z. 46 (1940), 635–636.
- S. I. Pohozaev, *On the eigenfunctions of the equation `Δu + λf(u) = 0`*,
  Dokl. Akad. Nauk SSSR 165 (1965), 36–39 (Soviet Math. Dokl. 6 (1965), 1408–1411).
- L. Brown, B. M. Schreiber, B. A. Taylor, *Spectral synthesis and the Pompeiu problem*,
  Ann. Inst. Fourier 23(3) (1973), 125–154.
- C. A. Berenstein, *An inverse spectral theorem and its relation to the Pompeiu problem*,
  J. Analyse Math. 37 (1980), 128–144.
- Monograph Theorems G1.1 (Pohozaev mass identity & exact Rayleigh energy) and B2a.1
  (universal weighted `L^p_α` / finite Radon measure Pompeiu property).
-/

namespace PompeiuMathlib

open Set Filter Metric MeasureTheory Topology
open scoped BigOperators RealInnerProductSpace Pointwise

/-! ## Section 1: General Bounded-Open Coordinate Divergence Theorem & Schiffer Boundary Regularity -/

section CoordDivergence

/--
**1D Open Bounded Integral of Derivative with Zero Boundary Trace**:
If `U : Set ℝ` is open and bounded, `f` is continuous on `closure U` and vanishes on `frontier U`,
and `f'` is the derivative of `f` on `U` with `IntegrableOn f' U volume`, then `∫ t in U, f' t = 0`.
Proved by decomposing `U` into its countable pairwise-disjoint family of connected components
`(a_n, b_n)` and applying the Fundamental Theorem of Calculus on each component.
-/
theorem open_bounded_real_integral_deriv_eq_zero {U : Set ℝ}
    (hopen : IsOpen U) (hbdd : Bornology.IsBounded U)
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (closure U))
    (hf_zero : ∀ t ∈ frontier U, f t = 0)
    (hf_deriv : ∀ t ∈ U, HasDerivAt f (f' t) t)
    (hf'_int : IntegrableOn f' U volume) :
    ∫ t in U, f' t = 0 := by
  let S : Set (Set ℝ) := {C : Set ℝ | ∃ t ∈ U, C = connectedComponentIn U t}
  have hcomp_props : ∀ C ∈ S,
      IsOpen C ∧
      C ⊆ U ∧
      sInf C < sSup C ∧
      C = Set.Ioo (sInf C) (sSup C) ∧
      sInf C ∈ frontier U ∧
      sSup C ∈ frontier U ∧
      Set.Icc (sInf C) (sSup C) ⊆ closure U := by
    rintro C ⟨t₀, ht₀, rfl⟩
    have hC_sub : connectedComponentIn U t₀ ⊆ U := connectedComponentIn_subset U t₀
    have hC_open : IsOpen (connectedComponentIn U t₀) := hopen.connectedComponentIn
    have hC_bdd : Bornology.IsBounded (connectedComponentIn U t₀) := hbdd.subset hC_sub
    have hC_conn : IsConnected (connectedComponentIn U t₀) :=
      isConnected_connectedComponentIn_iff.mpr ht₀
    have hC_conv : Convex ℝ (connectedComponentIn U t₀) :=
      convex_iff_ordConnected.mpr hC_conn.isPreconnected.ordConnected
    have hC_ne : (connectedComponentIn U t₀).Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
    rcases open_bounded_convex_real_eq_Ioo hC_open hC_bdd hC_conv hC_ne with
      ⟨hlt, hioo, hinf_frC, hsup_frC, hIcc_clC⟩
    have hcl_sub : closure (connectedComponentIn U t₀) ⊆ closure U := closure_mono hC_sub
    have hinf_not_U : sInf (connectedComponentIn U t₀) ∉ U := by
      intro hmemU
      rcases Metric.isOpen_iff.mp hopen _ hmemU with ⟨δ, hδ_pos, hδ_sub⟩
      set a := sInf (connectedComponentIn U t₀)
      set b := sSup (connectedComponentIn U t₀)
      set s := min (a + δ / 2) ((a + b) / 2)
      have hs_gt : a < s := lt_min (by linarith) (by linarith)
      have hs_lt : s < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hs_C : s ∈ connectedComponentIn U t₀ := hioo.symm ▸ ⟨hs_gt, hs_lt⟩
      have hs_ball : s ∈ Metric.ball a δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs_le : s ≤ a + δ / 2 := min_le_left _ _
        constructor <;> linarith
      have hball_conn : IsPreconnected (Metric.ball a δ) :=
        (convex_ball a δ).isPreconnected
      have hball_sub_comp : Metric.ball a δ ⊆ connectedComponentIn U s :=
        hball_conn.subset_connectedComponentIn hs_ball hδ_sub
      have hcomp_eq : connectedComponentIn U s = connectedComponentIn U t₀ :=
        (connectedComponentIn_eq hs_C).symm
      have ha_in_C : a ∈ connectedComponentIn U t₀ :=
        hcomp_eq ▸ hball_sub_comp (Metric.mem_ball_self hδ_pos)
      rw [frontier, hC_open.interior_eq] at hinf_frC
      exact hinf_frC.2 ha_in_C
    have hsup_not_U : sSup (connectedComponentIn U t₀) ∉ U := by
      intro hmemU
      rcases Metric.isOpen_iff.mp hopen _ hmemU with ⟨δ, hδ_pos, hδ_sub⟩
      set a := sInf (connectedComponentIn U t₀)
      set b := sSup (connectedComponentIn U t₀)
      set s := max (b - δ / 2) ((a + b) / 2)
      have hs_gt : a < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hs_lt : s < b := max_lt (by linarith) (by linarith)
      have hs_C : s ∈ connectedComponentIn U t₀ := hioo.symm ▸ ⟨hs_gt, hs_lt⟩
      have hs_ball : s ∈ Metric.ball b δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs_ge : b - δ / 2 ≤ s := le_max_left _ _
        constructor <;> linarith
      have hball_conn : IsPreconnected (Metric.ball b δ) :=
        (convex_ball b δ).isPreconnected
      have hball_sub_comp : Metric.ball b δ ⊆ connectedComponentIn U s :=
        hball_conn.subset_connectedComponentIn hs_ball hδ_sub
      have hcomp_eq : connectedComponentIn U s = connectedComponentIn U t₀ :=
        (connectedComponentIn_eq hs_C).symm
      have hb_in_C : b ∈ connectedComponentIn U t₀ :=
        hcomp_eq ▸ hball_sub_comp (Metric.mem_ball_self hδ_pos)
      rw [frontier, hC_open.interior_eq] at hsup_frC
      exact hsup_frC.2 hb_in_C
    have hinf_frU : sInf (connectedComponentIn U t₀) ∈ frontier U := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hcl_sub (frontier_subset_closure hinf_frC), hinf_not_U⟩
    have hsup_frU : sSup (connectedComponentIn U t₀) ∈ frontier U := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hcl_sub (frontier_subset_closure hsup_frC), hsup_not_U⟩
    exact ⟨hC_open, hC_sub, hlt, hioo, hinf_frU, hsup_frU, hIcc_clC.trans hcl_sub⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun C : S => C.1) := by
    intro C₁ C₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases C₁.2 with ⟨t₁, _, hC₁⟩
    rcases C₂.2 with ⟨t₂, _, hC₂⟩
    have hx₁' : x ∈ connectedComponentIn U t₁ := hC₁ ▸ hx₁
    have hx₂' : x ∈ connectedComponentIn U t₂ := hC₂ ▸ hx₂
    have heq : C₁.1 = C₂.1 := by
      rw [hC₁, hC₂, connectedComponentIn_eq hx₁', ← connectedComponentIn_eq hx₂']
    exact hne (Subtype.ext heq)
  have hS_countable : Countable S := by
    have hrat : ∀ C : S, ∃ q : ℚ, (q : ℝ) ∈ C.1 := fun C => by
      rcases hcomp_props C.1 C.2 with ⟨_, _, hlt, hioo, _, _, _⟩
      rcases exists_rat_btwn hlt with ⟨q, hq1, hq2⟩
      exact ⟨q, hioo.symm ▸ ⟨hq1, hq2⟩⟩
    choose φ hφ using hrat
    have hφ_inj : Function.Injective φ := by
      intro C₁ C₂ heq
      by_contra hne
      have h1 : (φ C₁ : ℝ) ∈ C₁.1 := hφ C₁
      have h2 : (φ C₁ : ℝ) ∈ C₂.1 := heq ▸ hφ C₂
      exact Set.disjoint_left.mp (hdisj hne) h1 h2
    exact hφ_inj.countable
  have hunion : (⋃ C : S, C.1) = U := by
    ext t
    simp only [Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨C, hC, htC⟩
      exact (hcomp_props C hC).2.1 htC
    · intro htU
      exact ⟨connectedComponentIn U t, ⟨t, htU, rfl⟩, mem_connectedComponentIn htU⟩
  have hmeas : ∀ C : S, MeasurableSet C.1 := fun C => (hcomp_props C.1 C.2).1.measurableSet
  have hC_zero : ∀ C : S, ∫ t in C.1, f' t = 0 := by
    intro C
    rcases hcomp_props C.1 C.2 with ⟨_, hC_sub, hlt, hioo, hinf_fr, hsup_fr, hIcc_cl⟩
    set a := sInf C.1
    set b := sSup C.1
    have hint_ioo : IntegrableOn f' (Set.Ioo a b) volume := by
      rw [← hioo]
      exact hf'_int.mono_set hC_sub
    have hint_int : IntervalIntegrable f' volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hint_ioo
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
      (hf_cont.mono hIcc_cl)
      (fun t ht => hf_deriv t (hC_sub (hioo.symm ▸ ht)))
      hint_int
    rw [hioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
      hftc, hf_zero b hsup_fr, hf_zero a hinf_fr, sub_self]
  rw [← hunion, MeasureTheory.integral_iUnion hmeas hdisj (hunion.symm ▸ hf'_int)]
  simp [hC_zero]

private noncomputable def splitEucEquiv {n : ℕ} (i : Fin (n + 1)) :
    Euc (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin (n + 1))).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)

private lemma measurePreserving_splitEucEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (splitEucEquiv i) volume (volume.prod volume) :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin (n + 1)))

private lemma splitEucEquiv_symm_eq_coordLine {n : ℕ} (i : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    (splitEucEquiv i).symm (t, y) =
      coordLine i (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) t := by
  ext j
  change (i.insertNth (α := fun _ => ℝ) t y) j =
    Function.update (i.insertNth (α := fun _ => ℝ) (0 : ℝ) y) i t j
  refine Fin.succAboveCases i ?_ ?_ j
  · simp
  · intro k
    simp [Function.update_of_ne (i.succAbove_ne k)]

private lemma coordLine_coordLine {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) (t s : ℝ) :
    coordLine i (coordLine i x' t) s = coordLine i x' s := by
  ext j
  change Function.update (Function.update x' i t) i s j = Function.update x' i s j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma coordLine_self {d : ℕ} (i : Fin d) (x : Euc d) :
    coordLine i x (x i) = x := by
  ext j
  change Function.update (x : Fin d → ℝ) i (x i) j = x j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji]

private lemma coordLine_apply_self {d : ℕ} (i : Fin d) (x' : Fin d → ℝ) (t : ℝ) :
    (coordLine i x' t) i = t := by
  change Function.update x' i t i = t
  simp

private lemma coordLine_apply_ne {d : ℕ} {i j : Fin d} (hji : j ≠ i) (x' : Fin d → ℝ) (t : ℝ) :
    (coordLine i x' t) j = x' j := by
  change Function.update x' i t j = x' j
  exact Function.update_of_ne hji t x'

/--
**General Bounded-Open Coordinate Divergence Theorem for Zero-Trace `C¹` Vector Fields
(`open_bounded_integral_coord_deriv_eq_zero`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω : Set (Euc d)`, every coordinate `i : Fin d`,
and every function `P : Euc d → ℝ` that is continuous on `closure Ω`, vanishes on `frontier Ω`,
and has a bounded `AEStronglyMeasurable` coordinate derivative `dP` along `e_i` on `Ω`:
`∫ x in Ω, dP x = 0`.
-/
theorem open_bounded_integral_coord_deriv_eq_zero {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin d)
    {P dP : Euc d → ℝ}
    (hP_cont : ContinuousOn P (closure Ω))
    (hP_zero : ∀ x ∈ frontier Ω, P x = 0)
    (hdP : ∀ x ∈ Ω, HasDerivAt (fun t => P (coordLine i x t)) (dP x) (x i))
    (hdP_meas : AEStronglyMeasurable dP (volume.restrict Ω))
    (hdP_bdd : ∃ M : ℝ, ∀ x ∈ Ω, |dP x| ≤ M) :
    ∫ x in Ω, dP x = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    rcases hdP_bdd with ⟨M, hM⟩
    haveI : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by simpa using hbdd.measure_lt_top⟩
    have hdP_int : IntegrableOn dP Ω volume := by
      refine (integrable_const M).mono' hdP_meas ?_
      rw [ae_restrict_iff' hopen.measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      rw [Real.norm_eq_abs]
      exact hM x hx
    let e := splitEucEquiv i
    have hmp : MeasurePreserving e volume (volume.prod volume) := measurePreserving_splitEucEquiv i
    have hmp_inv : MeasurePreserving e.symm (volume.prod volume) volume := hmp.symm e
    have hpre_meas : MeasurableSet (e.symm ⁻¹' Ω) := e.symm.measurable hopen.measurableSet
    have himg_eq : e '' Ω = e.symm ⁻¹' Ω := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [e.symm_apply_apply] using hx
      · intro hp
        exact ⟨e.symm p, hp, e.apply_symm_apply p⟩
    let G : ℝ × (Fin n → ℝ) → ℝ :=
      (e.symm ⁻¹' Ω).indicator (fun q => dP (e.symm q))
    have hG_int : Integrable G (volume.prod volume) := by
      rw [integrable_indicator_iff hpre_meas]
      exact (hmp_inv.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hdP_int
    have hpull : ∫ x in Ω, dP x = ∫ p : ℝ × (Fin n → ℝ), G p ∂(volume.prod volume) := by
      have h1 : ∫ p in e.symm ⁻¹' Ω, dP (e.symm p) ∂(volume.prod volume) = ∫ x in Ω, dP x := by
        rw [← himg_eq]
        have h := hmp.setIntegral_image_emb e.measurableEmbedding (fun p => dP (e.symm p)) Ω
        simpa [e.symm_apply_apply] using h
      rw [← h1, integral_indicator hpre_meas]
    rw [hpull, MeasureTheory.integral_prod_symm G hG_int]
    have hae_slice : ∀ᵐ y : Fin n → ℝ ∂volume, Integrable (fun t : ℝ => G (t, y)) volume :=
      (integrable_prod_iff' hG_int.aestronglyMeasurable).mp hG_int |>.1
    have hslice_zero : (fun y : Fin n → ℝ => ∫ t : ℝ, G (t, y)) =ᵐ[volume] 0 := by
      filter_upwards [hae_slice] with y hy_int
      set x' : Fin (n + 1) → ℝ := i.insertNth (α := fun _ => ℝ) (0 : ℝ) y with hx'_def
      set sl : Set ℝ := sliceSet Ω i x' with hsl_def
      have hind_eq : (fun t : ℝ => G (t, y)) = sl.indicator (fun t : ℝ => dP (coordLine i x' t)) := by
        ext t
        have hmem_iff : (t, y) ∈ e.symm ⁻¹' Ω ↔ t ∈ sl := by
          simp only [Set.mem_preimage, hsl_def, sliceSet, Set.mem_setOf_eq,
            e, splitEucEquiv_symm_eq_coordLine, ← hx'_def]
        by_cases ht : t ∈ sl
        · have ht' : (t, y) ∈ e.symm ⁻¹' Ω := hmem_iff.mpr ht
          simp only [G, Set.indicator, ht, ht', ↓reduceIte, e, splitEucEquiv_symm_eq_coordLine,
            ← hx'_def]
        · have ht' : (t, y) ∉ e.symm ⁻¹' Ω := mt hmem_iff.mp ht
          simp only [G, Set.indicator, ht, ht', ↓reduceIte]
      have hsl_open : IsOpen sl := sliceSet_isOpen hopen i x'
      have hsl_bdd : Bornology.IsBounded sl := sliceSet_isBounded hbdd i x'
      have hint_sl : IntegrableOn (fun t : ℝ => dP (coordLine i x' t)) sl volume := by
        rw [hind_eq] at hy_int
        exact (integrable_indicator_iff hsl_open.measurableSet).mp hy_int
      have hf_cont : ContinuousOn (fun t : ℝ => P (coordLine i x' t)) (closure sl) :=
        hP_cont.comp (continuous_coordLine i x').continuousOn fun t ht =>
          coordLine_mem_closure_of_mem_closure_sliceSet i x' ht
      have hf_zero : ∀ t ∈ frontier sl, P (coordLine i x' t) = 0 := fun t ht =>
        hP_zero _ (coordLine_mem_frontier_of_mem_frontier_sliceSet hopen i x' ht)
      have hf_deriv : ∀ t ∈ sl,
          HasDerivAt (fun s : ℝ => P (coordLine i x' s)) (dP (coordLine i x' t)) t := by
        intro t ht
        have h1 := hdP (coordLine i x' t) ht
        rw [coordLine_apply_self] at h1
        have hfun : (fun s : ℝ => P (coordLine i (coordLine i x' t) s)) =
            fun s : ℝ => P (coordLine i x' s) := by
          ext s
          rw [coordLine_coordLine]
        rwa [hfun] at h1
      change ∫ t : ℝ, G (t, y) = 0
      rw [hind_eq, integral_indicator hsl_open.measurableSet]
      exact open_bounded_real_integral_deriv_eq_zero hsl_open hsl_bdd hf_cont hf_zero hf_deriv
        hint_sl
    rw [integral_congr_ae hslice_zero]
    simp

/--
Uniform bound on the second Fréchet derivative `iteratedFDeriv ℝ 2 u` on any open bounded set `Ω`
given `ContDiffOn ℝ 2 u (closure Ω)`.
-/
theorem bounded_iteratedFDeriv_two_of_contDiffOn_closure {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {u : Euc d → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M := by
  have hloc : ∀ z : closure Ω, ∃ (r : ℝ) (C : ℝ), 0 < r ∧ 0 ≤ C ∧
      ∀ x ∈ Ω ∩ Metric.ball z.1 r, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C := by
    rintro ⟨z, hz⟩
    have hz_cd : ContDiffWithinAt ℝ (2 : ℕ∞) u (closure Ω) z := hu z hz
    rcases hz_cd 2 le_rfl with ⟨U, hU_mem, p, hp⟩
    rw [Set.insert_eq_of_mem hz, Metric.mem_nhdsWithin_iff] at hU_mem
    rcases hU_mem with ⟨r₁, hr₁_pos, hr₁_sub⟩
    have hzU : z ∈ U := hr₁_sub ⟨Metric.mem_ball_self hr₁_pos, hz⟩
    have hp2_cont : ContinuousOn (fun y => p y 2) U := hp.cont 2 le_rfl
    rcases Metric.continuousOn_iff.mp hp2_cont z hzU 1 zero_lt_one with ⟨r₂, hr₂_pos, hr₂_bound⟩
    set r : ℝ := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    refine ⟨r, ‖p z 2‖ + 1, hr_pos, by positivity, ?_⟩
    intro x ⟨hxΩ, hxb⟩
    let V : Set (Euc d) := Ω ∩ Metric.ball z r
    have hV_open : IsOpen V := hopen.inter Metric.isOpen_ball
    have hxV : x ∈ V := ⟨hxΩ, hxb⟩
    have hV_sub_U : V ⊆ U := fun y ⟨hyΩ, hyb⟩ =>
      hr₁_sub ⟨Metric.ball_subset_ball (min_le_left r₁ r₂) hyb, subset_closure hyΩ⟩
    have hpV : HasFTaylorSeriesUpToOn 2 u p V := hp.mono hV_sub_U
    have heq_ifd : p x 2 = iteratedFDeriv ℝ 2 u x :=
      (hpV.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 2) le_rfl hV_open.uniqueDiffOn hxV).trans
        (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := u) 2 hV_open hxV)
    have hdist : dist (p x 2) (p z 2) < 1 :=
      hr₂_bound x (hV_sub_U hxV) (lt_of_lt_of_le (Metric.mem_ball.mp hxb) (min_le_right r₁ r₂))
    rw [← heq_ifd]
    have htri : ‖p x 2‖ ≤ ‖p x 2 - p z 2‖ + ‖p z 2‖ := by
      simpa [sub_add_cancel] using norm_add_le (p x 2 - p z 2) (p z 2)
    rw [dist_eq_norm] at hdist
    linarith
  choose r C hr_pos hC_nn hC_bound using hloc
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hcov : closure Ω ⊆ ⋃ z : closure Ω, Metric.ball z.1 (r z) := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  rcases hcomp.elim_finite_subcover (fun z : closure Ω => Metric.ball z.1 (r z))
      (fun _ => Metric.isOpen_ball) hcov with ⟨t, ht⟩
  refine ⟨∑ z ∈ t, C z, Finset.sum_nonneg fun z _ => hC_nn z, ?_⟩
  intro x hxΩ
  have hx_mem : x ∈ ⋃ z ∈ t, Metric.ball z.1 (r z) := ht (subset_closure hxΩ)
  rcases Set.mem_iUnion₂.mp hx_mem with ⟨z, hz_t, hx_ball⟩
  exact le_trans (hC_bound z x ⟨hxΩ, hx_ball⟩)
    (Finset.single_le_sum (fun z' _ => hC_nn z') hz_t)

/--
**Universal Interior-Ball Gradient Distance Bound (`fderiv_le_mul_dist_frontier_of_contDiffOn_closure`)**:
For EVERY open bounded set `Ω ⊆ Euc d` (with NO boundary smoothness or convexity assumption) and
every `u ∈ C²(closure Ω)` whose intrinsic closure Fréchet derivative vanishes on `frontier Ω`:
if `‖iteratedFDeriv ℝ 2 u y‖ ≤ M` on `Ω`, then
`‖fderiv ℝ u x‖ ≤ M * dist x x₀` for every `x ∈ Ω` and every `x₀ ∈ frontier Ω`.
-/
theorem fderiv_le_mul_dist_frontier_of_contDiffOn_closure {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) {u : Euc d → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_grad : ∀ z ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) z)
    {M : ℝ} (hM_nn : 0 ≤ M) (hM : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) :
    ∀ x ∈ Ω, ∀ x₀ ∈ frontier Ω, ‖fderiv ℝ u x‖ ≤ M * dist x x₀ := by
  intro x hx x₀ hx₀
  -- Step 1: Find a closest boundary point `z ∈ frontier Ω` to `x`.
  let F : Set (Euc d) := frontier Ω ∩ Metric.closedBall x (dist x x₀)
  have hF_closed : IsClosed F :=
    isClosed_frontier.inter (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hF_bdd : Bornology.IsBounded F := Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hF_comp : IsCompact F := Metric.isCompact_of_isClosed_isBounded hF_closed hF_bdd
  have hF_ne : F.Nonempty := ⟨x₀, hx₀, by simp [Metric.mem_closedBall, dist_comm]⟩
  have hdist_cont : ContinuousOn (fun y : Euc d => dist x y) F :=
    (continuous_const.dist continuous_id).continuousOn
  rcases hF_comp.exists_isMinOn hF_ne hdist_cont with ⟨z, hzF, hz_min⟩
  have hz_fr : z ∈ frontier Ω := hzF.1
  have hz_le_x₀ : dist x z ≤ dist x x₀ := by
    have h1 : dist z x ≤ dist x x₀ := Metric.mem_closedBall.mp hzF.2
    rwa [dist_comm] at h1
  have hz_min_all : ∀ w ∈ frontier Ω, dist x z ≤ dist x w := by
    intro w hw
    by_cases hle : dist x w ≤ dist x x₀
    · exact hz_min ⟨hw, by rwa [Metric.mem_closedBall, dist_comm]⟩
    · exact le_trans hz_le_x₀ (le_of_not_ge hle)
  -- Step 2: Show `0 < r := dist x z` and `Metric.ball x r ⊆ Ω`.
  set r : ℝ := dist x z
  have hz_not_Ω : z ∉ Ω := by
    rw [frontier, hopen.interior_eq] at hz_fr
    exact hz_fr.2
  have hr_pos : 0 < r := dist_pos.mpr fun heq => hz_not_Ω (heq ▸ hx)
  have hball_sub : Metric.ball x r ⊆ Ω := by
    intro y hy
    by_contra hy_not
    let γ : ℝ → Euc d := fun t => x + t • (y - x)
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | γ t ∉ Ω}
    have h1_mem : (1 : ℝ) ∈ S := ⟨Set.right_mem_Icc.mpr zero_le_one, by simpa [γ] using hy_not⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (hopen.isClosed_compl.preimage hγ_cont)
    have hS_bddBelow : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    set tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨1, h1_mem⟩ hS_bddBelow
    have htstar_pos : 0 < tstar := by
      refine lt_of_le_of_ne htstar_mem.1.1 ?_
      intro heq
      have h0_mem : (0 : ℝ) ∈ S := heq ▸ htstar_mem
      have hx_not : x ∉ Ω := by simpa [γ] using h0_mem.2
      exact hx_not hx
    have hγ_cl : γ tstar ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont_at : ContinuousAt γ tstar := hγ_cont.continuousAt
      rcases Metric.continuousAt_iff.mp hcont_at ε hε with ⟨δ, hδ_pos, hδ⟩
      set s : ℝ := max 0 (tstar - δ / 2)
      have hs_lt : s < tstar := max_lt htstar_pos (by linarith)
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, le_trans hs_lt.le htstar_mem.1.2⟩
      have hs_not_S : s ∉ S := fun hsS => not_lt_of_ge (csInf_le hS_bddBelow hsS) hs_lt
      have hs_Ω : γ s ∈ Ω := by
        by_contra hnot
        exact hs_not_S ⟨hs_Icc, hnot⟩
      refine ⟨γ s, hs_Ω, ?_⟩
      rw [dist_comm]
      refine hδ ?_
      rw [Real.dist_eq, abs_lt]
      have hs_ge : tstar - δ / 2 ≤ s := le_max_right _ _
      constructor <;> linarith
    have hγ_fr : γ tstar ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hγ_cl, htstar_mem.2⟩
    have hdist_γ : dist x (γ tstar) < r := by
      have hsub : γ tstar - x = tstar • (y - x) := by simp [γ]
      rw [dist_comm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos htstar_pos,
        ← dist_eq_norm]
      have hy_lt : dist y x < r := Metric.mem_ball.mp hy
      calc
        tstar * dist y x ≤ 1 * dist y x :=
          mul_le_mul_of_nonneg_right htstar_mem.1.2 dist_nonneg
        _ = dist y x := one_mul _
        _ < r := hy_lt
    exact not_lt_of_ge (hz_min_all (γ tstar) hγ_fr) hdist_γ
  -- Step 3: Restrict `u` to the closed ball `K = closedBall x r ⊆ closure Ω`, which is
  -- convex with nonempty interior, hence `UniqueDiffOn ℝ K`.
  let K : Set (Euc d) := Metric.closedBall x r
  have hK_sub : K ⊆ closure Ω := by
    have hcl_ball : closure (Metric.ball x r) = K := closure_ball x hr_pos.ne'
    rw [← hcl_ball]
    exact closure_mono hball_sub
  have hK_uniq : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex (convex_closedBall x r)
      ⟨x, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball (Metric.mem_ball_self hr_pos)⟩
  let g : Euc d → (Euc d →L[ℝ] ℝ) := fderivWithin ℝ u K
  have hg_c1 : ContDiffOn ℝ 1 g K :=
    (hu.mono hK_sub).fderivWithin hK_uniq (m := 1) (by norm_num)
  have hz_K : z ∈ K := by
    rw [Metric.mem_closedBall, dist_comm]
  have hg_z : g z = 0 :=
    ((hu_grad z hz_fr).mono hK_sub).fderivWithin (hK_uniq z hz_K)
  have hg_ball : ∀ w ∈ Metric.ball x r, g w = fderiv ℝ u w := by
    intro w hw
    have hnhds : K ∈ 𝓝 w :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) Metric.ball_subset_closedBall
    exact fderivWithin_of_mem_nhds hnhds
  -- Step 4: Apply 1D real Mean Value Theorem along `γ(t) = z + t • (x - z)` for each vector `v`.
  refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ u x) (mul_nonneg hM_nn dist_nonneg) fun v => ?_
  let γ : ℝ → Euc d := fun t => z + t • (x - z)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - z) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (x - z)).const_add z
  have hγ_Icc : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) K := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : γ t - x = (1 - t) • (z - x) := by
      dsimp only [γ]
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]), ← dist_eq_norm,
      dist_comm]
    calc
      (1 - t) * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith [ht.1]) hr_pos.le
      _ = r := one_mul r
  have hγ_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ Metric.ball x r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : γ t - x = (1 - t) • (z - x) := by
      dsimp only [γ]
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.2]), ← dist_eq_norm,
      dist_comm]
    calc
      (1 - t) * r < 1 * r := mul_lt_mul_of_pos_right (by linarith [ht.1]) hr_pos
      _ = r := one_mul r
  let φ : ℝ → ℝ := fun t => g (γ t) v
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hg_c1.continuousOn).comp
      hγ_cont.continuousOn hγ_Icc
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ (fderiv ℝ u) (γ t) (x - z) v) t := by
    intro t ht
    have hw_ball : γ t ∈ Metric.ball x r := hγ_Ioo t ht
    have hw_Ω : γ t ∈ Ω := hball_sub hw_ball
    have hu_at : ContDiffAt ℝ 2 u (γ t) :=
      (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hw_Ω)
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) (γ t) :=
      (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp_v : HasFDerivAt (fun w => fderiv ℝ u w v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) (γ t))) (γ t) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ t) hfd_diff.hasFDerivAt
    have hderiv_raw : HasDerivAt (fun s => fderiv ℝ u (γ s) v)
        (fderiv ℝ (fderiv ℝ u) (γ t) (x - z) v) t := by
      simpa using hcomp_v.comp_hasDerivAt t (hγ_deriv t)
    have hev : (fun s => fderiv ℝ u (γ s) v) =ᶠ[𝓝 t] φ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      dsimp only [φ]
      rw [hg_ball (γ s) (hγ_Ioo s hs)]
    exact hderiv_raw.congr_of_eventuallyEq hev.symm
  rcases exists_hasDerivAt_eq_slope φ (fun t => fderiv ℝ (fderiv ℝ u) (γ t) (x - z) v)
      zero_lt_one hφ_cont hφ_deriv with ⟨c, hc_Ioo, hc_eq⟩
  have hφ1 : φ 1 = fderiv ℝ u x v := by
    have hγ1 : γ 1 = x := by simp [γ]
    dsimp only [φ]
    rw [hγ1, hg_ball x (Metric.mem_ball_self hr_pos)]
  have hφ0 : φ 0 = 0 := by
    have hγ0 : γ 0 = z := by simp [γ]
    dsimp only [φ]
    rw [hγ0, hg_z]
    simp
  rw [hφ1, hφ0, sub_zero, sub_zero, div_one] at hc_eq
  have hw_Ω : γ c ∈ Ω := hball_sub (hγ_Ioo c hc_Ioo)
  have hifd_eq : fderiv ℝ (fderiv ℝ u) (γ c) (x - z) v =
      iteratedFDeriv ℝ 2 u (γ c) ![x - z, v] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [← hc_eq, hifd_eq]
  have hop := (iteratedFDeriv ℝ 2 u (γ c)).le_opNorm ![x - z, v]
  have hprod : (∏ k : Fin 2, ‖(![x - z, v] : Fin 2 → Euc d) k‖) = ‖x - z‖ * ‖v‖ := by
    simp [Fin.prod_univ_two]
  rw [hprod] at hop
  calc
    ‖iteratedFDeriv ℝ 2 u (γ c) ![x - z, v]‖
        ≤ ‖iteratedFDeriv ℝ 2 u (γ c)‖ * (‖x - z‖ * ‖v‖) := hop
    _ ≤ M * (‖x - z‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right (hM (γ c) hw_Ω) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = M * dist x z * ‖v‖ := by rw [← dist_eq_norm]; ring
    _ ≤ M * dist x x₀ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_le_x₀ hM_nn) (norm_nonneg _)

/--
Zero-extended first partial derivative along axis `j`: equals `eucPartial1 j u x` on `Ω` and `0`
outside `Ω` (in particular on `frontier Ω`).
-/
noncomputable def zeroExtPartial {d : ℕ} (Ω : Set (Euc d)) (j : Fin d) (u : Euc d → ℝ)
    (x : Euc d) : ℝ :=
  Set.indicator Ω (eucPartial1 j u) x

lemma zeroExtPartial_eq_on_open {d : ℕ} {Ω : Set (Euc d)} (j : Fin d) (u : Euc d → ℝ)
    {x : Euc d} (hx : x ∈ Ω) :
    zeroExtPartial Ω j u x = eucPartial1 j u x :=
  Set.indicator_of_mem hx (eucPartial1 j u)

lemma zeroExtPartial_eq_zero_on_frontier {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    (j : Fin d) (u : Euc d → ℝ) {x : Euc d} (hx : x ∈ frontier Ω) :
    zeroExtPartial Ω j u x = 0 := by
  rw [frontier, hopen.interior_eq] at hx
  exact Set.indicator_of_not_mem hx.2 (eucPartial1 j u)

/--
For any open bounded `Ω ⊆ Euc d` and `u ∈ C²(closure Ω)` with vanishing closure Fréchet gradient
on `frontier Ω`, every zero-extended partial derivative `zeroExtPartial Ω j u` is continuous on
`closure Ω` and vanishes on `frontier Ω`.
-/
theorem continuousOn_zeroExtPartial_closure {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {u : Euc d → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hu_grad : ∀ z ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) z)
    (j : Fin d) :
    ContinuousOn (zeroExtPartial Ω j u) (closure Ω) := by
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hu with ⟨M, hM_nn, hM⟩
  have hgrad_bound := fderiv_le_mul_dist_frontier_of_contDiffOn_closure hopen hu hu_grad hM_nn hM
  intro x₀ hx₀
  by_cases hx₀_Ω : x₀ ∈ Ω
  · have hu_at : ContDiffAt ℝ 2 u x₀ :=
      (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx₀_Ω)
    have hcont_at : ContinuousAt (eucPartial1 j u) x₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.continuousAt.comp
        ((hu_at.fderiv_right (m := 1) (by norm_num)).continuousAt))
    have hev : zeroExtPartial Ω j u =ᶠ[𝓝 x₀] eucPartial1 j u := by
      filter_upwards [hopen.mem_nhds hx₀_Ω] with y hy
      exact zeroExtPartial_eq_on_open j u hy
    exact (hcont_at.congr hev.symm).continuousWithinAt
  · have hx₀_fr : x₀ ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hx₀, hx₀_Ω⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun x _ hx_dist => ?_⟩
    rw [zeroExtPartial_eq_zero_on_frontier hopen j u hx₀_fr, Real.dist_eq, sub_zero]
    by_cases hx_Ω : x ∈ Ω
    · rw [zeroExtPartial_eq_on_open j u hx_Ω, eucPartial1]
      have hei : ‖(EuclideanSpace.single j (1 : ℝ) : Euc d)‖ = 1 := by
        rw [EuclideanSpace.norm_single]; norm_num
      have h1 : |fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))| ≤ ‖fderiv ℝ u x‖ := by
        simpa [Real.norm_eq_abs, hei] using
          (fderiv ℝ u x).le_opNorm (EuclideanSpace.single j (1 : ℝ))
      have h2 : ‖fderiv ℝ u x‖ ≤ M * dist x x₀ := hgrad_bound x hx_Ω x₀ hx₀_fr
      have h3 : M * dist x x₀ < (M + 1) * (ε / (M + 1)) := by
        calc
          M * dist x x₀ ≤ M * (ε / (M + 1)) :=
            mul_le_mul_of_nonneg_left hx_dist.le hM_nn
          _ < (M + 1) * (ε / (M + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      rw [mul_div_cancel₀ ε (by linarith)] at h3
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    · rw [zeroExtPartial, Set.indicator_of_not_mem hx_Ω, abs_zero]
      exact hε

end CoordDivergence

/-! ## Section 2: Unconditional All-Dimensional Pohozaev Mass Identity & Rayleigh Energy (Theorem G1.1) -/

section PohozaevAndSpectral

/-- Mixed second partial derivative `∂_{x_i} ∂_{x_j} u(x)` via Mathlib `fderiv`. -/
noncomputable def eucPartial12 {d : ℕ} (i j : Fin d) (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ (eucPartial1 j u) x (EuclideanSpace.single i (1 : ℝ))

private lemma eucPartial12_eq_snd_fderiv {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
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

private lemma eucPartial12_symm {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    eucPartial12 i j u x = eucPartial12 j i u x := by
  rw [eucPartial12_eq_snd_fderiv hu i j, eucPartial12_eq_snd_fderiv hu j i]
  exact hu.isSymmSndFDerivAt (by norm_num) _ _

private lemma abs_eucPartial12_le_iteratedFDeriv {d : ℕ} {u : Euc d → ℝ} {x : Euc d}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin d) :
    |eucPartial12 i j u x| ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  set ej : Euc d := EuclideanSpace.single j (1 : ℝ)
  have hei : ‖ei‖ = 1 := by rw [EuclideanSpace.norm_single]; norm_num
  have hej : ‖ej‖ = 1 := by rw [EuclideanSpace.norm_single]; norm_num
  rw [eucPartial12_eq_snd_fderiv hu i j]
  have hrew : fderiv ℝ (fderiv ℝ u) x ei ej = iteratedFDeriv ℝ 2 u x ![ei, ej] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [hrew, ← Real.norm_eq_abs]
  have hop := (iteratedFDeriv ℝ 2 u x).le_opNorm ![ei, ej]
  have hprod : (∏ k : Fin 2, ‖(![ei, ej] : Fin 2 → Euc d) k‖) = 1 := by
    simp [Fin.prod_univ_two, hei, hej]
  simpa [hprod] using hop

private lemma continuousOn_eucPartial12 {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i j : Fin d) :
    ContinuousOn (eucPartial12 i j u) Ω := by
  intro x hx
  have hu_at : ContDiffAt ℝ 2 u x :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have h1 : ContDiffAt ℝ 1 (eucPartial1 j u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt.comp x
      (hu_at.fderiv_right (m := 1) (by norm_num))
  have hfd_cont : ContinuousAt (fderiv ℝ (eucPartial1 j u)) x :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.continuousAt.comp
    hfd_cont).continuousWithinAt

private lemma hasDerivAt_zeroExtPartial_coordLine {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i j : Fin d) {x : Euc d} (hx : x ∈ Ω) :
    HasDerivAt (fun t => zeroExtPartial Ω j u (coordLine i x t)) (eucPartial12 i j u x) (x i) := by
  have hu_at : ContDiffAt ℝ 2 u x :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have hp1_at : ContDiffAt ℝ 1 (eucPartial1 j u) x :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.contDiffAt.comp x
      (hu_at.fderiv_right (m := 1) (by norm_num))
  have hline_at : coordLine i x (x i) = x := coordLine_self i x
  have hraw : HasDerivAt (fun t => eucPartial1 j u (coordLine i x t)) (eucPartial12 i j u x) (x i) := by
    have hdiff : HasFDerivAt (eucPartial1 j u) (fderiv ℝ (eucPartial1 j u) x) (coordLine i x (x i)) := by
      rw [hline_at]
      exact (hp1_at.differentiableAt (by norm_num)).hasFDerivAt
    simpa [eucPartial12] using hdiff.comp_hasDerivAt (x i) (hasDerivAt_coordLine i x (x i))
  have hev : (fun t => eucPartial1 j u (coordLine i x t)) =ᶠ[𝓝 (x i)]
      fun t => zeroExtPartial Ω j u (coordLine i x t) := by
    have hpre : coordLine i x ⁻¹' Ω ∈ 𝓝 (x i) :=
      (hopen.preimage (continuous_coordLine i x)).mem_nhds (by simpa [hline_at] using hx)
    filter_upwards [hpre] with t ht
    exact (zeroExtPartial_eq_on_open j u ht).symm
  exact hraw.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_u_coordLine {d : ℕ} {Ω : Set (Euc d)} (hopen : IsOpen Ω)
    {u : Euc d → ℝ} (hu : ContDiffOn ℝ 2 u (closure Ω)) (i : Fin d) {x : Euc d} (hx : x ∈ Ω) :
    HasDerivAt (fun t => u (coordLine i x t)) (eucPartial1 i u x) (x i) := by
  have hu_at : ContDiffAt ℝ 2 u x :=
    (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
  have hline_at : coordLine i x (x i) = x := coordLine_self i x
  have hdiff : HasFDerivAt u (fderiv ℝ u x) (coordLine i x (x i)) := by
    rw [hline_at]
    exact (hu_at.differentiableAt (by norm_num)).hasFDerivAt
  simpa [eucPartial1] using hdiff.comp_hasDerivAt (x i) (hasDerivAt_coordLine i x (x i))

private lemma hasDerivAt_coord_coordLine {d : ℕ} (i j : Fin d) (x : Euc d) :
    HasDerivAt (fun t => (coordLine i x t) j) (if j = i then (1 : ℝ) else 0) (x i) := by
  by_cases hji : j = i
  · subst hji
    have hfun : (fun t : ℝ => (coordLine j x t) j) = id := by
      ext t
      exact coordLine_apply_self j x t
    simpa [hfun] using hasDerivAt_id (x j)
  · have hfun : (fun t : ℝ => (coordLine i x t) j) = fun _ => x j := by
      ext t
      exact coordLine_apply_ne hji x t
    simpa [hfun, hji] using hasDerivAt_const (x i) (x j)

private lemma bounded_of_continuousOn_closure {d : ℕ} {Ω : Set (Euc d)}
    (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ} (hf : ContinuousOn f (closure Ω)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |f x| ≤ C := by
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  rcases (hcomp.image_of_continuousOn hf).isBounded.subset_closedBall (0 : ℝ) with ⟨C₀, hC₀⟩
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx => ?_⟩
  have hm := hC₀ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
  exact le_trans hm (le_max_left _ _)

private lemma integrableOn_of_continuousOn_abs_le {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {f : Euc d → ℝ}
    (hcont : ContinuousOn f Ω) {M : ℝ} (hM : ∀ x ∈ Ω, |f x| ≤ M) :
    IntegrableOn f Ω volume := by
  haveI : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa using hbdd.measure_lt_top⟩
  refine (integrable_const M).mono' (hcont.aestronglyMeasurable hopen.measurableSet) ?_
  rw [ae_restrict_iff' hopen.measurableSet]
  exact Eventually.of_forall fun x hx => by simpa [Real.norm_eq_abs] using hM x hx

/--
Operator norm squared of any continuous linear functional `L : Euc d →L[ℝ] ℝ` equals the sum of
squares of its values on the standard orthonormal basis vectors `EuclideanSpace.single i 1`.
-/
theorem norm_sq_clm_eq_sum_single {d : ℕ} (L : Euc d →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin d, (L (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  set S : ℝ := ∑ i : Fin d, (L (EuclideanSpace.single i (1 : ℝ))) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hL_eval : ∀ y : Euc d, L y = ∑ i : Fin d, y i * L (EuclideanSpace.single i (1 : ℝ)) := by
    intro y
    have hy : y = ∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      change y j = EuclideanSpace.proj j (∑ i : Fin d, y i • EuclideanSpace.single i (1 : ℝ))
      rw [map_sum]
      simp only [_root_.map_smul, smul_eq_mul]
      change y j = ∑ i : Fin d, y i * (EuclideanSpace.single i (1 : ℝ)) j
      simp [EuclideanSpace.single_apply]
    conv_lhs => rw [hy]
    simp [map_sum, _root_.map_smul, smul_eq_mul]
  have hle : ‖L‖ ^ 2 ≤ S := by
    have hnorm_le : ‖L‖ ≤ Real.sqrt S := by
      refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg S) fun y => ?_
      rw [Real.norm_eq_abs, hL_eval y]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin d => y i) (fun i : Fin d => L (EuclideanSpace.single i (1 : ℝ)))
      have hy_sq : ∑ i : Fin d, (y i) ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hy_sq] at hcs
      have hsqrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg ‖y‖), Real.sqrt_sq (norm_nonneg y)] at hsqrt
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg L) hnorm_le 2
    rwa [Real.sq_sqrt hS_nn] at hsq
  have hge : S ≤ ‖L‖ ^ 2 := by
    let w : Euc d := ∑ i : Fin d, L (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
    have hw_coord : ∀ j : Fin d, w j = L (EuclideanSpace.single j (1 : ℝ)) := by
      intro j
      change EuclideanSpace.proj j (∑ i : Fin d, L (EuclideanSpace.single i (1 : ℝ)) •
        EuclideanSpace.single i (1 : ℝ)) = L (EuclideanSpace.single j (1 : ℝ))
      rw [map_sum]
      simp only [_root_.map_smul, smul_eq_mul]
      change ∑ i : Fin d, L (EuclideanSpace.single i (1 : ℝ)) * (EuclideanSpace.single i (1 : ℝ)) j =
        L (EuclideanSpace.single j (1 : ℝ))
      simp [EuclideanSpace.single_apply]
    have hw_norm_sq : ‖w‖ ^ 2 = S := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_coord i, Real.norm_eq_abs, sq_abs]
    have hLw : L w = S := by
      rw [hL_eval w]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw_coord i, sq]
    have hop := L.le_opNorm w
    rw [hLw, Real.norm_eq_abs, abs_of_nonneg hS_nn] at hop
    have hw_norm : ‖w‖ = Real.sqrt S := by
      rw [← hw_norm_sq, Real.sqrt_sq (norm_nonneg w)]
    by_cases hS0 : S = 0
    · rw [hS0]; exact sq_nonneg _
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
      have hle_norm : Real.sqrt S ≤ ‖L‖ := by
        have h1 : Real.sqrt S * Real.sqrt S ≤ ‖L‖ * Real.sqrt S := by
          rw [Real.mul_self_sqrt hS_nn, ← hw_norm]
          exact hop
        exact le_of_mul_le_mul_right h1 hsqrt_pos
      have hsq := pow_le_pow_left₀ hsqrt_pos.le hle_norm 2
      rwa [Real.sq_sqrt hS_nn] at hsq
  exact le_antisymm hle hge

/--
**Zero Mean of Every Schiffer Eigenfunction (`schiffer_integral_eq_zero`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d`, and EVERY Schiffer solution
`IsSchifferOverdetermined Ω u μ`, `∫ x in Ω, u x = 0`.
-/
theorem schiffer_integral_eq_zero {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∫ x in Ω, u x = 0 := by
  rcases hsch with ⟨hμ, hu, hpde, _, hu_grad⟩
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hu with ⟨M, _, hM⟩
  have hcoord_zero : ∀ i : Fin d, ∫ x in Ω, eucPartial2 i u x = 0 := by
    intro i
    refine open_bounded_integral_coord_deriv_eq_zero hopen hbdd i
      (P := zeroExtPartial Ω i u) (dP := eucPartial2 i u)
      (continuousOn_zeroExtPartial_closure hopen hbdd hu hu_grad i)
      (fun x hx => zeroExtPartial_eq_zero_on_frontier hopen i u hx)
      (fun x hx => hasDerivAt_zeroExtPartial_coordLine hopen hu i i hx)
      ((continuousOn_eucPartial12 hopen hu i i).aestronglyMeasurable hopen.measurableSet)
      ⟨M, fun x hx => ?_⟩
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    exact le_trans (abs_eucPartial12_le_iteratedFDeriv hu_at i i) (hM x hx)
  have hcoord_int : ∀ i : Fin d, IntegrableOn (eucPartial2 i u) Ω volume := by
    intro i
    refine integrableOn_of_continuousOn_abs_le hopen hbdd (continuousOn_eucPartial12 hopen hu i i)
      (M := M) fun x hx => ?_
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    exact le_trans (abs_eucPartial12_le_iteratedFDeriv hu_at i i) (hM x hx)
  have hlap_zero : ∫ x in Ω, laplacian u x = 0 := by
    have hlap_eq : (fun x => laplacian u x) = fun x => ∑ i : Fin d, eucPartial2 i u x := by
      ext x; rfl
    rw [hlap_eq, integral_finset_sum Finset.univ fun i _ => hcoord_int i]
    exact Finset.sum_eq_zero fun i _ => hcoord_zero i
  have hneg_eq : ∫ x in Ω, laplacian u x = -μ * ∫ x in Ω, u x := by
    rw [← integral_mul_left]
    refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
    linarith [hpde x hx]
  rw [hneg_eq] at hlap_zero
  have hmul : μ * ∫ x in Ω, u x = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hμ.ne'

/--
**Exact Dirichlet Energy Identity in Coordinate-Sum Form (`schiffer_dirichlet_energy_sum_eq`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d`, and EVERY Schiffer solution
`IsSchifferOverdetermined Ω u μ`,
`∫ x in Ω, (∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) = μ * ∫ x in Ω, (u x) ^ 2`.
-/
theorem schiffer_dirichlet_energy_sum_eq {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∫ x in Ω, (∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))) ^ 2) =
      μ * ∫ x in Ω, (u x) ^ 2 := by
  have hmean : ∫ x in Ω, u x = 0 := schiffer_integral_eq_zero hopen hbdd hsch
  rcases hsch with ⟨_, hu, hpde, hu_val, hu_grad⟩
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hu with ⟨M2, hM2_nn, hM2⟩
  rcases bounded_of_continuousOn_closure hbdd (hu.continuousOn.sub continuousOn_const) with
    ⟨Mv, hMv_nn, hMv⟩
  have hg_cont : ∀ i : Fin d, ContinuousOn (zeroExtPartial Ω i u) (closure Ω) :=
    continuousOn_zeroExtPartial_closure hopen hbdd hu hu_grad
  have hg_bdd : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |zeroExtPartial Ω i u x| ≤ C :=
    fun i => bounded_of_continuousOn_closure hbdd (hg_cont i)
  choose Mg hMg_nn hMg using hg_bdd
  have hcoord_zero : ∀ i : Fin d,
      ∫ x in Ω, ((eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x) = 0 := by
    intro i
    let P : Euc d → ℝ := fun x => (u x - 1) * zeroExtPartial Ω i u x
    let dP : Euc d → ℝ := fun x => (eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x
    have hP_cont : ContinuousOn P (closure Ω) :=
      (hu.continuousOn.sub continuousOn_const).mul (hg_cont i)
    have hP_zero : ∀ x ∈ frontier Ω, P x = 0 := fun x hx => by
      simp [P, hu_val x hx]
    have hdP_deriv : ∀ x ∈ Ω, HasDerivAt (fun t => P (coordLine i x t)) (dP x) (x i) := by
      intro x hx
      have h1 : HasDerivAt (fun t => u (coordLine i x t) - 1) (eucPartial1 i u x) (x i) :=
        (hasDerivAt_u_coordLine hopen hu i hx).sub_const 1
      have h2 : HasDerivAt (fun t => zeroExtPartial Ω i u (coordLine i x t))
          (eucPartial2 i u x) (x i) :=
        hasDerivAt_zeroExtPartial_coordLine hopen hu i i hx
      have hmul := h1.mul h2
      have hline : coordLine i x (x i) = x := coordLine_self i x
      rw [hline, zeroExtPartial_eq_on_open i u hx] at hmul
      convert hmul using 1
      dsimp only [dP]
      ring
    have hdP_cont : ContinuousOn dP Ω :=
      (((hg_cont i).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open i u hx).symm).pow 2
        |>.add (((hu.continuousOn.mono subset_closure).sub continuousOn_const).mul
          (continuousOn_eucPartial12 hopen hu i i))
    refine open_bounded_integral_coord_deriv_eq_zero hopen hbdd i hP_cont hP_zero hdP_deriv
      (hdP_cont.aestronglyMeasurable hopen.measurableSet)
      ⟨(Mg i) ^ 2 + Mv * M2, fun x hx => ?_⟩
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have h1 : |eucPartial1 i u x| ≤ Mg i := by
      rw [← zeroExtPartial_eq_on_open i u hx]
      exact hMg i x (subset_closure hx)
    have h2 : |u x - 1| ≤ Mv := hMv x (subset_closure hx)
    have h3 : |eucPartial2 i u x| ≤ M2 :=
      le_trans (abs_eucPartial12_le_iteratedFDeriv hu_at i i) (hM2 x hx)
    calc
      |(eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x|
          ≤ |(eucPartial1 i u x) ^ 2| + |(u x - 1) * eucPartial2 i u x| := abs_add_le _ _
      _ = |eucPartial1 i u x| ^ 2 + |u x - 1| * |eucPartial2 i u x| := by
            rw [abs_pow, abs_mul]
      _ ≤ (Mg i) ^ 2 + Mv * M2 :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2)
              (mul_le_mul h2 h3 (abs_nonneg _) hMv_nn)
  have hterm_int : ∀ i : Fin d,
      IntegrableOn (fun x => (eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x) Ω volume := by
    intro i
    have hcont : ContinuousOn (fun x => (eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x) Ω :=
      (((hg_cont i).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open i u hx).symm).pow 2
        |>.add (((hu.continuousOn.mono subset_closure).sub continuousOn_const).mul
          (continuousOn_eucPartial12 hopen hu i i))
    refine integrableOn_of_continuousOn_abs_le hopen hbdd hcont (M := (Mg i) ^ 2 + Mv * M2)
      fun x hx => ?_
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have h1 : |eucPartial1 i u x| ≤ Mg i := by
      rw [← zeroExtPartial_eq_on_open i u hx]; exact hMg i x (subset_closure hx)
    calc
      |(eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x|
          ≤ |(eucPartial1 i u x) ^ 2| + |(u x - 1) * eucPartial2 i u x| := abs_add_le _ _
      _ = |eucPartial1 i u x| ^ 2 + |u x - 1| * |eucPartial2 i u x| := by rw [abs_pow, abs_mul]
      _ ≤ (Mg i) ^ 2 + Mv * M2 :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2)
              (mul_le_mul (hMv x (subset_closure hx))
                (le_trans (abs_eucPartial12_le_iteratedFDeriv hu_at i i) (hM2 x hx))
                (abs_nonneg _) hMv_nn)
  have hsum_zero :
      ∫ x in Ω, (∑ i : Fin d, ((eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x)) = 0 := by
    rw [integral_finset_sum Finset.univ fun i _ => hterm_int i]
    exact Finset.sum_eq_zero fun i _ => hcoord_zero i
  have hrew :
      ∫ x in Ω, (∑ i : Fin d, ((eucPartial1 i u x) ^ 2 + (u x - 1) * eucPartial2 i u x)) =
      ∫ x in Ω, ((∑ i : Fin d, (eucPartial1 i u x) ^ 2) - μ * (u x) ^ 2 + μ * u x) := by
    refine setIntegral_congr_fun hopen.measurableSet fun x hx => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlap : ∑ i : Fin d, eucPartial2 i u x = laplacian u x := rfl
    rw [hlap]
    have hpx : laplacian u x = -μ * u x := by linarith [hpde x hx]
    rw [hpx]
    ring
  rw [hrew] at hsum_zero
  have hint_grad : IntegrableOn (fun x => ∑ i : Fin d, (eucPartial1 i u x) ^ 2) Ω volume := by
    have hcont : ContinuousOn (fun x => ∑ i : Fin d, (eucPartial1 i u x) ^ 2) Ω :=
      continuousOn_finset_sum Finset.univ fun i _ =>
        (((hg_cont i).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open i u hx).symm).pow 2
    refine integrableOn_of_continuousOn_abs_le hopen hbdd hcont
      (M := ∑ i : Fin d, (Mg i) ^ 2) fun x hx => ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : |eucPartial1 i u x| ≤ Mg i := by
      rw [← zeroExtPartial_eq_on_open i u hx]; exact hMg i x (subset_closure hx)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hint_u : IntegrableOn u Ω volume :=
    (hu.continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have hint_u2 : IntegrableOn (fun x => (u x) ^ 2) Ω volume :=
    ((hu.continuousOn.pow 2).integrableOn_compact hcomp).mono_set subset_closure
  have hsub_int : IntegrableOn (fun x => (∑ i : Fin d, (eucPartial1 i u x) ^ 2) - μ * (u x) ^ 2) Ω volume :=
    hint_grad.sub (hint_u2.const_mul μ)
  rw [integral_add hsub_int (hint_u.const_mul μ),
    integral_sub hint_grad (hint_u2.const_mul μ),
    integral_mul_left, integral_mul_left, hmean, mul_zero, add_zero] at hsum_zero
  simpa [eucPartial1] using sub_eq_zero.mp hsum_zero

/--
**Exact Dirichlet Energy Identity (`schiffer_dirichlet_energy_eq`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d`, and EVERY Schiffer solution
`IsSchifferOverdetermined Ω u μ`,
`∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = μ * ∫ x in Ω, (u x) ^ 2`.
-/
theorem schiffer_dirichlet_energy_eq {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = μ * ∫ x in Ω, (u x) ^ 2 := by
  have heq : (fun x : Euc d => ‖fderiv ℝ u x‖ ^ 2) =
      fun x : Euc d => ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
    ext x
    exact norm_sq_clm_eq_sum_single (fderiv ℝ u x)
  rw [heq]
  exact schiffer_dirichlet_energy_sum_eq hopen hbdd hsch

/--
**FLAGSHIP MONOGRAPH THEOREM G1.1 — All-Dimensional Pohozaev Mass Identity
(`schiffer_pohozaev_mass_identity`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d`, and EVERY Schiffer solution
`IsSchifferOverdetermined Ω u μ`:
`∫ x in Ω, (u x) ^ 2 = ((d : ℝ) / 2) * (volume Ω).toReal`.
-/
theorem schiffer_pohozaev_mass_identity {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∫ x in Ω, (u x) ^ 2 = ((d : ℝ) / 2) * (volume Ω).toReal := by
  have hdir := schiffer_dirichlet_energy_sum_eq hopen hbdd hsch
  rcases hsch with ⟨hμ, hu, hpde, hu_val, hu_grad⟩
  rcases bounded_iteratedFDeriv_two_of_contDiffOn_closure hopen hbdd hu with ⟨M2, hM2_nn, hM2⟩
  rcases bounded_of_continuousOn_closure hbdd hu.continuousOn with ⟨Mu, hMu_nn, hMu⟩
  rcases hbdd.closure.subset_closedBall (0 : Euc d) with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hcoord_le_R : ∀ x ∈ closure Ω, ∀ j : Fin d, |x j| ≤ R := by
    intro x hx j
    have hnorm : ‖x‖ ≤ R := by
      have hm := hR₀ hx
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact le_trans hm (le_max_left _ _)
    have hxj : |x j| ≤ ‖x‖ := by
      have hsq : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
        have h1 := Finset.single_le_sum (f := fun k : Fin d => ‖x k‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] at hsqrt
    exact le_trans hxj hnorm
  have hg_cont : ∀ j : Fin d, ContinuousOn (zeroExtPartial Ω j u) (closure Ω) :=
    continuousOn_zeroExtPartial_closure hopen hbdd hu hu_grad
  have hg_bdd : ∀ j : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closure Ω, |zeroExtPartial Ω j u x| ≤ C :=
    fun j => bounded_of_continuousOn_closure hbdd (hg_cont j)
  choose Mg hMg_nn hMg using hg_bdd
  set Gmax : ℝ := ∑ j : Fin d, Mg j
  have hGmax_nn : 0 ≤ Gmax := Finset.sum_nonneg fun j _ => hMg_nn j
  have hMg_le : ∀ j : Fin d, Mg j ≤ Gmax := fun j =>
    Finset.single_le_sum (fun k _ => hMg_nn k) (Finset.mem_univ j)
  -- Pohozaev vector field components `P i` and their exact coordinate derivatives `dP i` on `Ω`.
  let P : Fin d → Euc d → ℝ := fun i x =>
    2 * (∑ j : Fin d, x j * zeroExtPartial Ω j u x) * zeroExtPartial Ω i u x -
      (∑ j : Fin d, (zeroExtPartial Ω j u x) ^ 2) * x i +
      μ * ((u x) ^ 2 - 1) * x i
  let dP : Fin d → Euc d → ℝ := fun i x =>
    2 * (eucPartial1 i u x) ^ 2 +
      2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) +
      2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x -
      2 * (∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x) -
      (∑ j : Fin d, (eucPartial1 j u x) ^ 2) +
      2 * μ * u x * eucPartial1 i u x * x i +
      μ * ((u x) ^ 2 - 1)
  have hcoord_cont : ∀ j : Fin d, Continuous (fun x : Euc d => x j) := fun j =>
    (EuclideanSpace.proj j).continuous
  have hdP_cont : ∀ i : Fin d, ContinuousOn (dP i) Ω := by
    intro i
    have hp1_cont : ∀ j : Fin d, ContinuousOn (eucPartial1 j u) Ω := fun j =>
      ((hg_cont j).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open j u hx).symm
    have h1 : ContinuousOn (fun x => 2 * (eucPartial1 i u x) ^ 2) Ω :=
      continuousOn_const.mul ((hp1_cont i).pow 2)
    have h2 : ContinuousOn (fun x => 2 * ∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) Ω :=
      continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun j _ =>
        (((hcoord_cont j).continuousOn.mul (continuousOn_eucPartial12 hopen hu i j)).mul (hp1_cont i)))
    have h3 : ContinuousOn (fun x => 2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x) Ω :=
      (continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun j _ =>
        (hcoord_cont j).continuousOn.mul (hp1_cont j))).mul (continuousOn_eucPartial12 hopen hu i i)
    have h4 : ContinuousOn (fun x => 2 * ∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x) Ω :=
      continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun j _ =>
        (((hcoord_cont i).continuousOn.mul (hp1_cont j)).mul (continuousOn_eucPartial12 hopen hu i j)))
    have h5 : ContinuousOn (fun x => ∑ j : Fin d, (eucPartial1 j u x) ^ 2) Ω :=
      continuousOn_finset_sum Finset.univ fun j _ => (hp1_cont j).pow 2
    have h6 : ContinuousOn (fun x => 2 * μ * u x * eucPartial1 i u x * x i) Ω :=
      (((continuousOn_const.mul (hu.continuousOn.mono subset_closure)).mul (hp1_cont i)).mul
        (hcoord_cont i).continuousOn)
    have h7 : ContinuousOn (fun x => μ * ((u x) ^ 2 - 1)) Ω :=
      continuousOn_const.mul (((hu.continuousOn.mono subset_closure).pow 2).sub continuousOn_const)
    exact (((((h1.add h2).add h3).sub h4).sub h5).add h6).add h7
  set B : ℝ :=
    2 * Gmax ^ 2 +
    2 * ((d : ℝ) * (R * M2 * Gmax)) +
    2 * ((d : ℝ) * (R * Gmax)) * M2 +
    2 * ((d : ℝ) * (R * Gmax * M2)) +
    (d : ℝ) * Gmax ^ 2 +
    2 * μ * Mu * Gmax * R +
    μ * (Mu ^ 2 + 1)
  have hdP_bdd : ∀ i : Fin d, ∀ x ∈ Ω, |dP i x| ≤ B := by
    intro i x hx
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have hux : |u x| ≤ Mu := hMu x (subset_closure hx)
    have hgx : ∀ j : Fin d, |eucPartial1 j u x| ≤ Gmax := fun j => by
      rw [← zeroExtPartial_eq_on_open j u hx]
      exact le_trans (hMg j x (subset_closure hx)) (hMg_le j)
    have hxR : ∀ j : Fin d, |x j| ≤ R := fun j => hcoord_le_R x (subset_closure hx) j
    have h2x : ∀ j : Fin d, |eucPartial12 i j u x| ≤ M2 := fun j =>
      le_trans (abs_eucPartial12_le_iteratedFDeriv hu_at i j) (hM2 x hx)
    have hb1 : |2 * (eucPartial1 i u x) ^ 2| ≤ 2 * Gmax ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hgx i) 2) (by norm_num)
    have hb2 : |2 * ∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x| ≤
        2 * ((d : ℝ) * (R * M2 * Gmax)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        |∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x|
            ≤ ∑ j : Fin d, |x j * eucPartial12 i j u x * eucPartial1 i u x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (R * M2 * Gmax) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hxR j) (h2x j) (abs_nonneg _) hR_nn)
                (hgx i) (abs_nonneg _) (mul_nonneg hR_nn hM2_nn)
        _ = (d : ℝ) * (R * M2 * Gmax) := by simp
    have hb3 : |2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x| ≤
        2 * ((d : ℝ) * (R * Gmax)) * M2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul ?_ (h2x i) (abs_nonneg _) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        |∑ j : Fin d, x j * eucPartial1 j u x|
            ≤ ∑ j : Fin d, |x j * eucPartial1 j u x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (R * Gmax) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hxR j) (hgx j) (abs_nonneg _) hR_nn
        _ = (d : ℝ) * (R * Gmax) := by simp
    have hb4 : |2 * ∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x| ≤
        2 * ((d : ℝ) * (R * Gmax * M2)) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc
        |∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x|
            ≤ ∑ j : Fin d, |x i * eucPartial1 j u x * eucPartial12 i j u x| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin d, (R * Gmax * M2) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (hxR i) (hgx j) (abs_nonneg _) hR_nn)
                (h2x j) (abs_nonneg _) (mul_nonneg hR_nn hGmax_nn)
        _ = (d : ℝ) * (R * Gmax * M2) := by simp
    have hb5 : |∑ j : Fin d, (eucPartial1 j u x) ^ 2| ≤ (d : ℝ) * Gmax ^ 2 := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      calc
        ∑ j : Fin d, (eucPartial1 j u x) ^ 2
            ≤ ∑ _j : Fin d, Gmax ^ 2 := Finset.sum_le_sum fun j _ => by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hgx j) 2
        _ = (d : ℝ) * Gmax ^ 2 := by simp
    have hb6 : |2 * μ * u x * eucPartial1 i u x * x i| ≤ 2 * μ * Mu * Gmax * R := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hμ]
      have h12 : 2 * μ * |u x| ≤ 2 * μ * Mu :=
        mul_le_mul_of_nonneg_left hux (by positivity)
      have h123 : 2 * μ * |u x| * |eucPartial1 i u x| ≤ 2 * μ * Mu * Gmax :=
        mul_le_mul h12 (hgx i) (abs_nonneg _) (by positivity)
      exact mul_le_mul h123 (hxR i) (abs_nonneg _) (by positivity)
    have hb7 : |μ * ((u x) ^ 2 - 1)| ≤ μ * (Mu ^ 2 + 1) := by
      rw [abs_mul, abs_of_pos hμ]
      refine mul_le_mul_of_nonneg_left ?_ hμ.le
      calc
        |(u x) ^ 2 - 1| ≤ |(u x) ^ 2| + |1| := abs_sub _ _
        _ = |u x| ^ 2 + 1 := by rw [abs_pow, abs_one]
        _ ≤ Mu ^ 2 + 1 := add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) hux 2) 1
    dsimp only [dP, B]
    have htri := abs_add_le
      (2 * (eucPartial1 i u x) ^ 2 +
        2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) +
        2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x -
        2 * (∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x) -
        (∑ j : Fin d, (eucPartial1 j u x) ^ 2) +
        2 * μ * u x * eucPartial1 i u x * x i)
      (μ * ((u x) ^ 2 - 1))
    have htri2 := abs_add_le
      (2 * (eucPartial1 i u x) ^ 2 +
        2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) +
        2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x -
        2 * (∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x) -
        (∑ j : Fin d, (eucPartial1 j u x) ^ 2))
      (2 * μ * u x * eucPartial1 i u x * x i)
    have htri3 := abs_sub
      (2 * (eucPartial1 i u x) ^ 2 +
        2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) +
        2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x -
        2 * (∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x))
      (∑ j : Fin d, (eucPartial1 j u x) ^ 2)
    have htri4 := abs_sub
      (2 * (eucPartial1 i u x) ^ 2 +
        2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) +
        2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x)
      (2 * (∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x))
    have htri5 := abs_add_le
      (2 * (eucPartial1 i u x) ^ 2 +
        2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x))
      (2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x)
    have htri6 := abs_add_le
      (2 * (eucPartial1 i u x) ^ 2)
      (2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x))
    linarith
  have hdP_zero : ∀ i : Fin d, ∫ x in Ω, dP i x = 0 := by
    intro i
    have hP_cont : ContinuousOn (P i) (closure Ω) :=
      (((continuousOn_const.mul (continuousOn_finset_sum Finset.univ fun j _ =>
        (hcoord_cont j).continuousOn.mul (hg_cont j))).mul (hg_cont i)).sub
        ((continuousOn_finset_sum Finset.univ fun j _ => (hg_cont j).pow 2).mul
          (hcoord_cont i).continuousOn)).add
        ((continuousOn_const.mul ((hu.continuousOn.pow 2).sub continuousOn_const)).mul
          (hcoord_cont i).continuousOn)
    have hP_zero : ∀ x ∈ frontier Ω, P i x = 0 := by
      intro x hx
      have hu1 : u x = 1 := hu_val x hx
      have hg0 : ∀ j : Fin d, zeroExtPartial Ω j u x = 0 := fun j =>
        zeroExtPartial_eq_zero_on_frontier hopen j u hx
      simp [P, hu1, hg0]
    have hP_deriv : ∀ x ∈ Ω, HasDerivAt (fun t => P i (coordLine i x t)) (dP i x) (x i) := by
      intro x hx
      have hline : coordLine i x (x i) = x := coordLine_self i x
      have h1 : HasDerivAt (fun t => ∑ j : Fin d, (coordLine i x t) j * zeroExtPartial Ω j u (coordLine i x t))
          (∑ j : Fin d, ((if j = i then (1 : ℝ) else 0) * eucPartial1 j u x +
            x j * eucPartial12 i j u x)) (x i) := by
        refine HasDerivAt.sum fun j _ => ?_
        have ha := hasDerivAt_coord_coordLine i j x
        have hb := hasDerivAt_zeroExtPartial_coordLine hopen hu i j hx
        have hm := ha.mul hb
        rw [hline, zeroExtPartial_eq_on_open j u hx] at hm
        exact hm
      have h1_simp : (∑ j : Fin d, ((if j = i then (1 : ℝ) else 0) * eucPartial1 j u x +
          x j * eucPartial12 i j u x)) =
          eucPartial1 i u x + ∑ j : Fin d, x j * eucPartial12 i j u x := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp
      rw [h1_simp] at h1
      have hterm1 : HasDerivAt
          (fun t => 2 * (∑ j : Fin d, (coordLine i x t) j * zeroExtPartial Ω j u (coordLine i x t)) *
            zeroExtPartial Ω i u (coordLine i x t))
          (2 * (eucPartial1 i u x + ∑ j : Fin d, x j * eucPartial12 i j u x) * eucPartial1 i u x +
            2 * (∑ j : Fin d, x j * eucPartial1 j u x) * eucPartial2 i u x) (x i) := by
        have hm := (h1.const_mul 2).mul (hasDerivAt_zeroExtPartial_coordLine hopen hu i i hx)
        simpa [hline, zeroExtPartial_eq_on_open _ u hx, eucPartial2, eucPartial12] using hm
      have h2_sum : HasDerivAt (fun t => ∑ j : Fin d, (zeroExtPartial Ω j u (coordLine i x t)) ^ 2)
          (∑ j : Fin d, 2 * eucPartial1 j u x * eucPartial12 i j u x) (x i) := by
        refine HasDerivAt.sum fun j _ => ?_
        have hsq := (hasDerivAt_zeroExtPartial_coordLine hopen hu i j hx).pow 2
        rw [hline, zeroExtPartial_eq_on_open j u hx] at hsq
        convert hsq using 1
        ring
      have hterm2 : HasDerivAt
          (fun t => (∑ j : Fin d, (zeroExtPartial Ω j u (coordLine i x t)) ^ 2) *
            (coordLine i x t) i)
          ((∑ j : Fin d, 2 * eucPartial1 j u x * eucPartial12 i j u x) * x i +
            (∑ j : Fin d, (eucPartial1 j u x) ^ 2) * 1) (x i) := by
        have hi_d : HasDerivAt (fun t => (coordLine i x t) i) 1 (x i) := by
          simpa using hasDerivAt_coord_coordLine i i x
        have hm := h2_sum.mul hi_d
        simpa [hline, zeroExtPartial_eq_on_open _ u hx] using hm
      have h3_u : HasDerivAt (fun t => μ * ((u (coordLine i x t)) ^ 2 - 1))
          (2 * μ * u x * eucPartial1 i u x) (x i) := by
        have hsq := ((hasDerivAt_u_coordLine hopen hu i hx).pow 2).sub_const 1 |>.const_mul μ
        rw [hline] at hsq
        convert hsq using 1
        ring
      have hterm3 : HasDerivAt
          (fun t => μ * ((u (coordLine i x t)) ^ 2 - 1) * (coordLine i x t) i)
          (2 * μ * u x * eucPartial1 i u x * x i + μ * ((u x) ^ 2 - 1) * 1) (x i) := by
        have hi_d : HasDerivAt (fun t => (coordLine i x t) i) 1 (x i) := by
          simpa using hasDerivAt_coord_coordLine i i x
        have hm := h3_u.mul hi_d
        simpa [hline] using hm
      have htot := (hterm1.sub hterm2).add hterm3
      convert htot using 1
      dsimp only [dP]
      have hs1 : 2 * (∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) =
          2 * (∑ j : Fin d, x j * eucPartial12 i j u x) * eucPartial1 i u x := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hs2 : 2 * (∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x) =
          (∑ j : Fin d, 2 * eucPartial1 j u x * eucPartial12 i j u x) * x i := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hs1, hs2]
      ring
    exact open_bounded_integral_coord_deriv_eq_zero hopen hbdd i hP_cont hP_zero hP_deriv
      ((hdP_cont i).aestronglyMeasurable hopen.measurableSet) ⟨B, hdP_bdd i⟩
  have hdP_int : ∀ i : Fin d, IntegrableOn (dP i) Ω volume := fun i =>
    integrableOn_of_continuousOn_abs_le hopen hbdd (hdP_cont i) (hdP_bdd i)
  have hsum_zero : ∫ x in Ω, (∑ i : Fin d, dP i x) = 0 := by
    rw [integral_finset_sum Finset.univ fun i _ => hdP_int i]
    exact Finset.sum_eq_zero fun i _ => hdP_zero i
  -- Pointwise algebraic cancellation of the summed Pohozaev divergence on `Ω`.
  have hpointwise : ∀ x ∈ Ω,
      ∑ i : Fin d, dP i x =
        (2 - (d : ℝ)) * (∑ j : Fin d, (eucPartial1 j u x) ^ 2) +
          (d : ℝ) * μ * ((u x) ^ 2 - 1) := by
    intro x hx
    have hu_at : ContDiffAt ℝ 2 u x := (hu.mono subset_closure).contDiffAt (hopen.mem_nhds hx)
    have hcancel_double :
        (∑ i : Fin d, ∑ j : Fin d, x j * eucPartial12 i j u x * eucPartial1 i u x) =
        ∑ i : Fin d, ∑ j : Fin d, x i * eucPartial1 j u x * eucPartial12 i j u x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [eucPartial12_symm hu_at j i]
      ring
    have hlap : ∑ i : Fin d, eucPartial2 i u x = -μ * u x := by
      change laplacian u x = -μ * u x
      linarith [hpde x hx]
    have hcross : ∑ i : Fin d, 2 * μ * u x * eucPartial1 i u x * x i =
        2 * μ * u x * ∑ i : Fin d, x i * eucPartial1 i u x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [dP]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcancel_double, hlap, hcross]
    ring
  rw [setIntegral_congr_fun hopen.measurableSet hpointwise] at hsum_zero
  have hint_grad : IntegrableOn (fun x => ∑ j : Fin d, (eucPartial1 j u x) ^ 2) Ω volume := by
    have hcont : ContinuousOn (fun x => ∑ j : Fin d, (eucPartial1 j u x) ^ 2) Ω :=
      continuousOn_finset_sum Finset.univ fun j _ =>
        (((hg_cont j).mono subset_closure).congr fun x hx => (zeroExtPartial_eq_on_open j u hx).symm).pow 2
    refine integrableOn_of_continuousOn_abs_le hopen hbdd hcont
      (M := (d : ℝ) * Gmax ^ 2) fun x hx => ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    calc
      ∑ j : Fin d, (eucPartial1 j u x) ^ 2
          ≤ ∑ _j : Fin d, Gmax ^ 2 := Finset.sum_le_sum fun j _ => by
            have h1 : |eucPartial1 j u x| ≤ Gmax := by
              rw [← zeroExtPartial_eq_on_open j u hx]
              exact le_trans (hMg j x (subset_closure hx)) (hMg_le j)
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (d : ℝ) * Gmax ^ 2 := by simp
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hint_u2 : IntegrableOn (fun x => (u x) ^ 2) Ω volume :=
    ((hu.continuousOn.pow 2).integrableOn_compact hcomp).mono_set subset_closure
  have hint_1 : IntegrableOn (fun _ : Euc d => (1 : ℝ)) Ω volume :=
    integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  have hint_u2_sub : IntegrableOn (fun x => (u x) ^ 2 - 1) Ω volume := hint_u2.sub hint_1
  rw [integral_add (hint_grad.const_mul (2 - (d : ℝ)))
      (hint_u2_sub.const_mul ((d : ℝ) * μ)),
    integral_mul_left, integral_mul_left, integral_sub hint_u2 hint_1,
    setIntegral_const, smul_eq_mul, mul_one] at hsum_zero
  have hdir' : ∫ x in Ω, (∑ j : Fin d, (eucPartial1 j u x) ^ 2) = μ * ∫ x in Ω, (u x) ^ 2 :=
    hdir
  rw [hdir'] at hsum_zero
  have h2mu : μ * (2 * (∫ x in Ω, (u x) ^ 2) - (d : ℝ) * (volume Ω).toReal) = 0 := by
    have hring : μ * (2 * (∫ x in Ω, (u x) ^ 2) - (d : ℝ) * (volume Ω).toReal) =
        (2 - (d : ℝ)) * (μ * (∫ x in Ω, (u x) ^ 2)) +
          (d : ℝ) * μ * ((∫ x in Ω, (u x) ^ 2) - (volume Ω).toReal) := by ring
    rw [hring, hsum_zero]
  have hlin : 2 * (∫ x in Ω, (u x) ^ 2) = (d : ℝ) * (volume Ω).toReal :=
    sub_eq_zero.mp ((mul_eq_zero.mp h2mu).resolve_left hμ.ne')
  calc
    ∫ x in Ω, (u x) ^ 2 = (2 * (∫ x in Ω, (u x) ^ 2)) / 2 := by ring
    _ = ((d : ℝ) * (volume Ω).toReal) / 2 := by rw [hlin]
    _ = ((d : ℝ) / 2) * (volume Ω).toReal := by ring

/--
**Exact Rayleigh Energy Identity in Coordinate-Sum Form (`schiffer_exact_rayleigh_energy`)**:
For EVERY dimension `d : ℕ`, EVERY open bounded set `Ω ⊆ Euc d`, and EVERY Schiffer solution
`IsSchifferOverdetermined Ω u μ`:
`∫ x in Ω, (∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) = ((d : ℝ) / 2) * μ * (volume Ω).toReal`.
-/
theorem schiffer_exact_rayleigh_energy {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∫ x in Ω, (∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ))) ^ 2) =
      ((d : ℝ) / 2) * μ * (volume Ω).toReal := by
  rw [schiffer_dirichlet_energy_sum_eq hopen hbdd hsch,
    schiffer_pohozaev_mass_identity hopen hbdd hsch]
  ring

/--
**Exact Rayleigh Energy Identity in Operator-Norm Form (`schiffer_exact_rayleigh_norm_energy`)**:
`∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = ((d : ℝ) / 2) * μ * (volume Ω).toReal`.
-/
theorem schiffer_exact_rayleigh_norm_energy {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = ((d : ℝ) / 2) * μ * (volume Ω).toReal := by
  rw [schiffer_dirichlet_energy_eq hopen hbdd hsch,
    schiffer_pohozaev_mass_identity hopen hbdd hsch]
  ring

/--
**Pointwise Lower Bound `∃ x ∈ Ω, d / 2 ≤ (u x)^2` (`schiffer_exists_point_sq_ge_half_dim`)**:
On any open, bounded, nonempty set `Ω ⊆ Euc d`, every Schiffer solution `u` achieves
`(u x)^2 ≥ d / 2` at some interior point `x ∈ Ω`. In particular, for every dimension `d ≥ 3`,
`|u|` must strictly exceed its boundary value `1` inside `Ω`.
-/
theorem schiffer_exists_point_sq_ge_half_dim {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hsch : IsSchifferOverdetermined Ω u μ) :
    ∃ x ∈ Ω, ((d : ℝ) / 2) ≤ (u x) ^ 2 := by
  by_contra hlt
  push_neg at hlt
  rcases hne with ⟨x₀, hx₀⟩
  set ε : ℝ := ((d : ℝ) / 2 - (u x₀) ^ 2) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hlt x₀ hx₀]
  have hcont_sq : ContinuousOn (fun x => (u x) ^ 2) Ω :=
    (hsch.2.1.continuousOn.mono subset_closure).pow 2
  have hcont_at : ContinuousAt (fun x => (u x) ^ 2) x₀ :=
    hcont_sq.continuousAt (hopen.mem_nhds hx₀)
  rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r₁, hr₁_pos, hr₁_sub⟩
  rcases Metric.continuousAt_iff.mp hcont_at ε hε_pos with ⟨r₂, hr₂_pos, hr₂_sub⟩
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hball_sub : Metric.ball x₀ r ⊆ Ω :=
    (Metric.ball_subset_ball (min_le_left r₁ r₂)).trans hr₁_sub
  have hdiff_nonneg : ∀ x ∈ Ω, 0 ≤ (d : ℝ) / 2 - (u x) ^ 2 := fun x hx =>
    sub_nonneg.mpr (hlt x hx).le
  have hdiff_ball : ∀ x ∈ Metric.ball x₀ r, ε ≤ (d : ℝ) / 2 - (u x) ^ 2 := by
    intro x hx
    have hdist : dist ((u x) ^ 2) ((u x₀) ^ 2) < ε :=
      hr₂_sub (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right r₁ r₂))
    rw [Real.dist_eq, abs_lt] at hdist
    dsimp only [ε] at hdist ⊢
    linarith
  have hcomp : IsCompact (closure Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hint_u2 : IntegrableOn (fun x => (u x) ^ 2) Ω volume :=
    ((hsch.2.1.continuousOn.pow 2).integrableOn_compact hcomp).mono_set subset_closure
  have hint_c : IntegrableOn (fun _ : Euc d => (d : ℝ) / 2) Ω volume :=
    integrableOn_const.mpr (Or.inr hbdd.measure_lt_top)
  have hint_diff : IntegrableOn (fun x => (d : ℝ) / 2 - (u x) ^ 2) Ω volume :=
    hint_c.sub hint_u2
  have hball_vol_pos : 0 < (volume (Metric.ball x₀ r)).toReal :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume ⟨x₀, Metric.mem_ball_self hr_pos⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hpos_int : 0 < ∫ x in Ω, ((d : ℝ) / 2 - (u x) ^ 2) := by
    have h1 : ∫ x in Metric.ball x₀ r, ε ≤ ∫ x in Metric.ball x₀ r, ((d : ℝ) / 2 - (u x) ^ 2) :=
      setIntegral_mono_on (integrableOn_const.mpr (Or.inr Metric.isBounded_ball.measure_lt_top))
        (hint_diff.mono_set hball_sub) measurableSet_ball hdiff_ball
    have h2 : ∫ x in Metric.ball x₀ r, ((d : ℝ) / 2 - (u x) ^ 2) ≤
        ∫ x in Ω, ((d : ℝ) / 2 - (u x) ^ 2) :=
      setIntegral_mono_set hint_diff
        (ae_restrict_of_forall_mem hopen.measurableSet hdiff_nonneg)
        (Eventually.of_forall hball_sub)
    have h3 : ∫ x in Metric.ball x₀ r, ε = (volume (Metric.ball x₀ r)).toReal * ε := by
      rw [setIntegral_const, smul_eq_mul]
    have h4 : 0 < (volume (Metric.ball x₀ r)).toReal * ε := mul_pos hball_vol_pos hε_pos
    linarith
  have hzero_int : ∫ x in Ω, ((d : ℝ) / 2 - (u x) ^ 2) = 0 := by
    rw [integral_sub hint_c hint_u2, setIntegral_const, smul_eq_mul,
      schiffer_pohozaev_mass_identity hopen hbdd hsch]
    ring
  linarith

end PohozaevAndSpectral

/-! ## Section 3: Exact Similarity Scaling Invariance & Isospectral Quantity `μ · Vol(Ω)^{2/d}` -/

section SimilarityScaling

/-- Homothetic dilation `t • Ω = (fun x => t • x) '' Ω` of a domain in `Euc d`. -/
def scaleDomain {d : ℕ} (t : ℝ) (Ω : Set (Euc d)) : Set (Euc d) :=
  (fun x : Euc d => t • x) '' Ω

private lemma fderiv_comp_inv_smul {d : ℕ} {f : Euc d → ℝ} {t : ℝ} (ht : t ≠ 0) (y w : Euc d) :
    fderiv ℝ (fun z : Euc d => f (t⁻¹ • z)) y w = t⁻¹ * fderiv ℝ f (t⁻¹ • y) w := by
  let L : Euc d →L[ℝ] Euc d := t⁻¹ • ContinuousLinearMap.id ℝ (Euc d)
  have hL : HasFDerivAt (fun z : Euc d => t⁻¹ • z) L y :=
    (hasFDerivAt_id y).const_smul t⁻¹
  by_cases hd : DifferentiableAt ℝ f (t⁻¹ • y)
  · have hcomp : HasFDerivAt (fun z : Euc d => f (t⁻¹ • z)) ((fderiv ℝ f (t⁻¹ • y)).comp L) y :=
      hd.hasFDerivAt.comp y hL
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    simp [L, _root_.map_smul, smul_eq_mul]
  · have hnd : ¬ DifferentiableAt ℝ (fun z : Euc d => f (t⁻¹ • z)) y := by
      intro hdiff
      have hL2 : HasFDerivAt (fun x : Euc d => t • x) (t • ContinuousLinearMap.id ℝ (Euc d))
          (t⁻¹ • y) :=
        (hasFDerivAt_id (t⁻¹ • y)).const_smul t
      have hy_eq : t • (t⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
      have hdiff' : DifferentiableAt ℝ (fun z : Euc d => f (t⁻¹ • z)) (t • (t⁻¹ • y)) :=
        hy_eq.symm ▸ hdiff
      have hback : DifferentiableAt ℝ (fun x : Euc d => f (t⁻¹ • (t • x))) (t⁻¹ • y) :=
        hdiff'.comp (t⁻¹ • y) hL2.differentiableAt
      have heq : (fun x : Euc d => f (t⁻¹ • (t • x))) = f := by
        ext x
        rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [heq] at hback
      exact hd hback
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
    simp

private lemma laplacian_comp_inv_smul {d : ℕ} (u : Euc d → ℝ) {t : ℝ} (ht : t ≠ 0) (y : Euc d) :
    laplacian (fun z : Euc d => u (t⁻¹ • z)) y = (t ^ 2)⁻¹ * laplacian u (t⁻¹ • y) := by
  unfold laplacian
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set ei : Euc d := EuclideanSpace.single i (1 : ℝ)
  have h1 : (fun z : Euc d => fderiv ℝ (fun z' => u (t⁻¹ • z')) z ei) =
      fun z : Euc d => t⁻¹ * fderiv ℝ u (t⁻¹ • z) ei := by
    ext z
    exact fderiv_comp_inv_smul ht z ei
  rw [h1]
  have h2 : fderiv ℝ (fun z : Euc d => t⁻¹ * fderiv ℝ u (t⁻¹ • z) ei) y ei =
      t⁻¹ * fderiv ℝ (fun z : Euc d => fderiv ℝ u (t⁻¹ • z) ei) y ei := by
    by_cases hd : DifferentiableAt ℝ (fun z : Euc d => fderiv ℝ u (t⁻¹ • z) ei) y
    · rw [fderiv_const_mul hd]
      simp
    · have hnd : ¬ DifferentiableAt ℝ (fun z : Euc d => t⁻¹ * fderiv ℝ u (t⁻¹ • z) ei) y := by
        intro hmul
        have hback := hmul.const_mul t
        have heq : (fun z : Euc d => t * (t⁻¹ * fderiv ℝ u (t⁻¹ • z) ei)) =
            fun z : Euc d => fderiv ℝ u (t⁻¹ • z) ei := by
          ext z
          rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
        rw [heq] at hback
        exact hd hback
      rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd]
      simp
  rw [h2, fderiv_comp_inv_smul (f := fun x => fderiv ℝ u x ei) ht y ei, ← mul_assoc, sq, mul_inv]

/--
**Exact Similarity Scaling Invariance of Schiffer Solutions (`isSchifferOverdetermined_scale`)**:
For every dimension `d : ℕ`, every set `Ω ⊆ Euc d`, and every dilation factor `t > 0`,
rescaling `(Ω, u, μ)` to `(t • Ω, y ↦ u(t⁻¹ • y), μ / t²)` preserves `IsSchifferOverdetermined`.
-/
theorem isSchifferOverdetermined_scale {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ t : ℝ}
    (ht : 0 < t) (hsch : IsSchifferOverdetermined Ω u μ) :
    IsSchifferOverdetermined (scaleDomain t Ω) (fun y => u (t⁻¹ • y)) (μ / t ^ 2) := by
  rcases hsch with ⟨hμ, hu, hpde, hu_val, hu_grad⟩
  let Φ : Euc d ≃ₜ Euc d := Homeomorph.smulOfNeZero t ht.ne'
  have hscale_eq : scaleDomain t Ω = Φ '' Ω := rfl
  have hcl_eq : closure (scaleDomain t Ω) = Φ '' closure Ω := by
    rw [hscale_eq, Φ.image_closure Ω]
  have hfr_eq : frontier (scaleDomain t Ω) = Φ '' frontier Ω := by
    rw [hscale_eq, frontier, frontier, Set.image_diff Φ.injective, Φ.image_closure Ω,
      Φ.image_interior Ω]
  have hmaps_cl : Set.MapsTo (fun y : Euc d => t⁻¹ • y) (closure (scaleDomain t Ω)) (closure Ω) := by
    intro y hy
    rw [hcl_eq] at hy
    rcases hy with ⟨x, hx, rfl⟩
    simpa [Φ, smul_smul, inv_mul_cancel₀ ht.ne'] using hx
  refine ⟨div_pos hμ (sq_pos_of_pos ht), ?_, ?_, ?_, ?_⟩
  · exact hu.comp (contDiff_const.smul contDiff_id).contDiffOn hmaps_cl
  · intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only
    rw [laplacian_comp_inv_smul u ht.ne' (t • x), smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    have hpx := hpde x hx
    calc
      (t ^ 2)⁻¹ * laplacian u x + μ / t ^ 2 * u x
          = (t ^ 2)⁻¹ * (laplacian u x + μ * u x) := by ring
      _ = (t ^ 2)⁻¹ * 0 := by rw [hpx]
      _ = 0 := mul_zero _
  · intro y hy
    rw [hfr_eq] at hy
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only
    have hinv : t⁻¹ • Φ x = x := by simp [Φ, smul_smul, inv_mul_cancel₀ ht.ne']
    rw [hinv]
    exact hu_val x hx
  · intro y hy
    rw [hfr_eq] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hinv : t⁻¹ • Φ x = x := by simp [Φ, smul_smul, inv_mul_cancel₀ ht.ne']
    have hlin : HasFDerivWithinAt (fun z : Euc d => t⁻¹ • z)
        (t⁻¹ • ContinuousLinearMap.id ℝ (Euc d)) (closure (scaleDomain t Ω)) (Φ x) :=
      ((hasFDerivAt_id (Φ x)).const_smul t⁻¹).hasFDerivWithinAt
    have hg : HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) (t⁻¹ • Φ x) :=
      hinv.symm ▸ hu_grad x hx
    have hcomp := hg.comp (Φ x) hlin hmaps_cl
    simpa using hcomp

/-- Exact Lebesgue volume scaling law `volume (scaleDomain t Ω) = ENNReal.ofReal (t ^ d) * volume Ω`. -/
theorem volume_scaleDomain {d : ℕ} {t : ℝ} (ht : 0 < t) (Ω : Set (Euc d)) :
    volume (scaleDomain t Ω) = ENNReal.ofReal (t ^ d) * volume Ω := by
  have heq : scaleDomain t Ω = t • Ω := rfl
  rw [heq, Measure.addHaar_smul volume t Ω, finrank_euclideanSpace_fin,
    abs_pow, abs_of_pos ht]

/--
**Isospectral Scaling Invariance of `μ · Vol(Ω)^{2/d}` (`schiffer_scale_invariant_eigenvalue_volume`)**:
For every dimension `d ≥ 1`, every set `Ω ⊆ Euc d`, every `μ : ℝ`, and every dilation factor
`t > 0`, the dimensionless eigenvalue-volume product is strictly scale-invariant:
`(μ / t ^ 2) * (volume (scaleDomain t Ω)).toReal ^ ((2 : ℝ) / (d : ℝ)) = μ * (volume Ω).toReal ^ ((2 : ℝ) / (d : ℝ))`.
-/
theorem schiffer_scale_invariant_eigenvalue_volume {d : ℕ} (hd : 1 ≤ d) (Ω : Set (Euc d))
    (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    (μ / t ^ 2) * (volume (scaleDomain t Ω)).toReal ^ ((2 : ℝ) / (d : ℝ)) =
      μ * (volume Ω).toReal ^ ((2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  rw [volume_scaleDomain ht Ω, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le d),
    Real.mul_rpow (pow_nonneg ht.le d) ENNReal.toReal_nonneg,
    ← Real.rpow_natCast t d, ← Real.rpow_mul ht.le,
    mul_div_cancel₀ (2 : ℝ) hd_pos.ne', Real.rpow_two]
  field_simp [ht.ne']
  ring

end SimilarityScaling

/-! ## Section 4: All-Dimensional Weighted `L^p_α(ℝ^d)` Universal Pompeiu Theorem (Theorem B2a.1) -/

section WeightedLpPompeiu

private lemma integrable_one_add_abs_rpow_neg_real {γ : ℝ} (hγ : 1 < γ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-γ)) volume := by
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-γ)) :=
    (continuous_const.add continuous_abs).rpow_const fun t => Or.inl (by linarith [abs_nonneg t])
  have hint_Icc : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-γ)) (Set.Icc (0 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hint_Ioi : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-γ)) (Set.Ioi (1 : ℝ)) volume := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-γ)) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' (hcont.aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1t_pos.le _)]
    have hle : t ≤ 1 + |t| := by rw [abs_of_pos ht_pos]; linarith
    exact Real.rpow_le_rpow_of_nonpos ht_pos hle (by linarith)
  have hint_Ici : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-γ)) (Set.Ici (0 : ℝ)) volume := by
    have hsub : Set.Ici (0 : ℝ) ⊆ Set.Icc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      intro t ht
      rcases le_or_gt t 1 with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr hgt
    exact (hint_Icc.union hint_Ioi).mono_set hsub
  let g : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun t : ℝ => (1 + |t|) ^ (-γ))
  have hg : Integrable g volume := hint_Ici.integrable_indicator measurableSet_Ici
  have hg_neg : Integrable (fun t : ℝ => g (-t)) volume := hg.comp_neg
  refine (hg.add hg_neg).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s =>
    Set.indicator_nonneg (fun u _ => Real.rpow_nonneg (by linarith [abs_nonneg u]) _) s
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1t_pos.le _)]
  change (1 + |t|) ^ (-γ) ≤ g t + g (-t)
  rcases le_total 0 t with ht_nn | ht_np
  · have hgt : g t = (1 + |t|) ^ (-γ) := Set.indicator_of_mem ht_nn _
    linarith [hg_nn (-t)]
  · have hgn : g (-t) = (1 + |t|) ^ (-γ) := by
      have hmem : -t ∈ Set.Ici (0 : ℝ) := neg_nonneg.mpr ht_np
      dsimp only [g]
      rw [Set.indicator_of_mem hmem, abs_neg]
    linarith [hg_nn t]

private lemma integrable_fin_prod {n : ℕ} {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, g (x i)) volume := by
  induction n with
  | zero =>
    haveI : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by simp⟩
    simp [integrable_const]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmeas : AEStronglyMeasurable (fun p : ℝ × (Fin m → ℝ) => g p.1 * ∏ j : Fin m, g (p.2 j))
        (volume.prod volume) :=
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (ih.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => g p.1 * ∏ j : Fin m, g (p.2 j))
        (volume.prod volume) := by
      rw [integrable_prod_iff hmeas]
      refine ⟨Eventually.of_forall fun t => ih.const_mul (g t), ?_⟩
      have heq : (fun t : ℝ => ∫ y : Fin m → ℝ, ‖g t * ∏ j : Fin m, g (y j)‖) =
          fun t : ℝ => ‖g t‖ * ∫ y : Fin m → ℝ, ‖∏ j : Fin m, g (y j)‖ := by
        ext t
        simp_rw [norm_mul]
        rw [integral_mul_left]
      rw [heq]
      exact hg.norm.mul_const _
    have hcomp : Integrable (fun x : Fin (m + 1) → ℝ =>
        g (e x).1 * ∏ j : Fin m, g ((e x).2 j)) volume :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
    refine hcomp.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Fin.prod_univ_succ]
    rfl

/--
**Supercritical Inverse-Polynomial Integrability on `ℝ^d` (`integrable_one_add_norm_rpow_neg`)**:
For every dimension `d : ℕ` and every exponent `β > d`,
`fun x : Euc d => (1 + ‖x‖) ^ (-β)` is Lebesgue integrable on `Euc d`.
-/
theorem integrable_one_add_norm_rpow_neg {d : ℕ} {β : ℝ} (hβ : (d : ℝ) < β) :
    Integrable (fun x : Euc d => (1 + ‖x‖) ^ (-β)) volume := by
  have hcont : Continuous (fun x : Euc d => (1 + ‖x‖) ^ (-β)) :=
    (continuous_const.add continuous_norm).rpow_const fun x =>
      Or.inl (by linarith [norm_nonneg x])
  cases d with
  | zero =>
    haveI : IsFiniteMeasure (volume : Measure (Euc 0)) := by
      have hmp : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin 0)) volume volume :=
        EuclideanSpace.volume_preserving_measurableEquiv (Fin 0)
      have h1 : (volume : Measure (Euc 0)) Set.univ = (volume : Measure (Fin 0 → ℝ)) Set.univ := by
        rw [← hmp.measure_preimage MeasurableSet.univ]
        simp
      exact ⟨by rw [h1]; simp⟩
    refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hx_ge : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hpos : 0 ≤ (1 + ‖x‖) ^ (-β) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    have hβ_pos : 0 < β := by simpa using hβ
    exact Real.rpow_le_one_of_one_le_of_nonpos hx_ge (by linarith)
  | succ n =>
    set d' : ℕ := n + 1
    have hd_pos : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    set γ : ℝ := β / (d' : ℝ)
    have hγ : 1 < γ := (one_lt_div hd_pos).mpr hβ
    have h1d : Integrable (fun t : ℝ => (1 + |t|) ^ (-γ)) volume :=
      integrable_one_add_abs_rpow_neg_real hγ
    have hpi : Integrable (fun x : Fin d' → ℝ => ∏ i : Fin d', (1 + |x i|) ^ (-γ)) volume :=
      integrable_fin_prod h1d
    have hmp : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin d')) volume volume :=
      EuclideanSpace.volume_preserving_measurableEquiv (Fin d')
    have heuc_prod : Integrable (fun x : Euc d' => ∏ i : Fin d', (1 + |x i|) ^ (-γ)) volume :=
      (hmp.integrable_comp_emb (EuclideanSpace.measurableEquiv (Fin d')).measurableEmbedding).mpr hpi
    refine heuc_prod.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hx_pos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hprod_le : ∏ i : Fin d', (1 + |x i|) ^ γ ≤ (1 + ‖x‖) ^ β := by
      have hcoord : ∀ i : Fin d', (1 + |x i|) ^ γ ≤ (1 + ‖x‖) ^ γ := by
        intro i
        have hxi : |x i| ≤ ‖x‖ := by
          have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
            have h1 := Finset.single_le_sum (f := fun k : Fin d' => ‖x k‖ ^ 2)
              (fun k _ => sq_nonneg _) (Finset.mem_univ i)
            simpa [Real.norm_eq_abs, sq_abs] using h1
          have hsqrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] at hsqrt
        exact Real.rpow_le_rpow (by linarith [abs_nonneg (x i)]) (by linarith) (by linarith)
      calc
        ∏ i : Fin d', (1 + |x i|) ^ γ
            ≤ ∏ _i : Fin d', (1 + ‖x‖) ^ γ :=
              Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (by linarith [abs_nonneg (x i)]) _)
                fun i _ => hcoord i
        _ = ((1 + ‖x‖) ^ γ) ^ d' := by simp
        _ = (1 + ‖x‖) ^ (γ * (d' : ℝ)) := by
              rw [← Real.rpow_natCast ((1 + ‖x‖) ^ γ) d', ← Real.rpow_mul hx_pos.le]
        _ = (1 + ‖x‖) ^ β := by rw [div_mul_cancel₀ β hd_pos.ne']
    have hprod_pos : 0 < ∏ i : Fin d', (1 + |x i|) ^ γ :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (by linarith [abs_nonneg (x i)]) _
    have hinv_le : ((1 + ‖x‖) ^ β)⁻¹ ≤ (∏ i : Fin d', (1 + |x i|) ^ γ)⁻¹ :=
      inv_anti₀ hprod_pos hprod_le
    rw [Real.rpow_neg hx_pos.le]
    refine le_trans hinv_le ?_
    rw [← Finset.prod_inv_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [Real.rpow_neg (by linarith [abs_nonneg (x i)])]

/--
**Subcritical Weighted `L^p_α(ℝ^d)` Embedding into `L¹(ℝ^d)` (`integrable_of_inWeightedLp_subcritical`)**:
For every dimension `d : ℕ`, every `p ≥ 1`, and every weight `α` in the sharp subcritical regime
`(p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (p - 1) < α)`, membership in `InWeightedLp α p f`
(`|f(x)|^p (1 + ‖x‖)^α ∈ L¹`) together with `AEStronglyMeasurable f volume` implies
`Integrable f volume`.
-/
theorem integrable_of_inWeightedLp_subcritical {d : ℕ} {α p : ℝ} {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hwp : InWeightedLp α p f)
    (hsub : (p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (p - 1) < α)) :
    Integrable f volume := by
  rcases hsub with ⟨rfl, hα⟩ | ⟨hp, hα⟩
  · refine hwp.mono' hf_meas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.rpow_one]
    have hge : (1 : ℝ) ≤ (1 + ‖x‖) ^ α :=
      Real.one_le_rpow (by linarith [norm_nonneg x]) hα
    calc
      |f x| = |f x| * 1 := (mul_one _).symm
      _ ≤ |f x| * (1 + ‖x‖) ^ α := mul_le_mul_of_nonneg_left hge (abs_nonneg _)
  · set q : ℝ := p / (p - 1)
    have hp_pos : 0 < p := by linarith
    have hp1_pos : 0 < p - 1 := by linarith
    have hq_pos : 0 < q := div_pos hp_pos hp1_pos
    have hβ : (d : ℝ) < α / (p - 1) := (lt_div_iff₀ hp1_pos).mpr hα
    have hint_w : Integrable (fun x : Euc d => (1 + ‖x‖) ^ (-(α / (p - 1)))) volume :=
      integrable_one_add_norm_rpow_neg hβ
    have hdom : Integrable
        (fun x : Euc d => p⁻¹ * (|f x| ^ p * (1 + ‖x‖) ^ α) +
          q⁻¹ * (1 + ‖x‖) ^ (-(α / (p - 1)))) volume :=
      (hwp.const_mul p⁻¹).add (hint_w.const_mul q⁻¹)
    refine hdom.mono' hf_meas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1x : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
    set a : ℝ := |f x| ^ p * (1 + ‖x‖) ^ α
    set b : ℝ := (1 + ‖x‖) ^ (-(α / (p - 1)))
    have ha_nn : 0 ≤ a := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg h1x.le _)
    have hb_nn : 0 ≤ b := Real.rpow_nonneg h1x.le _
    have hpq : p⁻¹ + q⁻¹ = 1 := by
      dsimp only [q]
      field_simp [hp_pos.ne', hp1_pos.ne']
    have hyoung := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.mpr hp_pos.le)
      (inv_nonneg.mpr hq_pos.le) ha_nn hb_nn hpq
    have ha_pow : a ^ p⁻¹ = |f x| * (1 + ‖x‖) ^ (α / p) := by
      dsimp only [a]
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg h1x.le _),
        ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul h1x.le, div_eq_mul_inv]
    have hb_pow : b ^ q⁻¹ = (1 + ‖x‖) ^ (-(α / p)) := by
      dsimp only [b]
      rw [← Real.rpow_mul h1x.le]
      congr 1
      dsimp only [q]
      field_simp [hp_pos.ne', hp1_pos.ne']
      ring
    have hprod : a ^ p⁻¹ * b ^ q⁻¹ = |f x| := by
      rw [ha_pow, hb_pow, mul_assoc, ← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero, mul_one]
    rwa [hprod] at hyoung

/--
Norm-weighted form of subcritical `L^p_α` integrability: if `‖(1 + ‖·‖)^α f‖_{L^p} < ∞`
(expressed as `InWeightedLp (α * p) p f`) and `(p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (1 - 1 / p) < α)`,
then `Integrable f volume`.
-/
theorem integrable_of_inWeightedLp_norm_subcritical {d : ℕ} {α p : ℝ} {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hwp : InWeightedLp (α * p) p f)
    (hsub : (p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (1 - 1 / p) < α)) :
    Integrable f volume := by
  refine integrable_of_inWeightedLp_subcritical hf_meas hwp ?_
  rcases hsub with ⟨rfl, hα⟩ | ⟨hp, hα⟩
  · exact Or.inl ⟨rfl, by simpa using hα⟩
  · refine Or.inr ⟨hp, ?_⟩
    have hp_pos : 0 < p := by linarith
    have hmul := mul_lt_mul_of_pos_right hα hp_pos
    have hrew : (d : ℝ) * (1 - 1 / p) * p = (d : ℝ) * (p - 1) := by
      field_simp [hp_pos.ne']
    rwa [hrew] at hmul

/--
**All-Dimensional Weighted `L^p_α(ℝ^d)` Universal Pompeiu Theorem (a.e. form — Monograph B2a.1)**:
For EVERY dimension `d : ℕ`, EVERY open, nonempty, bounded set `Ω ⊆ Euc d` (including all
Euclidean balls!), EVERY `p ≥ 1`, and EVERY weight `α` in the sharp subcritical regime
`(p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (p - 1) < α)`: if `f ∈ InWeightedLp α p`
(`AEStronglyMeasurable f volume`) has vanishing Pompeiu integrals over all orientation-preserving
rigid-motion images `σ(Ω)`, then `f =ᵐ[volume] 0`.
-/
theorem weighted_lp_universal_pompeiu_ae {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {α p : ℝ} {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hwp : InWeightedLp α p f)
    (hsub : (p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (p - 1) < α))
    (hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) :
    f =ᵐ[volume] 0 :=
  signed_l1_universal_pompeiu_ae hopen hne hbdd
    (integrable_of_inWeightedLp_subcritical hf_meas hwp hsub) hvanish

/--
**All-Dimensional Weighted `L^p_α(ℝ^d)` Universal Pompeiu Theorem (pointwise continuous form)**:
If in addition `f` is continuous, then `∀ x : Euc d, f x = 0`.
-/
theorem weighted_lp_continuous_universal_pompeiu {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {α p : ℝ} {f : Euc d → ℝ}
    (hcont : Continuous f)
    (hwp : InWeightedLp α p f)
    (hsub : (p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (p - 1) < α))
    (hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) :
    ∀ x : Euc d, f x = 0 :=
  signed_l1_continuous_universal_pompeiu hopen hne hbdd
    (integrable_of_inWeightedLp_subcritical hcont.aestronglyMeasurable hwp hsub) hcont hvanish

/--
**Norm-Weighted `L^p_α(ℝ^d)` Universal Pompeiu Theorem (a.e. form)**:
Under the norm-weighted convention `InWeightedLp (α * p) p f` and
`(p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (1 - 1 / p) < α)`, vanishing Pompeiu integrals force
`f =ᵐ[volume] 0`.
-/
theorem weighted_lp_norm_universal_pompeiu_ae {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {α p : ℝ} {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hwp : InWeightedLp (α * p) p f)
    (hsub : (p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (1 - 1 / p) < α))
    (hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) :
    f =ᵐ[volume] 0 :=
  signed_l1_universal_pompeiu_ae hopen hne hbdd
    (integrable_of_inWeightedLp_norm_subcritical hf_meas hwp hsub) hvanish

/--
**Norm-Weighted `L^p_α(ℝ^d)` Universal Pompeiu Theorem (pointwise continuous form)**:
Under the norm-weighted convention `InWeightedLp (α * p) p f` with continuous `f` and
`(p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (1 - 1 / p) < α)`, vanishing Pompeiu integrals force
`∀ x : Euc d, f x = 0`.
-/
theorem weighted_lp_norm_continuous_universal_pompeiu {d : ℕ} {Ω : Set (Euc d)}
    (hopen : IsOpen Ω) (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    {α p : ℝ} {f : Euc d → ℝ}
    (hcont : Continuous f)
    (hwp : InWeightedLp (α * p) p f)
    (hsub : (p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (1 - 1 / p) < α))
    (hvanish : ∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) :
    ∀ x : Euc d, f x = 0 :=
  signed_l1_continuous_universal_pompeiu hopen hne hbdd
    (integrable_of_inWeightedLp_norm_subcritical hcont.aestronglyMeasurable hwp hsub) hcont hvanish

end WeightedLpPompeiu

end PompeiuMathlib
