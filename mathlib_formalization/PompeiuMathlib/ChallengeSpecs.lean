import PompeiuMathlib.CoreDefinitions
import PompeiuMathlib.IntervalArithmetic
import PompeiuMathlib.GeneratedCertificates
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S3CAP3AndCAP5Bridge
import PompeiuMathlib.S4WeightedBanachAndDiskWitness

/-!
# Challenge Specifications (`ChallengeSpecs`) — Anti-Smuggling & Statement-Fidelity Target File

This file contains TWO cleanly separated sections:

## Part I: End-to-End Formalization Challenges (1 of 7 Proved; 6 of 7 Remain Open)
These are the exact, unweakened Mathlib 4 statements of the 7 main Pompeiu / Schiffer theorems
from `pompeiu_lean_gaps.md` (`P1 / S1`). They are defined strictly as `Prop` values using only
the core analytic definitions in `CoreDefinitions.lean` — **NO `sorry`, NO custom `axiom`,
NO bundled structure hypotheses**.
- **1 of 7 Part I Targets (`Target_FiniteMeasurePompeiu`, Target 6) is NOW UNCONDITIONALLY PROVED**
  for all `d : ℕ` in `S4Target6MeasurePompeiu.target6_finite_measure_pompeiu` and definitionally
  checked by `SolutionSpecCheck.check_target6_finiteMeasurePompeiu`.
  *Difficulty note*: Target 6 (positive finite measure covering) is the **lightest, purely
  measure-theoretic** target among the 7 Part I targets — it does not resolve the core PDE or
  geometric difficulties of the Pompeiu/Schiffer problem (for genuinely Fourier-analytic harmonic
  analysis, see also the proved signed finite Borel measure & signed `L¹`/`L^p_α` Pompeiu theorems
  in Part II).
- **6 of 7 Part I Targets (`Targets 1, 2, 3, 4, 5, 7`) remain OPEN** (no end-to-end proof terms
  yet; their statement fidelity is verified by human inspection of `CoreDefinitions.lean` and this
  file).

## Part II: Verified Challenge Specifications (101 Proved Theorems in this Repository)
These are the exact target types of the 101 genuine Mathlib 4 theorems that ARE completely proved
across the 32 proof modules (`CoreDefinitions.lean`, `IntervalArithmetic.lean`,
`GeneratedCertificates.lean`, `KrawczykAndCurvatureBridge.lean`, `S2BesselAndSturm.lean`,
`S2GreenAndSpectral.lean`, `S2AnalyticBifurcation.lean`, `S3SchurAndBanachCAP.lean`,
`S3CAP3AndCAP5Bridge.lean`, `S4WeightedBanachAndDiskWitness.lean`,
`S4ConvexGreenAndHighDimWitness.lean`, `S4Target6MeasurePompeiu.lean`,
`S4ConformalGeometryAndGreen.lean`, `S4DiskPolynomialInverseLaplacian.lean`,
`S4Target5FourierAndSmoothEquiv.lean`, `S4Target7FractalAndFatBoundary.lean`,
`S4Target4ChiralAndSymmetry.lean`, `S4Target123RadiiPolynomialPipeline.lean`,
`S4GeneralGreenAndTarget2To1.lean`, `S4DiskHarmonicProjectionAndOperator.lean`,
`S4Target7FreeBoundaryAndBlowup.lean`, `S4HighDimSpectralAndPohozaev.lean`,
`S4Target5ComplexLaplaceAndWilliams.lean`, `S4Target7C2FlatnessAndLiouville.lean`,
`S4CAP3ConcreteMatrixAndBlockSchur.lean`, `S4CubicSchifferOperatorAndZ2.lean`,
`S4RigidityAndNonexistence.lean`, `S4AllDimBallWitness.lean`,
`S4SpectralFloorsD4D5AndD1.lean`, `S4NoetherBorderedAndD1Symmetry.lean`,
`S4CornerObstructionAndWeissMonotonicity.lean`, and
`S4Target5FourierInversionAndBifurcation.lean`).
`SolutionSpecCheck.lean` acts as a strict definitional comparator asserting that Target 6 plus
every solved Part II theorem matches its challenge specification identically.
-/

namespace PompeiuMathlib.ChallengeSpecs

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-! ## Part I: End-to-End Formalization Targets (Target 6 PROVED; Targets 1–5, 7 OPEN) -/

/--
**Target 1 (Main 2D Pompeiu Counterexample Existence)**:
There exists a bounded open connected domain `Ω ⊂ ℝ²` with connected exterior
(`IsBoundedDomain Ω`) that is NOT congruent to a Euclidean ball (`¬ CongruentToBall Ω`) and
fails the classic continuous-function Pompeiu property (`¬ HasPompeiuProperty Ω`).

**Non-triviality check**: All three predicates constrain the same domain `Ω`: open balls fail
`¬ CongruentToBall Ω`, disconnected / unbounded / annular sets fail `IsBoundedDomain Ω`, and
generic non-balls (e.g., polygons or ellipses) satisfy `HasPompeiuProperty Ω`.
-/
def Target_MainPompeiuCounterexample2D : Prop :=
  ∃ (Ω : Set (Euc 2)),
    IsBoundedDomain Ω ∧
    ¬ CongruentToBall Ω ∧
    ¬ HasPompeiuProperty Ω

/--
**Target 2 (Main 2D Schiffer Overdetermined Non-Ball Counterexample)**:
There exists a bounded open connected `C²` domain `Ω ⊂ ℝ²` with connected exterior
(`IsC2Domain Ω`), NOT congruent to a ball (`¬ CongruentToBall Ω`), admitting a positive
eigenvalue `μ > 0` and a `C²(Ω̄)` solution `u` of the overdetermined Schiffer problem
`Δu + μu = 0` in `Ω`, `u = 1` and intrinsic closure gradient
`HasFDerivWithinAt u (0 : Euc 2 →L[ℝ] ℝ) (closure Ω) x` on `∂Ω` (`IsSchifferOverdetermined Ω u μ`,
which prevents Mathlib's `fderiv` junk-value loophole and is equivalent to `∂_ν u = 0` because
`Ω` has a `C²` boundary).

**Non-triviality check**: `(Ω, u, μ)` are tightly coupled: balls fail `¬ CongruentToBall Ω`,
constant `u` is ruled out mechanically by `schiffer_solution_nonconstant` (`0 < μ`, `u|_{∂Ω} = 1`,
`Δu + μu = 0`), `μ ≤ 0` is forbidden by `0 < μ`, and `IsC2Domain Ω` excludes rough boundaries.
-/
def Target_MainSchifferOverdetermined2D : Prop :=
  ∃ (Ω : Set (Euc 2)) (u : Euc 2 → ℝ) (μ : ℝ),
    IsC2Domain Ω ∧
    ¬ CongruentToBall Ω ∧
    IsSchifferOverdetermined Ω u μ

/--
**Target 3 (Strictly Convex 2D Real-Analytic Counterexample — CAP-5 Target)**:
There exists a bounded `C²` non-ball 2D Schiffer domain `Ω ⊂ ℝ²` with connected exterior
(`IsC2Domain Ω`, `¬ CongruentToBall Ω`, `IsSchifferOverdetermined Ω u μ`) explicitly coupled
to a globally univalent conformal map `Φ : ℂ → ℂ` complex-analytic across the closed unit disk
`Metric.closedBall (0 : ℂ) 1` (hence real-analytic boundary) via
`Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1` and
`frontier Ω = (fun z => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1`, with uniform
strictly positive boundary curvature floor `κ_min > 0`
(`IsStrictlyConvexConformalBoundary Φ κ_min`).

**Non-triviality check**: `Φ` is explicitly linked to `Ω` and `frontier Ω`; setting `Φ = id`
forces `Ω = Metric.ball (0 : Euc 2) 1` (proved mechanically by `id_conformal_gives_ball`),
contradicting `¬ CongruentToBall Ω` (and likewise for any disk automorphism or affine map).
`AnalyticOnNhd ℂ Φ (Metric.closedBall 0 1)` and `Set.InjOn Φ (Metric.closedBall 0 1)` rule out
non-analytic or self-intersecting parametrizations.
-/
def Target_StrictlyConvex2DCounterexample : Prop :=
  ∃ (Ω : Set (Euc 2)) (u : Euc 2 → ℝ) (μ : ℝ) (Φ : ℂ → ℂ) (κ_min : ℝ),
    IsC2Domain Ω ∧
    ¬ CongruentToBall Ω ∧
    IsSchifferOverdetermined Ω u μ ∧
    Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1 ∧
    frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1 ∧
    IsStrictlyConvexConformalBoundary Φ κ_min

/--
**Target 4 (Chiral Completely Asymmetric Counterexample — `Sym(Ω) = {I}`)**:
There exists a bounded `C²` non-ball 2D Schiffer domain `Ω ⊂ ℝ²` with connected exterior
(`IsC2Domain Ω`, `¬ CongruentToBall Ω`, `IsSchifferOverdetermined Ω u μ`) having trivial full
Euclidean symmetry group `Sym(Ω) = {I}` (`HasTrivialSymmetry Ω`, ruling out all nontrivial
rotations and all orientation-reversing reflections in `E(2) = ℝ² ⋊ O(2)`).

**Non-triviality check**: `HasTrivialSymmetry Ω` quantifies over all `σ ∈ SymmetryGroup Ω`
with `σ.image Ω = Ω`, and `RigidMotion.exists_reflection` proves mechanically that
`RigidMotion 2` includes `det = -1` reflections (not merely `SO(2)` rotations). Thus balls,
all `D_n`-symmetric Schiffer domains, and any domain with a reflection axis fail
`HasTrivialSymmetry Ω`, while `(Ω, u, μ)` remain coupled via `IsSchifferOverdetermined Ω u μ`.
-/
def Target_ChiralAsymmetric2D : Prop :=
  ∃ (Ω : Set (Euc 2)) (u : Euc 2 → ℝ) (μ : ℝ),
    IsC2Domain Ω ∧
    ¬ CongruentToBall Ω ∧
    IsSchifferOverdetermined Ω u μ ∧
    HasTrivialSymmetry Ω

/--
**Target 5 (Pompeiu ↔ Schiffer Equivalence on `C²` Domains with Connected Exterior)**:
For every dimension `d ≥ 2` (`2 ≤ d`) and every bounded open connected `C²` domain `Ω ⊂ ℝ^d`
with connected exterior (`IsC2Domain Ω`), failure of the continuous-function Pompeiu property
(`¬ HasPompeiuProperty Ω`) is equivalent to existence of a positive eigenvalue `μ > 0` and a
`C²(Ω̄)` solution `u` of the Schiffer overdetermined Neumann problem
(`IsSchifferOverdetermined Ω u μ`).

**Non-triviality check**: Requiring `2 ≤ d` avoids the vacuous `d = 0, 1` cases where
`IsBoundedDomain Ω` is uninhabited (the complement of a closed interval in `ℝ¹` is
disconnected). For `d ≥ 2`, `IsC2Domain` is richly inhabited (balls fail Pompeiu and admit
radial Bessel Schiffer eigenfunctions; non-ball ellipsoids satisfy Pompeiu and admit none),
and `IsSchifferOverdetermined` bundles `0 < μ`, `u ∈ C²(Ω̄)`, PDE, and boundary conditions.
-/
def Target_SchifferPompeiuEquivalence (d : ℕ) (_hd : 2 ≤ d) : Prop :=
  ∀ Ω : Set (Euc d), IsC2Domain Ω →
    (¬ HasPompeiuProperty Ω ↔ ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ)

/--
**Target 6 (Universal Positive Finite Radon Measure Pompeiu Property — Theorem B2a.1)**
`[STATUS: UNCONDITIONALLY PROVED for all d : ℕ in S4Target6MeasurePompeiu.target6_finite_measure_pompeiu
and verified by SolutionSpecCheck.check_target6_finiteMeasurePompeiu]`:
For every dimension `d : ℕ`, every bounded open connected domain `Ω ⊂ ℝ^d` with connected exterior
(`IsBoundedDomain Ω`, without requiring `C²` boundary regularity) satisfies the positive finite
Radon / Borel measure Pompeiu property (`HasPositiveFiniteMeasurePompeiuProperty Ω`).

**Non-triviality & difficulty note**: Stated unconditionally for all `d : ℕ` (restored without any
unused `2 ≤ d` hypothesis; for `d = 0, 1` `IsBoundedDomain` is vacuous, while for `d ≥ 2` it
includes open balls — which fail the continuous-function `HasPompeiuProperty` — as well as rough
bounded connected domains). Crucially, among the 7 Part I targets this positive-measure statement
is the **lightest, purely measure-theoretic** target (proved by countable dense translation
covering); the genuinely Fourier-analytic **signed** finite Borel measure uniqueness theorem
(`Spec_FiniteMeasureEqOfPompeiuEq`) and **signed** `L¹`/`L^p_α` Pompeiu theorems
(`Spec_SignedL1UniversalPompeiu`, `Spec_WeightedLpUniversalPompeiu`) are verified in Part II, while
Targets 1–5 and 7 carry the core PDE/geometric difficulty.
-/
def Target_FiniteMeasurePompeiu (d : ℕ) : Prop :=
  ∀ Ω : Set (Euc d), IsBoundedDomain Ω → HasPositiveFiniteMeasurePompeiuProperty Ω

/--
**Target 7 (Fractal Boundary Exclusion — Theorem G7.3)**:
For every dimension `d ≥ 2` (`2 ≤ d`), every bounded open connected domain `Ω ⊂ ℝ^d` with
connected exterior (`IsBoundedDomain Ω`, deliberately NOT assuming `IsC2Domain` because
fractal boundaries are not `C²`) whose boundary has Hausdorff dimension `dim_H(∂Ω) > d - 1`
(`HasFractalBoundary Ω`) satisfies the classic continuous-function Pompeiu property
(`HasPompeiuProperty Ω`).

**Non-triviality check**: Requiring `2 ≤ d` avoids the vacuous `d = 0, 1` cases where
`IsBoundedDomain` is empty and ensures `d - 1 ≥ 1` is non-degenerate in `ℕ` subtraction. For
`d ≥ 2`, fractal-boundary domains (e.g., Koch-snowflake domains in `ℝ²` with
`dim_H(∂Ω) = log 4 / log 3 > 1`) inhabit `IsBoundedDomain Ω ∧ HasFractalBoundary Ω`, so the
implication asserts a genuinely nontrivial analytic conclusion.
-/
def Target_FractalBoundaryExclusion (d : ℕ) (_hd : 2 ≤ d) : Prop :=
  ∀ Ω : Set (Euc d), IsBoundedDomain Ω → HasFractalBoundary Ω → HasPompeiuProperty Ω

/-! ## Part II: Verified Specifications (Proved with ZERO `sorry` in `PompeiuMathlib`) -/

def Spec_RigidMotionImageBall : Prop :=
  ∀ {d : ℕ} (σ : RigidMotion d) (c : Euc d) (r : ℝ),
    σ.image (Metric.ball c r) = Metric.ball (σ.apply c) r

def Spec_SchifferSolutionNonconstant : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ},
    IsBoundedDomain Ω → IsSchifferOverdetermined Ω u μ → (frontier Ω).Nonempty →
    ¬ (∃ c : ℝ, ∀ x ∈ closure Ω, u x = c)

def Spec_RealOrderedFieldBridge : Prop :=
  ((0 : ℝ) < 1) ∧
  (∀ a : ℝ, a ≠ 0 → a * a⁻¹ = 1) ∧
  (∀ a b c : ℝ, a < b → a + c < b + c) ∧
  (∀ a b c : ℝ, 0 < c → a < b → c * a < c * b)

def Spec_IntervalAddSound : Prop :=
  ∀ {x y : ℝ} {I J : RatInterval},
    RatInterval.mem x I → RatInterval.mem y J → RatInterval.mem (x + y) (RatInterval.add I J)

def Spec_IntervalMulSound : Prop :=
  ∀ {x y : ℝ} {I J : RatInterval},
    RatInterval.mem x I → RatInterval.mem y J → RatInterval.mem (x * y) (RatInterval.mul I J)

def Spec_IntervalDivPosSound : Prop :=
  ∀ {x y : ℝ} {I J : RatInterval} (hpos : 0 < J.lo),
    RatInterval.mem x I → RatInterval.mem y J →
    RatInterval.mem (x / y) (RatInterval.divPos I J hpos)

def Spec_Krawczyk1DUniqueZero : Prop :=
  ∀ (F : ℝ → ℝ) (I F_mid Z : RatInterval) (Y : ℚ),
    Y ≠ 0 →
    (∀ x ∈ Icc (I.lo : ℝ) (I.hi : ℝ), DifferentiableAt ℝ F x) →
    RatInterval.mem (F (RatInterval.mid I : ℝ)) F_mid →
    (∀ x ∈ Icc (I.lo : ℝ) (I.hi : ℝ), RatInterval.mem (1 - (Y : ℝ) * deriv F x) Z) →
    RatInterval.absUpper Z < 1 →
    RatInterval.subsetBool
      (RatInterval.add
        (RatInterval.sub (RatInterval.point (RatInterval.mid I))
          (RatInterval.mul (RatInterval.point Y) F_mid))
        (RatInterval.mul Z (RatInterval.sub I (RatInterval.point (RatInterval.mid I))))) I = true →
    ∃! x : ℝ, RatInterval.mem x I ∧ F x = 0

def Spec_ConformalCurvaturePosBridge : Prop :=
  ∀ (Φ' Φ'' eθ : ℂ) (I_norm I_re : RatInterval),
    0 < I_norm.lo → 0 < 1 + I_re.lo →
    RatInterval.mem ‖Φ'‖ I_norm →
    RatInterval.mem (eθ * Φ'' / Φ').re I_re →
    ((1 + I_re.lo) / I_norm.hi : ℝ) ≤ conformalCurvature Φ' Φ'' eθ ∧
    0 < conformalCurvature Φ' Φ'' eθ

def Spec_CAP5D182CurvatureFloor : Prop :=
  ∀ (Φ' Φ'' eθ : ℂ),
    RatInterval.mem ‖Φ'‖ cap5_norm_phi_prime_interval →
    RatInterval.mem (eθ * Φ'' / Φ').re cap5_re_ratio_interval →
    (cap5_kappa_floor_rat : ℝ) ≤ conformalCurvature Φ' Φ'' eθ ∧
    0 < conformalCurvature Φ' Φ'' eθ

def Spec_ComplexToEuc2UnitBall : Prop :=
  ((fun z : ℂ => complexToEuc2 z) '' Metric.ball (0 : ℂ) 1) = Metric.ball (0 : Euc 2) 1

def Spec_ExistsReflection : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∃ σ : RigidMotion d, LinearMap.det σ.linear.toLinearMap = -1

def Spec_BesselJ0FirstZero : Prop :=
  ∃ z ∈ Set.Ioo (240 / 100 : ℝ) (241 / 100 : ℝ), besselJ 0 z = 0

def Spec_BesselJ1FirstZero : Prop :=
  ∃ z ∈ Set.Ioo (383 / 100 : ℝ) (384 / 100 : ℝ), besselJ 1 z = 0

def Spec_SturmComparisonZero : Prop :=
  ∀ {a b : ℝ}, a < b →
    ∀ {u u' v v' q₁ q₂ : ℝ → ℝ},
      (∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t) →
      (∀ t ∈ Set.Icc a b, HasDerivAt u' (-q₁ t * u t) t) →
      (∀ t ∈ Set.Icc a b, HasDerivAt v (v' t) t) →
      (∀ t ∈ Set.Icc a b, HasDerivAt v' (-q₂ t * v t) t) →
      u a = 0 → u b = 0 →
      (∀ t ∈ Set.Ioo a b, 0 < u t) →
      0 < u' a → u' b < 0 →
      (∀ t ∈ Set.Icc a b, q₁ t ≤ q₂ t) →
      (∃ t₀ ∈ Set.Ioo a b, q₁ t₀ < q₂ t₀) →
      ∃ c ∈ Set.Ioo a b, v c = 0

def Spec_SchifferImpliesNotPompeiuOfGreen : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ},
      IsSchifferOverdetermined Ω u μ →
      SatisfiesGreenSecondId Ω →
      ¬ HasPompeiuProperty Ω

def Spec_Rellich1DZero : Prop :=
  ∀ {k : ℝ}, 0 < k →
    ∀ {u u' : ℝ → ℝ},
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u (u' x) x) →
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt u' (-(k ^ 2) * u x) x) →
      Filter.Tendsto u Filter.atTop (nhds 0) →
      ∀ x ∈ Set.Ici (0 : ℝ), u x = 0

def Spec_NoshiroWarschawskiInjOn : Prop :=
  ∀ {S : Set ℂ}, Convex ℝ S →
    ∀ {Φ : ℂ → ℂ}, (∀ z ∈ S, DifferentiableAt ℂ Φ z) →
      ∀ {α : ℂ}, (∀ z ∈ S, 0 < (α * deriv Φ z).re) →
        Set.InjOn Φ S

def Spec_FourierSphereZeroImpliesNotPompeiu : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ {Ω : Set (Euc d)}, Bornology.IsBounded Ω →
      ∀ {k : ℝ}, 0 < k →
        (∀ ξ : Euc d, ‖ξ‖ = k → fourierChar Ω ξ = 0) →
        ¬ HasPompeiuProperty Ω

def Spec_BlockSchurInvertibleOfTailBound.{u, v} : Prop :=
  ∀ {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] X) (C : X →L[ℝ] Y) (D : Y →L[ℝ] Y)
    (YA : X →L[ℝ] X) (qA : ℝ),
    qA < 1 →
    ‖ContinuousLinearMap.id ℝ X - YA.comp A‖ ≤ qA →
    ‖ContinuousLinearMap.id ℝ X - A.comp YA‖ ≤ qA →
    ∀ (D0 : Y ≃L[ℝ] Y) (bB bC bDD bDinv : ℝ),
      ‖B‖ ≤ bB → ‖C‖ ≤ bC →
      ‖D - D0.toContinuousLinearMap‖ ≤ bDD →
      ‖D0.symm.toContinuousLinearMap‖ ≤ bDinv →
      bDinv * (bDD + bC * (‖YA‖ / (1 - qA)) * bB) < 1 →
      let aB : ℝ := ‖YA‖ / (1 - qA)
      let qS : ℝ := bDinv * (bDD + bC * aB * bB)
      let sB : ℝ := bDinv / (1 - qS)
      let C_M : ℝ := max (aB * (1 + bB * sB * (1 + bC * aB))) (sB * (1 + bC * aB))
      ∃ (Ainv : X ≃L[ℝ] X) (Sinv : Y ≃L[ℝ] Y) (M_equiv : (X × Y) ≃L[ℝ] (X × Y)),
        Ainv.toContinuousLinearMap = A ∧
        Sinv.toContinuousLinearMap = D - C.comp (Ainv.symm.toContinuousLinearMap.comp B) ∧
        M_equiv.toContinuousLinearMap = blockOp A B C D ∧
        ‖M_equiv.symm.toContinuousLinearMap‖ ≤ C_M ∧
        (∀ z : X × Y, ‖z‖ ≤ C_M * ‖blockOp A B C D z‖)

def Spec_BanachRadiiPolynomialUniqueZero.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E)
    (r Y₀ Z₁ Z₂ : ℝ),
    Function.Injective A →
    0 ≤ r → 0 ≤ Z₂ →
    (∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x) →
    ‖A (F x₀)‖ ≤ Y₀ →
    (∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤ Z₁ + Z₂ * ‖x - x₀‖) →
    Z₁ + Z₂ * r < 1 →
    Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r →
    ∃! x : E, x ∈ Metric.closedBall x₀ r ∧ F x = 0

def Spec_CAP3AllSectorsWeylIsolation : Prop :=
  ∀ (δ lam lam_tilde : ℝ),
    0 ≤ δ →
    δ < (cap3_min_delta_rel_rat : ℝ) →
    (1 - δ) * lam ≤ lam_tilde →
    lam_tilde ≤ (1 + δ) * lam →
    ((lam ≤ (cap3_sector_0p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_0p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_0m_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_0m_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_1p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_1p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_2p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_2p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_3p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_3p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_4p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_4p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_5p_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_5p_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1) ∧
    ((lam ≤ (cap3_sector_5m_tau_hi.hi : ℝ) ∨ (RatInterval.mid cap3_sector_5m_tau_lo : ℝ) ≤ lam) → lam_tilde ≠ 1)

def Spec_CAP5BanachRadiiInstantiation.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E),
    Function.Injective A →
    (∀ x ∈ Metric.closedBall x₀ (cap5_r_star : ℝ), HasFDerivAt F (DF x) x) →
    ‖A (F x₀)‖ ≤ (cap5_Y0 : ℝ) →
    (∀ x ∈ Metric.closedBall x₀ (cap5_r_star : ℝ),
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤
        (cap5_Z1 : ℝ) + (cap5_Z2 : ℝ) * ‖x - x₀‖) →
    ∃! x : E, x ∈ Metric.closedBall x₀ (cap5_r_star : ℝ) ∧ F x = 0

def Spec_CAP5TruncatedStrictlyConvex : Prop :=
  IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100)

def Spec_SignedL1UniversalPompeiu : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
    ∀ {f : Euc d → ℝ}, Integrable f volume →
      (∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) →
      f =ᵐ[volume] 0

def Spec_FiniteMeasureEqOfPompeiuEq : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
    ∀ (ν₁ ν₂ : Measure (Euc d)) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      (∀ b : Euc d, ν₁ ((fun x : Euc d => x + b) '' Ω) = ν₂ ((fun x : Euc d => x + b) '' Ω)) →
      ν₁ = ν₂

def Spec_CAP5TruncatedDomainGeometry : Prop :=
  let Ω := (fun z : ℂ => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.ball (0 : ℂ) 1
  IsC2Domain Ω ∧
  ¬ CongruentToBall Ω ∧
  frontier Ω = (fun z : ℂ => complexToEuc2 (cap5TruncatedPhi z)) '' Metric.sphere (0 : ℂ) 1 ∧
  IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100)

def Spec_LaplacianCompConformal : Prop :=
  ∀ {Φ : ℂ → ℂ} {u : Euc 2 → ℝ} {z : ℂ},
    AnalyticAt ℂ Φ z →
    ContDiffAt ℝ 2 u (complexToEuc2 (Φ z)) →
    laplacian (fun x : Euc 2 => u (complexToEuc2 (Φ (complexToEuc2.symm x)))) (complexToEuc2 z) =
      ‖deriv Φ z‖ ^ 2 * laplacian u (complexToEuc2 (Φ z))

def Spec_Target3ImpliesTarget1 : Prop :=
  Target_StrictlyConvex2DCounterexample → Target_MainPompeiuCounterexample2D

def Spec_WeightedL1BanachAlgebraAndAnalytic : Prop :=
  (∀ {ν : ℝ} (a b : WeightedL1 ν), ‖WeightedL1.cauchyMul a b‖ ≤ ‖a‖ * ‖b‖) ∧
  (∀ {ν : ℝ}, 1 < ν → ∀ a : WeightedL1 ν,
    AnalyticOnNhd ℂ (WeightedL1.evalSeries a) (Metric.closedBall (0 : ℂ) 1))

def Spec_UnitDiskSchifferAndNonPompeiuWitness : Prop :=
  IsC2Domain (Metric.ball (0 : Euc 2) 1) ∧
  (∃ (u : Euc 2 → ℝ) (μ : ℝ), IsSchifferOverdetermined (Metric.ball (0 : Euc 2) 1) u μ) ∧
  ¬ HasPompeiuProperty (Metric.ball (0 : Euc 2) 1)

def Spec_ConvexSatisfiesGreenSecondId : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω → SatisfiesGreenSecondId Ω

def Spec_Target5ForwardConvex : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ {Ω : Set (Euc d)}, IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
      (∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ) →
      ¬ HasPompeiuProperty Ω

def Spec_UnitBallAllDimIsC2Domain : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → IsC2Domain (Metric.ball (0 : Euc d) 1)

def Spec_UnitBall3DSchifferAndNonPompeiuWitness : Prop :=
  IsC2Domain (Metric.ball (0 : Euc 3) 1) ∧
  (∃ (u : Euc 3 → ℝ) (μ : ℝ), IsSchifferOverdetermined (Metric.ball (0 : Euc 3) 1) u μ) ∧
  ¬ HasPompeiuProperty (Metric.ball (0 : Euc 3) 1)

def Spec_SchifferAnsatzBoundaryConditions : Prop :=
  ∀ {g : Euc 2 → ℝ},
    ContDiffOn ℝ 2 g (Metric.closedBall (0 : Euc 2) 1) →
    let u : Euc 2 → ℝ := fun x => 1 + (1 - ‖x‖ ^ 2) ^ 2 * g x
    ContDiffOn ℝ 2 u (closure (Metric.ball (0 : Euc 2) 1)) ∧
    (∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1), u x = 1) ∧
    (∀ x ∈ frontier (Metric.ball (0 : Euc 2) 1),
      HasFDerivWithinAt u (0 : Euc 2 →L[ℝ] ℝ) (closure (Metric.ball (0 : Euc 2) 1)) x)

def Spec_ConformalSchifferOfDiskSolution : Prop :=
  ∀ {Φ : ℂ → ℂ} {c : ℝ},
    0 ≤ c → c < 1 / 4 →
    Φ 0 = 0 →
    AnalyticOnNhd ℂ Φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Φ z - 1‖ ≤ c) →
    ∀ {U : Euc 2 → ℝ} {μ : ℝ},
      0 < μ →
      ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1) →
      (∀ x ∈ Metric.ball (0 : Euc 2) 1,
        laplacian U x + μ * ‖deriv Φ (complexToEuc2.symm x)‖ ^ 2 * U x = 0) →
      (∀ x ∈ Metric.sphere (0 : Euc 2) 1, U x = 1) →
      (∀ x ∈ Metric.sphere (0 : Euc 2) 1,
        HasFDerivWithinAt U (0 : Euc 2 →L[ℝ] ℝ) (Metric.closedBall (0 : Euc 2) 1) x) →
      let Ω : Set (Euc 2) := (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1
      ∃ u : Euc 2 → ℝ, IsSchifferOverdetermined Ω u μ ∧ ¬ HasPompeiuProperty Ω

def Spec_HasPompeiuPropertyIffSmooth : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    Bornology.IsBounded Ω →
    (HasPompeiuProperty Ω ↔
      ∀ f : Euc d → ℝ, ContDiff ℝ ∞ f →
        (∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) →
        ∀ x : Euc d, f x = 0)

def Spec_AnnulusNonConvexSatisfiesGreenSecondId : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ →
    let A : Set (Euc d) := Metric.ball (0 : Euc d) R₂ \ Metric.closedBall (0 : Euc d) R₁
    ¬ Convex ℝ A ∧ SatisfiesGreenSecondId A

def Spec_SchifferIffInhomogeneousHelmholtz : Prop :=
  ∀ {d : ℕ} (Ω : Set (Euc d)) (μ : ℝ),
    (∃ u : Euc d → ℝ, IsSchifferOverdetermined Ω u μ) ↔
    (∃ v : Euc d → ℝ,
      0 < μ ∧
      ContDiffOn ℝ 2 v (closure Ω) ∧
      (∀ x ∈ Ω, laplacian v x + μ * v x = -1) ∧
      (∀ x ∈ frontier Ω, v x = 0) ∧
      (∀ x ∈ frontier Ω, HasFDerivWithinAt v (0 : Euc d →L[ℝ] ℝ) (closure Ω) x))

def Spec_SchifferImpliesFourierSphereZero : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    Bornology.IsBounded Ω →
    SatisfiesGreenSecondId Ω →
    ∀ {u : Euc d → ℝ} {μ : ℝ},
      IsSchifferOverdetermined Ω u μ →
      ∀ ξ : Euc d, ‖ξ‖ ^ 2 = μ → fourierChar Ω ξ = 0

def Spec_FourierDivisionGivesSchifferOfC2Domain : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    IsC2Domain Ω →
    ∀ {v : Euc d → ℝ} {μ : ℝ},
      0 < μ →
      ContDiff ℝ 2 v →
      (∀ x ∉ closure Ω, v x = 0) →
      (∀ ξ : Euc d,
        ((μ - ‖ξ‖ ^ 2 : ℝ) : ℂ) * (∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (v x : ℂ)) =
          -fourierChar Ω ξ) →
      IsSchifferOverdetermined Ω (fun x => 1 + μ * v x) μ

def Spec_FatBoundaryContradiction : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    0 < volume (frontier Ω) →
    ∀ {v : Euc d → ℝ}, ContDiff ℝ 2 v →
      (∀ x ∈ frontier Ω, v x = 0) →
      ∀ {μ : ℝ}, (∀ x ∈ frontier Ω, laplacian v x + μ * v x = -1) → False

def Spec_SubharmonicQuadraticNondegeneracy : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ {c₀ r : ℝ}, 0 < c₀ → 0 < r →
      ∀ {Ω : Set (Euc d)}, IsOpen Ω →
        ∀ {y : Euc d}, y ∈ Ω →
          ∀ {w : Euc d → ℝ},
            ContinuousOn w (closure (Ω ∩ Metric.ball y (r / 2))) →
            (∀ x ∈ Ω ∩ Metric.ball y (r / 2), ContDiffAt ℝ 2 w x) →
            (∀ x ∈ Ω ∩ Metric.ball y (r / 2), c₀ ≤ laplacian w x) →
            (∀ x ∈ frontier Ω, w x ≤ 0) →
            0 < w y →
            ∃ z ∈ Metric.sphere y (r / 2), (c₀ / (16 * (d : ℝ))) * r ^ 2 ≤ w z

def Spec_HasFractalBoundaryImpliesNonFlat : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    ∀ {Ω : Set (Euc d)}, HasFractalBoundary Ω →
      ∃ p₀ ∈ frontier Ω, ∃ ε₀ > 0, ∀ r₀ > 0, ∃ r ∈ Set.Ioo (0 : ℝ) r₀,
        ¬ (∃ n : Euc d, ‖n‖ = 1 ∧ ∀ x ∈ frontier Ω ∩ Metric.ball p₀ r, |⟪n, x - p₀⟫| ≤ ε₀ * r)

def Spec_ConePositivityBarrierFromPDE : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ {Ω_j : Set (Euc d)}, IsOpen Ω_j →
      ∀ {x₀ : Euc d}, x₀ ∈ Ω_j → x₀ ∈ Metric.ball (0 : Euc d) (1 / 4) →
        ∀ (e : Euc d) (w_j : Euc d → ℝ),
          ContinuousOn w_j (closure (Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2))) →
          ContinuousOn (fun x => fderiv ℝ w_j x e) (closure (Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2))) →
          (∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2), ContDiffAt ℝ 2 w_j x) →
          (∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2), ContDiffAt ℝ 2 (fun y => fderiv ℝ w_j y e) x) →
          (∀ x ∈ Ω_j ∩ Metric.ball (0 : Euc d) (1 / 2),
            4 * laplacian (fun y => fderiv ℝ w_j y e) x - laplacian w_j x < -(1 / 2)) →
          (∀ z ∈ frontier Ω_j ∩ Metric.closedBall (0 : Euc d) (1 / 2), w_j z = 0 ∧ fderiv ℝ w_j z e = 0) →
          (∀ z ∈ closure Ω_j ∩ Metric.sphere (0 : Euc d) (1 / 2),
            -(1 / (64 * (d : ℝ))) ≤ 4 * fderiv ℝ w_j z e - w_j z) →
          0 ≤ 4 * fderiv ℝ w_j x₀ e - w_j x₀

def Spec_ExistsChiralC2StrictlyConvexNonBall : Prop :=
  ∃ (Ω : Set (Euc 2)) (Φ : ℂ → ℂ) (κ_min : ℝ),
    IsC2Domain Ω ∧
    ¬ CongruentToBall Ω ∧
    HasTrivialSymmetry Ω ∧
    Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.ball (0 : ℂ) 1 ∧
    frontier Ω = (fun z : ℂ => complexToEuc2 (Φ z)) '' Metric.sphere (0 : ℂ) 1 ∧
    IsStrictlyConvexConformalBoundary Φ κ_min

def Spec_ExistsOpenBallChiralC2ConformalDomains : Prop :=
  ∃ (Φ₀ : ℂ → ℂ) (ε : ℝ), 0 < ε ∧
    ∀ Ψ : ℂ → ℂ,
      Ψ 0 = 0 →
      AnalyticOnNhd ℂ Ψ (Metric.closedBall (0 : ℂ) 1) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖Ψ z - Φ₀ z‖ < ε) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv Ψ z - deriv Φ₀ z‖ < ε) →
      let Ω := (fun z : ℂ => complexToEuc2 (Ψ z)) '' Metric.ball (0 : ℂ) 1
      IsC2Domain Ω ∧
      HasTrivialSymmetry Ω ∧
      ¬ CongruentToBall Ω ∧
      frontier Ω = (fun z : ℂ => complexToEuc2 (Ψ z)) '' Metric.sphere (0 : ℂ) 1

def Spec_Target3ImpliesTarget2AndTarget1 : Prop :=
  Target_StrictlyConvex2DCounterexample →
    Target_MainSchifferOverdetermined2D ∧ Target_MainPompeiuCounterexample2D

def Spec_WeightedL1DerivBounds : Prop :=
  ∀ {ν : ℝ}, 1 < ν →
    ∀ (b : WeightedL1 ν) {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) 1 →
      ‖deriv (WeightedL1.evalSeries b) z‖ ≤ ‖b‖ / (ν - 1) ∧
      ‖deriv (deriv (WeightedL1.evalSeries b)) z‖ ≤ (2 / (ν - 1) ^ 2) * ‖b‖

def Spec_Targets123OfWeightedL1RadiiPolynomial.{u} : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (DF : E → (E →L[ℝ] E)) (x₀ : E) (A : E →L[ℝ] E)
    (r Y₀ Z₁ Z₂ : ℝ),
    Function.Injective A →
    0 ≤ r → 0 ≤ Z₂ →
    (∀ x ∈ Metric.closedBall x₀ r, HasFDerivAt F (DF x) x) →
    ‖A (F x₀)‖ ≤ Y₀ →
    (∀ x ∈ Metric.closedBall x₀ r,
      ‖ContinuousLinearMap.id ℝ E - A.comp (DF x)‖ ≤ Z₁ + Z₂ * ‖x - x₀‖) →
    Z₁ + Z₂ * r < 1 →
    Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r →
    ∀ {ν : ℝ}, 1 < ν →
      ∀ (a_bar : WeightedL1 ν) (c₀ κ_bar M₂ : ℝ),
        0 ≤ c₀ →
        c₀ + r / (ν - 1) < 1 / 4 →
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖deriv (WeightedL1.evalSeries a_bar) z - 1‖ ≤ c₀) →
        0 ≤ M₂ →
        (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖deriv (deriv (WeightedL1.evalSeries a_bar)) z‖ ≤ M₂) →
        0 < κ_bar →
        (∀ θ : ℝ,
          let eθ : ℂ := Complex.exp (Complex.I * θ)
          κ_bar ≤ conformalCurvature (deriv (WeightedL1.evalSeries a_bar) eθ)
            (deriv (deriv (WeightedL1.evalSeries a_bar)) eθ) eθ) →
        (let δ₁ : ℝ := r / (ν - 1)
         let δ₂ : ℝ := (2 / (ν - 1) ^ 2) * r
         let m_bar : ℝ := 1 - c₀
         let m_star : ℝ := 1 - (c₀ + δ₁)
         let Δ_ratio : ℝ := δ₂ / m_star + M₂ * δ₁ / (m_star * m_bar)
         0 < (1 - δ₁ / m_star) * κ_bar - Δ_ratio / m_star) →
        (∀ c : ℂ, ∃ z₁ ∈ Metric.sphere (0 : ℂ) 1, ∃ z₂ ∈ Metric.sphere (0 : ℂ) 1,
          2 * r < ‖WeightedL1.evalSeries a_bar z₁ - c‖ - ‖WeightedL1.evalSeries a_bar z₂ - c‖) →
        (∀ x ∈ Metric.closedBall x₀ r, F x = 0 →
          ∃ (a : WeightedL1 ν) (U : Euc 2 → ℝ) (μ : ℝ),
            a ∈ Metric.closedBall a_bar r ∧
            a.coeff 0 = 0 ∧
            0 < μ ∧
            ContDiffOn ℝ 2 U (Metric.closedBall (0 : Euc 2) 1) ∧
            (∀ y ∈ Metric.ball (0 : Euc 2) 1,
              laplacian U y + μ * ‖deriv (WeightedL1.evalSeries a) (complexToEuc2.symm y)‖ ^ 2 * U y = 0) ∧
            (∀ y ∈ Metric.sphere (0 : Euc 2) 1, U y = 1) ∧
            (∀ y ∈ Metric.sphere (0 : Euc 2) 1,
              HasFDerivWithinAt U (0 : Euc 2 →L[ℝ] ℝ) (Metric.closedBall (0 : Euc 2) 1) y)) →
        Target_StrictlyConvex2DCounterexample ∧
        Target_MainSchifferOverdetermined2D ∧
        Target_MainPompeiuCounterexample2D

def Spec_OpenBoundedSatisfiesGreenSecondId : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    IsOpen Ω → Bornology.IsBounded Ω → SatisfiesGreenSecondId Ω

def Spec_Target5ForwardIsC2Domain : Prop :=
  ∀ (d : ℕ) (_hd : 2 ≤ d) (Ω : Set (Euc d)),
    IsC2Domain Ω →
    (∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ) →
    ¬ HasPompeiuProperty Ω

def Spec_Target2ImpliesTarget1 : Prop :=
  Target_MainSchifferOverdetermined2D → Target_MainPompeiuCounterexample2D

def Spec_Target4ImpliesTarget2AndTarget1 : Prop :=
  Target_ChiralAsymmetric2D →
    Target_MainSchifferOverdetermined2D ∧ Target_MainPompeiuCounterexample2D

def Spec_DerivWeightedOperatorExists : Prop :=
  ∀ {ν ν' : ℝ}, 0 < ν' → ν' < ν →
    ∃ T : WeightedL1 ν →L[ℂ] WeightedL1 ν',
      ‖T‖ ≤ 1 / (ν - ν') ∧
      ∀ (a : WeightedL1 ν) (z : ℂ), ‖z‖ ≤ ν' →
        WeightedL1.evalSeries (T a) z = deriv (WeightedL1.evalSeries a) z

def Spec_ContDiffOnConformalJacobianSq : Prop :=
  ∀ {ν : ℝ}, 1 < ν → ∀ a : WeightedL1 ν,
    ContDiffOn ℝ 2 (fun x : Euc 2 => ‖deriv (WeightedL1.evalSeries a) (complexToEuc2.symm x)‖ ^ 2)
      (Metric.closedBall (0 : Euc 2) 1)

def Spec_UnitDiskBesselSeriesPDE : Prop :=
  ∀ (μ : ℝ) (x : Euc 2),
    laplacian (fun y : Euc 2 => j0Sq (μ * ‖y‖ ^ 2)) x + μ * j0Sq (μ * ‖x‖ ^ 2) = 0

def Spec_LaplacianFBRescale : Prop :=
  ∀ {d : ℕ} {v : Euc d → ℝ} {p₀ x : Euc d} {r : ℝ},
    r ≠ 0 → ContDiffAt ℝ 2 v (p₀ + r • x) →
    laplacian (fun y : Euc d => v (p₀ + r • y) / r ^ 2) x = laplacian v (p₀ + r • x)

def Spec_HalfSpaceBlowupModel : Prop :=
  ∀ {d : ℕ} {n : Euc d}, ‖n‖ = 1 →
    let w : Euc d → ℝ := fun x => -(1 / 2 : ℝ) * (max (0 : ℝ) ⟪n, x⟫) ^ 2
    (∀ x : Euc d, 0 < ⟪n, x⟫ → ContDiffAt ℝ 2 w x ∧ laplacian w x = -1) ∧
    (∀ x : Euc d, ⟪n, x⟫ ≤ 0 → w x = 0 ∧ fderiv ℝ w x = 0) ∧
    (∀ (t : ℝ) (x : Euc d), 0 ≤ t → w (t • x) = t ^ 2 * w x)

def Spec_Target7OfCKSFlatness : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d),
    (∀ Ω : Set (Euc d), IsBoundedDomain Ω → ¬ HasPompeiuProperty Ω →
      ∀ p ∈ frontier Ω, ∀ ε > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        ∃ n : Euc d, ‖n‖ = 1 ∧ ∀ x ∈ frontier Ω ∩ Metric.ball p r, |⟪n, x - p⟫| ≤ ε * r) →
    Target_FractalBoundaryExclusion d hd

def Spec_SchifferIntegralEqZero : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ},
    IsOpen Ω → Bornology.IsBounded Ω → IsSchifferOverdetermined Ω u μ →
    ∫ x in Ω, u x = 0

def Spec_SchifferPohozaevMassIdentity : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ},
    IsOpen Ω → Bornology.IsBounded Ω → IsSchifferOverdetermined Ω u μ →
    ∫ x in Ω, (u x) ^ 2 = ((d : ℝ) / 2) * (volume Ω).toReal

def Spec_SchifferExactRayleighNormEnergy : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ},
    IsOpen Ω → Bornology.IsBounded Ω → IsSchifferOverdetermined Ω u μ →
    ∫ x in Ω, ‖fderiv ℝ u x‖ ^ 2 = ((d : ℝ) / 2) * μ * (volume Ω).toReal

def Spec_SchifferScaleInvariance : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ t : ℝ},
      0 < t → IsSchifferOverdetermined Ω u μ →
      let Ωt : Set (Euc d) := (fun x : Euc d => t • x) '' Ω
      IsSchifferOverdetermined Ωt (fun y => u (t⁻¹ • y)) (μ / t ^ 2) ∧
      (μ / t ^ 2) * (volume Ωt).toReal ^ ((2 : ℝ) / (d : ℝ)) =
        μ * (volume Ω).toReal ^ ((2 : ℝ) / (d : ℝ))

def Spec_WeightedLpUniversalPompeiu : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)},
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
    ∀ {α p : ℝ} {f : Euc d → ℝ},
      AEStronglyMeasurable f volume →
      InWeightedLp α p f →
      ((p = 1 ∧ 0 ≤ α) ∨ (1 < p ∧ (d : ℝ) * (p - 1) < α)) →
      (∀ σ : RigidMotion d, σ.IsOrientationPreserving → pompeiuIntegral Ω f σ = 0) →
      f =ᵐ[volume] 0

def Spec_PaleyWienerFourierLaplaceBound : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)} {R : ℝ},
    Ω ⊆ Metric.closedBall (0 : Euc d) R →
    ∀ ζ : Fin d → ℂ,
      ‖∫ x in Ω, Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ))‖ ≤
        (volume Ω).toReal * Real.exp (R * Real.sqrt (∑ j : Fin d, (ζ j).im ^ 2))

def Spec_WilliamsComplexEigenvalueRealPos : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ {Ω : Set (Euc d)}, IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω →
      ∀ {v : Euc d → ℂ} {μ : ℂ},
        ContDiffOn ℝ 2 (fun x => (v x).re) (closure Ω) →
        ContDiffOn ℝ 2 (fun x => (v x).im) (closure Ω) →
        (∀ x ∈ Ω,
          (laplacian (fun y => (v y).re) x : ℂ) +
            Complex.I * (laplacian (fun y => (v y).im) x : ℂ) + μ * v x = -1) →
        (∀ x ∈ frontier Ω, v x = 0) →
        (∀ x ∈ frontier Ω,
          HasFDerivWithinAt (fun y => (v y).re) (0 : Euc d →L[ℝ] ℝ) (closure Ω) x ∧
          HasFDerivWithinAt (fun y => (v y).im) (0 : Euc d →L[ℝ] ℝ) (closure Ω) x) →
        μ.im = 0 ∧ 0 < μ.re ∧
        IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re

def Spec_OpenBoundedSchifferImpliesFourierLaplaceZero : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)}, IsOpen Ω → Bornology.IsBounded Ω →
    ∀ {u : Euc d → ℝ} {μ : ℝ}, IsSchifferOverdetermined Ω u μ →
      ∀ ζ : Fin d → ℂ, ∑ j : Fin d, (ζ j) ^ 2 = (μ : ℂ) →
        ∫ x in Ω, Complex.exp (-Complex.I * ∑ j : Fin d, ζ j * (x j : ℂ)) = 0

def Spec_Target5FullEquivalenceOfComplexFourierDivision : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    (∀ Ω : Set (Euc d), IsC2Domain Ω → ¬ HasPompeiuProperty Ω →
      ∃ (v : Euc d → ℂ) (μ : ℂ),
        ContDiff ℝ 2 (fun x => (v x).re) ∧
        ContDiff ℝ 2 (fun x => (v x).im) ∧
        (∀ x ∉ closure Ω, v x = 0) ∧
        (∀ ξ : Euc d,
          (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            (∫ x : Euc d, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * v x) =
            -fourierChar Ω ξ)) →
    Target_SchifferPompeiuEquivalence d hd

def Spec_IsC2BoundaryDimHAndZeroVolume : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {Ω : Set (Euc d)}, IsC2Boundary Ω →
    dimH (frontier Ω) ≤ ((d - 1 : ℕ) : ENNReal) ∧
    ¬ HasFractalBoundary Ω ∧
    volume (frontier Ω) = 0

def Spec_LaplacianOrthogonalInvariance : Prop :=
  ∀ {d : ℕ} (U : Euc d ≃ₗᵢ[ℝ] Euc d) {f : Euc d → ℝ} {x : Euc d},
    ContDiffAt ℝ 2 f (U x) →
    laplacian (fun y => f (U y)) x = laplacian f (U x)

def Spec_CKSQuadraticFormHalfSpaceUnique : Prop :=
  ∀ {d : ℕ} {A : Euc d →L[ℝ] Euc d} {n : Euc d},
    ‖n‖ = 1 →
    (∀ x y : Euc d, ⟪A x, y⟫ = ⟪x, A y⟫) →
    (∀ x : Euc d, ⟪n, x⟫ = 0 → fderiv ℝ (fun y : Euc d => ⟪y, A y⟫) x = 0) →
    (∀ x : Euc d, 0 < ⟪n, x⟫ → laplacian (fun y : Euc d => ⟪y, A y⟫) x = -1) →
    ∀ x : Euc d, ⟪x, A x⟫ = -(1 / 2 : ℝ) * ⟪n, x⟫ ^ 2

def Spec_FiniteMatrixIntervalNeumannCert : Prop :=
  ∀ {N : ℕ} {A Y : Fin N → Fin N → ℝ} {AI YI : Fin N → Fin N → RatInterval},
    (∀ i j, RatInterval.mem (A i j) (AI i j)) →
    (∀ i j, RatInterval.mem (Y i j) (YI i j)) →
    ∀ (q yNorm : ℚ), 0 ≤ q → q < 1 → 0 ≤ yNorm →
      (∀ i : Fin N,
        ∑ j : Fin N, RatInterval.absUpper (RatInterval.sub (RatInterval.point (if i = j then 1 else 0))
          ((List.finRange N).foldl
            (fun acc k => RatInterval.add acc (RatInterval.mul (YI i k) (AI k j)))
            (RatInterval.point 0))) ≤ q) →
      (∀ i : Fin N,
        ∑ j : Fin N, RatInterval.absUpper (RatInterval.sub (RatInterval.point (if i = j then 1 else 0))
          ((List.finRange N).foldl
            (fun acc k => RatInterval.add acc (RatInterval.mul (AI i k) (YI k j)))
            (RatInterval.point 0))) ≤ q) →
      (∀ i : Fin N, ∑ j : Fin N, RatInterval.absUpper (YI i j) ≤ yNorm) →
      ∃ Ainv : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ),
        (∀ v i, Ainv v i = ∑ j : Fin N, A i j * v j) ∧
        ‖Ainv.symm.toContinuousLinearMap‖ ≤ (yNorm : ℝ) / (1 - (q : ℝ))

def Spec_BesselJTailBoundOfCAP3K0 : Prop :=
  ∀ (k0 : ℝ), RatInterval.mem k0 cap3_k0_interval →
    ∀ (m M_bessel : ℕ), 16 ≤ M_bessel →
      let ratio : ℝ := k0 ^ 2 / (4 * ((M_bessel + 1 : ℕ) : ℝ) * ((m + M_bessel + 1 : ℕ) : ℝ))
      ratio < 1 ∧
      |besselJ m k0 - ∑ n ∈ Finset.range (M_bessel + 1), besselTerm m n k0| ≤
        |besselTerm m M_bessel k0| * ratio / (1 - ratio)

def Spec_ConcreteMatrixWeightedL1BlockSchurInvertible : Prop :=
  ∀ {N : ℕ} {ν : ℝ}
    (A Y : Fin N → Fin N → ℝ) (AI YI : Fin N → Fin N → RatInterval)
    (B : WeightedL1 ν →L[ℝ] (Fin N → ℝ))
    (C : (Fin N → ℝ) →L[ℝ] WeightedL1 ν)
    (D : WeightedL1 ν →L[ℝ] WeightedL1 ν)
    (qA yNorm bB bC bDD : ℚ),
    (∀ i j, RatInterval.mem (A i j) (AI i j)) →
    (∀ i j, RatInterval.mem (Y i j) (YI i j)) →
    0 ≤ qA → qA < 1 → 0 ≤ yNorm →
    (∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (RatInterval.sub (RatInterval.point (if i = j then 1 else 0))
        ((List.finRange N).foldl
          (fun acc k => RatInterval.add acc (RatInterval.mul (YI i k) (AI k j)))
          (RatInterval.point 0))) ≤ qA) →
    (∀ i : Fin N,
      ∑ j : Fin N, RatInterval.absUpper (RatInterval.sub (RatInterval.point (if i = j then 1 else 0))
        ((List.finRange N).foldl
          (fun acc k => RatInterval.add acc (RatInterval.mul (AI i k) (YI k j)))
          (RatInterval.point 0))) ≤ qA) →
    (∀ i : Fin N, ∑ j : Fin N, RatInterval.absUpper (YI i j) ≤ yNorm) →
    ‖B‖ ≤ (bB : ℝ) →
    ‖C‖ ≤ (bC : ℝ) →
    ‖D - ContinuousLinearMap.id ℝ (WeightedL1 ν)‖ ≤ (bDD : ℝ) →
    bDD + bC * (yNorm / (1 - qA)) * bB < 1 →
    let aB : ℚ := yNorm / (1 - qA)
    let qS : ℚ := bDD + bC * aB * bB
    let sB : ℚ := 1 / (1 - qS)
    let C_M : ℚ := max (aB * (1 + bB * sB * (1 + bC * aB))) (sB * (1 + bC * aB))
    ∃ M_equiv : ((Fin N → ℝ) × WeightedL1 ν) ≃L[ℝ] ((Fin N → ℝ) × WeightedL1 ν),
      (∀ (v : Fin N → ℝ) (w : WeightedL1 ν) (i : Fin N),
        (M_equiv (v, w)).1 i = (∑ j : Fin N, A i j * v j) + B w i) ∧
      (∀ (v : Fin N → ℝ) (w : WeightedL1 ν),
        (M_equiv (v, w)).2 = C v + D w) ∧
      ‖M_equiv.symm.toContinuousLinearMap‖ ≤ (C_M : ℝ)

def Spec_G3D1ZeroRotationCAPRadiiAndSymmetry : Prop :=
  g3_d1_Y0 + (g3_d1_Z01 - 1) * g3_d1_r_star + g3_d1_Z2 * g3_d1_r_star * g3_d1_r_star < 0 ∧
  g3_d1_Z0 + g3_d1_Z1 ≤ g3_d1_Z01 ∧
  g3_d1_Z01 + 2 * g3_d1_Z2 * g3_d1_r_star < 1 ∧
  g3_d1_unival_hi_rat < 1 ∧
  0 < g3_d1_min_re_phi_prime_lo_rat ∧
  2447 < g3_d1_noether_gram_lo_rat ∧
  0 < g3_d1_m12_abs_lo_rat ∧
  0 < g3_d1_m17_abs_lo_rat ∧
  5 * (17 : ℤ) - 7 * (12 : ℤ) = 1

def Spec_G5D4D5ClosureCertificateValid : Prop :=
  g5_d5_max_rel_err_ub_rat < (1 : ℚ) / 10 ^ 8 ∧
  0 < g5_d5_min_diff_eig_lo_rat ∧
  g5_d4_max_deficit_rel_err_ub_rat < (1 : ℚ) / 10 ^ 8 ∧
  0 < g5_d4_rayleigh_drop_p1q1_lo_rat ∧
  0 < g5_d4_rayleigh_drop_p2q3_lo_rat ∧
  0 < g5_d4_rayleigh_drop_p1q4_lo_rat

def Spec_SchifferCubicFrechetDerivativeAndZ2 : Prop :=
  ∀ {ν : ℝ} (x₀ : WeightedL1 ν × WeightedL1 ν × ℝ) {r : ℝ}, 0 ≤ r →
    let F : (WeightedL1 ν × WeightedL1 ν × ℝ) → WeightedL1 ν :=
      fun x => x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1
    let Z2 : ℝ :=
      ((2 * ‖x₀.1‖ + r) * (‖x₀.2.1‖ + r) + ‖x₀.1‖ ^ 2) +
      (2 * (‖x₀.1‖ + r) * (‖x₀.2.1‖ + r) + 2 * |x₀.2.2| * (‖x₀.1‖ + ‖x₀.2.1‖ + r)) +
      ((‖x₀.1‖ + r) ^ 2 + |x₀.2.2| * (2 * ‖x₀.1‖ + r))
    ∃ DF : (WeightedL1 ν × WeightedL1 ν × ℝ) → ((WeightedL1 ν × WeightedL1 ν × ℝ) →L[ℝ] WeightedL1 ν),
      (∀ x, HasFDerivAt F (DF x) x) ∧
      (∀ x ∈ Metric.closedBall x₀ r, ‖DF x - DF x₀‖ ≤ Z2 * ‖x - x₀‖)

def Spec_SchifferCubicRadiiPolynomialUniqueZero : Prop :=
  ∀ {ν : ℝ}
    (L : (WeightedL1 ν × WeightedL1 ν × ℝ) →L[ℝ] (WeightedL1 ν × WeightedL1 ν × ℝ))
    (K : WeightedL1 ν →L[ℝ] (WeightedL1 ν × WeightedL1 ν × ℝ))
    (f₀ x₀ : WeightedL1 ν × WeightedL1 ν × ℝ)
    (A : (WeightedL1 ν × WeightedL1 ν × ℝ) →L[ℝ] (WeightedL1 ν × WeightedL1 ν × ℝ))
    (r Y₀ Z₁ Z₂ : ℝ),
    let F : (WeightedL1 ν × WeightedL1 ν × ℝ) → (WeightedL1 ν × WeightedL1 ν × ℝ) :=
      fun x => L x + K (x.2.2 • WeightedL1.cauchyMul (WeightedL1.cauchyMul x.1 x.1) x.2.1) - f₀
    let Z2b : ℝ :=
      ((2 * ‖x₀.1‖ + r) * (‖x₀.2.1‖ + r) + ‖x₀.1‖ ^ 2) +
      (2 * (‖x₀.1‖ + r) * (‖x₀.2.1‖ + r) + 2 * |x₀.2.2| * (‖x₀.1‖ + ‖x₀.2.1‖ + r)) +
      ((‖x₀.1‖ + r) ^ 2 + |x₀.2.2| * (2 * ‖x₀.1‖ + r))
    Function.Injective A →
    0 ≤ r →
    ‖A (F x₀)‖ ≤ Y₀ →
    ‖ContinuousLinearMap.id ℝ (WeightedL1 ν × WeightedL1 ν × ℝ) - A.comp (fderiv ℝ F x₀)‖ ≤ Z₁ →
    ‖A.comp K‖ * Z2b ≤ Z₂ →
    Z₁ + Z₂ * r < 1 →
    Y₀ + Z₁ * r + Z₂ * r ^ 2 ≤ r →
    ∃! x : WeightedL1 ν × WeightedL1 ν × ℝ, x ∈ Metric.closedBall x₀ r ∧ F x = 0

def Spec_HyperrectangleNoSchiffer : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {a b : Fin d → ℝ}, (∀ i : Fin d, a i < b i) →
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ),
      IsSchifferOverdetermined {x : Euc d | ∀ i : Fin d, x i ∈ Set.Ioo (a i) (b i)} u μ

def Spec_EllipsoidNoSchiffer : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {r : Fin d → ℝ}, (∀ k : Fin d, 0 < r k) → (∃ i j : Fin d, r i ≠ r j) →
    let E : Set (Euc d) := {x : Euc d | ∑ i : Fin d, (x i / r i) ^ 2 < 1}
    IsC2Domain E ∧ ¬ CongruentToBall E ∧ ¬ ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined E u μ

def Spec_SchifferOscillationAndOrthogonality : Prop :=
  (∀ {d : ℕ}, 1 ≤ d → ∀ {Ω : Set (Euc d)} {u : Euc d → ℝ} {μ : ℝ},
    IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → IsSchifferOverdetermined Ω u μ →
    (∃ x ∈ Ω, u x < 0) ∧ 1 < sSup (u '' Ω) - sInf (u '' Ω)) ∧
  (∀ {d : ℕ} {Ω : Set (Euc d)}, IsOpen Ω → Bornology.IsBounded Ω →
    ∀ {u₁ u₂ : Euc d → ℝ} {μ₁ μ₂ : ℝ},
      IsSchifferOverdetermined Ω u₁ μ₁ → IsSchifferOverdetermined Ω u₂ μ₂ → μ₁ ≠ μ₂ →
      ∫ x in Ω, u₁ x * u₂ x = 0)

def Spec_AllDimUnitBallSchifferAndNotPompeiu : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    IsC2Domain (Metric.ball (0 : Euc d) 1) ∧
    (∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined (Metric.ball (0 : Euc d) 1) u μ) ∧
    ¬ HasPompeiuProperty (Metric.ball (0 : Euc d) 1)

def Spec_AllDimUnitBallTarget5BothSides : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    (¬ HasPompeiuProperty (Metric.ball (0 : Euc d) 1) ↔
      ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined (Metric.ball (0 : Euc d) 1) u μ)

def Spec_D5SO3IrredRotationalSOS : Prop :=
  (∀ a b c x y : ℝ,
    3 * (a + b) * ((3 * a + 3 * b) * x ^ 2 - 2 * Real.sqrt 3 * (a - b) * x * y + (a + b + 4 * c) * y ^ 2) =
      (3 * (a + b) * x - Real.sqrt 3 * (a - b) * y) ^ 2 + 12 * (a * b + b * c + c * a) * y ^ 2) ∧
  (∀ {a b c x y : ℝ}, 0 < a → 0 < b → 0 < c → (x ≠ 0 ∨ y ≠ 0) →
    0 < (3 * a + 3 * b) * x ^ 2 - 2 * Real.sqrt 3 * (a - b) * x * y + (a + b + 4 * c) * y ^ 2)

def Spec_D4S1pqWeightDropIdentity : Prop :=
  ∀ {p q : ℝ}, 0 < p → 0 < q → ∀ {x : Euc 4}, x ≠ 0 →
    ∀ {F : Euc 4 → ℂ}, DifferentiableAt ℝ F x →
      let ρSq : Euc 4 → ℝ := fun y => p * (y 0 ^ 2 + y 1 ^ 2) + q * (y 2 ^ 2 + y 3 ^ 2)
      let w1 : Euc 4 → ℂ := fun y =>
        ((Real.sqrt p / Real.sqrt (ρSq y) : ℝ) : ℂ) * ((y 0 : ℂ) - Complex.I * (y 1 : ℂ))
      let w2 : Euc 4 → ℂ := fun y =>
        ((Real.sqrt q / Real.sqrt (ρSq y) : ℝ) : ℂ) * ((y 2 : ℂ) - Complex.I * (y 3 : ℂ))
      let cD : Fin 4 → (Euc 4 → ℂ) → Euc 4 → ℂ := fun j G y =>
        (fderiv ℝ (fun z => (G z).re) y (EuclideanSpace.single j (1 : ℝ)) : ℂ) +
          Complex.I * (fderiv ℝ (fun z => (G z).im) y (EuclideanSpace.single j (1 : ℝ)) : ℂ)
      let cGrad : (Euc 4 → ℂ) → Euc 4 → ℝ := fun G y => ∑ j : Fin 4, ‖cD j G y‖ ^ 2
      ((p : ℂ) * ((x 0 : ℂ) * cD 1 F x - (x 1 : ℂ) * cD 0 F x)) +
        ((q : ℂ) * ((x 2 : ℂ) * cD 3 F x - (x 3 : ℂ) * cD 2 F x)) =
          Complex.I * ((p + q : ℝ) : ℂ) * F x →
      cGrad (fun y => w1 y * F y) x + cGrad (fun y => w2 y * F y) x =
        cGrad F x - ((p ^ 2 * (x 0 ^ 2 + x 1 ^ 2) + q ^ 2 * (x 2 ^ 2 + x 3 ^ 2)) / (ρSq x) ^ 2) * ‖F x‖ ^ 2 ∧
      (F x ≠ 0 → cGrad (fun y => w1 y * F y) x + cGrad (fun y => w2 y * F y) x < cGrad F x)

def Spec_D1SymmetricSchifferAxisCriticalPoint : Prop :=
  ∀ {Ω : Set (Euc 2)}, IsOpen Ω → ∀ {u : Euc 2 → ℝ} {μ a b : ℝ}, a < b →
    let pt : ℝ → Euc 2 := fun t => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![t, 0]
    let refl : Euc 2 → Euc 2 := fun x => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1]
    (∀ t ∈ Set.Ioo a b, pt t ∈ Ω) →
    pt a ∈ frontier Ω →
    pt b ∈ frontier Ω →
    IsSchifferOverdetermined Ω u μ →
    (∀ x ∈ Ω, u (refl x) = u x) →
    (∀ t ∈ Set.Ioo a b, fderiv ℝ u (pt t) (EuclideanSpace.single 1 (1 : ℝ)) = 0) ∧
    (∃ x₀ ∈ Set.Ioo a b, fderiv ℝ u (pt x₀) = 0)

def Spec_C2SymmetricSchifferOriginCriticalPoint : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)}, IsOpen Ω → (0 : Euc d) ∈ Ω →
    ∀ {u : Euc d → ℝ} {μ : ℝ}, IsSchifferOverdetermined Ω u μ →
      (∀ x ∈ Ω, u (-x) = u x) → fderiv ℝ u 0 = 0

def Spec_CourantOddSectorFinrankLeOne : Prop :=
  ∀ {α J : Type*} {U : J → Set α}, Pairwise (Function.onFun Disjoint U) →
    ∀ {V : Submodule ℝ (α → ℝ)},
      (∀ h ∈ V, h ≠ 0 → ∃ j : J, (∀ x ∈ U j, h x ≠ 0) ∧ (∀ x ∉ U j, h x = 0)) →
      Module.finrank ℝ V ≤ 1

def Spec_G3D1UnconstrainedRigidityCert : Prop :=
  g3_d1_rig_dv_ball_hi_rat < g3_d1_rig_delta_v_even_lo_rat ∧
  g3_d1_rig_dv_ball_hi_rat < g3_d1_rig_delta_v_cluster_lo_rat ∧
  0 < g3_d1_rig_spd_neg_lo_rat ∧
  0 < g3_d1_rig_spd_pos_lo_rat ∧
  0 < g3_d1_rig_lambda_odd3_interval.lo ∧
  g3_d1_rig_lambda_odd3_interval.hi < g3_d1_rig_tau_hi_star_rat ∧
  g3_d1_rig_rho3_hi_rat < g3_d1_rig_tau3_interval.lo ∧
  (99 : ℚ) < g3_d1_rig_kb_margin_lo_rat ∧
  (296 : ℕ) - 131 - 162 = 3 ∧
  (1 : ℕ) + 2 = 3

def Spec_NoetherPointwiseDivergenceIdentity : Prop :=
  ∀ {d : ℕ} (v : Euc d) (A : Euc d →L[ℝ] Euc d),
    (∀ x y : Euc d, ⟪A x, y⟫ = -⟪x, A y⟫) →
    ∀ {u : Euc d → ℝ} {x : Euc d}, ContDiffAt ℝ 2 u x → ∀ μ : ℝ,
      let K : Euc d → Euc d := fun y => v + A y
      let Ku : Euc d → ℝ := fun y => fderiv ℝ u y (K y)
      let gradU : Euc d → Euc d := fun y =>
        (WithLp.equiv 2 (Fin d → ℝ)).symm fun j => fderiv ℝ u y (EuclideanSpace.single j (1 : ℝ))
      let flux : Euc d → Euc d := fun y =>
        (Ku y) • gradU y + ((1 / 2 : ℝ) * (μ * (u y ^ 2 - 1) - ‖fderiv ℝ u y‖ ^ 2)) • K y
      (laplacian u x + μ * u x) * Ku x =
        ∑ j : Fin d, fderiv ℝ (fun y => flux y j) x (EuclideanSpace.single j (1 : ℝ))

def Spec_NoetherBorderedEliminationAllDim : Prop :=
  ∀ {d m : ℕ} {Ω : Set (Euc d)}, IsOpen Ω → Bornology.IsBounded Ω →
    ∀ (v : Fin m → Euc d) (A : Fin m → (Euc d →L[ℝ] Euc d)),
      (∀ ℓ : Fin m, ∀ x y : Euc d, ⟪A ℓ x, y⟫ = -⟪x, A ℓ y⟫) →
      ∀ (χ : Fin m → Euc d → ℝ) (lam : Fin m → ℝ) {u : Euc d → ℝ} {μ : ℝ},
        0 < μ →
        ContDiffOn ℝ 2 u (closure Ω) →
        (∀ x ∈ Ω, -(laplacian u x) - μ * u x + ∑ j : Fin m, lam j * χ j x = 0) →
        (∀ x ∈ frontier Ω, u x = 1) →
        (∀ x ∈ frontier Ω, HasFDerivWithinAt u (0 : Euc d →L[ℝ] ℝ) (closure Ω) x) →
        (∀ ℓ j : Fin m,
          IntegrableOn (fun x => χ j x * fderiv ℝ u x (v ℓ + A ℓ x)) Ω volume) →
        Matrix.det (fun ℓ j : Fin m => ∫ x in Ω, χ j x * fderiv ℝ u x (v ℓ + A ℓ x)) ≠ 0 →
        (∀ j : Fin m, lam j = 0) ∧ IsSchifferOverdetermined Ω u μ

def Spec_SymmetryGroupEqD1OfCoprimeMoments : Prop :=
  ∀ {Ω : Set (Euc 2)}, Bornology.IsBounded Ω → 0 < (volume Ω).toReal →
    let M : ℕ → ℂ := fun n => ∫ x in Ω, (complexToEuc2.symm x) ^ n
    M 1 = 0 →
    (∃ r : RigidMotion 2,
      (∀ x : Euc 2, r.apply x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1]) ∧
      r.image Ω = Ω ∧
      ∀ {n₁ n₂ : ℕ}, Nat.Coprime n₁ n₂ → M n₁ ≠ 0 → M n₂ ≠ 0 →
        RigidMotion.id 2 ∈ SymmetryGroup Ω ∧
        r ∈ SymmetryGroup Ω ∧
        ∀ σ ∈ SymmetryGroup Ω, σ = RigidMotion.id 2 ∨ σ = r) ∨
    (¬ ∀ x : Euc 2, x ∈ Ω ↔ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1] ∈ Ω)

def Spec_NoSchifferConvexWithCorner : Prop :=
  ∀ {d : ℕ} {Ω : Set (Euc d)}, IsOpen Ω → Ω.Nonempty → Convex ℝ Ω →
    ∀ {p : Euc d}, p ∈ frontier Ω → ∀ {δ : ℝ}, 0 < δ →
      ∀ {v : Fin d → Euc d}, LinearIndependent ℝ v →
        (∀ i : Fin d, ∀ t ∈ Set.Ioo (0 : ℝ) δ, p + t • v i ∈ frontier Ω) →
        ¬ ∃ (u : Euc d → ℝ) (μ : ℝ), IsSchifferOverdetermined Ω u μ ∧ ContDiffAt ℝ 2 u p

def Spec_SimplexNoSchifferSmoothAtVertex : Prop :=
  ∀ {d : ℕ}, 2 ≤ d →
    ¬ ∃ (u : Euc d → ℝ) (μ : ℝ),
      IsSchifferOverdetermined {x : Euc d | (∀ i : Fin d, 0 < x i) ∧ ∑ i : Fin d, x i < 1} u μ ∧
      ContDiffAt ℝ 2 u 0

def Spec_WeissRadialDerivAndMonotonicity : Prop :=
  (∀ {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}, r ≠ 0 → DifferentiableAt ℝ v (r • y) →
    let rescale : ℝ → Euc d → ℝ := fun s z => v (s • z) / s ^ 2
    deriv (fun s : ℝ => rescale s y) r = (fderiv ℝ (rescale r) y y - 2 * rescale r y) / r ∧
    (deriv (fun s : ℝ => rescale s y) r = 0 ↔ fderiv ℝ v (r • y) (r • y) = 2 * v (r • y))) ∧
  (∀ {d : ℕ} {v : Euc d → ℝ} {y : Euc d} {r : ℝ}, 0 < r → ContDiffAt ℝ 2 v (r • y) →
    laplacian v (r • y) = -1 →
    let rescale : ℝ → Euc d → ℝ := fun s z => v (s • z) / s ^ 2
    let u_r : ℝ := (fderiv ℝ (rescale r) y y - 2 * rescale r y) / r
    2 * u_r * fderiv ℝ (rescale r) y y - deriv (fun s : ℝ => 2 * (rescale s y) ^ 2) r =
      (2 / r) * (fderiv ℝ (rescale r) y y - 2 * rescale r y) ^ 2 ∧
    0 ≤ (2 / r) * (fderiv ℝ (rescale r) y y - 2 * rescale r y) ^ 2)

def Spec_CKS2HomogHalfSpaceClassification2D : Prop :=
  ∀ {n : Euc 2}, ‖n‖ = 1 → ∀ {v : Euc 2 → ℝ},
    ContDiff ℝ 1 v →
    (∀ t : ℝ, 0 < t → ∀ x : Euc 2, v (t • x) = t ^ 2 * v x) →
    (∀ x : Euc 2, ⟪n, x⟫ ≤ 0 → v x = 0) →
    ContDiffOn ℝ 2 v {x : Euc 2 | 0 < ⟪n, x⟫} →
    (∀ x : Euc 2, 0 < ⟪n, x⟫ → laplacian v x = -1) →
    ∀ x : Euc 2, v x = -(1 / 2 : ℝ) * (max (0 : ℝ) ⟪n, x⟫) ^ 2

def Spec_Target5ReverseOfFourierQuotientC2Domain : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {Ω : Set (Euc d)}, IsC2Domain Ω →
    ∀ {μ : ℂ} {g : Euc d → ℂ},
      let v : Euc d → ℂ := fun x =>
        ((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) •
          ∫ ξ : Euc d, Complex.exp (Complex.I * (⟪ξ, x⟫ : ℂ)) * g ξ
      Integrable g volume →
      Integrable (fun ξ : Euc d => ‖ξ‖ * ‖g ξ‖) volume →
      Integrable (fun ξ : Euc d => ‖ξ‖ ^ 2 * ‖g ξ‖) volume →
      (∀ ξ : Euc d, (μ - ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * g ξ = -fourierChar Ω ξ) →
      (∀ x ∉ closure Ω, v x = 0) →
      μ.im = 0 ∧ 0 < μ.re ∧ IsSchifferOverdetermined Ω (fun x => 1 + μ.re * (v x).re) μ.re

def Spec_BanachLyapunovSchmidtReduction : Prop :=
  ∀ {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (P : E →L[ℝ] E), P.comp P = P →
    ∀ (Q : G →L[ℝ] G), Q.comp Q = Q →
    ∀ (F : E × ℝ → G) (L : E →L[ℝ] G)
      (L_W : LinearMap.ker P.toLinearMap ≃L[ℝ] LinearMap.range Q.toLinearMap),
      (∀ k : LinearMap.range P.toLinearMap, L k.1 = 0) →
      (∀ w : LinearMap.ker P.toLinearMap, (L_W w : G) = L w.1) →
      ∀ (lam₀ δ r κ_u κ_lam : ℝ),
        0 ≤ δ → 0 ≤ r → 0 ≤ κ_u → 0 ≤ κ_lam →
        F (0, lam₀) = 0 →
        (∀ u₁ ∈ Metric.closedBall (0 : E) (δ + r), ∀ u₂ ∈ Metric.closedBall (0 : E) (δ + r),
          ∀ lam ∈ Metric.closedBall lam₀ δ,
            ‖(F (u₁, lam) - L u₁) - (F (u₂, lam) - L u₂)‖ ≤ κ_u * ‖u₁ - u₂‖) →
        (∀ u ∈ Metric.closedBall (0 : E) (δ + r),
          ∀ lam₁ ∈ Metric.closedBall lam₀ δ, ∀ lam₂ ∈ Metric.closedBall lam₀ δ,
            ‖F (u, lam₁) - F (u, lam₂)‖ ≤ κ_lam * |lam₁ - lam₂|) →
        ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * κ_u) < 1 →
        ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * (κ_u + κ_lam)) * δ ≤
          (1 - ‖L_W.symm.toContinuousLinearMap‖ * (‖Q‖ * κ_u)) * r →
        let K := LinearMap.range P.toLinearMap
        let W := LinearMap.ker P.toLinearMap
        ∃ wStar : K × ℝ → W,
          wStar (0, lam₀) = 0 ∧
          (∀ kl ∈ Metric.closedBall ((0 : K), lam₀) δ,
            (∃ w ∈ Metric.closedBall (0 : W) r, F (kl.1.1 + w.1, kl.2) = 0) ↔
              (ContinuousLinearMap.id ℝ G - Q) (F (kl.1.1 + (wStar kl).1, kl.2)) = 0)

def Spec_BesselJODEAllOrder : Prop :=
  ∀ (n : ℕ) (x : ℝ),
    x ^ 2 * deriv (deriv (besselJ n)) x +
      x * deriv (besselJ n) x +
      (x ^ 2 - (n : ℝ) ^ 2) * besselJ n x = 0

def Spec_BesselJZerosInterlace : Prop :=
  (∀ (n : ℕ) {a b : ℝ}, 0 < a → a < b → besselJ n a = 0 → besselJ n b = 0 →
    ∃ c ∈ Set.Ioo a b, besselJ (n + 1) c = 0) ∧
  (∀ (n : ℕ) {a b : ℝ}, 0 < a → a < b → besselJ (n + 1) a = 0 → besselJ (n + 1) b = 0 →
    ∃ c ∈ Set.Ioo a b, besselJ n c = 0)

end PompeiuMathlib.ChallengeSpecs
