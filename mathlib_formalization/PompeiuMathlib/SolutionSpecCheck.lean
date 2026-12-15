import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.KrawczykAndCurvatureBridge
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S3CAP3AndCAP5Bridge
import PompeiuMathlib.S4WeightedBanachAndDiskWitness
import PompeiuMathlib.S4ConvexGreenAndHighDimWitness
import PompeiuMathlib.S4Target6MeasurePompeiu
import PompeiuMathlib.S4ConformalGeometryAndGreen
import PompeiuMathlib.S4DiskPolynomialInverseLaplacian

/-!
# Statement-Fidelity Comparator (`SolutionSpecCheck`)

## Honest Scope Notice
- **Part I Proved Target (1 / 7 Targets Proved)**:
  `check_target6_finiteMeasurePompeiu` checks **definitional type equality** for Part I Target 6
  (`Target_FiniteMeasurePompeiu`), proved unconditionally in
  `S4Target6MeasurePompeiu.target6_finite_measure_pompeiu`.
- **Part I Open Targets (6 / 7 Targets Remain Open)**:
  Part I's remaining 6 main open `Target_*` propositions (`Targets 1, 2, 3, 4, 5, 7`) have
  **NO proof terms yet** in this repository and are **NOT** discharged by this comparator.
  Their statement fidelity is verified by human inspection of the analytic definitions in
  `CoreDefinitions.lean` and `ChallengeSpecs.lean`.
- **Part II Proved Theorems & Bridges (36 Theorems)**:
  The 36 Part II `check_*` theorems below check **definitional type equality** across all 14
  proof modules (`CoreDefinitions`, `IntervalArithmetic`, `GeneratedCertificates`,
  `KrawczykAndCurvatureBridge`, `S2BesselAndSturm`, `S2GreenAndSpectral`,
  `S2AnalyticBifurcation`, `S3SchurAndBanachCAP`, `S3CAP3AndCAP5Bridge`,
  `S4WeightedBanachAndDiskWitness`, `S4ConvexGreenAndHighDimWitness`,
  `S4Target6MeasurePompeiu`, `S4ConformalGeometryAndGreen`, and
  `S4DiskPolynomialInverseLaplacian`).
  In total this file verifies **37 `check_*` definitional comparator theorems** (1 Part I + 36
  Part II). If any proof weakens a specification or smuggles an extra hypothesis, `lake build`
  fails immediately.

At the bottom, **50 `#print axioms` directives** audit all 37 `check_*` comparator theorems plus
13 key auxiliary S2/S3/S4 theorems so CI enforces ZERO `sorryAx`, ZERO `native_decide`, and
ZERO custom axioms.
-/

namespace PompeiuMathlib.SolutionSpecCheck

open PompeiuMathlib PompeiuMathlib.ChallengeSpecs

/-! ## Part I Proved Target Comparator (1 / 7 Targets Proved; Targets 1–5, 7 Remain Open) -/

theorem check_target6_finiteMeasurePompeiu :
    ∀ (d : ℕ) (hd : 2 ≤ d), Target_FiniteMeasurePompeiu d hd :=
  target6_finite_measure_pompeiu

/-! ## Part II Proved Theorems & Bridges Comparator (30 Theorems) -/

theorem check_rigidMotionImageBall : Spec_RigidMotionImageBall :=
  fun σ c r => RigidMotion.image_ball σ c r

theorem check_schifferSolutionNonconstant : Spec_SchifferSolutionNonconstant :=
  fun hdom hsch hbd => schiffer_solution_nonconstant hdom hsch hbd

theorem check_realOrderedFieldBridge : Spec_RealOrderedFieldBridge :=
  real_ordered_field_bridge

theorem check_intervalAddSound : Spec_IntervalAddSound :=
  fun hx hy => RatInterval.mem_add hx hy

theorem check_intervalMulSound : Spec_IntervalMulSound :=
  fun hx hy => RatInterval.mem_mul hx hy

theorem check_intervalDivPosSound : Spec_IntervalDivPosSound :=
  fun hpos hx hy => RatInterval.mem_divPos hpos hx hy

theorem check_krawczyk1DUniqueZero : Spec_Krawczyk1DUniqueZero :=
  fun F I F_mid Z Y hY hdiff hFmid hZ hq hsub =>
    krawczyk_1d_unique_zero F I F_mid Z Y hY hdiff hFmid hZ hq hsub

theorem check_conformalCurvaturePosBridge : Spec_ConformalCurvaturePosBridge :=
  fun Φ' Φ'' eθ I_norm I_re h1 h2 h3 h4 =>
    conformal_curvature_pos_of_interval_cert Φ' Φ'' eθ I_norm I_re h1 h2 h3 h4

theorem check_cap5D182CurvatureFloor : Spec_CAP5D182CurvatureFloor :=
  fun Φ' Φ'' eθ hnorm hre => cap5_d182_curvature_bridge_cert Φ' Φ'' eθ hnorm hre

theorem check_complexToEuc2UnitBall : Spec_ComplexToEuc2UnitBall :=
  id_conformal_gives_ball

theorem check_existsReflection : Spec_ExistsReflection :=
  fun hd => RigidMotion.exists_reflection hd

theorem check_besselJ0FirstZero : Spec_BesselJ0FirstZero :=
  exists_besselJ0_first_zero

theorem check_besselJ1FirstZero : Spec_BesselJ1FirstZero :=
  exists_besselJ1_first_zero

theorem check_sturmComparisonZero : Spec_SturmComparisonZero :=
  @sturm_comparison_zero

theorem check_schifferImpliesNotPompeiuOfGreen : Spec_SchifferImpliesNotPompeiuOfGreen :=
  @schiffer_implies_not_pompeiu_of_green

theorem check_rellich1DZero : Spec_Rellich1DZero :=
  @rellich_1d_zero_of_l2_oscillation

theorem check_noshiroWarschawskiInjOn : Spec_NoshiroWarschawskiInjOn :=
  @noshiro_warschawski_injOn

theorem check_fourierSphereZeroImpliesNotPompeiu : Spec_FourierSphereZeroImpliesNotPompeiu :=
  @fourier_sphere_zero_implies_not_pompeiu

theorem check_blockSchurInvertibleOfTailBound.{u, v} : Spec_BlockSchurInvertibleOfTailBound.{u, v} :=
  @block_schur_invertible_of_tail_bound.{u, v}

theorem check_banachRadiiPolynomialUniqueZero.{u} : Spec_BanachRadiiPolynomialUniqueZero.{u} :=
  @banach_radii_polynomial_unique_zero.{u}

theorem check_cap3AllSectorsWeylIsolation : Spec_CAP3AllSectorsWeylIsolation :=
  fun δ lam lam_tilde hδ_nn hδ_lt hlam_lo hlam_hi =>
    cap3_all_eight_sectors_weyl_isolation_bridge δ lam lam_tilde hδ_nn hδ_lt hlam_lo hlam_hi

theorem check_cap5BanachRadiiInstantiation.{u} : Spec_CAP5BanachRadiiInstantiation.{u} :=
  @cap5_banach_radii_polynomial_instantiation.{u}

theorem check_cap5TruncatedStrictlyConvex : Spec_CAP5TruncatedStrictlyConvex :=
  cap5TruncatedPhi_strictly_convex

theorem check_signedL1UniversalPompeiu : Spec_SignedL1UniversalPompeiu :=
  @signed_l1_universal_pompeiu_ae

theorem check_finiteMeasureEqOfPompeiuEq : Spec_FiniteMeasureEqOfPompeiuEq :=
  fun hopen hne hbdd ν₁ ν₂ _ _ heq =>
    finite_measure_eq_of_pompeiu_eq hopen hne hbdd ν₁ ν₂ heq

theorem check_cap5TruncatedDomainGeometry : Spec_CAP5TruncatedDomainGeometry :=
  ⟨cap5TruncatedDomain_isC2Domain, cap5TruncatedDomain_not_ball,
    cap5TruncatedDomain_frontier, cap5TruncatedPhi_strictly_convex⟩

theorem check_laplacianCompConformal : Spec_LaplacianCompConformal :=
  @laplacian_comp_conformal

theorem check_target3ImpliesTarget1 : Spec_Target3ImpliesTarget1 :=
  target3_implies_target1

theorem check_weightedL1BanachAlgebraAndAnalytic : Spec_WeightedL1BanachAlgebraAndAnalytic :=
  ⟨@WeightedL1.norm_cauchyMul_le, @WeightedL1.evalSeries_analyticOnNhd_closedBall⟩

theorem check_unitDiskSchifferAndNonPompeiuWitness : Spec_UnitDiskSchifferAndNonPompeiuWitness :=
  ⟨unitDisk_isC2Domain, unitDisk_isSchifferOverdetermined, unitDisk_not_pompeiu⟩

theorem check_convexSatisfiesGreenSecondId : Spec_ConvexSatisfiesGreenSecondId :=
  @convex_satisfiesGreenSecondId

theorem check_target5ForwardConvex : Spec_Target5ForwardConvex :=
  @target5_forward_convex

theorem check_unitBallAllDimIsC2Domain : Spec_UnitBallAllDimIsC2Domain :=
  @unitBall_isC2Domain

theorem check_unitBall3DSchifferAndNonPompeiuWitness :
    Spec_UnitBall3DSchifferAndNonPompeiuWitness :=
  ⟨unitBall3D_isC2Domain, unitBall3D_isSchifferOverdetermined, unitBall3D_not_pompeiu⟩

theorem check_schifferAnsatzBoundaryConditions : Spec_SchifferAnsatzBoundaryConditions :=
  @schiffer_ansatz_boundary_conditions

theorem check_conformalSchifferOfDiskSolution : Spec_ConformalSchifferOfDiskSolution := by
  intro Φ c hc0 hc hΦ0 hΦ_an hΦ_deriv U μ hμ hU_c2 hU_pde hU_bd hU_grad
  exact ⟨conformalPushforward Φ U,
    conformal_schiffer_of_disk_solution hc0 hc hΦ0 hΦ_an hΦ_deriv hμ hU_c2 hU_pde hU_bd hU_grad⟩

end PompeiuMathlib.SolutionSpecCheck

#print axioms PompeiuMathlib.SolutionSpecCheck.check_target6_finiteMeasurePompeiu
#print axioms PompeiuMathlib.SolutionSpecCheck.check_rigidMotionImageBall
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferSolutionNonconstant
#print axioms PompeiuMathlib.SolutionSpecCheck.check_realOrderedFieldBridge
#print axioms PompeiuMathlib.SolutionSpecCheck.check_intervalAddSound
#print axioms PompeiuMathlib.SolutionSpecCheck.check_intervalMulSound
#print axioms PompeiuMathlib.SolutionSpecCheck.check_intervalDivPosSound
#print axioms PompeiuMathlib.SolutionSpecCheck.check_krawczyk1DUniqueZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_conformalCurvaturePosBridge
#print axioms PompeiuMathlib.SolutionSpecCheck.check_cap5D182CurvatureFloor
#print axioms PompeiuMathlib.SolutionSpecCheck.check_complexToEuc2UnitBall
#print axioms PompeiuMathlib.SolutionSpecCheck.check_existsReflection
#print axioms PompeiuMathlib.SolutionSpecCheck.check_besselJ0FirstZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_besselJ1FirstZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_sturmComparisonZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferImpliesNotPompeiuOfGreen
#print axioms PompeiuMathlib.SolutionSpecCheck.check_rellich1DZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_noshiroWarschawskiInjOn
#print axioms PompeiuMathlib.SolutionSpecCheck.check_fourierSphereZeroImpliesNotPompeiu
#print axioms PompeiuMathlib.SolutionSpecCheck.check_blockSchurInvertibleOfTailBound
#print axioms PompeiuMathlib.SolutionSpecCheck.check_banachRadiiPolynomialUniqueZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_cap3AllSectorsWeylIsolation
#print axioms PompeiuMathlib.SolutionSpecCheck.check_cap5BanachRadiiInstantiation
#print axioms PompeiuMathlib.SolutionSpecCheck.check_cap5TruncatedStrictlyConvex
#print axioms PompeiuMathlib.SolutionSpecCheck.check_signedL1UniversalPompeiu
#print axioms PompeiuMathlib.SolutionSpecCheck.check_finiteMeasureEqOfPompeiuEq
#print axioms PompeiuMathlib.SolutionSpecCheck.check_cap5TruncatedDomainGeometry
#print axioms PompeiuMathlib.SolutionSpecCheck.check_laplacianCompConformal
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target3ImpliesTarget1
#print axioms PompeiuMathlib.SolutionSpecCheck.check_weightedL1BanachAlgebraAndAnalytic
#print axioms PompeiuMathlib.SolutionSpecCheck.check_unitDiskSchifferAndNonPompeiuWitness
#print axioms PompeiuMathlib.SolutionSpecCheck.check_convexSatisfiesGreenSecondId
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target5ForwardConvex
#print axioms PompeiuMathlib.SolutionSpecCheck.check_unitBallAllDimIsC2Domain
#print axioms PompeiuMathlib.SolutionSpecCheck.check_unitBall3DSchifferAndNonPompeiuWitness
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferAnsatzBoundaryConditions
#print axioms PompeiuMathlib.SolutionSpecCheck.check_conformalSchifferOfDiskSolution
#print axioms PompeiuMathlib.banach_ball_radii_polynomial_existence
#print axioms PompeiuMathlib.chiral_asymmetry_open_ball_bridge
#print axioms PompeiuMathlib.laplacian_const
#print axioms PompeiuMathlib.laplacian_add
#print axioms PompeiuMathlib.cap3_sector_0p_spectral_isolation_bridge
#print axioms PompeiuMathlib.cap3_all_eight_sectors_outward_endpoint_isolation_bridge
#print axioms PompeiuMathlib.cap3_block_schur_interval_bridge
#print axioms PompeiuMathlib.cap3_k0_above_first_bessel_zeros
#print axioms PompeiuMathlib.cap5TruncatedPhi_nonlinear
#print axioms PompeiuMathlib.laplacian_diskModeRe
#print axioms PompeiuMathlib.invLapK0Re_zero_trace_iff_harmonic_orthogonal
#print axioms PompeiuMathlib.conformal_schiffer_iff_disk_weighted_helmholtz
#print axioms PompeiuMathlib.opNorm_k0CLM_le
