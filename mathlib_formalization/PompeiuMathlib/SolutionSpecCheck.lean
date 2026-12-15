import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.KrawczykAndCurvatureBridge
import PompeiuMathlib.S2BesselAndSturm
import PompeiuMathlib.S2GreenAndSpectral
import PompeiuMathlib.S2AnalyticBifurcation
import PompeiuMathlib.S3SchurAndBanachCAP
import PompeiuMathlib.S3CAP3AndCAP5Bridge

/-!
# Statement-Fidelity Comparator (`SolutionSpecCheck`)

## Honest Scope Notice
- This comparator checks **definitional type equality** for the **23 proved theorems in Part II**
  of `PompeiuMathlib.ChallengeSpecs` (`check_*` theorems below), spanning `CoreDefinitions`,
  `IntervalArithmetic`, `GeneratedCertificates`, `KrawczykAndCurvatureBridge`,
  `S2BesselAndSturm`, `S2GreenAndSpectral`, `S2AnalyticBifurcation`, `S3SchurAndBanachCAP`, and
  `S3CAP3AndCAP5Bridge`. If any of those 23 proofs weakens a specification or smuggles an extra
  hypothesis, `lake build` fails immediately.
- **Part I's 7 main open `Target_*` propositions have NO proof terms yet** in this repository
  and are **NOT** checked by this comparator. Their statement fidelity is verified by human
  inspection of the analytic definitions in `CoreDefinitions.lean` and `ChallengeSpecs.lean`.

At the bottom, `#print axioms` audits every verified `check_*` theorem (plus key auxiliary
S2/S3 bridge theorems) so CI enforces ZERO `sorryAx`, ZERO `native_decide`, and ZERO custom axioms.
-/

namespace PompeiuMathlib.SolutionSpecCheck

open PompeiuMathlib PompeiuMathlib.ChallengeSpecs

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

end PompeiuMathlib.SolutionSpecCheck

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
#print axioms PompeiuMathlib.banach_ball_radii_polynomial_existence
#print axioms PompeiuMathlib.chiral_asymmetry_open_ball_bridge
#print axioms PompeiuMathlib.laplacian_const
#print axioms PompeiuMathlib.laplacian_add
#print axioms PompeiuMathlib.cap3_sector_0p_spectral_isolation_bridge
#print axioms PompeiuMathlib.cap3_all_eight_sectors_outward_endpoint_isolation_bridge
#print axioms PompeiuMathlib.cap3_block_schur_interval_bridge
#print axioms PompeiuMathlib.cap3_k0_above_first_bessel_zeros
#print axioms PompeiuMathlib.cap5TruncatedPhi_nonlinear
