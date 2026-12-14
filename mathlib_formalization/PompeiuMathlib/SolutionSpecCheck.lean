import PompeiuMathlib.ChallengeSpecs
import PompeiuMathlib.KrawczykAndCurvatureBridge

/-!
# Statement-Fidelity Comparator (`SolutionSpecCheck`)

Every `theorem check_*` below asserts **definitional type equality** between an unweakened
specification in `PompeiuMathlib.ChallengeSpecs` and its proved theorem in `PompeiuMathlib`.
If a proof weakens a statement or smuggles an extra hypothesis, `lake build` fails immediately.

At the bottom, `#print axioms` audits every verified theorem so CI enforces ZERO `sorryAx`
and ZERO custom axioms.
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
#print axioms PompeiuMathlib.banach_ball_radii_polynomial_existence
#print axioms PompeiuMathlib.chiral_asymmetry_open_ball_bridge
#print axioms PompeiuMathlib.laplacian_const
#print axioms PompeiuMathlib.laplacian_add
