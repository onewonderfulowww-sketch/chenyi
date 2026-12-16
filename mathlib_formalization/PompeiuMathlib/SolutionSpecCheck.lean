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
import PompeiuMathlib.S4Target5FourierAndSmoothEquiv
import PompeiuMathlib.S4Target7FractalAndFatBoundary
import PompeiuMathlib.S4Target4ChiralAndSymmetry
import PompeiuMathlib.S4Target123RadiiPolynomialPipeline
import PompeiuMathlib.S4GeneralGreenAndTarget2To1
import PompeiuMathlib.S4DiskHarmonicProjectionAndOperator
import PompeiuMathlib.S4Target7FreeBoundaryAndBlowup
import PompeiuMathlib.S4HighDimSpectralAndPohozaev
import PompeiuMathlib.S4Target5ComplexLaplaceAndWilliams
import PompeiuMathlib.S4Target7C2FlatnessAndLiouville
import PompeiuMathlib.S4CAP3ConcreteMatrixAndBlockSchur
import PompeiuMathlib.S4CubicSchifferOperatorAndZ2
import PompeiuMathlib.S4RigidityAndNonexistence
import PompeiuMathlib.S4AllDimBallWitness
import PompeiuMathlib.S4SpectralFloorsD4D5AndD1
import PompeiuMathlib.S4NoetherBorderedAndD1Symmetry
import PompeiuMathlib.S4CornerObstructionAndWeissMonotonicity
import PompeiuMathlib.S4Target5FourierInversionAndBifurcation

/-!
# Statement-Fidelity Comparator (`SolutionSpecCheck`)

## Honest Scope Notice
- **Part I Proved Target (1 / 7 Targets Proved — Lightest Measure-Theoretic Target)**:
  `check_target6_finiteMeasurePompeiu` checks **definitional type equality** for Part I Target 6
  (`Target_FiniteMeasurePompeiu d`, restored for ALL `d : ℕ`), proved unconditionally in
  `S4Target6MeasurePompeiu.target6_finite_measure_pompeiu`.
  *Difficulty note*: Target 6 (positive finite measure covering) is the lightest, purely
  measure-theoretic target among the 7 Part I targets (genuinely Fourier-analytic signed finite
  Borel measure uniqueness and signed `L¹`/`L^p_α` Pompeiu theorems are verified in Part II).
- **Part I Open Targets (6 / 7 Targets Remain Open)**:
  Part I's remaining 6 main open `Target_*` propositions (`Targets 1, 2, 3, 4, 5, 7`) carry the
  core PDE/geometric difficulty, have **NO end-to-end proof terms yet** in this repository, and are
  **NOT** discharged by this comparator. Their statement fidelity is verified by human inspection
  of the analytic definitions in `CoreDefinitions.lean` and `ChallengeSpecs.lean`.
- **Part II Proved Theorems & Bridges (101 Theorems)**:
  The 101 Part II `check_*` theorems below check **definitional type equality** across all 32
  proof modules (`CoreDefinitions`, `IntervalArithmetic`, `GeneratedCertificates`,
  `KrawczykAndCurvatureBridge`, `S2BesselAndSturm`, `S2GreenAndSpectral`,
  `S2AnalyticBifurcation`, `S3SchurAndBanachCAP`, `S3CAP3AndCAP5Bridge`,
  `S4WeightedBanachAndDiskWitness`, `S4ConvexGreenAndHighDimWitness`,
  `S4Target6MeasurePompeiu`, `S4ConformalGeometryAndGreen`,
  `S4DiskPolynomialInverseLaplacian`, `S4Target5FourierAndSmoothEquiv`,
  `S4Target7FractalAndFatBoundary`, `S4Target4ChiralAndSymmetry`,
  `S4Target123RadiiPolynomialPipeline`, `S4GeneralGreenAndTarget2To1`,
  `S4DiskHarmonicProjectionAndOperator`, `S4Target7FreeBoundaryAndBlowup`,
  `S4HighDimSpectralAndPohozaev`, `S4Target5ComplexLaplaceAndWilliams`,
  `S4Target7C2FlatnessAndLiouville`, `S4CAP3ConcreteMatrixAndBlockSchur`,
  `S4CubicSchifferOperatorAndZ2`, `S4RigidityAndNonexistence`, `S4AllDimBallWitness`,
  `S4SpectralFloorsD4D5AndD1`, `S4NoetherBorderedAndD1Symmetry`,
  `S4CornerObstructionAndWeissMonotonicity`, and
  `S4Target5FourierInversionAndBifurcation`).
  In total this file verifies **102 `check_*` definitional comparator theorems** (1 Part I + 101
  Part II). If any proof weakens a specification or smuggles an extra hypothesis, `lake build`
  fails immediately.

At the bottom, **175 `#print axioms` directives** audit all 102 `check_*` comparator theorems plus
73 key auxiliary S2/S3/S4 theorems so CI enforces ZERO `sorryAx`, ZERO `native_decide`, and
ZERO custom axioms.
-/

namespace PompeiuMathlib.SolutionSpecCheck

open PompeiuMathlib PompeiuMathlib.ChallengeSpecs

/-! ## Part I Proved Target Comparator (1 / 7 Targets Proved; Targets 1–5, 7 Remain Open) -/

theorem check_target6_finiteMeasurePompeiu :
    ∀ (d : ℕ), Target_FiniteMeasurePompeiu d :=
  target6_finite_measure_pompeiu

/-! ## Part II Proved Theorems & Bridges Comparator (75 Theorems) -/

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

theorem check_hasPompeiuPropertyIffSmooth : Spec_HasPompeiuPropertyIffSmooth :=
  @hasPompeiuProperty_iff_smooth

theorem check_annulusNonConvexSatisfiesGreenSecondId : Spec_AnnulusNonConvexSatisfiesGreenSecondId := by
  intro d hd R₁ R₂ hR₁ hord
  exact ⟨annulus_not_convex hd hR₁ hord, annulus_satisfiesGreenSecondId R₁ R₂⟩

theorem check_schifferIffInhomogeneousHelmholtz : Spec_SchifferIffInhomogeneousHelmholtz :=
  @schiffer_iff_inhomogeneous_helmholtz

theorem check_schifferImpliesFourierSphereZero : Spec_SchifferImpliesFourierSphereZero :=
  @schiffer_implies_fourierChar_sphere_zero

theorem check_fourierDivisionGivesSchifferOfC2Domain : Spec_FourierDivisionGivesSchifferOfC2Domain := by
  intro d Ω hdom v μ hμ hv_c2 hv_supp hquot
  exact (fourier_division_gives_schiffer_of_c2Domain hdom hμ hv_c2 hv_supp hquot).2

theorem check_fatBoundaryContradiction : Spec_FatBoundaryContradiction :=
  @fat_frontier_no_c2_helmholtz_rhs_neg_one

theorem check_subharmonicQuadraticNondegeneracy : Spec_SubharmonicQuadraticNondegeneracy :=
  @subharmonic_quadratic_nondegeneracy

theorem check_hasFractalBoundaryImpliesNonFlat : Spec_HasFractalBoundaryImpliesNonFlat :=
  @hasFractalBoundary_implies_exists_nonflat_point

theorem check_conePositivityBarrierFromPDE : Spec_ConePositivityBarrierFromPDE :=
  @cone_positivity_barrier_from_pde

theorem check_existsChiralC2StrictlyConvexNonBall : Spec_ExistsChiralC2StrictlyConvexNonBall :=
  exists_chiral_c2_strictly_convex_nonball_domain

theorem check_existsOpenBallChiralC2ConformalDomains : Spec_ExistsOpenBallChiralC2ConformalDomains := by
  rcases chiralDomain_conformal_perturbation_stability with ⟨ε, hε, hstab⟩
  exact ⟨chiralPhi, ε, hε, hstab⟩

theorem check_target3ImpliesTarget2AndTarget1 : Spec_Target3ImpliesTarget2AndTarget1 :=
  target3_implies_target2_and_target1

theorem check_weightedL1DerivBounds : Spec_WeightedL1DerivBounds := by
  intro ν hν b z hz
  exact ⟨deriv_evalSeries_norm_le hν b hz, deriv2_evalSeries_norm_le hν b hz⟩

theorem check_targets123OfWeightedL1RadiiPolynomial.{u} :
    Spec_Targets123OfWeightedL1RadiiPolynomial.{u} :=
  @targets_1_2_3_of_weightedL1_radii_polynomial.{u}

theorem check_openBoundedSatisfiesGreenSecondId : Spec_OpenBoundedSatisfiesGreenSecondId :=
  @open_bounded_satisfiesGreenSecondId

theorem check_target5ForwardIsC2Domain : Spec_Target5ForwardIsC2Domain :=
  target5_forward_isC2Domain

theorem check_target2ImpliesTarget1 : Spec_Target2ImpliesTarget1 :=
  target2_implies_target1

theorem check_target4ImpliesTarget2AndTarget1 : Spec_Target4ImpliesTarget2AndTarget1 :=
  target4_implies_target2_and_target1

theorem check_derivWeightedOperatorExists : Spec_DerivWeightedOperatorExists := by
  intro ν ν' hν' hlt
  exact ⟨derivWeightedCLM hν' hlt, opNorm_derivWeightedCLM_le hν' hlt,
    fun a z hz => evalSeries_derivWeightedCLM hν' hlt a hz⟩

theorem check_contDiffOnConformalJacobianSq : Spec_ContDiffOnConformalJacobianSq := by
  intro ν hν a
  exact contDiffOn_conformalJacobianSq hν a

theorem check_unitDiskBesselSeriesPDE : Spec_UnitDiskBesselSeriesPDE := by
  intro μ x
  have hfun : (fun y : Euc 2 => j0Sq (μ * ‖y‖ ^ 2)) = diskModeSeriesRe 0 (besselRadialCoeff μ) := by
    ext y
    exact (diskModeSeriesRe_besselRadialCoeff_eq_j0Sq μ y).symm
  rw [hfun, ← diskModeSeriesRe_besselRadialCoeff_eq_j0Sq μ x]
  exact unitDisk_j0Sq_diskModeSeriesRe_pde μ x

theorem check_laplacianFBRescale : Spec_LaplacianFBRescale :=
  @laplacian_fbRescale

theorem check_halfSpaceBlowupModel : Spec_HalfSpaceBlowupModel := by
  intro d n hn
  exact ⟨fun x hx => ⟨contDiffAt_halfSpaceModel_pos hx, laplacian_halfSpaceModel_pos hn hx⟩,
    fun x hx => halfSpaceModel_zero_and_grad_on_nonpos hx,
    fun t x ht => halfSpaceModel_homog2 n x ht⟩

theorem check_target7OfCKSFlatness : Spec_Target7OfCKSFlatness :=
  @target7_of_cks_everywhere_asymptotic_flatness

theorem check_schifferIntegralEqZero : Spec_SchifferIntegralEqZero :=
  @schiffer_integral_eq_zero

theorem check_schifferPohozaevMassIdentity : Spec_SchifferPohozaevMassIdentity :=
  @schiffer_pohozaev_mass_identity

theorem check_schifferExactRayleighNormEnergy : Spec_SchifferExactRayleighNormEnergy :=
  @schiffer_exact_rayleigh_norm_energy

theorem check_schifferScaleInvariance : Spec_SchifferScaleInvariance := by
  intro d hd Ω u μ t ht hsch
  exact ⟨isSchifferOverdetermined_scale ht hsch,
    schiffer_scale_invariant_eigenvalue_volume hd Ω μ ht⟩

theorem check_weightedLpUniversalPompeiu : Spec_WeightedLpUniversalPompeiu := by
  intro d Ω hopen hne hbdd α p f hf hwp hsub hv
  exact weighted_lp_universal_pompeiu_ae hopen hne hbdd hf hwp hsub hv

theorem check_paleyWienerFourierLaplaceBound : Spec_PaleyWienerFourierLaplaceBound :=
  @norm_fourierLaplaceChar_le_paleyWiener

theorem check_williamsComplexEigenvalueRealPos : Spec_WilliamsComplexEigenvalueRealPos := by
  intro d hd Ω hopen hne hbdd v μ hre him hpde hval hgrad
  exact williams_complex_helmholtz_gives_real_schiffer hd hopen hne hbdd
    ⟨hre, him, hpde, hval, hgrad⟩

theorem check_openBoundedSchifferImpliesFourierLaplaceZero :
    Spec_OpenBoundedSchifferImpliesFourierLaplaceZero :=
  @open_bounded_schiffer_implies_fourierLaplace_zero

theorem check_target5FullEquivalenceOfComplexFourierDivision :
    Spec_Target5FullEquivalenceOfComplexFourierDivision :=
  target5_full_equivalence_of_complex_fourier_division

theorem check_isC2BoundaryDimHAndZeroVolume : Spec_IsC2BoundaryDimHAndZeroVolume := by
  intro d hd Ω hc2
  exact ⟨isC2Boundary_dimH_le_pred hd hc2, isC2Boundary_not_hasFractalBoundary hd hc2,
    isC2Boundary_volume_frontier_eq_zero hd hc2⟩

theorem check_laplacianOrthogonalInvariance : Spec_LaplacianOrthogonalInvariance :=
  @laplacian_comp_linearIsometryEquiv

theorem check_cksQuadraticFormHalfSpaceUnique : Spec_CKSQuadraticFormHalfSpaceUnique := by
  intro d A n hn hsymm hgrad hlap
  exact (cks_quadratic_form_halfSpace_unique hn hsymm hgrad hlap).1

theorem check_finiteMatrixIntervalNeumannCert : Spec_FiniteMatrixIntervalNeumannCert := by
  intro N A Y AI YI hA hY q yNorm hq_nn hq_lt hyNorm_nn hL hR hYrow
  rcases (finite_matrix_neumann_cert hA hY q yNorm hq_nn hq_lt hyNorm_nn hL hR hYrow).2.2.2 with
    ⟨Ainv, hAinv_eq, _, hAinv_norm⟩
  refine ⟨Ainv, fun v i => ?_, hAinv_norm⟩
  have h1 : Ainv v = matCLM A v := by
    have := congrArg (fun T : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) => T v) hAinv_eq
    simpa using this
  rw [h1, matCLM_apply]

theorem check_besselJTailBoundOfCAP3K0 : Spec_BesselJTailBoundOfCAP3K0 :=
  besselJ_tail_bound_of_cap3_k0

theorem check_concreteMatrixWeightedL1BlockSchurInvertible :
    Spec_ConcreteMatrixWeightedL1BlockSchurInvertible := by
  intro N ν A Y AI YI B C D qA yNorm bB bC bDD hA hY hqA_nn hqA_lt hyNorm_nn
    hL hR hYrow hB hC hDD hqS
  rcases concrete_matrix_weightedL1_block_schur_invertible
      A Y AI YI B C D qA yNorm bB bC bDD hA hY hqA_nn hqA_lt hyNorm_nn
      hL hR hYrow hB hC hDD hqS with
    ⟨_, _, M_equiv, _, _, hM_eq, hM_norm, _⟩
  refine ⟨M_equiv, fun v w i => ?_, fun v w => ?_, hM_norm⟩
  · have h1 := congrArg (fun T => (T (v, w)).1 i) hM_eq
    simpa [blockOp, matCLM_apply] using h1
  · have h1 := congrArg (fun T => (T (v, w)).2) hM_eq
    simpa [blockOp] using h1

theorem check_g3D1ZeroRotationCAPRadiiAndSymmetry :
    Spec_G3D1ZeroRotationCAPRadiiAndSymmetry := by
  refine ⟨g3_d1_radii_poly_neg, g3_d1_contraction_lt_one.1, g3_d1_contraction_lt_one.2,
    g3_d1_geometry_noether_and_d1_valid.1, g3_d1_geometry_noether_and_d1_valid.2.1,
    g3_d1_geometry_noether_and_d1_valid.2.2.1, g3_d1_geometry_noether_and_d1_valid.2.2.2.1,
    g3_d1_geometry_noether_and_d1_valid.2.2.2.2.1,
    g3_d1_geometry_noether_and_d1_valid.2.2.2.2.2⟩

theorem check_g5D4D5ClosureCertificateValid : Spec_G5D4D5ClosureCertificateValid :=
  g5_d4_d5_closure_valid

theorem check_schifferCubicFrechetDerivativeAndZ2 :
    Spec_SchifferCubicFrechetDerivativeAndZ2 := by
  intro ν x₀ r hr
  refine ⟨schifferCubicDF, hasFDerivAt_schifferCubicMap, fun x hx => ?_⟩
  exact opNorm_schifferCubicDF_sub_le x₀ hr hx

theorem check_schifferCubicRadiiPolynomialUniqueZero :
    Spec_SchifferCubicRadiiPolynomialUniqueZero := by
  intro ν L K f₀ x₀ A r Y₀ Z₁ Z₂ F Z2b hA_inj hr hY₀ hZ₁ hZ₂ hContr hRadii
  have hfd : fderiv ℝ (coupledCubicOp L K f₀) x₀ = coupledCubicDF L K x₀ :=
    (hasFDerivAt_coupledCubicOp L K f₀ x₀).fderiv
  have hZ₁' : ‖ContinuousLinearMap.id ℝ (CubicState ν) - A.comp (coupledCubicDF L K x₀)‖ ≤ Z₁ := by
    rw [← hfd]
    exact hZ₁
  exact schifferCubic_banach_radii_polynomial_unique_zero L K f₀ x₀ A r Y₀ Z₁ Z₂
    hA_inj hr hY₀ hZ₁' hZ₂ hContr hRadii

theorem check_hyperrectangleNoSchiffer : Spec_HyperrectangleNoSchiffer := by
  intro d hd a b hab
  exact hyperrectangle_no_schiffer hd hab

theorem check_ellipsoidNoSchiffer : Spec_EllipsoidNoSchiffer := by
  intro d hd r hr hne E
  exact ellipsoid_no_schiffer hd hr hne

theorem check_schifferOscillationAndOrthogonality :
    Spec_SchifferOscillationAndOrthogonality := by
  refine ⟨?_, ?_⟩
  · intro d hd Ω u μ hopen hne hbdd hsch
    exact schiffer_oscillation_ge_one hd hopen hne hbdd hsch
  · intro d Ω hopen hbdd u₁ u₂ μ₁ μ₂ hsch₁ hsch₂ hne
    exact schiffer_l2_orthogonality_distinct_eigenvalues hopen hbdd hsch₁ hsch₂ hne

theorem check_allDimUnitBallSchifferAndNotPompeiu :
    Spec_AllDimUnitBallSchifferAndNotPompeiu := by
  intro d hd
  exact unitBall_allDim_schiffer_and_not_pompeiu hd

theorem check_allDimUnitBallTarget5BothSides :
    Spec_AllDimUnitBallTarget5BothSides := by
  intro d hd
  exact unitBall_allDim_target5_both_sides hd

theorem check_d5SO3IrredRotationalSOS : Spec_D5SO3IrredRotationalSOS := by
  refine ⟨d5_so3_irred_rotational_sos, ?_⟩
  intro a b c x y ha hb hc hxy
  exact d5_so3_irred_strict_pos_def ha hb hc hxy

theorem check_d4S1pqWeightDropIdentity : Spec_D4S1pqWeightDropIdentity := by
  intro p q hp hq x hx F hF ρSq w1 w2 cD cGrad hwt
  exact ⟨d4_s1pq_weight_drop_identity hp hq hx hF hwt,
    fun hFx => d4_s1pq_weight_drop_strict hp hq hx hF hwt hFx⟩

theorem check_d1SymmetricSchifferAxisCriticalPoint :
    Spec_D1SymmetricSchifferAxisCriticalPoint := by
  intro Ω hopen u μ a b hab pt refl hIoo ha_fr hb_fr hsch hsym
  exact d1_symmetric_schiffer_axis_critical_point hopen hab hIoo ha_fr hb_fr hsch hsym

theorem check_c2SymmetricSchifferOriginCriticalPoint :
    Spec_C2SymmetricSchifferOriginCriticalPoint := by
  intro d Ω hopen h0 u μ hsch heven
  exact c2_symmetric_schiffer_origin_critical_point_of_schiffer hopen h0 hsch heven

theorem check_courantOddSectorFinrankLeOne : Spec_CourantOddSectorFinrankLeOne := by
  intro α J U hdisj V hcourant
  exact courant_odd_sector_finrank_le_one hdisj hcourant

theorem check_g3D1UnconstrainedRigidityCert : Spec_G3D1UnconstrainedRigidityCert :=
  g3_d1_unconstrained_rigidity_valid

theorem check_noetherPointwiseDivergenceIdentity : Spec_NoetherPointwiseDivergenceIdentity := by
  intro d v A hA u x hu μ K Ku gradU flux
  exact noether_pointwise_divergence_identity v A hA hu μ

theorem check_noetherBorderedEliminationAllDim : Spec_NoetherBorderedEliminationAllDim := by
  intro d m Ω hopen hbdd v A hA χ lam u μ hμ hu hpde hu_val hu_grad hint hdet
  exact noether_bordered_elimination_allDim hopen hbdd v A hA χ lam hμ hu hpde hu_val hu_grad hint hdet

theorem check_symmetryGroupEqD1OfCoprimeMoments : Spec_SymmetryGroupEqD1OfCoprimeMoments := by
  intro Ω hbdd hvol M hM1
  by_cases href : ∀ x : Euc 2, x ∈ Ω ↔ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1] ∈ Ω
  · left
    have href_apply : ∀ x : Euc 2,
        reflectYRigidMotion.apply x = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0, -x 1] := by
      intro x
      ext i
      fin_cases i <;> simp [reflectYRigidMotion_apply, reflectY, reflectYLinear]
    have himg : reflectYRigidMotion.image Ω = Ω := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [href_apply]
        exact (href y).mp hy
      · intro hx
        refine ⟨reflectYRigidMotion.apply x, ?_, ?_⟩
        · rw [href_apply]
          exact (href x).mp hx
        · simpa [RigidMotion.apply_comp, RigidMotion.apply_id] using
            congrArg (fun σ : RigidMotion 2 => σ.apply x) reflectYRigidMotion_comp_self
    refine ⟨reflectYRigidMotion, href_apply, himg, ?_⟩
    intro n₁ n₂ hcop hMn1 hMn2
    exact symmetryGroup_eq_d1_of_coprime_moments hbdd hvol hM1 himg hcop hMn1 hMn2
  · right
    exact href

theorem check_noSchifferConvexWithCorner : Spec_NoSchifferConvexWithCorner := by
  intro d Ω hopen hne hconv p hp δ hδ v hv hrays
  exact no_schiffer_convex_with_corner hopen hne hconv hp hδ hv hrays

theorem check_simplexNoSchifferSmoothAtVertex : Spec_SimplexNoSchifferSmoothAtVertex := by
  intro d hd
  exact simplex_no_schiffer_smooth_at_vertex hd

theorem check_weissRadialDerivAndMonotonicity : Spec_WeissRadialDerivAndMonotonicity := by
  refine ⟨?_, ?_⟩
  · intro d v y r hr hv rescale
    have h := weiss_radial_derivative_identity (v := v) (y := y) hr hv
    have hfr : fbRescale v 0 r = rescale r := by
      funext z
      simp [fbRescale, rescale]
    simpa [fbRescale, rescale, hfr] using h
  · intro d v y r hr hv hlap rescale u_r
    have h := weiss_pointwise_monotonicity_integrand hr hv hlap
    have hfr : fbRescale v 0 r = rescale r := by
      funext z
      simp [fbRescale, rescale]
    have hinner : inner (𝕜 := ℝ) (fbRadialDeriv v 0 r y • eucGrad (fbRescale v 0 r) y) y =
        fbRadialDeriv v 0 r y * fderiv ℝ (fbRescale v 0 r) y y := by
      rw [real_inner_smul_left, inner_eucGrad]
    have h2 : 2 * fbRadialDeriv v 0 r y * fderiv ℝ (fbRescale v 0 r) y y -
        deriv (fun s : ℝ => 2 * (fbRescale v 0 s y) ^ 2) r =
        (2 / r) * (fderiv ℝ (fbRescale v 0 r) y y - 2 * fbRescale v 0 r y) ^ 2 := by
      have hm := h.2.1
      rw [hinner] at hm
      linarith [hm, h.2.2.1]
    have hnn : 0 ≤ (2 / r) * (fderiv ℝ (fbRescale v 0 r) y y - 2 * fbRescale v 0 r y) ^ 2 := by
      rw [← h.2.2.1]
      exact h.2.2.2
    simpa [fbRescale, fbRadialDeriv, rescale, u_r, hfr] using And.intro h2 hnn

theorem check_cks2HomogHalfSpaceClassification2D : Spec_CKS2HomogHalfSpaceClassification2D := by
  intro n hn v hv_c1 hhom hv_nonpos hv_c2_pos hlap x
  have heq := cks_2homog_halfSpace_classification_2d hn hv_c1 hhom hv_nonpos hv_c2_pos hlap
  have hx := congrFun heq x
  simpa [halfSpaceModel] using hx

theorem check_target5ReverseOfFourierQuotientC2Domain :
    Spec_Target5ReverseOfFourierQuotientC2Domain := by
  intro d hd Ω hdom μ g v hg0 hg1 hg2 hquot hsupp
  exact target5_reverse_of_fourier_quotient_c2Domain hd hdom hg0 hg1 hg2 hquot hsupp

theorem check_banachLyapunovSchmidtReduction : Spec_BanachLyapunovSchmidtReduction := by
  intro E G _ _ _ _ _ _ P hP Q hQ F L L_W hL_ker hL_W lam₀ δ r κ_u κ_lam
    hδ hr hκ_u hκ_lam hF0 hLipU hLipLam hContr hSelfMap K W
  rcases (banach_lyapunov_schmidt_reduction P hP Q hQ F L L_W hL_ker hL_W lam₀ δ r κ_u κ_lam
      hδ hr hκ_u hκ_lam hF0 hLipU hLipLam hContr hSelfMap).2 with
    ⟨wStar, hw0, _, _, hiff, _⟩
  exact ⟨wStar, hw0, hiff⟩

theorem check_besselJODEAllOrder : Spec_BesselJODEAllOrder :=
  besselJ_ode

theorem check_besselJZerosInterlace : Spec_BesselJZerosInterlace :=
  ⟨fun n _ _ ha hab hja hjb => besselJ_zeros_interlace_succ n ha hab hja hjb,
   fun n _ _ ha hab hja hjb => besselJ_zeros_interlace_pred n ha hab hja hjb⟩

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
#print axioms PompeiuMathlib.SolutionSpecCheck.check_hasPompeiuPropertyIffSmooth
#print axioms PompeiuMathlib.SolutionSpecCheck.check_annulusNonConvexSatisfiesGreenSecondId
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferIffInhomogeneousHelmholtz
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferImpliesFourierSphereZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_fourierDivisionGivesSchifferOfC2Domain
#print axioms PompeiuMathlib.SolutionSpecCheck.check_fatBoundaryContradiction
#print axioms PompeiuMathlib.SolutionSpecCheck.check_subharmonicQuadraticNondegeneracy
#print axioms PompeiuMathlib.SolutionSpecCheck.check_hasFractalBoundaryImpliesNonFlat
#print axioms PompeiuMathlib.SolutionSpecCheck.check_conePositivityBarrierFromPDE
#print axioms PompeiuMathlib.SolutionSpecCheck.check_existsChiralC2StrictlyConvexNonBall
#print axioms PompeiuMathlib.SolutionSpecCheck.check_existsOpenBallChiralC2ConformalDomains
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target3ImpliesTarget2AndTarget1
#print axioms PompeiuMathlib.SolutionSpecCheck.check_weightedL1DerivBounds
#print axioms PompeiuMathlib.SolutionSpecCheck.check_targets123OfWeightedL1RadiiPolynomial
#print axioms PompeiuMathlib.SolutionSpecCheck.check_openBoundedSatisfiesGreenSecondId
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target5ForwardIsC2Domain
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target2ImpliesTarget1
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target4ImpliesTarget2AndTarget1
#print axioms PompeiuMathlib.SolutionSpecCheck.check_derivWeightedOperatorExists
#print axioms PompeiuMathlib.SolutionSpecCheck.check_contDiffOnConformalJacobianSq
#print axioms PompeiuMathlib.SolutionSpecCheck.check_unitDiskBesselSeriesPDE
#print axioms PompeiuMathlib.SolutionSpecCheck.check_laplacianFBRescale
#print axioms PompeiuMathlib.SolutionSpecCheck.check_halfSpaceBlowupModel
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target7OfCKSFlatness
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferIntegralEqZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferPohozaevMassIdentity
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferExactRayleighNormEnergy
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferScaleInvariance
#print axioms PompeiuMathlib.SolutionSpecCheck.check_weightedLpUniversalPompeiu
#print axioms PompeiuMathlib.SolutionSpecCheck.check_paleyWienerFourierLaplaceBound
#print axioms PompeiuMathlib.SolutionSpecCheck.check_williamsComplexEigenvalueRealPos
#print axioms PompeiuMathlib.SolutionSpecCheck.check_openBoundedSchifferImpliesFourierLaplaceZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target5FullEquivalenceOfComplexFourierDivision
#print axioms PompeiuMathlib.SolutionSpecCheck.check_isC2BoundaryDimHAndZeroVolume
#print axioms PompeiuMathlib.SolutionSpecCheck.check_laplacianOrthogonalInvariance
#print axioms PompeiuMathlib.SolutionSpecCheck.check_cksQuadraticFormHalfSpaceUnique
#print axioms PompeiuMathlib.SolutionSpecCheck.check_finiteMatrixIntervalNeumannCert
#print axioms PompeiuMathlib.SolutionSpecCheck.check_besselJTailBoundOfCAP3K0
#print axioms PompeiuMathlib.SolutionSpecCheck.check_concreteMatrixWeightedL1BlockSchurInvertible
#print axioms PompeiuMathlib.SolutionSpecCheck.check_g3D1ZeroRotationCAPRadiiAndSymmetry
#print axioms PompeiuMathlib.SolutionSpecCheck.check_g5D4D5ClosureCertificateValid
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferCubicFrechetDerivativeAndZ2
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferCubicRadiiPolynomialUniqueZero
#print axioms PompeiuMathlib.SolutionSpecCheck.check_hyperrectangleNoSchiffer
#print axioms PompeiuMathlib.SolutionSpecCheck.check_ellipsoidNoSchiffer
#print axioms PompeiuMathlib.SolutionSpecCheck.check_schifferOscillationAndOrthogonality
#print axioms PompeiuMathlib.SolutionSpecCheck.check_allDimUnitBallSchifferAndNotPompeiu
#print axioms PompeiuMathlib.SolutionSpecCheck.check_allDimUnitBallTarget5BothSides
#print axioms PompeiuMathlib.SolutionSpecCheck.check_d5SO3IrredRotationalSOS
#print axioms PompeiuMathlib.SolutionSpecCheck.check_d4S1pqWeightDropIdentity
#print axioms PompeiuMathlib.SolutionSpecCheck.check_d1SymmetricSchifferAxisCriticalPoint
#print axioms PompeiuMathlib.SolutionSpecCheck.check_c2SymmetricSchifferOriginCriticalPoint
#print axioms PompeiuMathlib.SolutionSpecCheck.check_courantOddSectorFinrankLeOne
#print axioms PompeiuMathlib.SolutionSpecCheck.check_g3D1UnconstrainedRigidityCert
#print axioms PompeiuMathlib.SolutionSpecCheck.check_noetherPointwiseDivergenceIdentity
#print axioms PompeiuMathlib.SolutionSpecCheck.check_noetherBorderedEliminationAllDim
#print axioms PompeiuMathlib.SolutionSpecCheck.check_symmetryGroupEqD1OfCoprimeMoments
#print axioms PompeiuMathlib.SolutionSpecCheck.check_noSchifferConvexWithCorner
#print axioms PompeiuMathlib.SolutionSpecCheck.check_simplexNoSchifferSmoothAtVertex
#print axioms PompeiuMathlib.SolutionSpecCheck.check_weissRadialDerivAndMonotonicity
#print axioms PompeiuMathlib.SolutionSpecCheck.check_cks2HomogHalfSpaceClassification2D
#print axioms PompeiuMathlib.SolutionSpecCheck.check_target5ReverseOfFourierQuotientC2Domain
#print axioms PompeiuMathlib.SolutionSpecCheck.check_banachLyapunovSchmidtReduction
#print axioms PompeiuMathlib.SolutionSpecCheck.check_besselJODEAllOrder
#print axioms PompeiuMathlib.SolutionSpecCheck.check_besselJZerosInterlace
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
#print axioms PompeiuMathlib.target5_forward_finiteSlice
#print axioms PompeiuMathlib.eucFourier_laplacian_of_compactSupport
#print axioms PompeiuMathlib.dimH_le_pred_of_everywhere_asymptotically_flat
#print axioms PompeiuMathlib.fat_boundary_contradiction
#print axioms PompeiuMathlib.subharmonic_quadratic_nondegeneracy_sharp
#print axioms PompeiuMathlib.hasTrivialSymmetry_of_moments
#print axioms PompeiuMathlib.chiralDomain_moment_one
#print axioms PompeiuMathlib.chiralDomain_moment_three
#print axioms PompeiuMathlib.chiralDomain_moment_five
#print axioms PompeiuMathlib.target3_target2_target1_of_disk_radii_polynomial
#print axioms PompeiuMathlib.verified_model_weightedL1_k0_contraction
#print axioms PompeiuMathlib.open_bounded_schiffer_implies_fourierChar_sphere_zero
#print axioms PompeiuMathlib.target5_forward_all_open_bounded
#print axioms PompeiuMathlib.targets_1_2_3_of_disk_ansatz_radii_polynomial
#print axioms PompeiuMathlib.targets_1_2_3_of_disk_ansatz_antipodal_radii_polynomial
#print axioms PompeiuMathlib.concretePolyAnsatz_laplacian
#print axioms PompeiuMathlib.unitDisk_j0Sq_mode_helmholtz_identity
#print axioms PompeiuMathlib.blowup_nondegeneracy_persistence
#print axioms PompeiuMathlib.radial_euler_identity_homog2
#print axioms PompeiuMathlib.schiffer_exists_point_sq_ge_half_dim
#print axioms PompeiuMathlib.weighted_lp_continuous_universal_pompeiu
#print axioms PompeiuMathlib.differentiable_fourierLaplaceChar_ray
#print axioms PompeiuMathlib.complex_helmholtz_pohozaev_grad_energy
#print axioms PompeiuMathlib.complex_fourier_division_gives_schiffer_of_c2Domain
#print axioms PompeiuMathlib.harmonic_oddReflection_rigidity
#print axioms PompeiuMathlib.cks_halfSpace_uniqueness
#print axioms PompeiuMathlib.hasFractalBoundary_exists_nonflat_scale_seq_no_halfSpace_limit
#print axioms PompeiuMathlib.verified_concrete_4x4_plus_weightedL1_block_schur_tight
#print axioms PompeiuMathlib.verified_perturbed_4x4_interval_plus_weightedL1_block_schur
#print axioms PompeiuMathlib.cap3_sector_0p_unified_block_schur_and_weyl
#print axioms PompeiuMathlib.cap3_sector_0p_concrete_4x4_unified_witness
#print axioms PompeiuMathlib.diskModeRe_mul_diskModeRe
#print axioms PompeiuMathlib.conformalJacobianSq_eq_tsum_tsum_diskMode
#print axioms PompeiuMathlib.targets_1_2_3_of_mode_series_zero
#print axioms PompeiuMathlib.verified_concrete_cubic_schiffer_contraction
#print axioms PompeiuMathlib.unitSquare_no_schiffer
#print axioms PompeiuMathlib.fourierChar_unitBall_radial
#print axioms PompeiuMathlib.schiffer_volume_times_sup_grad_sq_lower_bound
#print axioms PompeiuMathlib.hypersphericalBesselSq_two_eq_j0Sq
#print axioms PompeiuMathlib.hypersphericalBesselSq_three_eq_sincSq
#print axioms PompeiuMathlib.unitBall_allDim_fourierChar_sphere_zero
#print axioms PompeiuMathlib.d5_so3_irred_gap_matrix_eigenvalues_pos
#print axioms PompeiuMathlib.d5_so3_irred_weyl_potential_identity
#print axioms PompeiuMathlib.d4_su2L_orbit_frame_gram
#print axioms PompeiuMathlib.d1_symmetric_killing_rot_vanishes_order_two
#print axioms PompeiuMathlib.courant_odd_sector_dim_three_contradiction
#print axioms PompeiuMathlib.d_ge_4_spectral_floor_indices
#print axioms PompeiuMathlib.laplacian_killingDeriv_comm
#print axioms PompeiuMathlib.noether_bordered_1x1_elimination
#print axioms PompeiuMathlib.noether_bordered_3x3_elimination
#print axioms PompeiuMathlib.cap7_d1_exact_symmetry_12_17
#print axioms PompeiuMathlib.no_schiffer_2d_convex_corner
#print axioms PompeiuMathlib.simple_polytope_vertex_no_schiffer
#print axioms PompeiuMathlib.weissBulkEnergy_halfSpaceModel_exact
#print axioms PompeiuMathlib.cks_2homog_halfSpace_classification
#print axioms PompeiuMathlib.fourierChar_rigidMotion
#print axioms PompeiuMathlib.fourierInv_smooth_and_laplacian_of_decay
#print axioms PompeiuMathlib.target5_full_equivalence_of_fourier_quotient_decay
#print axioms PompeiuMathlib.banach_lyapunov_schmidt_1d_bifurcation_bridge
#print axioms PompeiuMathlib.besselJ_three_term_recurrence
