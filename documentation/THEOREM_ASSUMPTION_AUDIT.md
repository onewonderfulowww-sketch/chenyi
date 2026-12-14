# 逐定理与逐结构假设审计表（Pure-Init 层）

> 本文档由 `scripts/audit_lean_claims.py` 自动扫描去注释后的 `Pompeiu_Complete_Formalization.lean` 生成，严格落实 `pompeiu_lean_gaps.md` P0 要求：**绝不将纯代数引理、带解析黑箱假设的条件推论或 `decide` 整数不等式混称为“庞佩乌问题主定理已形式化”。**

## 1. 总体分类统计（128 条 `#print axioms` 声明）

| 分类 | 条数 | 真实数学含义 |
|---|---:|---|
| **Class A**：纯代数 / 组合 / 有序域 / 抽象不动点引理 | **42** | 在抽象 `OrderedField` 或 `Nat`/`Int` 上无黑箱假设自包含证毕（如加权 Cauchy–Schwarz、Banach 球不动点、Heron 因式分解、6 行椭球 SOS、矩形 `44/35`、3-adic 递推等） |
| **Class B**：条件结构命题（含外部解析前提或 `structure` 字段） | **52** | 证明「若外部解析定理/结构字段成立 ⇒ 目标代数/谱不等式成立」；所依赖的 PDE/位势/正则性前提尚未在纯 `Init` 层证明 |
| **Class C**：`decide` 整数 / 有理算术内核证书 | **34** | 在 Lean 内核对 Python `mpmath.iv` 认证脚本导出的通分后整数/有理不等式执行零公理 `decide` 核验；依赖 `mathlib_formalization/` 区间算术桥与外部脚本复算 |
| **合计** | **128** | 禁用词扫描：`sorry=0`, `admit=0`, `native_decide=0`, `axiom=0` |

## 2. 逐 `structure` / `class` 夹带审计

| 结构名 | 行号 | 字段数 | 审计结论 | 含待证解析前提的字段 |
|---|---:|---:|---|---|
| `Pompeiu.OrderedField` | 70 | 22 | SAFE (pure algebraic / data container) | 无 |
| `Pompeiu.MetricSpaceOF` | 636 | 6 | SAFE (pure algebraic / data container) | 无 |
| `Pompeiu.QRatConsistency.RawRat` | 844 | 3 | SAFE (pure algebraic / data container) | 无 |
| `Pompeiu.SpectralMoments.SchifferMomentData` | 1164 | 17 | CONTAINS INTEGRAL/POHOZAEV/CAUCHY-SCHWARZ IDENTITIES AS FIELDS (NOT PROVED IN PURE-INIT LEAN) | `hS_gt`, `hS_ge_a1`, `hCS_minus`, `hQ_minus_ge_a1`, `hCS_plus`, `hParseval` |
| `Pompeiu.Classification.HelmholtzDoubleLayerData` | 2611 | 18 | CONTAINS ANALYTIC THEOREMS AS FIELDS (NOT PROVED IN PURE-INIT LEAN) | `jump_int_re`, `jump_int_im`, `jump_ext_re`, `jump_ext_im`, `dnu_cont_re`, `dnu_cont_im`, `rellich_ext_unique`, `green_schiffer_ext_zero` |

## 3. 全部 128 条 `#print axioms` 声明逐条清单

| # | 声明全名 | 行号 | 分类 | `decide` | 前提假设 / 来源说明 |
|---:|---|---:|---|---|---|
| 1 | `Pompeiu.OF.weighted_cauchy_schwarz` | 563 | Class A（纯代数/组合） | 否 | `hp` |
| 2 | `Pompeiu.banach_fixed_point_ball` | 674 | Class A（纯代数/组合） | 否 | `hComplete`, `hr`, `hGeomNull`, `hSelfMap`, `hLip` |
| 3 | `Pompeiu.QRatConsistency.instOrderedFieldQRat` | 1019 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 4 | `Pompeiu.SpectralMoments.theorem_M1_1_mass_floor` | 1201 | Class B（条件推论） | 否 | `SchifferMomentData` |
| 5 | `Pompeiu.SpectralMoments.theorem_M1_1_mass_floor_2d` | 1237 | Class B（条件推论） | 否 | `SchifferMomentData` |
| 6 | `Pompeiu.SpectralMoments.theorem_O2_1_universal_first_gap` | 1255 | Class B（条件推论） | 否 | `SchifferMomentData` |
| 7 | `Pompeiu.SpectralMoments.theorem_O2_1_mu_gt` | 1326 | Class B（条件推论） | 否 | `SchifferMomentData` |
| 8 | `Pompeiu.SpectralMoments.theorem_M1_1_single_mode_lower` | 1342 | Class B（条件推论） | 否 | `SchifferMomentData` |
| 9 | `Pompeiu.SpectralMoments.theorem_M1_2_even_ge_three_imp_ge_four` | 1365 | Class B（条件推论） | 否 | `heven`, `hge3` |
| 10 | `Pompeiu.SpectralMoments.theorem_M1_3_winding_nonzero` | 1372 | Class B（条件推论） | 否 | `hN` |
| 11 | `Pompeiu.SpectralMoments.lemma_O2_1_euler_handshaking` | 1411 | Class B（条件推论） | 否 | `hd`, `hc`, `hEuler`, `hDeg` |
| 12 | `Pompeiu.SpectralMoments.lemma_O2_1_rigidity_F3_H4` | 1432 | Class B（条件推论） | 否 | `hd`, `hc`, `hEq`, `hF`, `hH` |
| 13 | `Pompeiu.SpectralMoments.theorem_O2_2_lambda3_pinning` | 1450 | Class B（条件推论） | 否 | `h12`, `hmono`, `hRohleder`, `hCourant_gt_2`, `hmult` |
| 14 | `Pompeiu.SpectralMoments.theorem_O2_2_frenet_quartic_cancellation` | 1480 | Class A（纯代数/组合） | 否 | `h48` |
| 15 | `Pompeiu.SpectralMoments.theorem_O2_2_frenet_coeff_check` | 1548 | Class C（`decide` 内核证书） | 是 | 来源：`External Python CAP / symbolic computation` |
| 16 | `Pompeiu.SpectralMoments.theorem_O2_2_frenet_signs` | 1553 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 17 | `Pompeiu.SpectralMoments.theorem_O2_2_concave_turning_strict` | 1570 | Class B（条件推论） | 否 | `hpi`, `hBanach`, `hH_le4`, `hEq_contradict` |
| 18 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O1_1_energy_gap_identity` | 1631 | Class B（条件推论） | 否 | `hn` |
| 19 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O1_1_dual_channel_contradiction` | 1690 | Class B（条件推论） | 否 | `hn`, `harea`, `hr0`, `hr1`, `hEq` |
| 20 | `Pompeiu.CuspsCavitiesLieGroups.theorem_M3_1_parity_split` | 1718 | Class B（条件推论） | 否 | `hE`, `hO`, `hSum` |
| 21 | `Pompeiu.CuspsCavitiesLieGroups.theorem_M3_1_annulus_energy_deriv_nonneg` | 1746 | Class B（条件推论） | 否 | `hn`, `ht`, `hODE` |
| 22 | `Pompeiu.CuspsCavitiesLieGroups.theorem_M3_1_annulus_no_double_zero` | 1765 | Class B（条件推论） | 否 | `hz`, `hr0`, `hr1`, `hStrictMono`, `hZero1` 等共 6 项假设 |
| 23 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O1_2_sakai_leading_pde` | 1798 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 24 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O1_3_odd_dim_log_coeff_neg` | 1810 | Class B（条件推论） | 否 | `hp` |
| 25 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O1_3_even_dim_binom_bound` | 1824 | Class B（条件推论） | 否 | `hn`, `hp` |
| 26 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O3_1_singularity_hull_obstruction` | 1836 | Class B（条件推论） | 否 | `hNoGlobal`, `hAgrees`, `hSmoothAcrossSingularity` |
| 27 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O3_2_heisenberg_laguerre_normalization` | 1933 | Class B（条件推论） | 否 | `hm` |
| 28 | `Pompeiu.CuspsCavitiesLieGroups.theorem_O3_2_three_geometry_thresholds` | 1946 | Class B（条件推论） | 否 | `hn`, `hrho` |
| 29 | `Pompeiu.CAP1Sphere.theorem_CAP1_radii_polynomial_contraction` | 2076 | Class A（纯代数/组合） | 否 | `hComplete`, `hZ1_nn`, `hZ2_nn`, `hr_pos`, `hY0` 等共 10 项假设 |
| 30 | `Pompeiu.CAP1Sphere.theorem_CAP1_shifted_weight_algebra` | 2141 | Class B（条件推论） | 否 | `hnu` |
| 31 | `Pompeiu.CAP1Sphere.theorem_CAP1_shifted_weight_ratio` | 2151 | Class B（条件推论） | 否 | `hnu` |
| 32 | `Pompeiu.CAP1Sphere.theorem_CAP1_green_integral_identity` | 2165 | Class B（条件推论） | 否 | `hne` |
| 33 | `Pompeiu.CAP1Sphere.theorem_CAP1_distributional_pompeiu_failure` | 2244 | Class B（条件推论） | 否 | `hPair_smul`, `hPair_zero_right`, `hSymm`, `hmu`, `hPDE` 等共 6 项假设 |
| 34 | `Pompeiu.CAP1Sphere.theorem_CAP1_s2_kernel_certificate` | 2285 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/cap1_s2_rigorous_certifier.py` |
| 35 | `Pompeiu.CAP3Isolation.theorem_CAP3_schur_complement_quadratic_bound` | 2355 | Class B（条件推论） | 否 | `hnPerp_nn`, `hrN_nn`, `hTail`, `hCS_Parseval` |
| 36 | `Pompeiu.CAP3Isolation.theorem_CAP3_multiplicative_potential_sandwich` | 2472 | Class A（纯代数/组合） | 否 | `hVmin_le`, `hLow`, `hHigh` |
| 37 | `Pompeiu.CAP3Isolation.theorem_CAP3_weyl_gap_preservation` | 2501 | Class B（条件推论） | 否 | `hWeyl_lo`, `hWeyl_hi` |
| 38 | `Pompeiu.CAP3Isolation.theorem_CAP3_dim_killing_exact_three` | 2522 | Class B（条件推论） | 否 | `h0p`, `h0m`, `h1`, `h2`, `h3` 等共 9 项假设 |
| 39 | `Pompeiu.CAP3Isolation.theorem_CAP3_d10_all_8_sectors_kernel_certificate` | 2549 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/cap3_d10_rigorous_certifier.py` |
| 40 | `Pompeiu.Classification.theorem_C1_boundary_double_layer_iff` | 2665 | Class B（条件推论） | 否 | `HelmholtzDoubleLayerData` |
| 41 | `Pompeiu.Classification.theorem_C1_real_part_schiffer` | 2707 | Class B（条件推论） | 否 | `HelmholtzDoubleLayerData` |
| 42 | `Pompeiu.Classification.theorem_C2_zero_excess_implies_trivial_tangent` | 2728 | Class B（条件推论） | 否 | `h_bdy_lin`, `h_decomp`, `h_scale_id`, `h_zero_excess` |
| 43 | `Pompeiu.Classification.theorem_C2_killing_dim_ball` | 2752 | Class C（`decide` 内核证书） | 是 | 来源：`External Python CAP / symbolic computation` |
| 44 | `Pompeiu.Classification.theorem_C2_universal_ball_isolation_all_dim` | 2803 | Class B（条件推论） | 否 | `h_bourget`; `h_schiffer`; `J_val` |
| 45 | `Pompeiu.Classification.theorem_C2_no_local_jet_criterion` | 2838 | Class B（条件推论） | 否 | `h_agree`, `h_fail1`, `h_pass2`, `h_local` |
| 46 | `Pompeiu.Classification.theorem_C3_annulus_fourier_cancellation` | 2865 | Class B（条件推论） | 否 | `h_match` |
| 47 | `Pompeiu.Classification.theorem_C3_annulus_fourier_iff` | 2872 | Class B（条件推论） | 否 | `hc_ne` |
| 48 | `Pompeiu.Classification.theorem_C3_cubic_fold_obstruction` | 2892 | Class B（条件推论） | 否 | `h_same_sign` |
| 49 | `Pompeiu.Classification.theorem_C3_2d_bourget_atlas_sign_certificate` | 2928 | Class C（`decide` 内核证书） | 是 | 来源：`External Python CAP / symbolic computation` |
| 50 | `Pompeiu.CAP4Atlas.theorem_CAP4_strong_radii_polynomial` | 2984 | Class A（纯代数/组合） | 否 | `hp2` |
| 51 | `Pompeiu.CAP4Atlas.theorem_CAP4B_dim_killing_d42_exact_three` | 2999 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/cap4a_d23_rigorous_certifier.py & cap4b_d42_rigorous_certifier.py` |
| 52 | `Pompeiu.CAP4Atlas.theorem_CAP4B_d42_complete_kernel_certificate` | 3070 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/cap4a_d23_rigorous_certifier.py & cap4b_d42_rigorous_certifier.py` |
| 53 | `Pompeiu.CAP4Atlas.theorem_CAP4A_d23_complete_kernel_certificate` | 3107 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/cap4a_d23_rigorous_certifier.py & cap4b_d42_rigorous_certifier.py` |
| 54 | `Pompeiu.StageB2a.theorem_B2a_weighted_lp_exponents` | 3170 | Class A（纯代数/组合） | 否 | `hn1` |
| 55 | `Pompeiu.StageB2a.theorem_B2a_peetre_base` | 3201 | Class A（纯代数/组合） | 否 | `hb`, `hc`, `h_tri` |
| 56 | `Pompeiu.StageB2a.theorem_B2a_connected_exterior_order_one` | 3217 | Class B（条件推论） | 否 | `h_ibp`, `h_ortho` |
| 57 | `Pompeiu.StageB2a.theorem_B2a_annulus_no_double_zero_lyapunov` | 3229 | Class B（条件推论） | 否 | `hx1`, `h12`, `hu`, `hv`, `h_strict_inc` |
| 58 | `Pompeiu.StageB2a.theorem_B2a_angular_separation_lower` | 3252 | Class B（条件推论） | 否 | `hs` |
| 59 | `Pompeiu.StageB2a.theorem_B2a_generalized_koch_invariant_triangle` | 3304 | Class A（纯代数/组合） | 否 | `ht0`, `ht1` |
| 60 | `Pompeiu.StageB2a.theorem_B2a_density_to_minimal_diameter` | 3423 | Class B（条件推论） | 否 | `hr`, `hrp`, `hvn`, `hvnm1`, `h_slab` |
| 61 | `Pompeiu.StageB2b.theorem_B2b_lommel_positivity_nat` | 3470 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/b2b_hyperbolic_and_liegroups.py` |
| 62 | `Pompeiu.StageB2b.theorem_B2b_h2_d4_d5_crandall_rabinowitz_certificate` | 3501 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/b2b_hyperbolic_and_liegroups.py` |
| 63 | `Pompeiu.StageB2b.theorem_B2b_complexified_quadric_domination` | 3525 | Class A（纯代数/组合） | 否 | `hM`, `hs_sq`, `hxy`, `hx` |
| 64 | `Pompeiu.StageB2b.theorem_B2b_su2_so3_3adic_recurrence` | 3569 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/b2b_hyperbolic_and_liegroups.py` |
| 65 | `Pompeiu.StageB2b.theorem_B2b_su2_so3_exponential_dominance` | 3627 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/b2b_hyperbolic_and_liegroups.py` |
| 66 | `Pompeiu.StageB2b.theorem_B2b_four_geometry_lp_ordering` | 3655 | Class A（纯代数/组合） | 否 | `hn1` |
| 67 | `Pompeiu.StageB1b.theorem_B1b_three_rolling_balls_contradiction` | 3712 | Class A（纯代数/组合） | 否 | `h12`, `h13`, `h23`, `hnorm_nn` |
| 68 | `Pompeiu.StageB1b.theorem_B1b_shape_variation_quadratic_and_two_value` | 3781 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 69 | `Pompeiu.StageB1b.theorem_B1b_caccioppoli_contraction` | 3817 | Class B（条件推论） | 否 | `hstep` |
| 70 | `Pompeiu.StageB1b.theorem_B1b_pohozaev_cancellation` | 3854 | Class A（纯代数/组合） | 否 | `hPoh` |
| 71 | `Pompeiu.StageB1b.theorem_B1b_convex_morse_coindex_floor` | 3867 | Class B（条件推论） | 否 | `h_LW`, `h_morse` |
| 72 | `Pompeiu.StageB1b.theorem_B1b_orbit_stabilizer_and_break_mu_3d` | 3881 | Class C（`decide` 内核证书） | 是 | 来源：`External Python CAP / symbolic computation` |
| 73 | `Pompeiu.StageB1b.theorem_B1b_coxeter_Bd_inradius_identity` | 3954 | Class B（条件推论） | 否 | `hk1`, `hkd` |
| 74 | `Pompeiu.StageB1a.theorem_B1a_polar_normal_radial_iff` | 4033 | Class A（纯代数/组合） | 否 | `hr`, `h_tang` |
| 75 | `Pompeiu.StageB1a.theorem_B1a_cubic_sign_dichotomy` | 4059 | Class A（纯代数/组合） | 否 | `hk` |
| 76 | `Pompeiu.StageB1a.theorem_B1a_pole_curvature_boost` | 4127 | Class A（纯代数/组合） | 否 | `hk`, `hdk`, `hN`, `hR2N` |
| 77 | `Pompeiu.StageB1a.theorem_B1a_hankel_exact_cancellation` | 4221 | Class A（纯代数/组合） | 否 | `hk` |
| 78 | `Pompeiu.StageB1a.theorem_B1a_coupled_matrix_det` | 4258 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 79 | `Pompeiu.StageB1a.theorem_B1a_certified_morse_atlas_certificate` | 4311 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/b1a_spectral_bifurcation_atlas.py` |
| 80 | `Pompeiu.FrontierF4.theorem_F4_cstar_lt_one_and_poincare` | 4366 | Class A（纯代数/组合） | 否 | `hmu`, `hm`, `hE`, `hcne` |
| 81 | `Pompeiu.FrontierF4.theorem_F4_starshaped_quadratic_envelope` | 4415 | Class B（条件推论） | 否 | `hn`, `hmt1` |
| 82 | `Pompeiu.FrontierF4.theorem_F4_bessel_l3_algebraic_crossing` | 4464 | Class B（条件推论） | 否 | `hk`, `hJ0`, `hrec` |
| 83 | `Pompeiu.FrontierF4.theorem_F4_nonconvex_highdim_floors` | 4501 | Class B（条件推论） | 否 | `hFilonov`, `hMorse` |
| 84 | `Pompeiu.FrontierF4.theorem_F4_ellipsoid_6line_sos` | 4515 | Class A（纯代数/组合） | 否 | `hc1`, `hcn`, `hS` |
| 85 | `Pompeiu.FrontierF4.theorem_F4_weighted_moment_and_anticircularity` | 4604 | Class B（条件推论） | 否 | `hmu`, `hR`, `hk`, `hj1`, `hj2` 等共 9 项假设 |
| 86 | `Pompeiu.FrontierF5.theorem_F5_cap6a_h2_banach_kernel_certificate` | 4720 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f5_noneuclidean_final_closures.py` |
| 87 | `Pompeiu.FrontierF5.theorem_F5_h3_crandall_rabinowitz_kernel_certificate` | 4743 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f5_noneuclidean_final_closures.py` |
| 88 | `Pompeiu.FrontierF5.theorem_F5_sl3c_rank2_nonball_kernel_certificate` | 4762 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f5_noneuclidean_final_closures.py` |
| 89 | `Pompeiu.FrontierF5.theorem_F5_sl3c_perfect_square_identity` | 4772 | Class B（条件推论） | 否 | `hs2` |
| 90 | `Pompeiu.FrontierF3.theorem_F3_riccati_two_line_bound` | 4885 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f3_infinite_families_scaling.py` |
| 91 | `Pompeiu.FrontierF3.theorem_F3_s2_max_principle_monotone` | 5036 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f3_infinite_families_scaling.py` |
| 92 | `Pompeiu.FrontierF3.theorem_F3_ivt_bifurcation_sign_change` | 5109 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f3_infinite_families_scaling.py` |
| 93 | `Pompeiu.FrontierF3.theorem_F3_legendre_pi_sq_dichotomy` | 5265 | Class A（纯代数/组合） | 否 | `hr`, `hu`, `hrel` |
| 94 | `Pompeiu.FrontierF3.theorem_F3_three_line_rational_grid_gap` | 5309 | Class A（纯代数/组合） | 否 | `hQ`, `hlen`, `hg_lo`, `hg_hi`, `hx_lo` 等共 6 项假设 |
| 95 | `Pompeiu.FrontierF3.theorem_F3_kernel_rational_certificate` | 5360 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f3_infinite_families_scaling.py` |
| 96 | `Pompeiu.CAP5Convex2D.theorem_CAP5_block_schur_two_sided_gap` | 5438 | Class A（纯代数/组合） | 否 | `hLow`, `hHigh` |
| 97 | `Pompeiu.CAP5Convex2D.theorem_CAP5_curvature_positivity_sufficient` | 5475 | Class A（纯代数/组合） | 否 | `habs`, `hc`, `hturn` |
| 98 | `Pompeiu.CAP5Convex2D.theorem_CAP5_d182_strictly_convex_2d_kernel_certificate` | 5510 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/cap5_convex_2d_rigorous_certifier.py` |
| 99 | `Pompeiu.FrontierF2.theorem_F2_chiral_minimum_1D` | 5602 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f2_chiral_asymmetric_search.py` |
| 100 | `Pompeiu.FrontierF2.theorem_F2_heron_factorization_and_hessian_det` | 5716 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f2_chiral_asymmetric_search.py` |
| 101 | `Pompeiu.FrontierF2.theorem_F2_chiral_skewness_lagrange_sos` | 5982 | Class A（纯代数/组合） | 否 | `hWpos`, `hS`, `hTri` |
| 102 | `Pompeiu.FrontierF2.theorem_F2_pure_quadratic_5mode_obstruction` | 6200 | Class A（纯代数/组合） | 否 | `he3` |
| 103 | `Pompeiu.FrontierF2.theorem_F2_chiral_4ap_kernel_certificate` | 6271 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/f2_chiral_asymmetric_search.py` |
| 104 | `Pompeiu.FrontierG5.theorem_G5_1_unconditional_2d_mu7_floor` | 6341 | Class B（条件推论） | 否 | `h_rohleder` |
| 105 | `Pompeiu.FrontierG5.theorem_G5_2_nodal_graph_euler_handshaking` | 6351 | Class A（纯代数/组合） | 否 | `h_cG`, `h_handshake`, `h_euler` |
| 106 | `Pompeiu.FrontierG5.theorem_G5_2a_six_normal_mu8_and_cn_floor` | 6361 | Class B（条件推论） | 否 | `h_rohleder`; `h_courant` |
| 107 | `Pompeiu.FrontierG5.theorem_G5_2c_rectangle_floor_44_35` | 6388 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g5_spectral_floors_verify.py` |
| 108 | `Pompeiu.FrontierG5.theorem_G5_2b_limacon_negative_curvature` | 6532 | Class A（纯代数/组合） | 否 | `hlo`, `hhi` |
| 109 | `Pompeiu.FrontierG5.theorem_G5_3_discrete_and_block_thresholds` | 6574 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 110 | `Pompeiu.FrontierG5.theorem_G5_3_krein_rutman_and_kyfan_floors` | 6601 | Class B（条件推论） | 否 | `hd4`, `hk`, `h_kra`, `h_dima`, `h_fa` 等共 10 项假设 |
| 111 | `Pompeiu.FrontierG5.theorem_G5_kernel_certificate` | 6624 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g5_spectral_floors_verify.py` |
| 112 | `Pompeiu.FrontierG4G7.theorem_G4_1_vekua_saddle_doubling` | 6702 | Class A（纯代数/组合） | 否 | `h_saddle`, `hB`, `hA1`, `hFp` |
| 113 | `Pompeiu.FrontierG4G7.theorem_G4_2_mobius_simple_pole_kappa` | 6724 | Class A（纯代数/组合） | 否 | `ha`, `h1` |
| 114 | `Pompeiu.FrontierG4G7.theorem_G4_3_rational_sakai_cusp_kappa_neg` | 6747 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 115 | `Pompeiu.FrontierG4G7.theorem_G4_4_exact_circle_steepest_descent_gap` | 6806 | Class A（纯代数/组合） | 否 | `hm` |
| 116 | `Pompeiu.FrontierG4G7.theorem_G4_5_borel_geometric_sum_bound` | 6873 | Class A（纯代数/组合） | 否 | `hr0`, `hr1` |
| 117 | `Pompeiu.FrontierG4G7.theorem_G7_1_stampacchia_contradiction` | 6905 | Class B（条件推论） | 否 | `hpde`, `hv`, `hL` |
| 118 | `Pompeiu.FrontierG4G7.theorem_G7_2_subharmonic_nondegeneracy_and_slab_duality` | 6915 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g4_g7_cusps_regularity_verify.py` |
| 119 | `Pompeiu.FrontierG4G7.theorem_G7_3_cone_positivity_barrier_and_kernel_cert` | 7003 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g4_g7_cusps_regularity_verify.py` |
| 120 | `Pompeiu.FrontierG6.theorem_G6_2_a2_cubic_ideal_identity` | 7064 | Class A（纯代数/组合） | 否 | 无外部解析假设 |
| 121 | `Pompeiu.FrontierG6.theorem_G6_2_kostant_det_lower_bound` | 7125 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g6_higher_rank_non_k_inv_verify.py` |
| 122 | `Pompeiu.FrontierG6.theorem_G6_3_and_G6_4_kernel_certificate` | 7210 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g6_higher_rank_non_k_inv_verify.py` |
| 123 | `Pompeiu.FrontierG1G2.theorem_G1_1_pohozaev_mass_and_isospectral_conservation` | 7311 | Class A（纯代数/组合） | 否 | `hd`, `hV`, `hMass`, `hVar` |
| 124 | `Pompeiu.FrontierG1G2.theorem_G2B_golden_window_s3_monotone` | 7369 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g1_g2_cap5b_92irrep_certifier.py` |
| 125 | `Pompeiu.FrontierG1G2.theorem_CAP5B_94irrep_global_isolation_kernel_certificate` | 7451 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g1_g2_cap5b_92irrep_certifier.py` |
| 126 | `Pompeiu.FrontierG3.theorem_G3_4_noether_bordered_3x3_elimination` | 7670 | Class A（纯代数/组合） | 否 | `hdet`, `hr1`, `hr2`, `hr3` |
| 127 | `Pompeiu.FrontierG3.theorem_G3_1_and_G3_2_nonap_closure_and_all_odd_parity` | 7748 | Class A（纯代数/组合） | 否 | `h3`, `h4`, `hodd1`, `hodd2` |
| 128 | `Pompeiu.FrontierG3.theorem_G3_chiral_and_convex_d1_kernel_certificate` | 7781 | Class C（`decide` 内核证书） | 是 | 来源：`cap_certifiers/g3_cap7_chiral_certifier.py` |
