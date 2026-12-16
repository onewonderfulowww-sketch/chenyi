# 仓库架构说明（Architecture）

本仓库采用**三层显式分离架构**，明确区分「纯 `Init` 代数引理、条件推论与有理常数证书」「Mathlib 4 真分析定义、开放主命题规格与实数桥接定理」以及「外部 Python `mpmath.iv` 区间认证脚本」，确保每一层声称的数学内容与机器核验边界完全透明。

```text
pompeiu-schiffer-lean4/
├── Pompeiu_Complete_Formalization.lean     # [Layer 1] 零依赖纯 Init 单文件版（42 代数引理 + 52 条件推论 + 34 decide 有理证书）
├── lean_formalization/                     # [Layer 1] 对应的 22 模块 Lake 包（与单文件同源）
├── mathlib_formalization/                  # [Layer 2] Mathlib 4.16.0 真分析定义、S2/S3/S4 形式化库（34 模块，零 structure 夹带）
│   └── PompeiuMathlib/
│       ├── CoreDefinitions.lean            #   ℝ, ℂ, Euc d, IsC2Domain, HasFDerivWithinAt, volume, ∫, laplacian, IsSchifferOverdetermined, HasPompeiuProperty, Sym(Ω), dimH
│       ├── IntervalArithmetic.lean         #   RatInterval 有理端点实区间四则/除法/包含的真 ℝ 包容性定理
│       ├── GeneratedCertificates.lean      #   由 scripts/generate_lean_certificates.py 自动生成的机生 JSON→Lean 有理常量证书（零手抄）
│       ├── KrawczykAndCurvatureBridge.lean #   1D Krawczyk 唯一零点、Banach 球不动点、共形曲率下界（引用 GeneratedCertificates）、开球手性保持桥
│       ├── S2BesselAndSturm.lean           #   [S2] 实 besselJ、连续性、尾项界、j_{0,1}/j_{1,1} 存在性与 Sturm 比较定理（16 条）
│       ├── S2GreenAndSpectral.lean         #   [S2] 1D Green、平面波 Helmholtz、RigidMotion 保测、schiffer_implies_not_pompeiu_of_green、1D Rellich（15 条）
│       ├── S2AnalyticBifurcation.lean      #   [S2] Noshiro–Warschawski 单叶性、Crandall–Rabinowitz 横截变号、Fourier 球面零点⇒¬Pompeiu（14 条）
│       ├── S3SchurAndBanachCAP.lean        #   [S3] Neumann 逆、无穷维 2×2 分块 Banach–Schur 补可逆、全 Banach 半径多项式、Gershgorin SPD、Weyl 谱隙（23 条）
│       ├── S3CAP3AndCAP5Bridge.lean        #   [S3] 机生 CAP-3 全 8 扇区 Weyl/Schur 桥、CAP-5 Banach 实例化与无条件 cap5TruncatedPhi_strictly_convex
│       ├── S4Target6MeasurePompeiu.lean    #   [S4] 无条件证毕 Part I Target 6 + 全维有号 L¹ 与有号有限 Borel 测度庞佩乌定理（B2a.1）
│       ├── S4ConformalGeometryAndGreen.lean #  [S4] 共形 IsC2Domain、cap5TruncatedDomain 四项认证、共形拉普拉斯、圆盘/共形 Green 与无条件 Target 3 → Target 1
│       ├── S4WeightedBanachAndDiskWitness.lean # [S4] 完备加权卷积 Banach 代数 WeightedL1 ν + 2D 单位圆盘完整 Schiffer/非庞佩乌见证（46 条）
│       ├── S4ConvexGreenAndHighDimWitness.lean # [S4] 全维凸域 Green 第二恒等式、Target 5 正向、全维球 IsC2Domain 与 3D 球完整见证（27 条）
│       ├── S4DiskPolynomialInverseLaplacian.lean # [S4] 圆盘多项式拉普拉斯公式、调和正交逆算子 K₀、WeightedL1 范数界与共形推前等价（51 条）
│       ├── S4Target5FourierAndSmoothEquiv.lean   # [S4] Target 5：C⇔C∞ 庞佩乌等价、非凸切片/圆环全维 Green、Schiffer⇔非齐次 Helmholtz 与 Fourier 双向桥（24 条）
│       ├── S4Target7FractalAndFatBoundary.lean   # [S4] Target 7：G7.1 胖边界排斥、G7.2 次调和非退化、G7.3a Jones β∞–dimH 非平坦点与 G7.3b 锥正性屏障（16 条）
│       ├── S4Target4ChiralAndSymmetry.lean       # [S4] Target 4：2D 等距分类、复矩破缺、严格凸 C² 非球零对称手性域 chiralDomain 与 C¹ 稳定性（28 条）
│       ├── S4Target123RadiiPolynomialPipeline.lean # [S4] Targets 1–3：Target 3⇒2∧1、WeightedL1 导数界与端到端半径多项式主归约 + 核内实证 k0CLM 模型（28 条）
│       ├── S4GeneralGreenAndTarget2To1.lean        # [S4] 任意有界开域与 IsC2Domain Green 第二恒等式、Target 5 全部正向及 Target 2/4 ⇒ 1（10 条）
│       ├── S4DiskHarmonicProjectionAndOperator.lean # [S4] derivWeightedCLM、ansatzShift 逐项拉普拉斯、零 hdecode 主归约与 j0Sq 逐模态恒等式（31 条）
│       ├── S4Target7FreeBoundaryAndBlowup.lean     # [S4] Target 7 CKS 二次缩放、半空间全局爆破解、极限非退化保持、Weiss 齐次性与单假设闭环（26 条）
│       ├── S4HighDimSpectralAndPohozaev.lean       # [S4] 全维 Pohozaev 质量恒等式 G1.1、相似缩放守恒与加权 L^p_α 普适庞佩乌定理 B2a.1（25 条）
│       ├── S4Target5ComplexLaplaceAndWilliams.lean # [S4] Target 5 复 Fourier–Laplace Paley–Wiener 界、Williams 复特征值实正性与复除法单假设闭环（19 条）
│       ├── S4Target7C2FlatnessAndLiouville.lean    # [S4] Target 7 IsC2Boundary⇒dimH≤d-1∧volume=0、O(d) 拉普拉斯不变性与 CKS 半空间唯一性（25 条）
│       ├── S4CAP3ConcreteMatrixAndBlockSchur.lean  # [S4] CAP-3 实区间矩阵 × WeightedL1 无限尾块 Schur 补核内实证与 0+ 扇区统一管线（26 条）
│       ├── S4CubicSchifferOperatorAndZ2.lean       # [S4] 圆盘实模乘积、三次 Schiffer 算子精确 Fréchet 导数/闭式 Z₂ 界与核内收缩定点（29 条）
│       ├── S4RigidityAndNonexistence.lean          # [S4] 全维 d≥2 超长方体与非球椭球无 Schiffer 刚性及普适振荡/正交下界（26 条）
│       ├── S4AllDimBallWitness.lean                # [S4] 全维 d≥2 单位球超球贝塞尔 Schiffer 与非庞佩乌统一见证（35 条）
│       ├── S4SpectralFloorsD4D5AndD1.lean          # [S4] d=5 SO(3)_irred SOS、d=4 S¹_{p,q} fderiv 权降恒等式、2D D₁/C₂ 临界点与 3D D₁ 奇扇区 Courant 界（31 条）
│       ├── S4NoetherBorderedAndD1Symmetry.lean     # [S4] 全维定理 G3.4 欧氏 Noether 点态散度恒等式与 m×m 增边消去 + 互素复矩强制 Sym(Ω)=D₁（21 条）
│       ├── S4CornerObstructionAndWeissMonotonicity.lean # [S4] 全维 d≥2 凸角点/单形/简单多胞体无 Schiffer 刚性 + Weiss 单调性与无符号 2D 半空间分类（47 条）
│       ├── S4Target5FourierInversionAndBifurcation.lean # [S4] Target 5 Mathlib 傅里叶反演商式逆推桥 + 实 Banach Lyapunov–Schmidt 约化 + 全阶 Bessel ODE/交错（22 条）
│       ├── ChallengeSpecs.lean             #   独立无夹带的目标命题（Part I：Target 6 全维已证 [最轻测度论目标]，6 条开放；Part II：101 条已证规格）
│       └── SolutionSpecCheck.lean          #   强类型定义等价比对器（1 条 Part I Target 6 + 101 条 Part II = 102 条 check_*）+ 175 条 #print axioms
├── cap_certifiers/                         # [Layer 3] 21 份 Python mpmath.iv CAP 脚本 + cert_utils.py + requirements.txt + requirements-lock.txt
├── certificates/                           # [C3] 实跑生成的机生 JSON 区间证书（cap3/cap5/f3/g5/g5_d4_d5/g3_d1/g3_d1_rigidity，含脚本 SHA-256）
├── tests/
│   └── test_negative.py                    # [C4] 5 项真实扰动负向失败测试（G5 / CAP-3 / CAP-5 / 证书篡改 / 去 metadata 数值漂移检测）
├── scripts/                                # 自动化审计与生成脚本（CI 直接调用）
│   ├── audit_lean_claims.py                #   扫描 128 条声明与 4 个 structure，分类输出 JSON/Markdown 审计表
│   ├── compare_certificates.py             #   跨平台去 metadata 证书数学数值严格比对（接入 cap-nightly.yml）
│   ├── generate_lean_certificates.py       #   从 7 份 certificates/*.json 自动生成与校验 GeneratedCertificates.lean（--check）
│   └── verify_cap_pipeline.py              #   验证 21 份 Python 脚本 Py3.11+ 语法、无硬编码路径、7 份 JSON SHA-256 与 Lean 证书同步
├── audit/
│   └── theorem_audit.json                  # 机器可读的 128 条声明逐条分类审计结果
├── documentation/                          # 工程文档、文献对账与审计归档
│   ├── ARCHITECTURE.md                     #   本架构与信任边界说明
│   ├── LITERATURE_COMPARISON.md            #   逐条文献对账表（本仓库 vs 2026 先行预印本与同期文献）
│   ├── GAP_AUDIT_2026-12-14.md             #   外部缺口审计清单 pompeiu_lean_gaps.md 逐字节原样归档
│   ├── REVERIFY_2026-12-15.md              #   第三轮外部复核报告 pompeiu_reverify_2026-12-15.md 逐字节原样归档
│   ├── GAP_CLOSURE_STATUS.md               #   逐项缺口闭环状态与 S2–S4 开放路线
│   ├── THEOREM_ASSUMPTION_AUDIT.md         #   128 条 Pure-Init 声明三分类与 structure 逐字段假设披露
│   ├── PROJECT-STATUS.md                   #   实测验证快照与前沿诚实状态摘要
│   └── PUBLIC-ASSET-MANIFEST.md            #   公开资产清单与排除项说明
├── Pompeiu_Complete_Proofs_Monograph.md    # 完整自然语言证明专著（最新口径，§7.2 与 §7.3 严格对齐）
├── Pompeiu_Complete_Proofs_Monograph.pdf   # A4 学术排版 PDF 专著（KaTeX 零错误渲染）
└── .github/workflows/
    ├── lean-ci.yml                         # Push/PR 双任务 CI（Pure-Init + 审计 + CAP 一致性；Mathlib 4 34 模块 + 102 条 Comparator / 175 条 #print axioms）
    └── cap-nightly.yml                     # [C2] 定时/手动实跑 7 份核心（含去 metadata 证书数值比对）与 14 份扩展 CAP 脚本 + 5 项负向测试 + 证书产物上传
```

## 三层信任边界（Trust Boundary）

1. **Layer 1（Pure-`Init`）**：仅依赖 Lean 4.16.0 内核，编译约 8–20 秒；适合快速核验纯代数恒等式、显式带外部解析前提的条件结构推论与通分后的有理常数不等式，但**不包含 `ℝ`、测度或微分算子**，**不称作「主定理」或「Complete Formalization」**。完整假设字段披露见 [`THEOREM_ASSUMPTION_AUDIT.md`](./THEOREM_ASSUMPTION_AUDIT.md)。
2. **Layer 2（Mathlib 4）**：建立在 `mathlib4 @ v4.16.0` 的真实实数、复数、欧氏空间、Lebesgue 测度、Bochner 积分、Fréchet 导数（内蕴 `HasFDerivWithinAt`）与 Hausdorff 维数之上（全部 34 模块零 `structure` 夹带）；给出了无夹带假设的 7 条庞佩乌/Schiffer 主命题精确陈述（Part I：**其中 Target 6 `Target_FiniteMeasurePompeiu` 已全维 `∀ d : ℕ` 无条件证毕——注：属七条中量级最低的测度论覆盖推论**，承载核心 PDE/几何难度的其余 6 条 `Targets 1–5, 7` 仍开放），并在真 `ℝ` 上零 `sorry` 证出了 S2 真分析库（含全阶 Bessel ODE/交错与实 Banach 空间 Lyapunov–Schmidt 约化）、S3 无穷维 Banach/Schur/Weyl/CAP-3/CAP-5 桥、S4 二十三模块（含全维有号 $L^1$/测度/加权 $L^p_\alpha$ 定理 B2a.1、任意有界开域与 `IsC2Domain` Green + Target 5 全正向 + 复 Fourier–Laplace Paley–Wiener 界 + Williams 实正性 + Mathlib 傅里叶反演商式逆推桥 + `Target 2/4 ⇒ 1`、全维 Pohozaev 质量 G1.1 与相似缩放守恒、全维 G3.4 Noether 增边消去与精确 `Sym(Ω)=D_1`、全维长方体/非球椭球/凸角点/单形与简单多胞体无 Schiffer 刚性、全维 $d\ge 2$ 单位球统一见证、$d=4,5/D_1/C_2$ 谱地板定理、三次 Schiffer 算子精确 $DF/Z_2$、零 `hdecode` 圆盘半径多项式主归约与 4×4 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补核内实证、`IsC2Boundary ⇒ dimH≤d-1 ∧ volume=0` + G7.1–G7.3b + Weiss 单调性与无符号 2D 半空间分类 + CKS 单假设闭环、严格凸零对称手性域 `chiralDomain` 与 $C^1$ 稳定性）。**Comparator 边界**：`SolutionSpecCheck.lean` 强类型比对器现覆盖 **1 条 Part I 已证目标（Target 6，全维 `∀ d : ℕ`）+ 101 条 Part II 定理/桥 = 102 条 `check_*`（175 条 `#print axioms` 审计）**；其余 6 条未证 Part I 目标仅含 `Prop` 规格陈述，其保真性由人工审读定义核验。
3. **Layer 3（Python `mpmath.iv` CAP）**：负责高精度（35–490 dps）有向舍入 Bessel / ODE / Schur 补数值区间计算、生成机器可读 `certificates/*.json`（7 份核心证书，含零旋转对称 CAP-7($D_1$) 存在性及其全无对称刚性孤立 $\Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$）及冻结候选域几何核验；其脚本通过验证的是 **Python 运行时区间断言**，**不等价于 Lean 4 端到端内核证明**（完整高维 PDE/无穷级数残差内核验证属 S4 开放路线）。同时，G3 方向虽已纯 48-dps 严格 CAP 证毕零旋转对称 $\operatorname{Sym}(\Omega^*)=D_1$ 的存在性与全无对称刚性孤立性，但完全手性 $\operatorname{Sym}=\{I\}$（`m=27` 与 `m=23` 候选域）及严格凸 $\Omega_{D_1}^{(63,109)}$ 的**全无穷维 Stage-2 存在性 CAP-7 仍属开放问题**。
