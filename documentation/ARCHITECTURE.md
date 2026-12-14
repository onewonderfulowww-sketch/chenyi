# 仓库架构说明（Architecture）

本仓库采用**三层显式分离架构**，明确区分「纯 `Init` 代数与有理内核证书」「Mathlib 4 真分析定义与实数桥接定理」以及「外部 Python `mpmath.iv` 区间认证脚本」，确保每一层声称的数学内容与机器核验边界完全透明。

```text
pompeiu-schiffer-lean4/
├── Pompeiu_Complete_Formalization.lean     # [Layer 1] 零依赖纯 Init 单文件版（42 代数引理 + 52 条件推论 + 34 decide 整数证书）
├── lean_formalization/                     # [Layer 1] 对应的 22 模块 Lake 包（与单文件同源）
├── mathlib_formalization/                  # [Layer 2] Mathlib 4.16.0 真实分析定义、主命题本体与真 ℝ 区间/Krawczyk 桥接库
│   └── PompeiuMathlib/
│       ├── CoreDefinitions.lean            #   ℝ, ℂ, Euc d, volume, ∫, laplacian, IsSchifferOverdetermined, HasPompeiuProperty, Sym(Ω), dimH
│       ├── IntervalArithmetic.lean         #   RatInterval 有理端点实区间四则/除法/包含的真 ℝ 包容性定理
│       ├── KrawczykAndCurvatureBridge.lean #   1D Krawczyk 唯一零点、Banach 球不动点、共形曲率下界（CAP-5 D182）、开球手性保持桥
│       ├── ChallengeSpecs.lean             #   独立无夹带的目标主命题（Part I：7 条开放主命题；Part II：9 条已证规格）
│       └── SolutionSpecCheck.lean          #   严格定义等价比对器（Comparator）与 #print axioms 审计
├── cap_certifiers/                         # [Layer 3] 18 份 Python mpmath.iv CAP 认证与数值/符号复核脚本 + requirements.txt
├── scripts/                                # 自动化审计与保真校验脚本（CI 直接调用）
│   ├── audit_lean_claims.py                #   扫描 128 条声明与 4 个 structure，分类输出 JSON/Markdown 审计表
│   └── verify_cap_pipeline.py              #   验证 18 份 Python 脚本语法、无硬编码个人路径及关键有理界一致性
├── audit/
│   └── theorem_audit.json                  # 机器可读的 128 条声明逐条分类审计结果
├── documentation/                          # 工程状态、逐定理假设审计、缺口闭环追踪与资产清单
├── Pompeiu_Complete_Proofs_Monograph.md    # 完整自然语言证明专著（GitHub MathJax 优化版）
├── Pompeiu_Complete_Proofs_Monograph.pdf   # 33 页 A4 学术排版 PDF 专著（2,297 公式零错误）
└── .github/workflows/lean-ci.yml           # GitHub Actions 自动化验证（Pure-Init + Mathlib 4 + Comparator + CAP 校验）
```

## 三层信任边界（Trust Boundary）

1. **Layer 1（Pure-`Init`）**：仅依赖 Lean 4.16.0 内核，编译约 8–20 秒；适合快速核验纯代数恒等式、条件结构推论与通分后的整数不等式，但**不包含 `ℝ`、测度或微分算子**。
2. **Layer 2（Mathlib 4）**：建立在 `mathlib4 @ v4.16.0` 的真实实数、复数、欧氏空间、Lebesgue 测度、Bochner 积分、Fréchet 导数与 Hausdorff 维数之上；给出了**无夹带假设的庞佩乌/Schiffer 主命题精确陈述**，并在真 `ℝ` 上无 `sorry` 证出了拉普拉斯非恒常性、有理区间算术包容性、Krawczyk 唯一零点定理、Banach 半径多项式球存在性与共形曲率下界桥接定理。
3. **Layer 3（Python `mpmath.iv` CAP）**：负责高精度（35–490 dps）有向舍入 Bessel / ODE / Schur 补数值区间计算；其导出的有理上下界在 Layer 1 中经 `decide` 核验、在 Layer 2 中经桥接定理连接到真 `ℝ` 几何与零点结论。
