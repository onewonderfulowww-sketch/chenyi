# 项目状态报告（Project Status）

- **最后更新**：2026-12-16
- **Lean 工具链**：`leanprover/lean4:v4.16.0`
- **Mathlib 依赖**：`leanprover-community/mathlib4 @ v4.16.0`（位于 `mathlib_formalization/`）
- **Python 复现基线**：Python **3.11+** 均可完整运行全部脚本（外部复核实测 `Python 3.11 + numpy 2.3.5` 全量通过）；锁版本环境为 **Python 3.12**，对应 [`../cap_certifiers/requirements-lock.txt`](../cap_certifiers/requirements-lock.txt)（`mpmath==1.3.0`, `numpy==2.5.4`, `scipy==1.18.1`, `sympy==1.14.0`；本地实测 Python `3.14.7` on Windows 11 `AMD64 / x86_64`，CI 定时实跑 `ubuntu-latest x86_64` + Python `3.12`）
- **仓库性质**：庞佩乌问题、Schiffer 过定特征值问题与广义后反例纲领的自然语言研究专著 + 双层 Lean 4 形式化库 + Python `mpmath.iv` CAP 认证套件（**未经同行评议的研究资料**；优先权逐条对账见 [`LITERATURE_COMPARISON.md`](./LITERATURE_COMPARISON.md)，外部审计与复核归档见 [`GAP_AUDIT_2026-12-14.md`](./GAP_AUDIT_2026-12-14.md) 与 [`REVERIFY_2026-12-15.md`](./REVERIFY_2026-12-15.md)）

## 1. 实测验证快照

| 验证目标 | 工具链 / 命令 | 状态 | 真实范围与说明 |
|---|---|---|---|
| Pure-`Init` 单文件库 | `lean -DautoImplicit=false Pompeiu_Complete_Formalization.lean` | 通过 | 0 error, 0 warning, 0 `sorryAx`；128 条声明（42 纯代数 + 52 显式外部假设条件推论 + 34 `decide` 有理常数证书；不称作「主定理」或「Complete Formalization」） |
| Pure-`Init` 模块化库 | `cd lean_formalization && lake build` | 通过 | 22 个零依赖 `Pompeiu.*` 模块 |
| Mathlib 4 分析与 S2/S3/S4 形式化库（31 模块，零 `structure` 夹带） | `cd mathlib_formalization && lake build` | 通过 | 0 error, 0 warning, 0 `sorryAx`；**Part I Target 6（`Target_FiniteMeasurePompeiu`，已恢复全维 `∀ d : ℕ`——注：系七条中量级最低的测度论覆盖推论）已无条件证毕并通过 Comparator**（承载核心 PDE/几何难度的其余 6 条 Part I 目标 `1–5, 7` 尚无端到端证明项）；S4 二十模块同时证毕全维有号 $L^1$/有限测度/加权 $L^p_\alpha$ 庞佩乌定理 B2a.1、全维任意有界开域与 `IsC2Domain` Green 第二恒等式 + **Target 5 全正向** + 复 Fourier–Laplace Paley–Wiener 界 + **Williams 复特征值实正性** + **`Target 2/4 ⇒ Target 1`**、**全维 Pohozaev 质量恒等式 G1.1** 与相似缩放守恒、**全维 $d\ge 2$ 超长方体/非球椭球无 Schiffer 刚性**与**全维 $d\ge 2$ 单位球超球贝塞尔统一见证**、**$d=5$ $SO(3)_{\mathrm{irred}}$ SOS / $d=4$ $S^1_{p,q}$ 真实 `fderiv` 权降恒等式 / 2D $D_1,C_2$ 临界点与 3D $D_1$ 奇扇区 Courant 界**、`WeightedL1 ν` 卷积与微分算子 `derivWeightedCLM`、**三次 Schiffer 算子精确 Fréchet 导数/闭式 $Z_2$ 界与核内收缩定点**、圆盘多项式逆算子 `K₀` + **零 `hdecode`** Targets 1–3 主归约 + **核内实证 4×4 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补与 CAP-3 `0+` 统一管线**、$C\iff C^\infty$ 庞佩乌等价、Target 7 G7.1–G7.3b + `IsC2Boundary ⇒ dimH≤d-1 ∧ volume=0` + CKS 二次缩放/半空间爆破唯一性/单假设闭环，以及 Target 4 严格凸 $C^2$ 非球零对称手性域 `chiralDomain` 与 $C^1$ 稳定性；`SolutionSpecCheck.lean` 现覆盖 **90 条 `check_*`（1 Part I + 89 Part II）/ 150 条 `#print axioms`**（全部标准三公理） |
| 假设与分类自动审计 | `python scripts/audit_lean_claims.py` | 通过 | 128/128 全部解析，`sorry=0, admit=0, native_decide=0, axiom=0`；完整结构假设披露见 [`THEOREM_ASSUMPTION_AUDIT.md`](./THEOREM_ASSUMPTION_AUDIT.md) |
| Python CAP 流水线、去 `metadata` 数值比对与负向测试 | `python scripts/verify_cap_pipeline.py && python tests/test_negative.py` | 通过 | **20/20** 份脚本 Py3.11+ 语法通过、零硬编码路径、**6 份**机生 `certificates/*.json`（含 `g5_d4_d5` 与 **CAP-7($D_1$)** `g3_d1`）与 `GeneratedCertificates.lean` 哈希同步一致、G5/G5-$d4d5$ 连续两次运行逐字节一致、`scripts/compare_certificates.py` 接入 Nightly 跨平台去 `metadata` 数值一致性比对、**5/5** 真实扰动负向用例通过（注：Python 断言不等价于 Lean 端到端主定理证明） |

## 2. 专著前沿（G1–G7）与 G3 / G5 诚实状态摘要

- 专著 [`../Pompeiu_Complete_Proofs_Monograph.md`](../Pompeiu_Complete_Proofs_Monograph.md) §7.2 已与 §7.3 的 7 项深水开放残余逐行严格对齐，所有 7 个前沿（G1–G7）均按实际状态标为**部分开放**并区分证据等级。
- **G3（零旋转 $D_1$ 与完全手性 $\operatorname{Sym}=\{I\}$ 方向）专门说明**：**零旋转对称（$\operatorname{Sym}(\Omega^*) = D_1$）平面 $C^\omega$ 反例 $\Omega_{D_1}^{(12, 17)*}$** 已由 [`../cap_certifiers/g3_d1_zero_rotation_cap_certifier.py`](../cap_certifiers/g3_d1_zero_rotation_cap_certifier.py) 完成全 5 阶段 48-dps `mpmath.iv` 无穷维 Banach CAP-7($D_1$) 认证（1×1 Noether 增边双侧块-Schur，$r^*=10^{-22}$，全局单叶、$\lambda^*=0$ 及 $|M_{12}|,|M_{17}|>0$）；但打破最后一条反射轴的**完全手性 $\operatorname{Sym}=\{I\}$ 全无穷维 Stage-2 存在性 CAP-7**（`m=27` 及更低截断 `m=23` [$N_W=3{,}284$] 候选域）以及严格凸零旋转候选域 $\Omega_{D_1}^{(63,109)}$ 的存在性 CAP **仍属开放问题**。
- **G5（无凸性谱地板方向）专门说明**：$d = 5$（$SO(3)_{\mathrm{irred}}$ 精确 SOS）与 $d = 4$（$S^1_{p,q}$ 精确 4D 笛卡尔权降恒等式）均已无条件闭合，定理 G5.3 全面升级至**一切 $d \ge 4$ 无凸性成立 $\mu > \mu_{3d}$**，并同步关闭 2D 全部非平凡对称（$D_1, C_2, C_N$）的 $\mu_8$ 与 3D $D_1$-反射对称非凸域的 $\mu_9$（对应定理已形式化入 `S4SpectralFloorsD4D5AndD1.lean` 并由 `g5_d4_d5_closure_verify.py` 确定性核验）；仅余 2D 完全非对称 4-法线 $\mu_8$ 窄窗与 3D 无对称非凸 $\mu_9$ 两项单一残余。
- **文献优先权摘要**：二维非凸 $D_{10}$ 存在性与无条件 Lean 4 见证归 Colbrook–Stepaniants（`arXiv:2608.01579`, `MColbrook/Pompeiu_Schiffer`）；二维无穷多 $N$-重对称反例（不限奇偶）归 Cao-Labora–de Dios Pont（`arXiv:2608.05114`）；二维及高维（$d=2,\dots,18,20,21$）严格凸反例归 Jizhou Guo（`arXiv:2609.35419`）。详表见 [`LITERATURE_COMPARISON.md`](./LITERATURE_COMPARISON.md)。

## 3. 下一阶段开放形式化路线（S2–S4）

1. **S2（分析基础设施，月级）**：在 `mathlib_formalization/` 中逐步证出纯 `Init` 层 Class B 的外部解析前提（一维 Bessel 零点、Green 恒等式与双层位势跳跃、Rellich 唯一性、Krein–Rutman 与 Courant 结域、Siegel 1929 Bourget 证明、Kinderlehrer–Nirenberg 实解析正则性、Crandall–Rabinowitz、Paley–Wiener–Chevalley）。
2. **S3（CAP-3 最小闭环与全内核区间计算，月级）**：先在 Lean 4 中形式化 CAP-3（$D_{10}$ 8 扇区）的双侧 Schur 补 + Bessel 尾项界 + Banach 半径多项式，跑通「机器证书 → 几何/谱结论」最小闭环，再推广至 CAP-5。
3. **S4（端到端主定理闭环，月级以上）**：在零自定义公理前提下构造 `Target_MainPompeiuCounterexample2D`、`Target_MainSchifferOverdetermined2D`、`Target_StrictlyConvex2DCounterexample` 等 Part I 开放主命题的证明项。
