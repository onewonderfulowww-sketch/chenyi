# 庞佩乌问题、Schiffer 过定特征值问题与广义后反例纲领：自然语言专著、双层 Lean 4 形式化与 Python CAP 套件

![Lean 4.16.0](https://img.shields.io/badge/Lean-v4.16.0-blue)
![Mathlib 4](https://img.shields.io/badge/Mathlib4-v4.16.0-blueviolet)
![sorryAx](https://img.shields.io/badge/sorryAx-0-brightgreen)
![Pure-Init Audit](https://img.shields.io/badge/Pure--Init-42%20Algebra%20%7C%2052%20Conditional%20%7C%2034%20CAP%20Certs-brightgreen)
![License](https://img.shields.io/badge/License-MIT-lightgrey)

庞佩乌问题（Pompeiu Problem）、Schiffer 过定特征值问题与广义后反例纲领的**完整自然语言研究专著**、**三层分离验证仓库**：
1. **Layer 1（Pure-`Init` 零依赖层）**：42 条纯代数/组合引理 + 52 条显式标注外部解析假设的条件结构推论 + 34 条 `decide` 整数/有理 CAP 内核证书（合计 128 条 `#print axioms` 声明）；
2. **Layer 2（Mathlib 4.16.0 真分析层）**：真正基于 Mathlib `ℝ`、`ℂ`、`EuclideanSpace ℝ (Fin d)`、`MeasureTheory.volume`、Bochner 积分、Fréchet `laplacian` 与 `dimH` 写出的**庞佩乌/Schiffer 主命题本体**（7 条无夹带开放目标规格），以及零 `sorry` 证毕的真 `ℝ` 有理区间算术库、**1D Krawczyk 唯一零点存在性定理**、**Banach 球半径多项式桥**、**共形曲率正性桥（含 CAP-5 $D_{182}$ 实例化）**、**开球无对称保持桥**与 **Statement-Fidelity Comparator**；
3. **Layer 3（Python `mpmath.iv` CAP 套件）**：18 份完整可审计、可独立复算的 Python 高精度区间认证与数值/符号复核脚本。

> **严格认识论声明（Epistemic Honesty & Scope Boundary）**：
> 1. **关于 Lean 形式化真实边界的坦诚说明**：
>    - 本仓库**尚未**在 Mathlib 4 中端到端无假设证出「`∃ Ω u μ, ...` 存在非球庞佩乌/Schiffer 反例」（该命题已无任何夹带地精确陈述于 [`mathlib_formalization/PompeiuMathlib/ChallengeSpecs.lean`](mathlib_formalization/PompeiuMathlib/ChallengeSpecs.lean) 的 Part I，记作 `Target_MainPompeiuCounterexample2D` / `Target_MainSchifferOverdetermined2D`）；
>    - Layer 1（`Pompeiu_Complete_Formalization.lean`）不引入 Mathlib，因此不包含 `ℝ`、测度或微分算子，其中 `HelmholtzDoubleLayerData` 与 `SchifferMomentData` 等结构将 Rellich 唯一性、Green 恒等式、Pohozaev 质量恒等式等解析定理作为显式前置字段，完整逐条审计见 [`documentation/THEOREM_ASSUMPTION_AUDIT.md`](documentation/THEOREM_ASSUMPTION_AUDIT.md)；
>    - 仓库全部已编入的 Lean 代码（Layer 1 + Layer 2）均保持 **0 个 `sorry`、0 个 `admit`、0 个 `native_decide`、0 个自定义 `axiom`**，且所有已证 Mathlib 定理均通过 `SolutionSpecCheck.lean` 强类型定义等价比对。
> 2. **2026 年学界公开基线**：1929 年经典庞佩乌猜想与 1954 年 Schiffer 猜想已在 2026 年被学界三篇里程碑预印本彻底证伪——**Colbrook–Stepaniants**（`arXiv:2608.01579`，含配套 Lean 4 仓库 `MColbrook/Pompeiu_Schiffer`）在二维构造了实解析非凸 $D_{10}$ 反例；**Cao-Labora–de Dios Pont**（`arXiv:2608.05114`）经实参数 $N$ 松弛分岔理论解析证得二维存在无穷多 $N$-重对称反例；**Jizhou Guo**（`arXiv:2609.35419`）在二维及高维（$d = 2, \dots, 18, 20, 21$）构造了严格凸实解析反例。同期重要相关文献还包括 **Rohleder**（*Math. Ann.* 392, 2025, `arXiv:2306.12922` 及严格化 `arXiv:2611.31134`）、**Seck**（`arXiv:2611.11615`）、`arXiv:2611.11620` 及 **Puls**（`arXiv:2505.03048`）。
> 3. **未经同行评议声明**：本专著在 2026 年基线之上推导的新解析定理、独立 `mpmath.iv` CAP 认证脚本及双层 Lean 4 代码均为本研究会话独立产出的未经同行评议的研究资料。

---

## 核心交付物总览

| 路径 | 层级 | 说明 |
|---|---|---|
| [`Pompeiu_Complete_Proofs_Monograph.pdf`](Pompeiu_Complete_Proofs_Monograph.pdf) | 自然语言专著（PDF，推荐阅读） | 33 页 A4 学术排版 PDF，全书 2,297 个 KaTeX 公式零错误渲染 |
| [`Pompeiu_Complete_Proofs_Monograph.md`](Pompeiu_Complete_Proofs_Monograph.md) | 自然语言专著（Markdown） | GitHub MathJax 全渲染优化版完整论证专著 |
| [`mathlib_formalization/`](mathlib_formalization/) | **Layer 2：Mathlib 4.16.0** | 真分析定义（`ℝ, ℂ, Euc d, ∫, Δ, Sym(Ω), dimH`）、7 条主命题本体、真 `ℝ` 区间算术、Krawczyk/Banach/曲率桥接定理与 Comparator 保真检查 |
| [`Pompeiu_Complete_Formalization.lean`](Pompeiu_Complete_Formalization.lean) | **Layer 1：Pure-`Init` 单文件** | 7,955 行零外部依赖库：42 条纯代数/组合引理 + 52 条条件结构推论 + 34 条 `decide` 有理内核证书 |
| [`lean_formalization/`](lean_formalization/) | **Layer 1：Pure-`Init` 模块化** | 22 个 `Pompeiu.*` Lake 模块（与单文件同源） |
| [`cap_certifiers/`](cap_certifiers/) | **Layer 3：Python CAP 套件** | 18 份完整 `mpmath.iv` 区间算术 CAP 认证与数值/符号复核脚本 + `requirements.txt` |
| [`documentation/THEOREM_ASSUMPTION_AUDIT.md`](documentation/THEOREM_ASSUMPTION_AUDIT.md) | 逐条假设审计表 | 全部 128 条 Pure-`Init` 声明三分类清单与 4 个 `structure` 逐字段夹带审计 |
| [`documentation/GAP_CLOSURE_STATUS.md`](documentation/GAP_CLOSURE_STATUS.md) | 缺口闭环总表 | 逐项对照 `pompeiu_lean_gaps.md` 标明已闭环项与 S2–S4 开放形式化路线 |
| [`documentation/ARCHITECTURE.md`](documentation/ARCHITECTURE.md) | 架构与信任边界 | 三层目录结构与信任边界说明 |
| [`scripts/`](scripts/) | 自动化审计脚本 | `audit_lean_claims.py`（假设分类）与 `verify_cap_pipeline.py`（CAP 流水线一致性） |

---

## 一键复现与核验

需安装 [elan](https://github.com/leanprover/elan)（自动匹配 `leanprover/lean4:v4.16.0`）与 Python 3.10+。

### 1. 核验 Layer 2（Mathlib 4.16.0 分析定义、区间/Krawczyk 桥与 Comparator）

```bash
cd mathlib_formalization
lake exe cache get
lake build
```

预期结果：零错误、零警告，[`SolutionSpecCheck.lean`](mathlib_formalization/PompeiuMathlib/SolutionSpecCheck.lean) 全部 9 条强类型保真检查与 13 条 `#print axioms` 通过（仅依赖标准 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`）。

### 2. 核验 Layer 1（Pure-`Init` 代数引理、条件推论与 `decide` 有理证书）

```bash
# 单文件一键编译（约 20 秒）
lean -DautoImplicit=false Pompeiu_Complete_Formalization.lean

# 模块化 Lake 构建（约 8 秒）
cd lean_formalization && lake build
```

### 3. 运行假设分类审计与 Python CAP 流水线一致性检查

```bash
python scripts/audit_lean_claims.py
python scripts/verify_cap_pipeline.py
```

### 4. 独立复算 Python `mpmath.iv` CAP 认证脚本

```bash
pip install -r cap_certifiers/requirements.txt
# 例如复算球面 S^2 CAP-1 或二维严格凸 D_182 CAP-5：
python cap_certifiers/cap1_s2_rigorous_certifier.py
python cap_certifiers/cap5_convex_2d_rigorous_certifier.py
```

---

## 双层 Lean 4 核验清单摘要

### Layer 2（Mathlib 4.16.0 — 真 `ℝ`/`ℂ`/PDE/区间桥，零假设夹带）

| 模块 | 证明/陈述内容 | 性质 |
|---|---|---|
| `PompeiuMathlib.CoreDefinitions` | `Euc d`, `IsBoundedDomain`, `CongruentToBall`, `RigidMotion`, `HasPompeiuProperty`, `InWeightedLp`, `HasPositiveFiniteMeasurePompeiuProperty`, `HasFractalBoundary`, `laplacian`, `IsSchifferOverdetermined`, `SymmetryGroup`, `HasTrivialSymmetry`, `conformalCurvature`；严证 `RigidMotion.image_ball`、`laplacian_const`、`laplacian_add`、`schiffer_solution_nonconstant`、`real_ordered_field_bridge` | 真实 Mathlib 定义与零夹带定理 |
| `PompeiuMathlib.IntervalArithmetic` | `RatInterval` 及 `add / neg / sub / mul / invPos / divPos / absUpper / subsetBool` 在真 `ℝ` 上的包容性定理 | 零 `sorry` 真 `ℝ` 区间算术 |
| `PompeiuMathlib.KrawczykAndCurvatureBridge` | `krawczyk_1d_unique_zero`（1D Krawczyk 区间收缩 ⇒ 唯一真零点）、`banach_ball_radii_polynomial_existence`（完备度量空间半径多项式球唯一不动点）、`conformal_curvature_pos_of_interval_cert`（有理区间 ⇒ 严格正曲率）、`cap5_d182_curvature_bridge_cert`（实例化 CAP-5 $D_{182}$ 曲率下界 `350255/1000000`）、`chiral_asymmetry_open_ball_bridge`（开球手性保持） | 零 `sorry` CAP 数值↔几何桥 |
| `PompeiuMathlib.ChallengeSpecs` | Part I：7 条端到端开放主命题本体（`Target_MainPompeiuCounterexample2D` 等）；Part II：9 条已证规格 | 无夹带挑战规格 |
| `PompeiuMathlib.SolutionSpecCheck` | 9 条强类型定义等价比对器 + 13 条 `#print axioms` 审计 | Statement-Fidelity Comparator |

### Layer 1（Pure-`Init` — 128 条 `#print axioms` 声明精确三分类）

| 分类 | 条数 | 说明 |
|---|---:|---|
| **Class A**（纯代数 / 组合 / 有序域 / 抽象不动点） | **42** | 自包含无黑箱假设（含加权 Cauchy–Schwarz、Banach 不动点、6 行椭球 SOS、Heron 分解、矩形 `44/35`、3-adic 递推等） |
| **Class B**（条件结构推论） | **52** | 显式标注所依赖的外部解析前提或 `structure` 字段（Rellich、Green、Bourget、Pohozaev、Rohleder、Filonov、CKS 等） |
| **Class C**（`decide` 整数 / 有理内核证书） | **34** | 对 `cap_certifiers/*.py` 导出的通分整数/有理不等式执行零公理 `decide` 核验 |

完整逐条明细与每个 `structure` 字段的审计结论见 [`documentation/THEOREM_ASSUMPTION_AUDIT.md`](documentation/THEOREM_ASSUMPTION_AUDIT.md) 与 [`audit/theorem_audit.json`](audit/theorem_audit.json)。

---

## 诚实界定的后续开放形式化路线（S2–S4）

- **S2（核心分析定理 Mathlib 形式化，月级 / 1 万–10 万行）**：Rellich 外域唯一性、Green 位势跳跃、Siegel（1929）Bourget 假设证明、Kinderlehrer–Nirenberg 实解析正则性、Crandall–Rabinowitz、Krein–Rutman、Courant 结域定理、Paley–Wiener–Chevalley 除法。
- **S3–S4（全内核 Bessel/ODE 区间轨迹与主定理拼装，月级以上）**：将 `cap_certifiers/` 中的多精度计算步骤编译进 Lean 内核并与 `KrawczykAndCurvatureBridge.lean` 对接，最终在零自定义公理下构造 `Target_MainPompeiuCounterexample2D`、`Target_MainSchifferOverdetermined2D` 等开放主命题的证明项。

## 许可证

本项目遵循 [MIT License](LICENSE) 开源（`mathlib_formalization/` 依赖的 Mathlib 4 遵循其上游 Apache 2.0 许可）。
