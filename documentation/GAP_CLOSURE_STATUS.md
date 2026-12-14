# 庞佩乌问题 Lean 形式化缺口闭环状态总表

本文档逐项对照外部审计清单 `pompeiu_lean_gaps.md`（2026-12-15），如实记录哪些缺口已彻底闭环、哪些已完成核心基础层、哪些属于真实的月级/数万行级深水开放形式化工程（**绝不以 `sorry`、自定义 `axiom` 或结构字段夹带冒充「已证明」**）。

## 1. 逐项闭环进度总览

| 优先级 / 阶段 | 缺口项目 | 当前状态 | 交付物与验证证据 |
|---|---|---|---|
| **P0 / S0** | 标题与摘要过度宣称修正 | **已完成** | `README.md`、专著 `.md` 与 `.pdf` 全面改为诚实口径：明确区分「纯 `Init` 代数/条件/有理证书层」与「Mathlib 4 真实分析定义与桥接层」，不再将 128 条混称为「已形式化主定理」 |
| **P0 / S0** | 128 条审计口径三分类拆分 | **已完成** | `scripts/audit_lean_claims.py` 自动分类为 **Class A（42 条纯代数/组合）**、**Class B（52 条条件推论）**、**Class C（34 条 `decide` 内核证书）**，见 `documentation/THEOREM_ASSUMPTION_AUDIT.md` 与 `audit/theorem_audit.json` |
| **P0 / S0** | `structure` 夹带审计 | **已完成** | 明确标注 `HelmholtzDoubleLayerData`（8 个分析字段）与 `SchifferMomentData`（6 个积分/Parseval 字段）属于未在纯 `Init` 层证出的外部前提；新建 Mathlib 层严禁夹带待证结论 |
| **P0 / S0** | CI 陈述保真比对（Comparator） | **已完成** | 新增 `PompeiuMathlib/ChallengeSpecs.lean` + `SolutionSpecCheck.lean` 强类型定义等价比对器，并接入 `.github/workflows/lean-ci.yml` 自动核验 |
| **P1 / S1** | Mathlib 4 真分析定义层（`ℝ`, `ℂ`, `Euc d`, `∫`, `Δ`, `Sym(Ω)`, `L^p_α`, `dimH`） | **已完成** | `mathlib_formalization/PompeiuMathlib/CoreDefinitions.lean`（零 `sorry`、零自定义 `axiom`），并证出真正 `ℝ` 上 `OrderedField` 桥、刚体保球、Fréchet 拉普拉斯线性性与 Schiffer 解非常数定理 |
| **P1 / S1** | 庞佩乌 / Schiffer 主命题本体（`∃ Ω u μ, ...`） | **已完成陈述** | `PompeiuMathlib/ChallengeSpecs.lean` Part I 无任何夹带地陈述了 7 条完整主命题本体（`Target_MainPompeiuCounterexample2D`、`Target_MainSchifferOverdetermined2D`、`Target_StrictlyConvex2DCounterexample`、`Target_ChiralAsymmetric2D`、`Target_SchifferPompeiuEquivalence`、`Target_FiniteMeasurePompeiu`、`Target_FractalBoundaryExclusion`） |
| **P1 / S3** | Python CAP 认证脚本全数入库与流水线核对 | **已完成** | 18 份完整 Python `mpmath.iv` CAP / 复核脚本全部入库 `cap_certifiers/`（AST 零语法错、零硬编码个人路径），`scripts/verify_cap_pipeline.py` 接入 CI |
| **P1 / S3** | Lean 真 `ℝ` 区间算术形式化 | **已完成** | `PompeiuMathlib/IntervalArithmetic.lean` 实现 `RatInterval` 并零 `sorry` 证出 `add/neg/sub/mul/invPos/divPos/absUpper/subsetBool` 的真 `ℝ` 包容性定理 |
| **P1 / S3** | Krawczyk / Banach / 曲率 / 开球无对称桥接定理 | **已完成核心桥** | `PompeiuMathlib/KrawczykAndCurvatureBridge.lean` 零 `sorry` 证出真 `ℝ` 上 1D Krawczyk 唯一零点存在性、Banach 球半径多项式存在性、共形曲率正性桥（实例化 CAP-5 $D_{182}$ 下界 `350255/1000000`）与开球手性保持桥 |
| **P2** | 工程文档、资产清单与依赖清单恢复 | **已完成** | 补全 `documentation/`（架构、逐定理审计、缺口追踪、项目状态、资产清单）、`cap_certifiers/requirements.txt` 与 `mathlib_formalization/lake-manifest.json` |
| **P1 / S2** | 核心重型分析定理库（Rellich、Green、Siegel 1929 Bourget、Kinderlehrer–Nirenberg 实解析正则性、Crandall–Rabinowitz、Krein–Rutman、Courant 结域、Paley–Wiener–Chevalley） | **真实开放工程（月级 / 1 万–10 万行）** | 自然语言证明见 `Pompeiu_Complete_Proofs_Monograph.md`；Mathlib 4 端到端形式化尚未完成，**绝不用 `sorry` 或 `axiom` 伪造** |
| **P1 / S3–S4** | Lean 内核内原生高精度 Bessel/ODE 区间算术 + 端到端无假设证出 `Target_MainPompeiuCounterexample2D` / 无穷族 / 模空间 / 高秩定理 | **真实开放工程（月级以上）** | 已备齐 `ChallengeSpecs.lean` 目标命题与 `IntervalArithmetic` / `Krawczyk` 基础设施；完整端到端拼装作为后续阶段开放攻关目标 |

## 2. 对验收清单（Definition of Done）的诚实核对

- [x] 存在关于 `∃ Ω u μ, ...` 的真正 Mathlib 4 主命题陈述，且与论文主定理逐项对应（见 `PompeiuMathlib/ChallengeSpecs.lean` Part I；目前为**精确陈述，端到端证明仍为 S2–S4 开放目标**）
- [x] 仓库全部已编入 Lean 代码零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`（仅使用 `propext / Classical.choice / Quot.sound`）
- [x] 逐 `structure` / 逐定理假设审计表已完整生成并纳入 CI（`documentation/THEOREM_ASSUMPTION_AUDIT.md` + `audit/theorem_audit.json`）
- [x] Python CAP 认证脚本全部入库 `cap_certifiers/` 可独立复算，且 Mathlib 4 中已有「有理区间包含真值 ⇒ 真零点 / 严格正曲率 / 开球无对称」的真 `ℝ` 桥接定理
- [x] Statement-Fidelity Comparator（`ChallengeSpecs.lean` ↔ `SolutionSpecCheck.lean`）已接入 CI 编译强校验
- [x] README、专著 Markdown 与 PDF 的全部口径已与代码事实严格对齐
