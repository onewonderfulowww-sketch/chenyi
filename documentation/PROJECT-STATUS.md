# 项目状态报告（Project Status）

- **最后更新**：2026-12-15
- **Lean 工具链**：`leanprover/lean4:v4.16.0`
- **Mathlib 依赖**：`leanprover-community/mathlib4 @ v4.16.0`（位于 `mathlib_formalization/`）
- **仓库性质**：庞佩乌问题、Schiffer 过定特征值问题与广义后反例纲领的自然语言研究专著 + 双层 Lean 4 形式化库 + Python `mpmath.iv` CAP 认证套件（未经同行评议的研究产出）

## 实测验证快照

| 验证目标 | 工具链 / 命令 | 状态 | 说明 |
|---|---|---|---|
| Pure-`Init` 单文件库 | `lean -DautoImplicit=false Pompeiu_Complete_Formalization.lean` | 通过 | 0 error, 0 warning, 0 `sorryAx`；128 条审计声明（42 代数 + 52 条件 + 34 `decide`） |
| Pure-`Init` 模块化库 | `cd lean_formalization && lake build` | 通过 | 22 个零依赖模块 |
| Mathlib 4 分析定义与桥接库 | `cd mathlib_formalization && lake build` | 通过 | 0 error, 0 warning, 0 `sorryAx`；含 7 条开放主命题规格 + 9 条 Comparator 校验已证真 `ℝ` 定理 |
| 假设与分类自动审计 | `python scripts/audit_lean_claims.py` | 通过 | 128/128 全部解析，`sorry=0, admit=0, native_decide=0, axiom=0` |
| Python CAP 流水线一致性 | `python scripts/verify_cap_pipeline.py` | 通过 | 18/18 份 `cap_certifiers/*.py` 语法通过、零硬编码个人路径、核心有理界一致 |

## 下一阶段开放形式化路线（S2–S4）

1. **S2（分析基础设施）**：在 `mathlib_formalization/` 中逐步消除纯 `Init` 层 Class B 的外部解析前提（Rellich 唯一性、Green 恒等式、Bessel 零点与 Siegel 1929 Bourget 证明、椭圆/实解析正则性、Crandall–Rabinowitz 与 Krein–Rutman）。
2. **S3（全内核区间计算）**：将 `cap_certifiers/` 中的多精度 Bessel 与 ODE Taylor 传播算子编译为可在 Lean 内核验证的有理区间轨迹，对接 `KrawczykAndCurvatureBridge.lean`。
3. **S4（端到端主定理闭环）**：在零自定义公理前提下构造 `Target_MainPompeiuCounterexample2D` 与 `Target_MainSchifferOverdetermined2D` 的证明项。
