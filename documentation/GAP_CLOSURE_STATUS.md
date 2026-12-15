# 庞佩乌问题 Lean 形式化缺口闭环状态总表

本文档逐项对照已入库归档的外部审计清单 **[`GAP_AUDIT_2026-12-14.md`](./GAP_AUDIT_2026-12-14.md)**（原始文件 `pompeiu_lean_gaps.md`，2026-12-15 核查），如实记录哪些缺口已落实、哪些已完成基础层、哪些属于真实的月级/数万行级深水开放形式化工程（**绝不以 `sorry`、自定义 `axiom` 或结构字段夹带冒充「已证明」**）。文献优先权与创新性逐条对账见 **[`LITERATURE_COMPARISON.md`](./LITERATURE_COMPARISON.md)**。

## 1. 逐项进度总览

| 优先级 / 阶段 | 缺口项目 | 当前状态 | 交付物与验证证据 |
|---|---|---|---|
| **P0 / S0 (A1–A3)** | 标题、摘要、专著 §7.2/§7.3 与优先权口径统一；外部审计清单入库 | **已完成** | `README.md` 与 `Pompeiu_Complete_Proofs_Monograph.md` 全文完成口径统一：明确区分三层验证边界、不再将 128 条 Pure-`Init` 称作「主定理」或「Complete Formalization」、专著 §7.2 状态表与 §7.3 7 项开放问题逐行对齐、清理全部无限定「首例/首次」、明确 **G3 全无穷维 Stage-2 存在性 CAP-7 仍属开放问题**（48-dps 仅核验冻结候选域几何/曲率/开球无对称性与 Gram）；审计原文已逐字节归档至 [`GAP_AUDIT_2026-12-14.md`](./GAP_AUDIT_2026-12-14.md) |
| **P0 / S0** | 128 条审计口径三分类拆分 | **已完成** | `scripts/audit_lean_claims.py` 自动分类为 **Class A（42 条纯代数/组合）**、**Class B（52 条条件推论）**、**Class C（34 条 `decide` 有理常数证书）**，见 [`THEOREM_ASSUMPTION_AUDIT.md`](./THEOREM_ASSUMPTION_AUDIT.md) 与 [`../audit/theorem_audit.json`](../audit/theorem_audit.json) |
| **P0 / S0** | `structure` 夹带审计 | **已完成（持续披露）** | 明确标注 `HelmholtzDoubleLayerData`（8 个分析字段）与 `SchifferMomentData`（6 个积分/Parseval 字段）属于未在纯 `Init` 层证出的外部前提；在 S2 证出对应分析定理前始终保留该披露，新建 Mathlib 层严禁夹带待证结论 |
| **P0 / S0 (A4)** | CI 陈述保真比对（Comparator）覆盖范围写实 | **Part II 已完成（23 条）；Part I 未证** | `SolutionSpecCheck.lean` 强类型比对器目前**仅覆盖 Part II 的 23 条已证引理与 S2/S3 桥接定理**（32 条 `#print axioms`，确保其陈述未被削弱），并接入 `.github/workflows/lean-ci.yml` 自动核验；**Part I 的 7 条主目标目前仅含 `Prop` 规格陈述、尚无证明项，其保真性由人工审读定义核验** |
| **D1–D3** | 文献逐条对账与优先权/局限性声明 | **已完成** | 新增 [`LITERATURE_COMPARISON.md`](./LITERATURE_COMPARISON.md) 逐条对账 `2608.01579`（Colbrook–Stepaniants & `MColbrook/Pompeiu_Schiffer`）、`2608.05114`（Cao-Labora–de Dios Pont）、`2609.35419`（Jizhou Guo）及 Rohleder / Diaraf Seck / Puls / Wang–Mischaikow–Gameiro；在 `README.md` 与专著开头增设优先权与局限性声明 |
| **P1 / S1 (B1–B5)** | Mathlib 4 真分析定义层与 7 条开放主命题规格修复 | **已完成陈述与规格加固** | `mathlib_formalization/PompeiuMathlib/CoreDefinitions.lean` 与 `ChallengeSpecs.lean` 基于真实 `ℝ, ℂ, Euc d, IsC2Domain, ∫, Δ, Sym(Ω), dimH` 精确陈述 7 条开放主命题本体（已将 `Target_StrictlyConvex2DCounterexample` 中的 `Φ` 与 `Ω`/`frontier Ω` 显式耦合、补全 `IsC2Domain` 与非平凡性说明）；**端到端证明仍为 S4 开放工程** |
| **P1 / S3 (C1–C5)** | Python CAP 依赖锁定、确定性排序、机生 JSON→Lean 证书、负向测试与 Nightly CI | **已完成并实测通过** | 18 份脚本全部入库，[`requirements-lock.txt`](../cap_certifiers/requirements-lock.txt) 精确锁版本，实跑生成 4 份 `certificates/*.json`（G5 两次运行逐字节一致），`scripts/generate_lean_certificates.py` 自动生成零手抄 `GeneratedCertificates.lean`（接入 `verify_cap_pipeline.py --check`），[`tests/test_negative.py`](../tests/test_negative.py) 4/4 真实扰动负向用例通过，[`.github/workflows/cap-nightly.yml`](../.github/workflows/cap-nightly.yml) 覆盖全部 18 份脚本；注：Python 断言不等价于 Lean 端到端主定理证明 |
| **P1 / S2 (E1)** | S2 真分析定理库（Mathlib 4） | **核心基础层已建成（45 条定理）；高维重型 PDE 仍开放** | 新增 `S2BesselAndSturm`（实 `besselJ`、$j_{0,1}/j_{1,1}$、Sturm 比较）、`S2GreenAndSpectral`（1D Green、平面波 Helmholtz、`schiffer_implies_not_pompeiu_of_green`、1D Rellich、正基态唯一性）、`S2AnalyticBifurcation`（Noshiro–Warschawski 单叶性、Crandall–Rabinowitz 横截变号、Fourier 球面零点 $\Rightarrow\neg$Pompeiu）；高维 `C²` 散度定理、Siegel 1929 Bourget、Kinderlehrer–Nirenberg 实解析正则性、Paley–Wiener–Chevalley 除法仍属开放工程 |
| **P1 / S3 (E2)** | S3 无穷维 Banach/Schur 补引擎与 CAP-3 / CAP-5 机生证书最小闭环桥 | **桥接引擎与几何/谱闭环已完成（零 `sorry`）** | `S3SchurAndBanachCAP.lean`（23 条：Neumann 逆、任意 Banach 空间 2×2 分块 Schur 补可逆、全 Banach Fréchet 半径多项式、Gershgorin SPD、Weyl 乘性谱隙、Bessel 几何尾项）+ `S3CAP3AndCAP5Bridge.lean`（机生 CAP-3 全 8 扇区 Weyl/Schur 隔离桥 + CAP-5 Banach 实例化 + 无条件证毕机生截断映射 `cap5TruncatedPhi_strictly_convex`） |
| **P2** | 工程文档、资产清单与依赖清单恢复 | **已完成** | 补全 `documentation/`（架构、逐定理审计、外部审计归档、文献对账、缺口追踪、项目状态、资产清单）、`cap_certifiers/requirements.txt` / `requirements-lock.txt` 与 `mathlib_formalization/lake-manifest.json` |
| **P1 / S4 (E3)** | 端到端无假设证出 Part I 7 条开放主命题（`Target_MainPompeiuCounterexample2D` 等） | **真实开放工程（月级以上）** | Part I 7 条主目标目前尚无证明项；需完成高维 `C²` 散度定理与 Lean 内核内无穷级数 PDE 残差验证后方可拼装，**绝不用 `sorry` 或 `axiom` 伪造** |

## 2. 对验收清单（Definition of Done，见 [`GAP_AUDIT_2026-12-14.md`](./GAP_AUDIT_2026-12-14.md)）的诚实核对

- [x] **主命题本体精确陈述**：存在关于 `∃ Ω u μ, ...` 的真正 Mathlib 4 主命题陈述（[`ChallengeSpecs.lean`](../mathlib_formalization/PompeiuMathlib/ChallengeSpecs.lean) Part I，含 `IsC2Domain` 与 `Φ ↔ Ω` 显式耦合），保真性由人工审读定义核验；**端到端证明尚未完成（见下条未勾选）**
- [ ] **端到端主命题证明闭环（S4 开放）**：Part I 的 7 条主目标目前**均尚无证明项**，待完成剩余 S2 高维 PDE 定理与内核级残差求值后逐项构造
- [x] **已编入代码零违禁公理**：仓库全部已编入 Lean 代码（Layer 1 + Layer 2 11 模块）零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`（仅使用 `propext / Classical.choice / Quot.sound`）
- [x] **逐 `structure` / 逐定理假设审计**：已完整生成并纳入 CI（[`THEOREM_ASSUMPTION_AUDIT.md`](./THEOREM_ASSUMPTION_AUDIT.md) + [`../audit/theorem_audit.json`](../audit/theorem_audit.json)），外部审计原文已归档至 [`GAP_AUDIT_2026-12-14.md`](./GAP_AUDIT_2026-12-14.md)
- [x] **Python CAP 可复现性、机生证书与 S2/S3 桥接定理**：18 份脚本锁版本入库、实跑生成 4 份 `certificates/*.json` 自动同步至 `GeneratedCertificates.lean`、4/4 负向测试通过、Nightly CI 已配置，Mathlib 4 已零 `sorry` 证毕 S2 45 条真分析定理与 S3 无穷维 Schur/Banach/CAP-3/CAP-5 桥接定理
- [x] **Part II Statement-Fidelity Comparator 已接入 CI**：`SolutionSpecCheck.lean` 强类型比对器目前仅覆盖 Part II 的 **23 条已证引理与 S2/S3 桥接定理**（32 条 `#print axioms`，确保其陈述未被削弱）；Part I 的 7 条主目标目前仅含 `Prop` 规格陈述、尚无证明项，其保真性由人工审读定义核验
- [x] **文档口径与文献优先权对齐**：`README.md`、[`LITERATURE_COMPARISON.md`](./LITERATURE_COMPARISON.md) 与 `Pompeiu_Complete_Proofs_Monograph.md` / `.pdf` 口径已与代码事实、2026 先行文献优先权及 §7.3 开放边界严格对齐
