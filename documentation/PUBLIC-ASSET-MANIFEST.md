# 公开资产清单（Public Asset Manifest）

本清单列示仓库中全部公开可审计的文件类别、用途与许可状态（全部原创代码与文档采用 MIT License；Mathlib 4 通过 `lakefile.toml` 引用，遵循 Apache 2.0 许可）。

| 路径 | 资产类别 | 说明 |
|---|---|---|
| [`../README.md`](../README.md) | 总览文档 | 优先权/文献定位与局限性声明（D3）、三层信任边界、Comparator 真实范围与一键复现命令 |
| [`../Pompeiu_Complete_Proofs_Monograph.md`](../Pompeiu_Complete_Proofs_Monograph.md) | 自然语言专著（Markdown，最新口径） | 完整自然语言论证专著（§7.2 与 §7.3 严格对齐、文献优先权与四级认识论标注） |
| [`../Pompeiu_Complete_Proofs_Monograph.pdf`](../Pompeiu_Complete_Proofs_Monograph.pdf) | 自然语言专著（PDF） | 28 页 A4 KaTeX 学术排版版（2,580 节点零错误渲染） |
| [`../Pompeiu_Complete_Formalization.lean`](../Pompeiu_Complete_Formalization.lean) | Layer 1 Lean 源码（单文件） | 纯 `Init` 代数引理（42）+ 条件推论（52）+ `decide` 有理常数证书（34） |
| [`../lean_formalization/`](../lean_formalization/) | Layer 1 Lean 源码（模块化） | 22 个零依赖 `Pompeiu.*` 模块与 Lake 配置 |
| [`../mathlib_formalization/`](../mathlib_formalization/) | Layer 2 Lean 源码（Mathlib 4，31 模块，零 `structure` 夹带） | 真实分析定义（含 `IsC2Domain` 与 `HasFDerivWithinAt` 加固）、7 条主命题（**Target 6 全维 `∀ d : ℕ` 已证 [最轻测度论目标]**，6 条开放）、机生证书 `GeneratedCertificates`（6 份 JSON）、S2 分析库（45 条）、S3 Schur/Banach/CAP 桥、S4 二十模块（含全维 Green/Target 5 全正向与复 Laplace/Williams 实正性、全维 Pohozaev G1.1 与加权 $L^p_\alpha$、全维长方体/非球椭球无 Schiffer 刚性与全维单位球统一见证、$d=4,5/D_1/C_2$ 谱地板、三次 Schiffer 算子精确 $DF/Z_2$、零 `hdecode` Targets 1–3 主归约与 4×4 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补、`IsC2Boundary⇒dimH≤d-1∧volume=0` 与 CKS 半空间唯一性、手性域 `chiralDomain`）与 Comparator（90 条 `check_*` / 150 `#print axioms`） |
| [`../cap_certifiers/`](../cap_certifiers/) | Layer 3 Python 源码与依赖锁定 | 20 份 `mpmath.iv` CAP 脚本（新增 `g5_d4_d5_closure_verify.py` 与 `g3_d1_zero_rotation_cap_certifier.py`）、`cert_utils.py`、`requirements.txt` 及精确锁定版本 [`requirements-lock.txt`](../cap_certifiers/requirements-lock.txt)（Python 3.11+ 可全跑，锁版本基线为 Python 3.12） |
| [`../certificates/`](../certificates/) | 机生 JSON 证书（C3） | 实跑生成的 `cap3`、`cap5`、`f3`、`g5`、`g5_d4_d5`、`g3_d1` 共 6 份有理区间 JSON 证书（含脚本 SHA-256 绑定） |
| [`../tests/test_negative.py`](../tests/test_negative.py) | 负向扰动测试（C4） | 5 项真实扰动负向用例（G5 / CAP-3 / CAP-5 / 证书篡改 / 去 `metadata` 数值漂移检测） |
| [`../scripts/`](../scripts/) | 审计与生成脚本 | `audit_lean_claims.py`、`compare_certificates.py`、`generate_lean_certificates.py`、`verify_cap_pipeline.py` |
| [`../audit/theorem_audit.json`](../audit/theorem_audit.json) | 机器可读审计数据 | 128 条 Pure-`Init` 声明与 4 个 `structure` 的逐项分类与假设元数据 |
| [`./LITERATURE_COMPARISON.md`](./LITERATURE_COMPARISON.md) | 文献对账文档（D1） | 本仓库 vs 三篇 2026 先行预印本与 Rohleder / Seck / Puls / Wang–Mischaikow–Gameiro 的逐条对账表 |
| [`./GAP_AUDIT_2026-12-14.md`](./GAP_AUDIT_2026-12-14.md) | 外部审计归档（A3） | `pompeiu_lean_gaps.md` 原始外部缺口核查清单逐字节归档 |
| [`./REVERIFY_2026-12-15.md`](./REVERIFY_2026-12-15.md) | 第三轮复核归档 | `pompeiu_reverify_2026-12-15.md` 第三轮外部复核报告逐字节归档 |
| [`./GAP_CLOSURE_STATUS.md`](./GAP_CLOSURE_STATUS.md) | 缺口闭环总表 | 对照 `GAP_AUDIT_2026-12-14.md` 与 `REVERIFY_2026-12-15.md` 的已完成项、Comparator 真实范围与 S2–S4 开放路线 |
| [`./THEOREM_ASSUMPTION_AUDIT.md`](./THEOREM_ASSUMPTION_AUDIT.md) | 逐条假设审计表 | 128 条 Pure-`Init` 声明三分类与 `structure` 逐字段假设披露 |
| [`./ARCHITECTURE.md`](./ARCHITECTURE.md) | 架构说明 | 三层目录结构与信任边界说明 |
| [`./PROJECT-STATUS.md`](./PROJECT-STATUS.md) | 项目状态报告 | 工具链、实测快照与 G1–G7 / CAP-7 诚实状态摘要 |
| [`./PUBLIC-ASSET-MANIFEST.md`](./PUBLIC-ASSET-MANIFEST.md) | 资产清单 | 本文档 |
| [`../.github/workflows/lean-ci.yml`](../.github/workflows/lean-ci.yml) | Push/PR 持续集成配置 | 自动运行 Pure-`Init` 编译、Mathlib 4（31 模块）编译、Comparator（90 条 `check_*` / 150 条 `#print axioms`）校验、假设审计与 CAP/JSON 一致性检查 |
| [`../.github/workflows/cap-nightly.yml`](../.github/workflows/cap-nightly.yml) | Nightly CAP 实跑 CI（C2） | 每日定时与手动触发实跑全部 20 份 CAP 脚本（含 6 份核心证书去 `metadata` 数值一致性比对）+ 5 项负向测试 + 证书产物上传 |
| [`../LICENSE`](../LICENSE) | 许可证 | MIT License |

## 明确排除的本地临时资产（不入库）
- `.lake/`、`lean_formalization/.lake/`、`mathlib_formalization/.lake/`（体积数 GB 的 Lake 构建缓存与 Mathlib `.olean` 文件，均由 `.gitignore` 排除，可通过 `lake exe cache get` 秒级复原）
- `__pycache__/`、`*.pyc`（Python 字节码缓存）
- 会话草稿与中间探索脚本（仅保留规范化、无硬编码个人路径的 20 份最终认证/复核脚本）
