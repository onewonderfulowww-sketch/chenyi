# 公开资产清单（Public Asset Manifest）

本清单列示仓库中全部公开可审计的文件类别、用途与许可状态（全部原创代码与文档采用 MIT License；Mathlib 4 通过 `lakefile.toml` 引用，遵循 Apache 2.0 许可）。

| 路径 | 资产类别 | 说明 |
|---|---|---|
| `README.md` | 总览文档 | 诚实认识论声明、三层架构说明、2026 文献归属与一键复现命令 |
| `Pompeiu_Complete_Proofs_Monograph.md` | 自然语言专著（Markdown） | GitHub MathJax 全渲染优化版完整论证专著 |
| `Pompeiu_Complete_Proofs_Monograph.pdf` | 自然语言专著（PDF） | 33 页 A4 KaTeX 学术排版版（2,297 公式零错误） |
| `Pompeiu_Complete_Formalization.lean` | Layer 1 Lean 源码（单文件） | 纯 `Init` 代数引理（42）+ 条件推论（52）+ `decide` 有理证书（34） |
| `lean_formalization/` | Layer 1 Lean 源码（模块化） | 22 个零依赖 `Pompeiu.*` 模块与 Lake 配置 |
| `mathlib_formalization/` | Layer 2 Lean 源码（Mathlib 4） | 真实分析定义、7 条主命题本体、真 `ℝ` 区间算术、Krawczyk/曲率桥接与 Comparator |
| `cap_certifiers/` | Layer 3 Python 源码 | 18 份 `mpmath.iv` CAP 认证与数值/符号复核脚本 + `requirements.txt` |
| `scripts/` | 审计与校验脚本 | `audit_lean_claims.py`、`verify_cap_pipeline.py` |
| `audit/theorem_audit.json` | 机器可读审计数据 | 128 条声明与 4 个 `structure` 的逐项分类与假设元数据 |
| `documentation/` | 工程文档套件 | `ARCHITECTURE.md`、`THEOREM_ASSUMPTION_AUDIT.md`、`GAP_CLOSURE_STATUS.md`、`PROJECT-STATUS.md`、`PUBLIC-ASSET-MANIFEST.md` |
| `.github/workflows/lean-ci.yml` | 持续集成配置 | 自动运行 Pure-Init 编译、Mathlib 4 编译、Comparator 校验、假设审计与 CAP 脚本一致性检查 |
| `LICENSE` | 许可证 | MIT License |

## 明确排除的本地临时资产（不入库）
- `.lake/`、`lean_formalization/.lake/`、`mathlib_formalization/.lake/`（体积数 GB 的 Lake 构建缓存与 Mathlib `.olean` 文件，均由 `.gitignore` 排除，可通过 `lake exe cache get` 秒级复原）
- `__pycache__/`、`*.pyc`（Python 字节码缓存）
- 会话草稿与中间探索脚本（仅保留规范化、无硬编码个人路径的 18 份最终认证/复核脚本）
