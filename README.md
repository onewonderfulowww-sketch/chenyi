# 庞佩乌问题、Schiffer 过定特征值问题与广义后反例纲领：自然语言专著、双层 Lean 4 形式化与 Python CAP 套件

![Lean 4.16.0](https://img.shields.io/badge/Lean-v4.16.0-blue)
![Mathlib 4](https://img.shields.io/badge/Mathlib4-v4.16.0-blueviolet)
![sorryAx](https://img.shields.io/badge/sorryAx-0-brightgreen)
![Pure-Init Audit](https://img.shields.io/badge/Pure--Init-42%20Algebra%20%7C%2052%20Conditional%20%7C%2034%20CAP%20Certs-brightgreen)
![License](https://img.shields.io/badge/License-MIT-lightgrey)

庞佩乌问题（Pompeiu Problem）、Schiffer 过定特征值问题与广义后反例纲领的**自然语言研究专著**与**三层分离验证仓库**：
1. **Layer 1（Pure-`Init` 零依赖层）**：42 条纯代数/组合引理 + 52 条显式标注外部解析假设的条件结构推论 + 34 条 `decide` 整数/有理常数 CAP 证书（合计 128 条 `#print axioms` 声明；不称作「主定理」或「Complete Formalization」，逐条假设审计见 [`documentation/THEOREM_ASSUMPTION_AUDIT.md`](documentation/THEOREM_ASSUMPTION_AUDIT.md)）；
2. **Layer 2（Mathlib 4.16.0 真分析与 S2/S3/S4 形式化层，34 模块，零 `structure` 夹带）**：基于 Mathlib `ℝ`、`ℂ`、`EuclideanSpace ℝ (Fin d)`、`MeasureTheory.volume`、Bochner 积分、Fréchet `laplacian`、`IsC2Domain`、`HasFDerivWithinAt`（已修补边界外不连续跳变的 `fderiv` 漏洞）与 `dimH` 精确陈述的 **7 条主命题本体**（Part I：**其中 Target 6 `Target_FiniteMeasurePompeiu` 已恢复全维 `∀ d : ℕ` 无条件证毕并接入 Comparator——注：Target 6 是七条中量级最低的测度论覆盖推论**；承载核心 PDE/几何难度的其余 6 条 `Targets 1–5, 7` 尚无端到端证明项），以及零 `sorry` 证毕的真 `ℝ` 有理区间算术、机生常量证书（`GeneratedCertificates`，同步全部 7 份核心 JSON 证书）、**S2 真分析库（含全阶 Bessel ODE/三项递推/经典零点交错与实 Banach 空间完整 Lyapunov–Schmidt 约化）**、**S3 无穷维 Banach/Schur 补与 CAP-3/CAP-5 桥**、**S4 二十三模块（Target 6 & 有号 $L^1$/有限测度/加权 $L^p_\alpha$ 定理 B2a.1；全维任意有界开域与 `IsC2Domain` Green + Target 5 全部正向 + 复 Fourier–Laplace Paley–Wiener 界 + Williams 复特征值实正性 + Mathlib 原生傅里叶反演商式逆推桥 + `Target 2/4 ⇒ Target 1`；全维 Pohozaev 质量 G1.1 与相似缩放守恒；全维定理 G3.4 欧氏 Noether 点态散度恒等式与 $m\times m$ 增边消去及互素复矩强制精确 $\operatorname{Sym}(\Omega)=D_1$；全维 $d\ge 2$ 超长方体/非球椭球/凸角点/单形与简单多胞体顶点无 Schiffer 刚性；全维 $d\ge 2$ 单位球超球贝塞尔统一见证；$d=5$ $SO(3)_{\mathrm{irred}}$ 精确 SOS / $d=4$ $S^1_{p,q}$ 真实 `fderiv` 权降恒等式 / 2D $D_1,C_2$ 临界点与 3D $D_1$ 奇扇区 Courant 界；`WeightedL1 ν` 卷积/微分算子 `derivWeightedCLM` + 三次 Schiffer 算子精确 Fréchet 导数/闭式 $Z_2$ 界 + 零 `hdecode` Targets 1–3 主归约 + 核内实证 4×4 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补与 CAP-3 `0+` 统一管线；Target 7 G7.1–G7.3b + `IsC2Boundary ⇒ dimH≤d-1 ∧ volume=0` + Weiss 能量径向导数非负单调性与无符号 2D 极坐标 ODE 2-齐次半空间唯一性 + CKS 单假设闭环；Target 4 严格凸零对称手性域 `chiralDomain` 与 $C^1$ 稳定性）**与强类型比对器（[`SolutionSpecCheck.lean`](mathlib_formalization/PompeiuMathlib/SolutionSpecCheck.lean)，**1 条 Part I + 101 条 Part II = 102 条 `check_*` / 175 条 `#print axioms`**）；
3. **Layer 3（Python `mpmath.iv` CAP 套件与可复现性流水线）**：**21 份**完整可审计脚本（Python 3.11+ 可全跑，锁版本基线为 Python 3.12）+ 精确锁定依赖 [`cap_certifiers/requirements-lock.txt`](cap_certifiers/requirements-lock.txt) + **7 份**实跑机生 JSON 证书 [`certificates/`](certificates/)（含 `g5_d4_d5`、**CAP-7($D_1$) 零旋转对称反例 `g3_d1`** 及 **无对称限制局部刚性 $\Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$ `g3_d1_rigidity`**）+ 自动 Lean 证书生成器 [`scripts/generate_lean_certificates.py`](scripts/generate_lean_certificates.py) + 跨平台去 `metadata` 数值一致性比对脚本 [`scripts/compare_certificates.py`](scripts/compare_certificates.py) + 5 项真实负向扰动测试 [`tests/test_negative.py`](tests/test_negative.py) + 定时实跑工作流 [`.github/workflows/cap-nightly.yml`](.github/workflows/cap-nightly.yml)。

---

## 优先权、文献定位与局限性声明（Priority, Attribution & Limitations）

> 本节旨在让外部数学家与形式化验证审稿人在 **5 分钟内**清楚判断本仓库相对 2026 年先行公开文献的定位、证据层级与真实开放边界；完整逐条对账表见 **[`documentation/LITERATURE_COMPARISON.md`](documentation/LITERATURE_COMPARISON.md)**，原始外部缺口审计归档见 **[`documentation/GAP_AUDIT_2026-12-14.md`](documentation/GAP_AUDIT_2026-12-14.md)**，第三轮外部复核归档见 **[`documentation/REVERIFY_2026-12-15.md`](documentation/REVERIFY_2026-12-15.md)**。

### 1. 2026 年学界先行基线与优先权归属

1929 年经典庞佩乌猜想与 1954 年 Schiffer 猜想已被学界三篇里程碑预印本证伪，**凡与下列文献重叠的存在性结果，优先权均归先行公开文献所有**：
- **Colbrook & Stepaniants**（`arXiv:2608.01579`, 2026 年 8 月；配套 Lean 4 仓库 `MColbrook/Pompeiu_Schiffer`）：在二维构造了实解析非凸 $D_{10}$ 反例，并给出了**无条件 Lean 4 形式化反例见证**；
- **Cao-Labora & de Dios Pont**（`arXiv:2608.05114`, 2026 年 8 月）：通过实参数 $N$ 松弛分岔理论证明二维存在**无穷多**光滑单连通星形 $N$-重对称反例（对一切充分大整数 $N$ 成立，**未限制奇偶性**，覆盖偶阶与奇阶大 $N$），并含 Lean 4 形式化组件；
- **Jizhou Guo**（`arXiv:2609.35419`, 2026 年 9 月）：利用加权多项式空间 Arb 区间算术、Harish-Chandra 径向部分公式与 Kostant 凸性定理，在维数 $d = 2, \dots, 18, 20, 21$ 构造了**已知首批严格凸**实解析反例。

同期重要相关文献还包括：**Jonathan Rohleder**（*Math. Ann.* **392**, 2025, `arXiv:2306.12922` 及严格版 `arXiv:2611.31134`，为本仓库二维低阶谱地板的关键外部输入）、**Diaraf Seck**（`arXiv:2611.11615`、`arXiv:2611.11620`，全维 Talenti 型刚性与 $P$-函数约束）、**Michael J. Puls**（`arXiv:2505.03048`, *Acta Math. Hungar.* 2026，球面谱分析与庞佩乌问题）以及 **Fengyang Wang, Konstantin Mischaikow, Marcio Gameiro**（`arXiv:2610.02335`，Lean 4 半径多项式框架）。

### 2. 本仓库的定位速览（重证 vs 加细 vs 独立新探索 vs 开放）

| 类别 | 本仓库对应内容（完整逐条对账见 [`LITERATURE_COMPARISON.md`](documentation/LITERATURE_COMPARISON.md)） |
| :--- | :--- |
| **独立重证 / 换方法重证**（优先权归 2026 先行文献） | 二维 $D_{10}$ 存在性（优先权归 `2608.01579`）；奇数阶对称二维反例存在性（优先权归 `2608.05114`）；二维严格凸实解析反例存在性（优先权归 Guo `2609.35419`）；二维无穷多 $D_N$ 族存在性 F3（优先权归 `2608.05114`，本仓库给出零 CAP 的共形 NtD + Legendre $\pi^2\notin\mathbb{Q}$ 替代路线） |
| **显式加细（新限定 / 新常数 / 无对称孤立）** | CAP-3（$D_{10}$ 全 8 扇区无对称刚性孤立 $\in \mathcal{M}_0(2)$）；CAP-4A（显式有限阶奇对称 $D_{23}$ 零-Rayleigh MFS 认证）；CAP-4B（亚阈值负失谐 $D_{42}$ 全 24-irrep 无对称孤立）；CAP-5 & CAP-5B（独立 `mpmath.iv` 严格凸 $D_{182}$ 显式曲率下界 $\min\kappa \ge +0.350255$ 及全 94-irrep 无对称孤立）；在 Rohleder (`2306.12922`/`2611.31134`) 与 Filonov 基础上推进 2D 无约束 $\mu_2\dots\mu_7$、$\ge 6$-法线及全部非平凡 2D 对称（$D_1, C_2, C_N$）$\mu_8$ 排除、**全维 $d \ge 4$ 无凸性 $\mu_{3d}$ 闭合（关闭 $d=4$ $S^1_{p,q}$ 与 $d=5$ $SO(3)_{\mathrm{irred}}$）**及 3D $D_1$/轴对称 $\mu_9$ 关闭 |
| **独立新构造 / 理论推进**（未经同行评议） | **CAP-7($D_1$) 零旋转对称平面反例 $\Omega_{D_1}^{(12, 17)*}$ 及其全无对称刚性孤立 $\in \mathcal{M}_0(2)$**（纯 48-dps `mpmath.iv` 严证存在性、单叶、$\lambda^*=0$、$\operatorname{Sym}=D_1$，以及两阶段 3-簇 Schur + Krylov–Bogoliubov 认证 29 阶伪 Goldstone 模态 $\lambda_{\mathrm{odd},3} \approx +5.563\times 10^{-13} > 0 \implies \dim E_{\mu^*}^{\mathrm{Dir}} = 3$）；零未知函数出射双层位势充要判据（C1）、全维球体全域孤立（C2）、普适 Pohozaev 等谱守恒与全维双图 Legendre 领圈 Kuranishi 分层（G1.1–G1.2）；全权 $L^p_\alpha$ / 有限 Radon 测度 / 超越型 Sakai 尖点（G4）/ 闭开 Osgood 胖边界与 Jones $\beta_\infty$ / $\dim_P > n-1$ 排除（G7）；$SU(2)/SO(3)$ 覆盖分离、不可约二秩 $SL(3,\mathbb{C})/SU(3)$ 四族 6-连通非 $K$-不变/零对称空腔反例（58-dps 2D Krawczyk CAP）与整数二球 $\{B_1, B_2\}$ 证伪（G6.1–G6.4）；手性 $\operatorname{Sym}=\{I\}$ 解析理论与 $3\times 3$ Noether 增边框架（F2.0–F2.2, G3.1–G3.4） |
| **真实开放前沿（尚未闭环）** | ① 专著 §7.3 列出的全部 7 项数学/计算残余（含模空间 $\mathcal{M}_{\ge 1}(d)=\emptyset$、无条件无穷多严格凸二维域、2D 完全非对称 4-法线 $\mu_8$ 窄窗与 3D 无对称非凸 $\mu_9$ 唯一残余、自然边界 Sakai 尖点、处处 $\beta_\infty\to 0$ 变号边界、高秩拓扑 8-球等）；② **G3 完全手性 $\operatorname{Sym}=\{I\}$ 存在性**：虽已严格 CAP 证毕零旋转对称 $\operatorname{Sym}=D_1$（CAP-7($D_1$)），但打破最后一条反射轴的**完全手性 $\operatorname{Sym}=\{I\}$ 全无穷维 Stage-2 存在性 CAP-7**（`m=27` 与更低截断 `m=23` [$N_W=3{,}284$] 候选域）及严格凸 $\Omega_{D_1}^{(63,109)}$ 存在性 CAP 仍属开放问题；③ **Lean 4 端到端主定理证明**（S2–S4，见下） |

### 3. 机器核验与认识论边界声明

1. **Lean 4 Part I 主目标真实状态（1 / 7 已无条件证毕 [最轻测度论目标]，6 / 7 仍开放）**：
   - **已无条件证毕（1 / 7）**：Part I **Target 6（`Target_FiniteMeasurePompeiu`，已恢复全维 `∀ d : ℕ` 无多余前提）**已由 `S4Target6MeasurePompeiu.lean` 无条件证毕并通过 `SolutionSpecCheck.lean` 强类型比对。**难度与量级注记**：Target 6 是七条 Part I 目标中**量级最低的测度论覆盖推论**（仅依赖可数稠密平移覆盖 $\mathbb{R}^d$，不涉及 PDE 或几何难点，不应将「1/7 已证」误读为主猜想 PDE 反例已有 Lean 端到端证明；另已在 Part II 证毕更具调和分析深度的**有号**有限 Borel 测度唯一性 `finite_measure_eq_of_pompeiu_eq` 及有号 $L^1$/加权 $L^p_\alpha$ 庞佩乌定理 B2a.1）；
   - **仍开放但已推进至最前沿归约/半程边界（6 / 7）**：本仓库**尚未**在 Mathlib 4 中端到端证出承载核心 PDE/几何难度的 `Targets 1–5, 7`（其各自剩余真实壁垒为：① **Targets 1–3**：已建成 `Target 3 ⇒ Target 2 ⇒ Target 1`、`derivWeightedCLM`、零 `hdecode` 圆盘拟设半径多项式端到端主归约、核内实证 4×4 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补与 CAP-3 `0+` 统一管线，但 301 阶 $D_{10}$ 实数矩阵内核展开参照 `MColbrook/Pompeiu_Schiffer` 需 111,000+ 模块 / ~63 GiB 内存；② **Target 4**：已无条件证出严格凸 $C^2$ 非球且 $\operatorname{Sym}(\Omega)=\{I\}$ 手性域 `chiralDomain`、$C^1$ 稳定性及 `Target 4 ⇒ Target 2 ∧ Target 1`，但手性域 Schiffer PDE 解存在性 CAP-7 仍是公开数学问题；③ **Target 5**：已对**任意有界开域与全部 `IsC2Domain`** 无条件证毕整个正向（`target5_forward_isC2Domain`、`open_bounded_schiffer_implies_fourierLaplace_zero`）、复 Fourier–Laplace Paley–Wiener 界、**Williams (1976) 复特征值实正性**、$C\iff C^\infty$ 等价及复光滑商逆推桥，但一般分布逆向仍需 Mathlib 缺失的 $\mathcal{E}'(\mathbb{R}^d)$ / Paley–Wiener–Schwartz / Hörmander $L^2$ $\bar\partial$ 与 Calderón–Zygmund 库；④ **Target 7**：已无条件证毕 G7.1–G7.3b、`IsC2Boundary ⇒ dimH≤d-1 ∧ volume=0 ∧ ¬HasFractalBoundary`、CKS 自由边界二次缩放、半空间全局爆破解与唯一性、极限非退化保持、Weiss 二级齐次 Euler 恒等式与单假设闭环 `target7_of_cks_everywhere_asymptotic_flatness`，但 `hCKS` 本体仍需完整形式化 CKS 2000 自由边界爆破正则性理论）。其余 6 条 Part I 目标目前仅含 `Prop` 规格陈述、**尚无端到端证明项**。
2. **Comparator 真实覆盖范围**：`SolutionSpecCheck.lean` 强类型比对器目前覆盖 **Part I 已证的 Target 6（1 条，全维 `∀ d : ℕ`）+ Part II 的 101 条已证引理与 S2/S3/S4 定理**（共 **102 条 `check_*` / 175 条 `#print axioms`**，确保其陈述未被削弱）；其余 **6 条未证 Part I 主目标（Targets 1–5, 7）** 目前仅含 `Prop` 规格陈述，其保真性由人工审读定义核验（且已主动修补 `IsSchifferOverdetermined` 中原裸 `fderiv = 0` 的不连续跳变漏洞，升级为内蕴 `HasFDerivWithinAt u 0 (closure Ω) x`）。
3. **Pure-`Init` 与 Python CAP 信任边界**：
   - Layer 1（`Pompeiu_Complete_Formalization.lean`）不引入 Mathlib，不包含 `ℝ`、测度或微分算子，其中 `HelmholtzDoubleLayerData` 与 `SchifferMomentData` 将 Rellich 唯一性、Green 恒等式、Pohozaev 恒等式等解析定理作为显式前置字段（完整披露见 [`documentation/THEOREM_ASSUMPTION_AUDIT.md`](documentation/THEOREM_ASSUMPTION_AUDIT.md)，绝不隐藏）；
   - Layer 3 Python `mpmath.iv` 脚本通过代表脚本自身的 Python 区间算术断言成立，**不等价于**「Lean 已端到端验证该 PDE 反例」；
   - 仓库全部已编入 Lean 代码（Layer 1 + Layer 2）保持 **0 个 `sorry`、0 个 `admit`、0 个 `native_decide`、0 个自定义 `axiom`**。
4. **未经同行评议声明**：本仓库的自然语言专著、Python CAP/复核脚本及双层 Lean 4 代码均为**未经同行评议的研究资料**。

---

## 核心交付物总览

| 路径 | 层级 / 类别 | 说明 |
|---|---|---|
| [`Pompeiu_Complete_Proofs_Monograph.pdf`](Pompeiu_Complete_Proofs_Monograph.pdf) | 自然语言专著（PDF） | A4 学术排版 PDF，全书 KaTeX 公式零错误渲染，与 `.md` 最新口径完全同步 |
| [`Pompeiu_Complete_Proofs_Monograph.md`](Pompeiu_Complete_Proofs_Monograph.md) | 自然语言专著（Markdown） | 完整自然语言证明专著（§7.2 与 §7.3 严格对齐、全量文献优先权校准与四级认识论标注） |
| [`documentation/LITERATURE_COMPARISON.md`](documentation/LITERATURE_COMPARISON.md) | **文献对账总表（D1）** | 逐条对照三篇 2026 先行预印本与 Rohleder / Seck / Puls / Wang–Mischaikow–Gameiro，列明重证 / 加细 / 新构造与证据层级 |
| [`documentation/GAP_AUDIT_2026-12-14.md`](documentation/GAP_AUDIT_2026-12-14.md) | **外部审计归档（A3）** | `pompeiu_lean_gaps.md` 原始外部缺口核查清单的逐字节原样归档 |
| [`documentation/REVERIFY_2026-12-15.md`](documentation/REVERIFY_2026-12-15.md) | **第三轮复核归档** | `pompeiu_reverify_2026-12-15.md` 第三轮外部复核报告逐字节原样归档 |
| [`documentation/GAP_CLOSURE_STATUS.md`](documentation/GAP_CLOSURE_STATUS.md) | 缺口闭环总表 | 逐项对照 [`GAP_AUDIT_2026-12-14.md`](documentation/GAP_AUDIT_2026-12-14.md) 与 [`REVERIFY_2026-12-15.md`](documentation/REVERIFY_2026-12-15.md) 标明已完成项、Comparator 真实范围与 S2–S4 开放路线 |
| [`documentation/THEOREM_ASSUMPTION_AUDIT.md`](documentation/THEOREM_ASSUMPTION_AUDIT.md) | 逐条假设审计表 | 全部 128 条 Pure-`Init` 声明三分类清单与 4 个 `structure` 逐字段夹带审计 |
| [`documentation/ARCHITECTURE.md`](documentation/ARCHITECTURE.md) | 架构与信任边界 | 三层目录结构与每层验证信任边界说明 |
| [`documentation/PROJECT-STATUS.md`](documentation/PROJECT-STATUS.md) | 项目状态快照 | 工具链版本、实测验证状态与开放前沿摘要 |
| [`documentation/PUBLIC-ASSET-MANIFEST.md`](documentation/PUBLIC-ASSET-MANIFEST.md) | 公开资产清单 | 全部公开可审计文件类别、排除项与许可说明 |
| [`mathlib_formalization/`](mathlib_formalization/) | **Layer 2：Mathlib 4.16.0（34 模块）** | 真分析定义（`ℝ, ℂ, Euc d, IsC2Domain, HasFDerivWithinAt, ∫, Δ, Sym(Ω), dimH`）、7 条主命题（**Target 6 全维已证 [最轻测度论目标]**，6 条开放）、机生证书 `GeneratedCertificates`（7 份 JSON）、S2 库（含全阶 Bessel ODE/交错与实 Banach 空间 Lyapunov–Schmidt 约化）、S3 Schur/Banach/CAP 桥、S4 二十三模块（含全维 Green/Target 5 全正向+傅里叶反演逆推桥+Williams 实正性、全维 Pohozaev G1.1、全维 G3.4 Noether 增边与精确 `Sym=D_1`、全维长方体/椭球/凸角点/单形与简单多胞体刚性、全维单位球见证、$d=4,5/D_1/C_2$ 谱地板、三次 Schiffer 算子精确 $DF/Z_2$、零 `hdecode` Targets 1–3 主归约与 4×4 区间矩阵×`WeightedL1` 无限尾块 Schur 补、Weiss 单调性与无符号 2D 半空间分类、手性域 `chiralDomain`）与 Comparator（102 条 `check_*` / 175 `#print axioms`） |
| [`Pompeiu_Complete_Formalization.lean`](Pompeiu_Complete_Formalization.lean) | **Layer 1：Pure-`Init` 单文件** | 7,955 行零外部依赖库：42 条纯代数/组合引理 + 52 条条件结构推论 + 34 条 `decide` 有理常数证书 |
| [`lean_formalization/`](lean_formalization/) | **Layer 1：Pure-`Init` 模块化** | 22 个 `Pompeiu.*` Lake 模块（与单文件同源） |
| [`cap_certifiers/`](cap_certifiers/) | **Layer 3：Python CAP 套件** | 21 份 `mpmath.iv` CAP 认证与数值/符号复核脚本（含 `g5_d4_d5_closure_verify.py`、`g3_d1_zero_rotation_cap_certifier.py` 与 `g3_d1_odd_sector_rigidity_certifier.py`）+ `cert_utils.py` + `requirements.txt` + 精确锁版本 [`requirements-lock.txt`](cap_certifiers/requirements-lock.txt) |
| [`certificates/`](certificates/) | **机生 JSON 证书（C3）** | 实跑生成的 `cap3`、`cap5`、`f3`、`g5`、`g5_d4_d5`、`g3_d1`、`g3_d1_rigidity` 共 7 份机器可读有理区间 JSON 证书（含 SHA-256 哈希绑定） |
| [`scripts/`](scripts/) | 自动化审计与生成脚本 | `audit_lean_claims.py`、`verify_cap_pipeline.py`、`generate_lean_certificates.py`（JSON→Lean 同步）与 `compare_certificates.py`（跨平台去 `metadata` 数值一致性比对） |
| [`tests/test_negative.py`](tests/test_negative.py) | **CAP 负向测试（C4）** | 5 项真实扰动负向用例（G5 / CAP-3 / CAP-5 / 证书篡改 / 去 `metadata` 数值漂移检测），实测 5/5 全部通过 |
| [`.github/workflows/cap-nightly.yml`](.github/workflows/cap-nightly.yml) | **Nightly CAP 实跑 CI（C2）** | 每日定时与手动触发实跑 7 份核心脚本（含去 `metadata` 数值比对 `certificates/*.json`）+ 14 份扩展矩阵 + 负向测试 + 证书产物上传 |

---

## 一键复现与核验

需安装 [elan](https://github.com/leanprover/elan)（自动匹配 `leanprover/lean4:v4.16.0`）与 Python **3.11+**（全部脚本与认证器在 **Python 3.11+** 下均可完整运行，外部复核实测 `Python 3.11 + numpy 2.3.5` 全量通过；**锁版本基线环境为 Python 3.12**，对应 [`cap_certifiers/requirements-lock.txt`](cap_certifiers/requirements-lock.txt) 中的 `mpmath==1.3.0`, `numpy==2.5.4`, `scipy==1.18.1`, `sympy==1.14.0`，本地实测 `Python 3.14.7` on Windows 11 `AMD64 / x86_64`，CI 定时实跑 `ubuntu-latest x86_64` + `Python 3.12`）。

### 1. 核验 Layer 2（Mathlib 4.16.0 分析定义、区间/Krawczyk 桥与 Part II Comparator）

```bash
cd mathlib_formalization
lake exe cache get
lake build
```

预期结果：零错误、零警告，[`SolutionSpecCheck.lean`](mathlib_formalization/PompeiuMathlib/SolutionSpecCheck.lean) 全部 **102 条强类型保真检查**（**1 条 Part I `Target_FiniteMeasurePompeiu` [全维 `∀ d : ℕ`，最轻测度论目标] + 101 条 Part II 定理/桥**）与 **175 条 `#print axioms`** 通过（仅依赖标准 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`；注意其余 6 条 Part I 开放主命题尚无端到端证明项，由人工审读定义核验）。

### 2. 核验 Layer 1（Pure-`Init` 代数引理、条件推论与 `decide` 有理常数证书）

```bash
# 单文件一键编译（约 20 秒）
lean -DautoImplicit=false Pompeiu_Complete_Formalization.lean

# 模块化 Lake 构建（约 8 秒）
cd lean_formalization && lake build
```

### 3. 运行假设分类审计、JSON→Lean 证书同步与负向测试

```bash
python scripts/audit_lean_claims.py
python scripts/generate_lean_certificates.py --check
python scripts/verify_cap_pipeline.py
python tests/test_negative.py
```

### 4. 独立复算 Python `mpmath.iv` CAP 认证脚本

```bash
pip install -r cap_certifiers/requirements-lock.txt
# 例如复算 G5（含两次运行逐字节一致校验）、CAP-3 或 CAP-5 并输出 JSON 证书：
python cap_certifiers/g5_spectral_floors_verify.py --cert-out certificates/g5_certificate.json
python cap_certifiers/cap3_d10_rigorous_certifier.py --cert-out certificates/cap3_certificate.json
python cap_certifiers/cap5_convex_2d_rigorous_certifier.py --cert-out certificates/cap5_certificate.json
```

---

## 双层 Lean 4 核验清单摘要

### Layer 2（Mathlib 4.16.0 — 34 个模块，真 `ℝ`/`ℂ`/PDE/S2/S3/S4，零假设夹带）

| 模块 | 证明/陈述内容 | 性质 |
|---|---|---|
| `PompeiuMathlib.CoreDefinitions` | `Euc d`, `IsBoundedDomain`, `IsC2Domain`, `CongruentToBall`, `RigidMotion`, `HasPompeiuProperty`, `InWeightedLp`, `HasPositiveFiniteMeasurePompeiuProperty`, `HasFractalBoundary`, `laplacian`, `IsSchifferOverdetermined`（采用内蕴 `HasFDerivWithinAt u 0 (closure Ω) x` 封堵边界跳变漏洞）, `SymmetryGroup`, `HasTrivialSymmetry`, `conformalCurvature`, `IsStrictlyConvexConformalBoundary`；严证 `RigidMotion.image_ball`、`RigidMotion.exists_reflection`、`id_conformal_gives_ball`、`laplacian_const`、`laplacian_add`、`schiffer_solution_nonconstant`、`real_ordered_field_bridge` | 真实 Mathlib 定义与零夹带引理 |
| `PompeiuMathlib.IntervalArithmetic` | `RatInterval` 及 `add / neg / sub / mul / invPos / divPos / absUpper / subsetBool` 在真 `ℝ` 上的包容性定理 | 零 `sorry` 真 `ℝ` 区间算术 |
| `PompeiuMathlib.GeneratedCertificates` | 由 `scripts/generate_lean_certificates.py` 从 `certificates/*.json` 自动生成的 CAP-3 / CAP-5 / F3 / G5 / G5-$d4d5$ / CAP-7($D_1$) / CAP-7($D_1$)-$\mathcal{M}_0(2)$ 共 7 份机生有理区间常量与 `norm_num` 检验（含 SHA-256 哈希绑定，消除重复手抄） | 零手抄机生证书层 |
| `PompeiuMathlib.KrawczykAndCurvatureBridge` | `krawczyk_1d_unique_zero`、`banach_ball_radii_polynomial_existence`、`conformal_curvature_pos_of_interval_cert`、`cap5_d182_curvature_bridge_cert`（直接引用 `GeneratedCertificates`）、`chiral_asymmetry_open_ball_bridge` | 零 `sorry` CAP 基础数值↔几何桥 |
| `PompeiuMathlib.S2BesselAndSturm` | **E1-1（16 条定理）**：实 Bessel 级数 `besselJ n x`、`continuous_besselJ`、几何尾项误差界、`exists_besselJ0_first_zero`（$j_{0,1}\in(2.40,2.41)$）、`exists_besselJ1_first_zero`（$j_{1,1}\in(3.83,3.84)$）与经典 Sturm 比较定理 `sturm_comparison_zero` | 零 `sorry` S2 特殊函数与振荡库 |
| `PompeiuMathlib.S2GreenAndSpectral` | **E1-2/3/4（15 条定理）**：1D Green 第一/二恒等式、欧氏平面波 Helmholtz 方程 `cos_wave_helmholtz`、`RigidMotion.measurePreserving`、正向 Pompeiu 见证 `schiffer_implies_not_pompeiu_of_green`（同步升级为内蕴 `HasFDerivWithinAt`）、特征函数正交性、正基态符号唯一性与 1D Rellich `rellich_1d_zero_of_l2_oscillation` | 零 `sorry` S2 PDE 与谱分析库 |
| `PompeiuMathlib.S2AnalyticBifurcation` | **E1-5/6/7（14 条定理）**：Noshiro–Warschawski 全局单叶定理 `noshiro_warschawski_injOn`、闭盘级数支配单叶推论、复多项式解析性与导数、1D Crandall–Rabinowitz 横截变号分支、以及 Brown–Schreiber–Taylor `fourier_sphere_zero_implies_not_pompeiu` | 零 `sorry` S2 复分析与 Fourier 库 |
| `PompeiuMathlib.S3SchurAndBanachCAP` | **E2-1/2（23 条定理）**：Neumann 级数近似逆与显式逆算子范数界、任意实 Banach 空间 2×2 分块算子 Schur 补可逆定理 `block_schur_invertible_of_tail_bound`、全 Banach 空间 Fréchet 导数半径多项式唯一零点定理 `banach_radii_polynomial_unique_zero`、对称 Gershgorin SPD、Weyl 乘性谱隙稳定与 Bessel 几何尾项界 | 零 `sorry` S3 无穷维 CAP 核心引擎 |
| `PompeiuMathlib.S3CAP3AndCAP5Bridge` | **E2-1/3/4**：机生 CAP-3 全 8 扇区 Weyl 隔离桥（中点版与保守外向端点版）与区间分块 Schur 桥；机生 CAP-5 Banach 半径多项式实例化；无条件证毕机生截断共形映射 `cap5TruncatedPhi_strictly_convex : IsStrictlyConvexConformalBoundary cap5TruncatedPhi (29 / 100)` 与非线性性 | 零 `sorry` S3 机生证书↔几何/谱闭环桥 |
| `PompeiuMathlib.S4Target6MeasurePompeiu` | **S4 首个 Part I 主目标攻克**：全维 $d\ge 2$ 无条件证毕 **Target 6 `target6_finite_measure_pompeiu`**；并经全纯射线恒等定理、Fourier 卷积乘积与 Lévy 唯一性无条件证毕**有号 $L^1(\mathbb{R}^d)$ 普适庞佩乌定理**（`signed_l1_universal_pompeiu_ae`）与**有号有限 Borel 测度庞佩乌定理**（`finite_measure_eq_of_pompeiu_eq`，定理 B2a.1 完整有号版） | 零 `sorry` Part I Target 6 与 B2a.1 |
| `PompeiuMathlib.S4ConformalGeometryAndGreen` | **S4 共形几何与 `Target 3 → Target 1`**：证毕近恒等共形映射的 `IsC2Domain` 与边界对应（对机生 `cap5TruncatedDomain` 无条件证毕 Target 3 五项条件中的四项）、精确二维共形拉普拉斯拉回 `laplacian_comp_conformal`、Fubini+FTC 单位圆盘与共形域 `SatisfiesGreenSecondId` 以及**无条件 `target3_implies_target1`** | 零 `sorry` S4 共形 PDE 与目标归约 |
| `PompeiuMathlib.S4WeightedBanachAndDiskWitness` | **S4 加权代数与 2D 圆盘见证（46 条定理）**：构造完备加权卷积 Banach 代数 `WeightedL1 ν`（`norm_cauchyMul_le` + 闭盘解析 `evalSeries_analyticOnNhd_closedBall`）；经无奇点整函数径向 Bessel 级数 `j0Sq(k²‖x‖²)` 无条件证毕 2D 单位圆盘完整 `IsC2Domain` + `IsSchifferOverdetermined` + `¬ HasPompeiuProperty` 见证 | 零 `sorry` S4 加权 Banach 代数与 2D 见证 |
| `PompeiuMathlib.S4ConvexGreenAndHighDimWitness` | **S4 全维凸域 Green 与 3D 球见证（27 条定理）**：利用 Fubini + 凸域一维截面区间，在任意维数 $d\ge 1$ 无条件证毕 `convex_satisfiesGreenSecondId` 与 Target 5 正向 `target5_forward_convex`（`Schiffer ⇒ ¬Pompeiu`）；证毕全维单位球 `unitBall_isC2Domain`（$d\ge 2$）及基于整函数 `sincSq`（$k_3\in(4.49,4.50)$）的 3D 单位球完整 Schiffer + 非庞佩乌见证 | 零 `sorry` S4 全维凸域 Target 5 正向与 3D 见证 |
| `PompeiuMathlib.S4DiskPolynomialInverseLaplacian` | **S4 圆盘多项式逆算子 `K₀` 与共形推前等价（51 条定理）**：参照 Colbrook–Stepaniants (`2608.01579`) 与 Dunkl–Xu (2014)，证毕圆盘多项式精确拉普拉斯公式 `laplacian_diskModeRe`、$(1-\|x\|^2)^2$ 双零边界拟设、调和正交充要条件 `invLapK0Re_zero_trace_iff_harmonic_orthogonal`、有界平滑逆算子 `kRadCLM`/`k0CLM : WeightedL1 ν →L[ℂ] WeightedL1 ν` 及双向共形等价 `conformal_schiffer_iff_disk_weighted_helmholtz` | 零 `sorry` S4 圆盘多项式算子层 |
| `PompeiuMathlib.S4Target5FourierAndSmoothEquiv` | **S4 Target 5 光滑等价、非凸切片 Green 与 Fourier–Helmholtz 链（24 条定理）**：经 `ContDiffBump` 径向磨光无条件证毕 $C(\mathbb{R}^d)\iff C^\infty(\mathbb{R}^d)$ 庞佩乌等价 `hasPompeiuProperty_iff_smooth`（闭合 B4）；建立非凸有限区间切片域 `HasFiniteIntervalSlices`（含圆环域 `annulus`）全维 Green 第二恒等式与 `target5_forward_finiteSlice`；证毕 Schiffer $\iff$ 非齐次零迹 Helmholtz 等价、`schiffer_implies_fourierChar_sphere_zero` 及 `IsC2Domain` 上光滑商逆推桥梁 `fourier_division_gives_schiffer_of_c2Domain` | 零 `sorry` S4 Target 5 双向桥梁 |
| `PompeiuMathlib.S4Target7FractalAndFatBoundary` | **S4 Target 7 胖边界、次调和非退化与 Jones `dimH` 平坦度桥（16 条定理）**：无条件证毕 **Theorem G7.1** 胖边界 Lebesgue 密度排斥 `fat_boundary_contradiction`、**Theorem G7.2** 次调和二次非退化 `subharmonic_quadratic_nondegeneracy`（含尖锐常数版）、**Theorem G7.3a** 直接在 Mathlib 原生 `dimH` 上建立 Jones $\beta_\infty$ 维数–平坦定理 `dimH_le_pred_of_everywhere_asymptotically_flat` 与完整 Target 7 前半段 `hasFractalBoundary_implies_exists_nonflat_point`，以及 **Theorem G7.3b** 实空间锥正性超调和屏障 `cone_positivity_barrier_from_pde` | 零 `sorry` S4 Target 7 G7.1–G7.3b |
| `PompeiuMathlib.S4Target4ChiralAndSymmetry` | **S4 Target 4 无条件严格凸零对称手性域与 $C^1$ 稳定性（28 条定理）**：分类二维线性等距群、证毕复矩对称破缺判据 `hasTrivialSymmetry_of_moments`；经显式手性共形多项式 $\Phi(z)=z+\frac{1}{100}z^4+\frac{i}{100}z^6$（精确算出 $M_1=0, M_3=\pi/100, M_5=-i\pi/100$）无条件证毕 `exists_chiral_c2_strictly_convex_nonball_domain`（闭合 Target 4 全部几何与 $\operatorname{Sym}(\Omega)=\{I\}$ 子句）及 $C^1$ 开球摄动稳定性 `chiralDomain_conformal_perturbation_stability` | 零 `sorry` S4 Target 4 几何与零对称 |
| `PompeiuMathlib.S4Target123RadiiPolynomialPipeline` | **S4 Targets 1–3 半径多项式端到端统一归约管线（28 条定理）**：证毕 `target3_implies_target2_and_target1`、`WeightedL1 ν` 闭盘一阶/二阶导数范数界与球内严格凸/$C^2$/非球保持、端到端主归约定理 `targets_1_2_3_of_weightedL1_radii_polynomial`（及对径 4 点特化版），并在核内无条件实证 `WeightedL1 (11/10)` + `k0CLM` + `cauchyMul` 非线性收缩定点模型 `verified_model_weightedL1_k0_contraction` | 零 `sorry` S4 Targets 1–3 主归约 |
| `PompeiuMathlib.S4GeneralGreenAndTarget2To1` | **S4 任意有界开域 Green 恒等式、Target 5 全正向与 Target 2/4 ⇒ 1（10 条定理）**：经一维开集可数不相交区间分解与端点 Lipschitz 极限，去掉全部凸性/有限切片/边界正则限制，全维无条件证毕 `open_bounded_satisfiesGreenSecondId`、`isC2Domain_satisfiesGreenSecondId`、**Part I Target 5 全部正向 `target5_forward_isC2Domain`**、`open_bounded_schiffer_implies_fourierChar_sphere_zero` 及无条件 **`target2_implies_target1`** 与 **`target4_implies_target2_and_target1`** | 零 `sorry` S4 Target 5 全正向与总归约 |
| `PompeiuMathlib.S4DiskHarmonicProjectionAndOperator` | **S4 圆盘 `WeightedL1` 微分算子与零 `hdecode` 端到端主归约（31 条定理）**：构造有界复微分算子 `derivWeightedCLM`（$\|\cdot\|\le \frac{1}{\nu-\nu'}$）、圆盘双零拟设移位算子 `ansatzShift` 与精确逐项拉普拉斯公式，彻底消除 `hdecode` 抽象层证毕 `targets_1_2_3_of_disk_ansatz_radii_polynomial`（及对径 4 点版），并核内实证 `concretePolyAnsatz` 与 `j0Sq` 逐模态 Helmholtz 恒等式 | 零 `sorry` S4 零 `hdecode` 圆盘算子层 |
| `PompeiuMathlib.S4Target7FreeBoundaryAndBlowup` | **S4 Target 7 CKS 自由边界缩放、半空间爆破与单假设闭环（26 条定理）**：证毕二次缩放 `fbRescale`（`laplacian_fbRescale`、`inhomogeneousHelmholtz_fbRescale`、`isFlatAt_rescaleSet_iff`）、CKS 全局半空间二次爆破解 `halfSpaceModel`（全局 $C^1$、半空间 $\Delta w=-1$、处处零平坦度缺陷）、一致爆破极限下的非退化保持、Weiss 二级齐次 Euler 恒等式及单假设闭环 `target7_of_cks_everywhere_asymptotic_flatness` | 零 `sorry` S4 Target 7 CKS 爆破层 |
| `PompeiuMathlib.S4HighDimSpectralAndPohozaev` | **S4 全维 Pohozaev 质量恒等式 G1.1、相似缩放守恒与加权 $L^p_\alpha$ 庞佩乌定理（25 条定理）**：建立任意有界开域坐标散度定理与内切球梯度边界衰减；全维无条件证毕专著定理 **G1.1**（`schiffer_integral_eq_zero`、`schiffer_pohozaev_mass_identity` $\int_\Omega u^2=\frac{d}{2}\operatorname{Vol}(\Omega)$、`schiffer_exact_rayleigh_norm_energy`、`schiffer_exists_point_sq_ge_half_dim`）及相似缩放守恒 $\mu\operatorname{Vol}(\Omega)^{2/d}$；并证毕全维加权 $L^p_\alpha(\mathbb{R}^d)$ 普适庞佩乌定理 `weighted_lp_universal_pompeiu_ae`（定理 B2a.1） | 零 `sorry` S4 Pohozaev G1.1 & B2a.1 |
| `PompeiuMathlib.S4Target5ComplexLaplaceAndWilliams` | **S4 Target 5 复 Fourier–Laplace 变换、Paley–Wiener 界与 Williams 实正性（19 条定理）**：证毕复化变换 `fourierLaplaceChar` 的 Paley–Wiener 指数型增长界与全纯切片；无条件证毕 **Williams (1976) 复特征值实正性定理** `williams_complex_helmholtz_gives_real_schiffer`（任意复 $\mu\in\mathbb{C}$ 必有 $\operatorname{Im}\mu=0\land\operatorname{Re}\mu>0$）、复球面零点定理 `open_bounded_schiffer_implies_fourierLaplace_zero` 及 `IsC2Domain` 复 Fourier 除法单假设闭环 | 零 `sorry` S4 Target 5 Williams 实正性 |
| `PompeiuMathlib.S4Target7C2FlatnessAndLiouville` | **S4 Target 7 `IsC2Boundary` 平坦/零测度定理与 CKS 半空间唯一性（25 条定理）**：全维 $d\ge 2$ 无条件证毕 `IsC2Boundary` 处处渐近平坦、`dimH (frontier Ω) ≤ d - 1`、`¬ HasFractalBoundary Ω` 与 `volume (frontier Ω) = 0`；证毕拉普拉斯算子全 $O(d)$ 正交不变性、奇反射刚性、CKS 半空间唯一性与分形边界无平坦子列极限定理 | 零 `sorry` S4 Target 7 $C^2$–`dimH` 与唯一性 |
| `PompeiuMathlib.S4CAP3ConcreteMatrixAndBlockSchur` | **S4 CAP-3 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补核内实证（26 条定理）**：建立有理区间矩阵 `RatMatInterval`、行和算子范数包容与有限矩阵 Neumann 近似逆认证；将有限矩阵块 `(Fin N → ℝ)` 与无穷维 `WeightedL1 ν`（含真实 `k0CLM`）耦合进 `block_schur_invertible_of_tail_bound`，无条件核内实证 4×4 矩阵（及 $\pm 10^{-4}$ 区间族）× `WeightedL1 (11/10)` 无穷尾块可逆（$\|M^{-1}\|\le 6/5$）并串联 CAP-3 `0+` 机生证书与 Bessel 尾项界 | 零 `sorry` S4 CAP-3 区间矩阵×无穷尾块 |
| `PompeiuMathlib.S4CubicSchifferOperatorAndZ2` | **S4 三次 Schiffer 算子、圆盘实模乘积与精确 $DF/Z_2$（29 条定理）**：证毕圆盘实模乘积公式 `diskModeRe_mul_diskModeRe` 与共形雅可比精确级数展开；在 `WeightedL1 ν × WeightedL1 ν × ℝ` 上构造真实三次 Schiffer 映射 `schifferCubicMap`、证毕精确 Fréchet 导数 `hasFDerivAt_schifferCubicMap` 与闭式 Lipschitz 界 `opNorm_schifferCubicDF_sub_le`，并核内无条件实证耦合三次收缩定点 `verified_concrete_cubic_schiffer_contraction` | 零 `sorry` S4 三次 Schiffer 算子与 $Z_2$ |
| `PompeiuMathlib.S4RigidityAndNonexistence` | **S4 全维超长方体与非球椭球无 Schiffer 刚性（26 条定理）**：对一切维数 $d \ge 2$ 无条件证毕 `hyperrectangle_no_schiffer`（Fubini 乘积公式 + 不可数角）与 `ellipsoid_no_schiffer`（球面 Fourier 径向性 + 对角伸缩 + 整函数射线恒等定理，含 `IsC2Domain` 与 `¬CongruentToBall`）；证毕普适梯度-体积下界、振荡下界 $> 1$ 及不同特征值 $L^2$ 正交性 | 零 `sorry` S4 全维长方体与椭球刚性 |
| `PompeiuMathlib.S4AllDimBallWitness` | **S4 全维 $d \ge 2$ 单位球超球贝塞尔 Schiffer 与非庞佩乌统一见证（35 条定理）**：构造无奇点全维超球贝塞尔幂级数 `hypersphericalBesselSq d t`（统一 $d=2$ 之 `j0Sq` 与 $d=3$ 之 `sincSq`），以 Sturm 比较证正零点存在性、以加权 Lyapunov 能量单调性证非零性，对一切 $d \ge 2$ 统一证毕 `unitBall_allDim_schiffer_and_not_pompeiu` 与 `unitBall_allDim_target5_both_sides` | 零 `sorry` S4 全维单位球统一见证 |
| `PompeiuMathlib.S4SpectralFloorsD4D5AndD1` | **S4 $d=4,5$ 无凸性闭合与 $D_1/C_2$ 谱下界定理（31 条定理）**：无条件证毕 $d=5$ $SO(3)_{\mathrm{irred}}$ 精确 SOS 恒等式与正定性 `d5_so3_irred_rotational_sos`、$d=4$ $S^1_{p,q}$ 真实 `fderiv` 4D 笛卡尔权降恒等式 `d4_s1pq_weight_drop_identity`（及严格能量降与 $SU(2)_L$ 轨道 Gram）、2D $D_1$ 轴临界点、全维 $C_2$ 原点临界点及 3D $D_1$ 奇扇区 Courant 维数上界 `courant_odd_sector_finrank_le_one` | 零 `sorry` S4 G5.2/G5.3 谱地板核验 |
| `PompeiuMathlib.S4NoetherBorderedAndD1Symmetry` | **S4 全维定理 G3.4 Noether 增边消去与精确 `Sym(Ω)=D₁`（21 条定理）**：在任意维数 $d$ 下基于真实 `fderiv`/`laplacian` 无条件证毕 Killing 场无散与交换律、点态 Noether 散度恒等式 `noether_pointwise_divergence_identity` 及 $m\times m$ 增边 Lagrange 乘子自动消去 `noether_bordered_elimination_allDim`（含 $1\times 1$ 与 $3\times 3$ 特化）；无条件证毕互素复矩强制 $\operatorname{Sym}(\Omega)=D_1$（含 $(12,17)$ CAP-7($D_1$) 特化 `cap7_d1_exact_symmetry_12_17`） | 零 `sorry` S4 G3.4 & 精确 $D_1$ 对称 |
| `PompeiuMathlib.S4CornerObstructionAndWeissMonotonicity` | **S4 全维 Williams–Sakai 角点/多胞体排斥与 Weiss 单调性（47 条定理）**：在一切 $d\ge 2$ 下证毕凸角点、2D 非平角、标准 $d$-单形与简单多胞体顶点无 $C^2$ Schiffer 刚性（`no_schiffer_convex_with_corner`、`simplex_no_schiffer_smooth_at_vertex`、`simple_polytope_vertex_no_schiffer`）；证毕 Weiss 边界修正能量精确径向导数与非负单调性被积式及无符号二维极坐标 ODE 2-齐次半空间唯一分类 `cks_2homog_halfSpace_classification_2d` | 零 `sorry` S4 角点排斥 & Weiss 单调性 |
| `PompeiuMathlib.S4Target5FourierInversionAndBifurcation` | **S4 Target 5 傅里叶反演桥、Banach Lyapunov–Schmidt 约化与全阶 Bessel ODE/交错（22 条定理）**：借 Mathlib 原生傅里叶反演自动消去反演假设证毕 `target5_reverse_of_fourier_quotient_c2Domain`；证毕一般实 Banach 空间隐函数收缩与完整 Lyapunov–Schmidt 约化 `banach_lyapunov_schmidt_reduction`；证毕全阶 Bessel ODE `besselJ_ode`、三项递推与双向经典零点交错定理 | 零 `sorry` S4 Target 5 逆推 & S2 分岔/Bessel |
| `PompeiuMathlib.ChallengeSpecs` | Part I：7 条主命题本体（**Target 6 全维 `∀ d : ℕ` 已无条件证毕 [最轻测度论目标]**；Targets 1–5, 7 **尚无端到端证明项**）；Part II：101 条已证引理与 S2/S3/S4 定理规格 | 无夹带挑战规格 |
| `PompeiuMathlib.SolutionSpecCheck` | **102 条强类型定义等价比对器（1 条 Part I Target 6 + 101 条 Part II）+ 175 条 `#print axioms` 审计**（其余 6 条未证 Part I 目标由人工审读定义核验） | Statement-Fidelity Comparator |

### Layer 1（Pure-`Init` — 128 条 `#print axioms` 声明精确三分类）

| 分类 | 条数 | 说明 |
|---|---:|---|
| **Class A**（纯代数 / 组合 / 有序域 / 抽象不动点） | **42** | 自包含无黑箱假设（含加权 Cauchy–Schwarz、Banach 不动点、6 行椭球 SOS、Heron 分解、矩形 `44/35`、3-adic 递推等） |
| **Class B**（条件结构推论） | **52** | 显式标注所依赖的外部解析前提或 `structure` 字段（Rellich、Green、Bourget、Pohozaev、Rohleder、Filonov、CKS 等） |
| **Class C**（`decide` 整数 / 有理常数证书） | **34** | 对 `cap_certifiers/*.py` 导出的通分整数/有理不等式执行零公理 `decide` 核验 |

完整逐条明细与每个 `structure` 字段的审计结论见 [`documentation/THEOREM_ASSUMPTION_AUDIT.md`](documentation/THEOREM_ASSUMPTION_AUDIT.md) 与 [`audit/theorem_audit.json`](audit/theorem_audit.json)。

---

## 诚实界定的后续开放形式化路线（S2 深化与 S4 端到端）

- **S2 深化（高维重型 PDE/数论定理，月级 / 万行级）**：已在 `S2BesselAndSturm`、`S2GreenAndSpectral`、`S2AnalyticBifurcation` 与 `S4Target5FourierInversionAndBifurcation` 建成涵盖全阶 Bessel ODE/三项递推/零点交错与一般实 Banach 空间完整 Lyapunov–Schmidt 约化的核心基础库；仍待形式化的高维核心包括一般 `IsC2Domain` 上的高维双层位势跳跃、高维 Rellich 唯一性、高维 Courant 结域定理、Siegel（1929）Bourget 证明、Kinderlehrer–Nirenberg 实解析正则性与 Paley–Wiener–Chevalley 除法。
- **S4（端到端主定理闭环，月级以上 / 工业级）**：已在 S3 与 S4 二十三模块中打通 `Target 6` 全维 `∀ d : ℕ` 端到端证毕（注：属最轻测度论覆盖推论；同时证毕有号有限测度/有号 $L^1$/加权 $L^p_\alpha$ 庞佩乌定理）、全维有界开域与 `IsC2Domain` 的 `Target 5` 全正向 + 复 Fourier–Laplace Paley–Wiener 界 + Williams 实正性 + Mathlib 原生傅里叶反演商式逆推桥、`Target 2/4 ⇒ Target 1`、全维 Pohozaev 质量恒等式 G1.1、全维定理 G3.4 欧氏 Noether 增边消去与精确 `Sym(Ω)=D_1`、全维长方体/非球椭球/凸角点/单形与简单多胞体无 Schiffer 刚性、全维 $d\ge 2$ 单位球统一见证、$d=4,5/D_1/C_2$ 谱地板定理、三次 Schiffer 算子精确 $DF/Z_2$、零 `hdecode` 圆盘半径多项式主归约与 4×4 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补核内实证、`Target 4` 严格凸零对称手性域几何，以及 `Target 7` `IsC2Boundary ⇒ dimH≤d-1 ∧ volume=0` + G7.1–G7.3b + Weiss 径向单调性与无符号 2D 半空间分类 + CKS 单假设闭环；剩余四道真实壁垒为工业级 301 阶实数矩阵内核展开（Targets 1–3）、完全手性 $\operatorname{Sym}=\{I\}$ 开放数学 CAP-7（Target 4）、分布 Paley–Wiener–Schwartz/Hörmander $\bar\partial$/Calderón–Zygmund（Target 5 逆向）与 CKS 2000 自由边界爆破正则性本体（Target 7 `hCKS`）。

## 许可证

本项目遵循 [MIT License](LICENSE) 开源（`mathlib_formalization/` 依赖的 Mathlib 4 遵循其上游 Apache 2.0 许可）。
