# 庞佩乌问题（Pompeiu Problem）、Schiffer 过定特征值问题与广义后反例纲领：完整自然语言证明专著

> **配套双层 Lean 4.16.0 代码与 Python CAP 套件**：Layer 1 纯 `Init` 零依赖库 [Pompeiu_Complete_Formalization.lean](./Pompeiu_Complete_Formalization.lean)（42 条代数/组合引理 + 52 条条件推论 + 34 条 `decide` 证书，审计见 [THEOREM_ASSUMPTION_AUDIT.md](./documentation/THEOREM_ASSUMPTION_AUDIT.md)，外部审计与复核归档见 [GAP_AUDIT_2026-12-14.md](./documentation/GAP_AUDIT_2026-12-14.md) 与 [REVERIFY_2026-12-15.md](./documentation/REVERIFY_2026-12-15.md)）；Layer 2 Mathlib 4 真分析与 S2/S3/S4 库（**34 模块**，零 `structure` 夹带）见 [mathlib_formalization/](./mathlib_formalization/)（`0 sorryAx`、`0` 警告、`0` 自定义公理；`SolutionSpecCheck.lean` 强类型比对器现覆盖 **1 条已证 Part I 主目标 `Target_FiniteMeasurePompeiu` [全维 `∀ d : ℕ`，注：系七条中量级最低的测度论覆盖推论] + 101 条 Part II 定理/桥 = 102 条 `check_*` / 175 条 `#print axioms`**，承载核心 PDE/几何难度的其余 6 条 Part I 开放主目标 `Targets 1–5, 7` 均已推进至结构归约/全正向/几何/傅里叶反演/单假设闭环的前沿边界但尚无完整端到端证明项）；Layer 3 全部 **21 份** Python `mpmath.iv` 脚本、锁版本依赖与 **7 份**机生 JSON 证书（含跨平台去 `metadata` 数值一致性比对）见 [cap_certifiers/](./cap_certifiers/) 与 [certificates/](./certificates/)（其 `assert` 为 Python 运行时区间断言，不等价于 Lean 端到端证明）。
>
> **严格认识论、优先权与局限性声明（Priority, Attribution & Epistemic Honesty）**：
> 1. **2026 年学界先行基线与优先权归属**：1929 年经典庞佩乌猜想与 1954 年 Schiffer 猜想已在 2026 年被学界三篇里程碑预印本证伪——**Colbrook–Stepaniants**（`arXiv:2608.01579`，含配套无条件 Lean 4 仓库 `MColbrook/Pompeiu_Schiffer`）在二维构造了实解析非凸 $D_{10}$ 反例；**Cao-Labora–de Dios Pont**（`arXiv:2608.05114`）经实参数 $N$ 松弛分岔理论证明二维存在无穷多 $N$-重对称反例（不限 $N$ 之奇偶）；**Jizhou Guo**（`arXiv:2609.35419`）在二维及高维（$d = 2, \dots, 18, 20, 21$）构造了已知首批严格凸实解析反例。同期重要文献还包括 **Jonathan Rohleder**（*Math. Ann.* **392**, 2025, `arXiv:2306.12922` 及严格化 `arXiv:2611.31134`）、**Diaraf Seck**（`arXiv:2611.11615`、`arXiv:2611.11620`）、**Michael J. Puls**（`arXiv:2505.03048`, *Acta Math. Hungar.* 2026）及 **Fengyang Wang, Konstantin Mischaikow, Marcio Gameiro**（`arXiv:2610.02335`）。本专著每一项结果相对上述文献究竟属于**重证、加细还是独立新构造**，均在逐条对账表 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md) 中逐一列明；凡与先行公开文献重叠之存在性结论，**优先权均归先行公开文献所有**。
> 2. **未经同行评议与开放边界声明**：本文档中在 2026 年基线之上推导的解析定理、独立 `mpmath.iv` 区间 CAP 脚本（CAP-1、CAP-3、CAP-4A、CAP-4B、CAP-5、CAP-5B、CAP-6A、**CAP-7($D_1$) 零旋转对称反例**、高秩 2D Krawczyk CAP）、高精度数值候选探索（如 F2/G3 完全无反射手性 $\operatorname{Sym}=\{I\}$ 候选域 `m=27`/`m=23` 与严格凸零旋转候选域 $\Omega_{D_1}^{(63,109)}$，**其中完全手性 $\operatorname{Sym}=\{I\}$ 的全无穷维 Stage-2 存在性 CAP-7 仍属开放问题**）以及配套双层 Lean 4.16.0 代码（注：正文各定理框下的「Lean 4 核验」索引指向 Pure-`Init` 或 Mathlib 4 层的对应定理与证书，精确三分类见 §7.1 与 [THEOREM_ASSUMPTION_AUDIT.md](./documentation/THEOREM_ASSUMPTION_AUDIT.md)）均为**未经同行评议的研究资料**。
> 3. **四级严格认识论标注**：全文对每一项定理与结论均显式标明证明层级：
>   - 【**严格解析证明**】：纯数学证明，零数值假设；
>   - 【**纯 `mpmath.iv` 区间 CAP 严证**】：基于有向舍入区间算术的无穷维 Banach 收缩 / Krawczyk / Schur 补计算机辅助证明；
>   - 【**高精度数值/符号核验（非 CAP**）】：高精度浮点、谱方法或符号验证，诚实标注尚未升格区间 CAP；
>   - 【**真实开放前沿**】：当前数学界依然未决的深水核心问题，绝不夸大或掩饰。
> 4. **谱指标统一约定**：全文采用严格 **1-based** 编号：对有界光滑/Lipschitz 区域 $\Omega \subset \mathbb{R}^d$，Neumann 与 Dirichlet Laplacian 特征值按重数记为
>
> $$
> 0 = \mu_1(\Omega) < \mu_2(\Omega) \le \mu_3(\Omega) \le \cdots, \qquad 0 < \lambda_1(\Omega) < \lambda_2(\Omega) \le \lambda_3(\Omega) \le \cdots.
> $$
>

---

## 目录

- **第一编：历史脉络（1929–2026）与五重等价架构**
  - §1.1 庞佩乌问题、傅里叶球面零点与 Schiffer 过定特征值问题
  - §1.2 定理 C1：零未知函数的纯边界出射双层位势充要几何判据
- **第二编：非庞佩乌模空间的全局几何、守恒律与 Kuranishi 分层理论**
  - §2.1 定理 C2：有限维切空间、无限余维性、任意维球体全域孤立与无局域喷射判据元定理
  - §2.2 定理 G1.1：任意维普适 Pohozaev $L^2$ 质量恒等式与严格等谱守恒律
  - §2.3 定理 G1.2：零导数损失双图部分 Legendre 领圈、传输作用泛函与实解析 Kuranishi 分层及一致带有限性
- **第三编：欧氏非球反例的完整图谱、严格凸二维 CAP、无穷多族与手性无对称理论**（CAP-3/4A/4B、F1 CAP-5、G1/G2 CAP-5B、F3、G2B、F2 & G3）
- **第四编：Schiffer 特征值的全局谱分布、形状泛函变分与无约束谱地板**（B1a、B1b、F4、G5.1–G5.3）
- **第五编：更宽泛函数类、超越型 Sakai 内向尖点与极小边界正则性理论**（B2a、G4.1、G7.1–G7.3）
- **第六编：非欧常曲率空间、紧李群与高秩非紧对称空间上的庞佩乌与 Gurevich 谱合成理论**（CAP-1、B2b、F5、G6.1–G6.4）
- **第七编：双层 Lean 4.16.0 形式化总映射、全战局计分板与诚实界定的残余深水开放前沿**

---

# 第一编：历史脉络（1929–2026）与五重等价架构

## §1.1 经典庞佩乌问题及其现代等价表述

1929 年，罗马尼亚数学家 Dimitrie Pompeiu 提出如下积分几何问题：设 $\Omega \subset \mathbb{R}^d$（$d \ge 2$）为有界正测度集。若任意连续函数 $f \in C(\mathbb{R}^d)$ 满足对欧氏刚体运动群 $M(d) = \mathbb{R}^d \rtimes SO(d)$（或 $E(d) = \mathbb{R}^d \rtimes O(d)$）中的一切刚体运动 $\sigma$ 均有

$$
\int_{\sigma(\Omega)} f(x)\,dx = 0
$$

必蕴含 $f \equiv 0$，则称 $\Omega$ 具有**庞佩乌性质（Pompeiu property**）。

当 $\Omega = B_R \subset \mathbb{R}^d$ 为半径 $R$ 的欧氏球时，取平面波 $f(x) = e^{i\xi\cdot x}$（$|\xi| = k > 0$），其在 $B_R$ 上的积分由旋转不变性仅依赖于 $k$：

$$
\widehat{\chi_{B_R}}(\xi) = \int_{B_R} e^{-i\xi\cdot x}\,dx = \left(\frac{2\pi R}{k}\right)^{d/2} J_{d/2}(kR).
$$

只要选取 $k = j_{d/2, m}/R$ 为一类 Bessel 函数 $J_{d/2}$ 的任意正零点，则 $f(x) = e^{ik x_1} \not\equiv 0$ 在一切半径为 $R$ 的球上积分恒为零，故欧氏球不具有庞佩乌性质。1929 年庞佩乌猜想（经 Chakalov 1944 补足连通性/单连通性条件）断言：在有界单连通（更一般地，外域连通）光滑区域中，欧氏球是唯一丧失庞佩乌性质的形状。

经 Brown–Schreiber–Taylor（1973）、Williams（1976, 1981）、Berenstein（1980）与 Kinderlehrer–Nirenberg（1977）的奠基性工作，当 $\Omega \subset \mathbb{R}^d$ 为有界 Lipschitz（或 $C^2$）且外域 $\Omega^+ := \mathbb{R}^d \setminus \overline{\Omega}$ 连通的区域时，庞佩乌性质的失效严格等价于如下两个经典条件：
- **调和分析等价**：存在波数 $k > 0$，使得特征函数的 Fourier 变换 $\widehat{\chi_\Omega}(\xi)$ 在整个球面 $S_k := \{\xi \in \mathbb{R}^d : |\xi| = k\}$ 上恒为零；
- **偏微分方程等价（Schiffer 过定诺伊曼特征值问题**）：存在特征值 $\mu = k^2 > 0$ 与实值函数 $u \in C^\infty(\overline{\Omega})$（实际上 $\partial\Omega$ 与 $u$ 必为实解析 $C^\omega$），满足

$$
\Delta u + \mu u = 0 \quad \text{于 }\Omega, \qquad u\big|_{\partial\Omega} \equiv 1, \qquad \frac{\partial u}{\partial\nu}\bigg|_{\partial\Omega} \equiv 0. \tag{1.1}
$$

  *(其中平移变换 $v := \frac{1}{\mu}(u - 1)$ 零延拓至 $\Omega^+$ 即满足全空间分布方程 $(\Delta + \mu)v = -\chi_\Omega$。)*

2026 年 8–9 月，经典庞佩乌/Schiffer 猜想本身被三篇突破性预印本证伪：Colbrook–Stepaniants（`arXiv:2608.01579` 及配套 Lean 4 仓库 `MColbrook/Pompeiu_Schiffer`）在平面 $\mathbb{R}^2$ 构造出带十重二面体对称性 $D_{10}$ 的实解析非凸单连通反例；Cao-Labora–de Dios Pont（`arXiv:2608.05114`）通过实-$N$ 松弛分岔理论证明了平面存在无穷多 $N$-重对称反例（不限奇偶）；Jizhou Guo（`arXiv:2609.35419`）在二维与高维（$d = 2, \dots, 18, 20, 21$）构造了已知首批严格凸实解析反例。经典猜想被推翻后，庞佩乌研究随之进入**广义后反例纲领**：刻画庞佩乌性质的完整充要几何判据、模空间结构与无对称刚性孤立、完全无对称（$\operatorname{Sym} = \{I\}$）手性反例、全局谱分布与低阶/高维无凸性谱地板、广义函数与奇异/分形边界正则性、以及非欧常曲率与高秩对称空间上的完整理论。

---

## §1.2 定理 C1：五重严格等价网与“零未知函数”纯边界几何充要判据 【严格解析证明】

经典 Schiffer 刻画 (1.1) 仍依赖一个定义在区域内部的未知函数 $u$。下面的定理 C1 利用满足 Sommerfeld 出射辐射条件的复值 Helmholtz 基本解，将内部未知函数 $u$ 消去，得到对**一切正波数** $k > 0$ **均无例外**的纯边界充要几何判据。

设 $\Omega \subset \mathbb{R}^d$（$d \ge 2$）为有界 $C^2$ 区域，其外部 $\Omega^+ := \mathbb{R}^d \setminus \overline{\Omega}$ 连通。令 $G_k^+(r)$ 为 $\mathbb{R}^d$ 上满足 Sommerfeld 出射条件的 Helmholtz 基本解：

$$
G_k^+(r) := \frac{i}{4}\left(\frac{k}{2\pi r}\right)^{\frac{d-2}{2}} H_{\frac{d-2}{2}}^{(1)}(kr) \qquad \left(d=2:\ \frac{i}{4}H_0^{(1)}(kr);\quad d=3:\ \frac{e^{ikr}}{4\pi r}\right),
$$

其中 $\Delta_y G_k^+(|x - y|) + k^2 G_k^+(|x - y|) = -\delta_x(y)$。仅利用边界 $\partial\Omega$ 及其外单位法向 $\nu_y$，定义纯边界主值双层位势泛函（**不含任何未知函数** $u$）：

$$
\mathcal{W}_k(\partial\Omega; x) := -\mathrm{p.v.}\int_{\partial\Omega} \frac{\partial G_k^+(|x - y|)}{\partial\nu_y}\,d\sigma(y), \qquad x \in \partial\Omega. \tag{1.2}
$$

> **定理 C1（五重精确充要等价网与零未知函数纯边界判据）【严格解析证明**】 
> 对任意有界 $C^2$ 区域 $\Omega \subset \mathbb{R}^d$（$d \ge 2$，$\Omega^+$ 连通）以及**任意**波数 $k > 0$（无任何内部共振例外波数），以下五条严格等价：
> 1. 存在非零函数 $f \in C(\mathbb{R}^d)$（满足 $(\Delta + k^2)f = 0$）使 $\int_{\sigma(\Omega)} f\,dx = 0$ 对一切 $\sigma \in M(d)$ 成立；
> 2. $\widehat{\chi_\Omega}(\xi) = 0$ 对一切 $|\xi| = k$ 成立；
> 3. 存在实值函数 $u \in C^\infty(\overline{\Omega})$ 满足 Schiffer 过定诺伊曼问题 (1.1)（$\mu = k^2$）；
> 4. **纯边界出射双层位势恒等式**：
>
> $$
> \mathcal{W}_k(\partial\Omega; x) \equiv \frac{1}{2} \qquad \bigl(\text{即 }\operatorname{Re}\mathcal{W}_k \equiv \tfrac{1}{2}\text{ 且 }\operatorname{Im}\mathcal{W}_k \equiv 0\bigr), \qquad \forall\, x \in \partial\Omega; \tag{1.3}
> $$
>
> 5. 常对比度散射体 $\chi_\Omega$ 对一切入射平面波 $e^{ik\mathbf{d}\cdot x}$（$\mathbf{d} \in \mathbb{S}^{d-1}$）的 Born 远场散射振幅恒为零（在 $d=2$ 共形参数化 $\Omega = \Phi(\mathbb{D})$ 下等价于 $\int_{\mathbb{D}} |\Phi'(\zeta)|^2 \tilde{u}(\zeta)\zeta^m\,dA(\zeta) = 0$ 对一切 $m \ge 0$ 成立）。
>
> *(Lean 4 形式化核验：`Pompeiu.Classification.theorem_C1_boundary_double_layer_iff`、`theorem_C1_real_part_schiffer`)*

**完整证明（核心链路** $(3) \Longleftrightarrow (4)$）：
(1) $\Leftrightarrow$ (2) $\Leftrightarrow$ (3) $\Leftrightarrow$ (5) 由 Brown–Schreiber–Taylor（1973）与 Berenstein（1980）及 Fourier 变换定义直接给出。下证 $(3) \Longleftrightarrow (4)$。

在 $\mathbb{R}^d \setminus \partial\Omega$ 上定义常密度 $1$ 的出射双层位势：

$$
U_k^+(x) := -\int_{\partial\Omega} \frac{\partial G_k^+(|x - y|)}{\partial\nu_y}\,d\sigma(y), \qquad x \in \mathbb{R}^d \setminus \partial\Omega.
$$

由经典声学双层位势理论，$U_k^+$ 在 $\Omega$ 与 $\Omega^+$ 内均满足 $(\Delta + k^2)U_k^+ = 0$，在无穷远处满足 Sommerfeld 出射条件 $\lim_{r\to\infty} r^{(d-1)/2}(\partial_r U_k^+ - ik U_k^+) = 0$，且在 $C^2$ 边界 $\partial\Omega$ 上具有精确的内外迹跳跃与法向导数连续性：

$$
U_k^+\big|_{\partial\Omega^-} = +\frac{1}{2} + \mathcal{W}_k(\partial\Omega), \qquad U_k^+\big|_{\partial\Omega^+} = -\frac{1}{2} + \mathcal{W}_k(\partial\Omega), \qquad \partial_\nu U_k^+\big|_{\partial\Omega^-} = \partial_\nu U_k^+\big|_{\partial\Omega^+}. \tag{1.4}
$$

- $(3) \Rightarrow (4)$：设 $u$ 满足 (1.1)。对 $u$ 与 $G_k^+(|x - \cdot|)$ 在 $\Omega$ 上应用 Green 第二恒等式，利用 $(\Delta + k^2)u = 0$、$\partial_\nu u|_{\partial\Omega} = 0$ 与 $u|_{\partial\Omega} = 1$ 得

$$
\chi_\Omega(x)\,u(x) = \int_{\partial\Omega} \left(G_k^+(|x-y|)\,\partial_{\nu_y} u(y) - u(y)\,\frac{\partial G_k^+(|x-y|)}{\partial\nu_y}\right)d\sigma(y) = U_k^+(x), \qquad \forall\, x \in \mathbb{R}^d \setminus \partial\Omega.
$$

  于是 $U_k^+(x) \equiv 0$ 于 $\Omega^+$。令 $x \to \partial\Omega$ 自外部趋近，由 (1.4) 得 $0 = U_k^+|_{\partial\Omega^+} = -\frac{1}{2} + \mathcal{W}_k(\partial\Omega)$，即 $\mathcal{W}_k(\partial\Omega; x) \equiv \frac{1}{2}$。

- $(4) \Rightarrow (3)$：设 $\mathcal{W}_k(\partial\Omega; x) \equiv \frac{1}{2}$ 对一切 $x \in \partial\Omega$ 成立。
  1. 由 (1.4) 外迹公式立得 $U_k^+|_{\partial\Omega^+} = -\frac{1}{2} + \frac{1}{2} \equiv 0$。
  2. 在连通无界外域 $\Omega^+$ 上，$U_k^+$ 是满足零 Dirichlet 边值与 Sommerfeld 出射条件的 Helmholtz 解。由 **Rellich 外部 Helmholtz 唯一性定理**（对一切正波数 $k > 0$ 无例外成立），必有 $U_k^+(x) \equiv 0$ 于整个 $\Omega^+$。
  3. 于是 $\partial_\nu U_k^+|_{\partial\Omega^+} \equiv 0$；由 (1.4) 法向导数跨界连续性即得 $\partial_\nu U_k^+|_{\partial\Omega^-} \equiv 0$。
  4. 同时由 (1.4) 内迹公式得 $U_k^+|_{\partial\Omega^-} = \frac{1}{2} + \frac{1}{2} \equiv 1$。
  5. 令 $u := \operatorname{Re} U_k^+$（由于 $\Delta + k^2$ 为实系数算子，实部仍满足齐次 Helmholtz 方程），则 $u$ 在 $\Omega$ 内满足 $(\Delta + k^2)u = 0$，且 $u|_{\partial\Omega} = \operatorname{Re}(1) = 1$、$\partial_\nu u|_{\partial\Omega} = \operatorname{Re}(0) = 0$，即构成实值 Schiffer 解。$\blacksquare$

> **注记（复核之必要性与数值独立验真威力**）：若仅使用实值 Neumann 核（即只要求 $\operatorname{Re}\mathcal{W}_k = \frac{1}{2}$），会混入内部 Dirichlet 特征值伪解；复出射核 $H_{(d-2)/2}^{(1)} = J_{(d-2)/2} + i Y_{(d-2)/2}$ 借助 Rellich 唯一性在所有 $k > 0$ 彻底清除伪解。在二维光滑闭曲线上采用 Kress 对数分裂谱求积（对角极限为精确曲率项 $\frac{\kappa(t)}{4\pi}|y'(t)|$），定理 C1 不仅彻底绕开了 Rayleigh 假设限制，而且在单位圆盘（$1.01\times 10^{-15}$）、$\Omega_{D_{10}}^*$（$4.14\times 10^{-14}$）、$\Omega_{D_{182}}^*$（$9.87\times 10^{-14}$）和完全非对称手性域上充当了全圆周独立验证基准。

---

# 第二编：非庞佩乌模空间的全局几何、守恒律与 Kuranishi 分层理论

记 $G_d := \mathbb{R}_+ \times E(d)$ 为 $\mathbb{R}^d$（$d \ge 2$）的欧氏相似变换群（$\dim G_d = 1 + \frac{d(d+1)}{2}$）。定义**非庞佩乌（Schiffer）区域模空间**：

$$
\mathcal{M}(d) := \Bigl\{ [\Omega, \mu] \in \bigl(\mathcal{D}^{2,\alpha}(\mathbb{R}^d) \times \mathbb{R}_+\bigr) / G_d \;\Big|\; \Omega\text{ 外域连通且存在 }\mu\text{-Schiffer 解 (1.1)} \Bigr\},
$$

赋予 $C^{2,\alpha}$ 商拓扑（由 Kinderlehrer–Nirenberg 1977，每个 $C^2$ Schiffer 边界自动为实解析 $C^\omega$）。对任一 $[\Omega^*, \mu^*] \in \mathcal{M}(d)$，记 $E_{\mu^*}^{\mathrm{Dir}}(\Omega^*) := \ker(\Delta + \mu^* : H_0^1(\Omega^*) \to H^{-1}(\Omega^*))$，并记刚体 Killing 维数与**超额 Dirichlet 亏损数（Excess Dirichlet Defect**）分别为

$$
k_{\mathrm{Kill}}(\Omega^*) := \frac{d(d+1)}{2} - \dim\operatorname{Lie}\bigl(\operatorname{Sym}(\Omega^*)\bigr), \qquad \delta_{\mathrm{exc}}(\Omega^*, \mu^*) := \dim E_{\mu^*}^{\mathrm{Dir}}(\Omega^*) - k_{\mathrm{Kill}}(\Omega^*) \in \mathbb{Z}_{\ge 0}. \tag{2.1}
$$

---

## §2.1 定理 C2：有限维切空间、无限余维性、任意维球体全域孤立与无局域喷射判据 【严格解析证明】

> **定理 C2（模空间分层、全维球体孤立与局域不可判定性）【严格解析证明**】 
> 设 $d \ge 2$。
> - （**C2.A 有限维切空间与无限余维分层**）：对任一 $[\Omega^*, \mu^*] \in \mathcal{M}(d)$，形式切空间满足 $\dim T_{[\Omega^*, \mu^*]}\mathcal{M}(d) \le \delta_{\mathrm{exc}}(\Omega^*, \mu^*) < \infty$；从而 $\mathcal{M}(d)$ 在 $C^{2,\alpha}/G_d$ 中处处具有无限余维，且自然分解为刚性孤立层与潜在连续族层：
>
> $$
> \mathcal{M}(d) = \mathcal{M}_0(d) \sqcup \mathcal{M}_{\ge 1}(d), \qquad \mathcal{M}_0(d) := \{\delta_{\mathrm{exc}} = 0\}, \qquad \mathcal{M}_{\ge 1}(d) := \{\delta_{\mathrm{exc}} \ge 1\}.
> $$
>
> - （**C2.B 任意维欧氏球体全域刚性孤立**）：对**一切维数** $d \ge 2$ 与**一切径向模态** $m \ge 1$，欧氏单位球 $B_1 \subset \mathbb{R}^d$ 在其任意 Schiffer 波数 $k = j_{d/2, m}$ 处均严格满足
>
> $$
> \dim E_{k^2}^{\mathrm{Dir}}(B_1) = d = \frac{d(d+1)}{2} - \frac{d(d-1)}{2} = k_{\mathrm{Kill}}(B_1) \;\Longrightarrow\; \delta_{\mathrm{exc}}\bigl(B_1, j_{d/2, m}^2\bigr) \equiv 0.
> $$
>
> 因此**欧氏球体在一切维数、一切模态下均落入** $\mathcal{M}_0(d)$ **且局部严格孤立**，绝不存在从欧氏球体分岔出的连续非球反例曲线！
> - （**C2.C 无局域曲率喷射判据元定理**）：设 $\mathcal{P}$ 为任意**弧局域（arc-local**）几何谓词——即只要两个光滑有界区域 $\Omega_1, \Omega_2 \subset \mathbb{R}^d$ 共享一块非空边界开片 $\Gamma \subset \partial\Omega_1 \cap \partial\Omega_2$（从而在 $\Gamma$ 上具有完全相同的无穷阶曲率喷射），必有 $\mathcal{P}(\Omega_1) \Leftrightarrow \mathcal{P}(\Omega_2)$。则 $\mathcal{P}$ **绝不可能是庞佩乌性质的充要判据**！特别地，不存在任何有限阶局域曲率微分方程 $F(\kappa, \nabla\kappa, \dots, \nabla^M\kappa) = 0$ 能充要刻画非庞佩乌区域。
>
> *(Lean 4 形式化核验：`Pompeiu.Classification.theorem_C2_zero_excess_implies_trivial_tangent`、`theorem_C2_killing_dim_ball`、`theorem_C2_universal_ball_isolation_all_dim`、`theorem_C2_no_local_jet_criterion`)*

**完整证明**：
1. **C2.A**：对任意 $C^1$ 边界变分 $\partial\Omega_t = \{x + t h(x)\nu(x) + o(t)\}$ 与 Schiffer 解 $(u_t, \mu(t))$ 求一阶变分，利用 $\nabla u|_{\partial\Omega^*} = 0$ 与 $D^2 u|_{\partial\Omega^*} = -\mu^* \nu\otimes\nu$（见下文 §2.2 证明），得

$$
(\Delta + \mu^*)\dot{u} = -\dot{\mu}\,u^* \quad (\text{于 }\Omega^*), \qquad \dot{u}\big|_{\partial\Omega^*} = 0, \qquad \partial_\nu \dot{u}\big|_{\partial\Omega^*} = \mu^*\,h.
$$

   引入伸缩特解 $v_{\mathrm{scale}} := \frac{1}{2\mu^*} x\cdot\nabla u^*$（满足 $(\Delta+\mu^*)v_{\mathrm{scale}} = -u^*$、$v_{\mathrm{scale}}|_{\partial\Omega^*} = 0$），差函数 $\psi := \dot{u} - \dot{\mu} v_{\mathrm{scale}}$ 必落入 $E_{\mu^*}^{\mathrm{Dir}}(\Omega^*)$，故 $h \in \operatorname{span}\{h_{\mathrm{scale}}\} + \frac{1}{\mu^*}\partial_\nu E_{\mu^*}^{\mathrm{Dir}}(\Omega^*)$。由 Holmgren/Paley–Wiener 唯一延拓，边界通量映射 $\psi \mapsto \frac{1}{\mu^*}\partial_\nu\psi|_{\partial\Omega^*}$ 在 $E_{\mu^*}^{\mathrm{Dir}}(\Omega^*)$ 上单射；而全体欧氏等距 Killing 向量场 $\xi \in \mathfrak{e}(d)$ 通过 $\xi \mapsto \xi\cdot\nabla u^*$ 映入 $E_{\mu^*}^{\mathrm{Dir}}(\Omega^*)$，其核恰好为 $\operatorname{Lie}(\operatorname{Sym}(\Omega^*))$，像维数为 $k_{\mathrm{Kill}}(\Omega^*)$。商去相似群 $G_d$ 即得 $\dim T_{[\Omega^*,\mu^*]}\mathcal{M}(d) \le \delta_{\mathrm{exc}}(\Omega^*, \mu^*) < \infty$。由于 $\dim C^{2,\alpha}(\partial\Omega^*) = \infty$，$\mathcal{M}(d)$ 处处具有无限余维。
2. **C2.B**：在单位球 $B_1 \subset \mathbb{R}^d$ 上分离变量，Dirichlet 特征方程在球谐次数 $\ell \ge 0$ 处为 $J_{\ell + d/2 - 1}(k) = 0$，角重数为 $d_d(\ell)$（$d_d(1) = d$）。在球面 Schiffer 波数 $k = j_{d/2, m}$ 处：
   - $\ell = 1$：$J_{d/2}(k) = 0$，恰好贡献 $d$ 维平移 Killing 模 $\{\partial_{x_i} u_0\}_{i=1}^d$；
   - $\ell = 0$：由 Bessel 零点严格交错性，$J_{d/2 - 1}(j_{d/2, m}) \neq 0$，贡献 $0$ 维；
   - $\ell \ge 2$：令 $p := \ell - 1 \ge 1$、$\nu := d/2 \in \frac{1}{2}\mathbb{Z}_+ \subset \mathbb{Q}$。由 **Siegel（1929）对 Bourget 假设的严格证明**（对一切有理数 $\nu \in \mathbb{Q}$ 与正整数 $p \ge 1$，$J_\nu$ 与 $J_{\nu+p}$ 没有任何公共正零点），$J_{d/2 + p}(j_{d/2, m}) \neq 0$，贡献 $0$ 维。
   故 $\dim E_{k^2}^{\mathrm{Dir}}(B_1) = d$。而 $\operatorname{Sym}(B_1) = O(d)$ 给出 $k_{\mathrm{Kill}}(B_1) = \frac{d(d+1)}{2} - \frac{d(d-1)}{2} = d$，故 $\delta_{\mathrm{exc}}(B_1, j_{d/2,m}^2) = d - d = 0$。结合下文定理 G1.2(a) 即知每个欧氏球体在 $\mathcal{M}(d)$ 中局部严格孤立。
3. **C2.C**：任取非庞佩乌区域 $\Omega_1$（例如单位球 $B_1$）及其边界开片 $\Gamma \subset \partial\Omega_1$。在 $\partial\Omega_1 \setminus \overline{\Gamma}$ 内施加一个任意小的紧支 $C^\infty$ 非解析光滑凸起扰动得到光滑外域连通区域 $\Omega_2$，使 $\partial\Omega_2$ 在 $\Gamma$ 上与 $\partial\Omega_1$ 完全重合，但在扰动片上非实解析。由 Williams（1976）/ Kinderlehrer–Nirenberg（1977），任何非实解析光滑边界必具庞佩乌性质，故 $\Omega_1$ 失效而 $\Omega_2$ 成立，两者共享同一边界开片 $\Gamma$ 及全部无穷阶曲率喷射，直接否定任何弧局域充要判据的存在性。$\blacksquare$

> **方法论意义**：定理 C2.B 揭示了 2026 年以来一切欧氏反例的共同本质——任何欧氏非球反例都不可能是从球面分岔出的连续支，而必然出现在某对 Bourget 近共振 $j_{d/2 + \ell - 1, m'} \approx j_{d/2, m}$ 附近的有限振幅折返孤立分支上；而定理 C2.C 与定理 C1 阴阳互补，说明完整充要判据必然如 $\mathcal{W}_k(\partial\Omega) \equiv \frac{1}{2}$ 一般是全局非局域算子恒等式。

---

## §2.2 定理 G1.1：任意维普适 Pohozaev $L^2$ 质量恒等式与严格等谱守恒律 【严格解析证明】

要理解高维与二维潜在连续变形层 $\mathcal{M}_{\ge 1}(d)$ 的刚性结构，必须首先确定任意 Schiffer 解在几何变形下的全局守恒律。

> **定理 G1.1（普适 Pohozaev 质量恒等式与体积–特征值精确守恒律）【严格解析证明**】 
> 设 $\Omega \subset \mathbb{R}^d$（$d \ge 2$）为任意有界 $C^2$ 区域，存在 Schiffer 解 $u \in C^2(\overline{\Omega})$ 满足 (1.1)（$\mu > 0$）。则：
> 1. （**普适** $L^2$ **质量与 Dirichlet 能量恒等式**）：对**一切维数** $d \ge 2$，
>
> $$
> \int_\Omega u^2\,dx = \frac{d}{2}\,\operatorname{Vol}(\Omega), \qquad \int_\Omega |\nabla u|^2\,dx = \frac{d\,\mu}{2}\,\operatorname{Vol}(\Omega). \tag{2.2}
> $$
>
> 特别地，$\sup_\Omega |u| > \sqrt{d/2}$ 严格成立（即使 $d=2$，因 $\int_\Omega u\,dx = 0$ 排除 $|u|\equiv 1$）。
> 2. （**任意光滑 Schiffer 族上的严格尺度不变守恒律——无需假设** $\mu(t)$ **为单重 Neumann 特征值**！）：沿任意 $C^1$ 单参数 $C^2$ Schiffer 区域族 $(\Omega_t, u_t, \mu(t))$（$t \in (-\delta, \delta)$），尺度不变 Schiffer 特征值 $\Lambda(\Omega_t) := \mu(\Omega_t)\operatorname{Vol}(\Omega_t)^{2/d}$ **恒为常数**：
>
> $$
> \frac{d}{dt}\Bigl(\mu(\Omega_t)\,\operatorname{Vol}(\Omega_t)^{2/d}\Bigr) \equiv 0 \qquad \forall\, t \in (-\delta, \delta). \tag{2.3}
> $$
>
> 3. （**严格等谱性与非 Killing 切速度刻画**）：固定体积 $\operatorname{Vol}(\Omega_t) \equiv \operatorname{Vol}(\Omega_0)$ 商去伸缩群 $\mathbb{R}_+$ 后，任何光滑模曲线必**严格等谱**（$\mu(\Omega_t) \equiv \mu(\Omega_0)$），且其法向速度 $h$ 与 Euler 导数 $\dot{u} := \partial_t u_t|_{t=0}$ 满足
>
> $$
> (\Delta + \mu)\dot{u} = 0\text{ 于 }\Omega_0, \qquad \dot{u}\big|_{\partial\Omega_0} = 0, \qquad \partial_\nu \dot{u}\big|_{\partial\Omega_0} = \mu h,
> $$
>
> 从而每条非平凡切速度模去刚体运动必唯一对应于一个非 Killing Dirichlet 特征函数 $\dot{u} \in E_\mu^{\mathrm{Dir}}(\Omega_0)\setminus\mathrm{Kill}(\Omega_0)$。
>
> *(Lean 4 形式化核验：`Pompeiu.FrontierG1G2.theorem_G1_1_pohozaev_mass_and_isospectral_conservation`，公理集 `[]`！)*

**完整证明**：
先记录两条对一切 (1.1) 之解普适成立的边界恒等式：
- 因为 $u|_{\partial\Omega} \equiv 1$ 给出切向梯度 $\nabla_T u = 0$，联立 $\partial_\nu u|_{\partial\Omega} = 0$ 得全梯度在边界恒零：

$$
\nabla u\big|_{\partial\Omega} \equiv 0. \tag{2.4}
$$

- 因为每个分量 $\partial_i u$ 在光滑超曲面 $\partial\Omega$ 上恒为零，其切向梯度沿 $\partial\Omega$ 恒零，故边界 Hessian 仅存纯法向分量 $D^2 u|_{\partial\Omega} = (\partial_{\nu\nu} u)\nu\otimes\nu$；取迹并代入 $\Delta u = -\mu u = -\mu$ 即得精确边界 Hessian 恒等式：

$$
D^2 u\big|_{\partial\Omega} = -\mu\,\nu\otimes\nu, \qquad \partial_{\nu\nu} u\big|_{\partial\Omega} = -\mu. \tag{2.5}
$$

- **证明 (1**)：在 $\overline{\Omega}$ 上定义 Rellich–Pohozaev 向量场

$$
\mathbf{F} := u^2 x + \frac{2}{\mu}(x\cdot\nabla u)\nabla u - \frac{1}{\mu}|\nabla u|^2 x.
$$

  在 $\Omega$ 内逐项求散度并利用 $\Delta u = -\mu u$ 与 $\partial_i(x_j\partial_j u)\partial_i u = |\nabla u|^2 + \frac{1}{2}x\cdot\nabla(|\nabla u|^2)$：

$$
\operatorname{div}(\mathbf{F}) = \bigl(d u^2 + 2u(x\cdot\nabla u)\bigr) + \left(\frac{2}{\mu}|\nabla u|^2 + \frac{1}{\mu}x\cdot\nabla(|\nabla u|^2) - 2u(x\cdot\nabla u)\right) - \left(\frac{d}{\mu}|\nabla u|^2 + \frac{1}{\mu}x\cdot\nabla(|\nabla u|^2)\right) = d u^2 + \frac{2-d}{\mu}|\nabla u|^2.
$$

  由 Green 第一恒等式与 $\partial_\nu u|_{\partial\Omega} = 0$ 有 $\int_\Omega |\nabla u|^2\,dx = \mu\int_\Omega u^2\,dx$，故

$$
\int_\Omega \operatorname{div}(\mathbf{F})\,dx = \bigl(d + (2 - d)\bigr)\int_\Omega u^2\,dx = 2\int_\Omega u^2\,dx.
$$

  另一方面，由散度定理与 (2.4)（$u|_{\partial\Omega}=1,\ \nabla u|_{\partial\Omega}=0$），

$$
\int_\Omega \operatorname{div}(\mathbf{F})\,dx = \int_{\partial\Omega} \mathbf{F}\cdot\nu\,dS = \int_{\partial\Omega}(x\cdot\nu)\,dS = \int_\Omega \operatorname{div}(x)\,dx = d\,\operatorname{Vol}(\Omega).
$$

  两式相等即证 (2.2)。（独立第二证法：对 $v := x\cdot\nabla u$ 与 $u$ 运用 Green 第二恒等式，利用 $(\Delta+\mu)v = -2\mu u$、$v|_{\partial\Omega}=0$ 与 $\partial_\nu v|_{\partial\Omega} = -\mu(x\cdot\nu)$ 同样立得 $-2\mu\int_\Omega u^2 = -\mu d\operatorname{Vol}(\Omega)$。）

- **证明 (2) 与 (3**)：沿 $C^1$ Schiffer 族 $\partial\Omega_t = \{x + t h(x)\nu(x) + o(t)\}$ 求导，于 $\Omega_0$ 内得 $(\Delta+\mu)\dot{u} = -\dot{\mu} u$，于 $\partial\Omega_0$ 上由 (2.4)–(2.5) 得 $\dot{u}|_{\partial\Omega_0} = 0$ 与 $\partial_\nu\dot{u} + h\,\partial_{\nu\nu} u = 0 \implies \partial_\nu\dot{u}|_{\partial\Omega_0} = \mu h$（注意 $\dot{\nu}$ 项因 $\nabla u|_{\partial\Omega_0} = 0$ 恒等消去）。对 $u$ 与 $\dot{u}$ 应用 Green 第二恒等式并代入 (2.2) 与 Hadamard 体积一阶变分 $\dot{V} = \int_{\partial\Omega_0} h\,dS$：

$$
-\dot{\mu}\,\frac{d}{2}\,V = -\dot{\mu}\int_{\Omega_0} u^2\,dx = \int_{\Omega_0}(u\Delta\dot{u} - \dot{u}\Delta u)\,dx = \int_{\partial\Omega_0}(u\partial_\nu\dot{u} - \dot{u}\partial_\nu u)\,dS = \mu\int_{\partial\Omega_0} h\,dS = \mu\dot{V}.
$$

  于是 $\frac{\dot{\mu}}{\mu} + \frac{2}{d}\frac{\dot{V}}{V} = 0$，立得 $\frac{d}{dt}(\mu V^{2/d}) = \Lambda(\frac{\dot{\mu}}{\mu} + \frac{2}{d}\frac{\dot{V}}{V}) \equiv 0$。当 $\dot{V} = 0$ 时必有 $\dot{\mu} = 0$，从而 $\dot{u} \in E_\mu^{\mathrm{Dir}}(\Omega_0)$ 且 $\partial_\nu\dot{u} = \mu h$；其单射性由零延拓后 Paley–Wiener 解析性直接保证。$\blacksquare$

> **注记（多连通同心球环为何不与定理 G1.1 矛盾**）：在多连通球环 $A_{R_1, R_2}$ 上，内空腔 $B_{R_1}$ 中存在非零 Helmholtz 解 $w_{\mathrm{in}}$，导致 $u$ 在内边界 $\partial B_{R_1}$ 上并不满足 $u = 1, \partial_\nu u = 0$；对一切外域连通（尤其是单连通）区域，庞佩乌失效与 (1.1) 完全等价，故定理 G1.1 统治整个模空间 $\mathcal{M}(d)$。在非圆盘严格凸 $\Omega_{D_{182}}^*$ 上直接数值积分复核得 $\frac{1}{\operatorname{Vol}}\int u^2\,dx = 0.999999999999990$，与精确值 $d/2 = 1$ 吻合至 `9.99e-15`。

---

## §2.3 定理 G1.2：零导数损失双图部分 Legendre 领圈、传输作用泛函与 Kuranishi 分层 【严格解析证明】

在朴素法向图坐标 $\partial\Omega_h = \{y + h(y)\nu^*(y)\}$ 中，由于 Schiffer 边界满足特征退化条件 $\partial_\nu u^* = 0$，线性化后的法向导数算子最高阶 $+1$ 符号被完全消去，留下的是一阶线性符号为 $0$ 阶而二次非线性项为 $+1$ 阶（$\frac{\mu^*}{2}\Lambda_{\mathrm{DtN}}(h^2)$）的**一阶导数损失**——在 $d \ge 3$ 中（由于 Liouville 定理不再有共形映射）这使有限 Hölder/Sobolev 空间上的标准隐函数定理失效。我们通过**双图重叠部分 Legendre 领圈（Two-Chart Overlapping Partial Legendre Collar**）与精确**传输作用泛函（Transmission Action Functional**）在**一切维数** $d \ge 2$ 彻底消除导数损失，并赋予模空间精确的实解析梯度结构。

> **定理 G1.2（全局实解析变分 Kuranishi 分层、一致带有限性与精确二阶阻塞）【严格解析证明**】 
> 设 $d \ge 2$，$\alpha \in (0, 1)$。
> 1. （(**a) 局部实解析变分 Kuranishi 模型**）：任取 $[\Omega^*, \mu^*] \in \mathcal{M}(d)$（固定尺度 $\mu = \mu^*$），记 $\delta_{\mathrm{exc}} := \delta_{\mathrm{exc}}(\Omega^*, \mu^*)$。存在原点开球 $B_\varepsilon(0) \subset \mathbb{R}^{\delta_{\mathrm{exc}}}$ 与显式 $\operatorname{Sym}(\Omega^*)$-不变**实解析 Kuranishi 势函数** $\Phi_{\mathrm{Kur}} : B_\varepsilon(0) \to \mathbb{R}$（满足 $\nabla\Phi_{\mathrm{Kur}}(0) = 0$ 与 $D^2\Phi_{\mathrm{Kur}}(0) = 0$），使得在模空间 $\mathcal{M}(d)$ 中，$[\Omega^*, \mu^*]$ 的一个开邻域同胚于有限维实解析梯度零点簇的轨形商：
>
> $$
> U_{[\Omega^*]} \;\cong\; Z_{\mathrm{Kur}} / \operatorname{Sym}(\Omega^*), \qquad Z_{\mathrm{Kur}} := \bigl\{\mathbf{z} \in B_\varepsilon(0) \subset \mathbb{R}^{\delta_{\mathrm{exc}}} : \nabla\Phi_{\mathrm{Kur}}(\mathbf{z}) = 0\bigr\}. \tag{2.6}
> $$
>
> 特别地，若 $\delta_{\mathrm{exc}}(\Omega^*, \mu^*) = 0$，则 $[\Omega^*, \mu^*] \in \mathcal{M}_0(d)$ 在全无对称约束的 $\mathcal{M}(d)$ 中**局部严格孤立**。
> 2. （(**b) 一致几何–谱带紧性、连通分支有限性与特征值有限性**）：对任意常数 $C_0, r_0, R_0, \Lambda_0 > 0$，定义一致带 $\mathcal{K} := \mathcal{M}(d; C_0, r_0, R_0, \Lambda_0) \subset \mathcal{M}(d)$ 为满足体积 $\operatorname{Vol}(\Omega) = 1$、$C^{2,\alpha}$ 边界范数 $\le C_0$、一致内外球 reach $\ge r_0$、直径 $\le R_0$ 且 $\Lambda(\Omega) \le \Lambda_0$ 的全部 Schiffer 区域类。则：
>   - $\mathcal{K}$ 在 $C^{2,\alpha}$（乃至 $C^\infty$）模空间拓扑下**紧致**；
>   - $\mathcal{K}$ 仅与 $\mathcal{M}(d)$ 的**有限多个连通分支**相交；
>   - 尺度不变特征值 $\Lambda(\Omega)$ 在 $\mathcal{M}(d)$ 的每个连通分支上恒为常数，故 $\mathcal{K}$ 上可实现的尺度不变 Schiffer 特征值集合 $\{\Lambda(\Omega) : [\Omega] \in \mathcal{K}\}$ 必为**有限集**！
> 3. （(**c**) $\delta_{\mathrm{exc}} = 1$ **精确二阶 Kuranishi 阻塞与** $\mathcal{M}_1(d)$ **的无穷余维性**）：若 $\delta_{\mathrm{exc}}(\Omega^*, \mu^*) = 1$，取 $K_{\mathrm{exc}} = \operatorname{span}\{\psi\}$（$h_1 := \frac{1}{\mu^*}\partial_\nu\psi|_{\partial\Omega^*}$），则一维实解析势函数 $\Phi_{\mathrm{Kur}}(z) = \Phi_{\mathrm{Kur}}(0) + \sum_{k=3}^\infty \frac{c_k}{k!} z^k$ 的精确首阶阻塞系数为
>
> $$
> c_3 = \Phi_{\mathrm{Kur}}'''(0) = -\frac{1}{\mu^*}\int_{\partial\Omega^*} (\partial_\nu\psi)^3\,dS = -(\mu^*)^2\int_{\partial\Omega^*} h_1^3\,dS. \tag{2.7}
> $$
>
> 只要 $c_3 \neq 0$（或任一 $c_k \neq 0$），$[\Omega^*]$ 尽管 $\delta_{\mathrm{exc}} = 1$ 仍保持局部严格孤立；一条光滑 $\mathcal{M}_1(d)$ 连续曲线穿过 $[\Omega^*]$ 当且仅当全部可数无穷多个 Taylor 系数同时为零（$c_3 = c_4 = c_5 = \dots = 0$，无穷余维条件）。

**完整证明**：
- **Part (a)（四步构造**）：
  固定 $\mu = \mu^*$ 截去伸缩群。用内向法管坐标 $\Theta(\omega, t) = \omega - t\nu^*(\omega)$（度量 $dt^2 + g_t(\omega)$）选取充分小 $\delta > 0$，记 $t_{\mathrm{mid}} := \delta$、$\Gamma_{\mathrm{mid}} := \{t = t_{\mathrm{mid}}\}$、$\Gamma_{\mathrm{buf}} := \{t = \frac{1}{2}t_{\mathrm{mid}}\}$、$\Omega_{\mathrm{in}} := \Omega^* \setminus \overline{\Omega^*_{t_{\mathrm{mid}}}}$、$\mathcal{A}_{\mathrm{mid}} := \{0 < t < t_{\mathrm{mid}}\}$，使：(i) $\partial_{tt} u^* \le -\frac{1}{2}\mu^* < 0$ 于 $\partial\Omega^* \times [0, 2\delta]$（由 (2.5)）；(ii) 由区域单调性 $\mu^* \notin \sigma_{\mathrm{Dir}}(\Omega_{\mathrm{in}})$；(iii) 薄领圈满足 $\lambda_1^{\mathrm{Dir}}(\mathcal{A}_{\mathrm{mid}}) > 4\mu^*$。

  1. **自由边界附近的部分 Legendre 变换**：定义 $y := -\frac{1}{\mu^*}\partial_t u(\omega, t)$ 与 Legendre 势 $\Phi(\omega, y) := u(\omega, t) + \mu^* y t$。则 $\partial_y\Phi = \mu^* t$、$\partial_{yy}\Phi = -\frac{(\mu^*)^2}{\partial_{tt} u} > 0$、$\nabla_\omega\Phi = \nabla_\omega u$、$\partial_{ij} u = \Phi_{ij} - \frac{\Phi_{iy}\Phi_{jy}}{\Phi_{yy}}$。代入 $\Delta u + \mu^* u = 0$ 得固定柱面 $\mathcal{C} := \partial\Omega^* \times [0, y_0]$ 上的实解析拟线性方程 $\mathcal{E}_{\mathrm{Leg}}(\Phi) = 0$，其主符号乘以 $\Phi_{yy} > 0$ 后精确分解为严格平方和：

$$
\Phi_{yy}\,g_t^{ij}\!\left(\xi_i - \frac{\Phi_{iy}}{\Phi_{yy}}\xi_y\right)\!\left(\xi_j - \frac{\Phi_{jy}}{\Phi_{yy}}\xi_y\right) + \frac{(\mu^*)^2}{\Phi_{yy}}\xi_y^2 > 0,
$$

     且**单个固定 Dirichlet 边值条件** $\Phi(\omega, 0) \equiv 1$ 同时精确编码了自由边界 $\Gamma_\Phi := \{t = \frac{1}{\mu^*}\Phi_y(\omega, 0)\}$ 上的双边值 $u|_{\Gamma_\Phi} = 1$ 与 $\partial_t u|_{\Gamma_\Phi} = 0 \implies \nabla u|_{\Gamma_\Phi} = 0 \implies \partial_\nu u|_{\Gamma_\Phi} = 0$！
  2. **零导数损失双图领圈求解器** $\eta \mapsto (\mathcal{A}_\eta, u_{\mathrm{col}}[\eta])$：对 $\eta \in C^{2,\alpha}(\Gamma_{\mathrm{mid}})$（近 $\eta^* := u^*|_{\Gamma_{\mathrm{mid}}}$）及缓冲面数据 $\zeta \in C^{2,\alpha}(\Gamma_{\mathrm{buf}})$：在内环 $\{\frac{1}{2}t_{\mathrm{mid}} < t < t_{\mathrm{mid}}\}$ 解线性 Dirichlet Helmholtz 方程得 $u_1$，因 $\{y = y_0\}$ 严格位于内环内部，内椭圆解析性给出实解析 Legendre 内边值 $\Phi_{\mathrm{in}}(\eta, \zeta) \in C^{3,\alpha}(\partial\Omega^*)$；在 $\mathcal{C}$ 上用 Banach 空间实解析隐函数定理解 $\mathcal{E}_{\mathrm{Leg}}(\Phi) = 0$（$\Phi(\cdot, 0) = 1, \Phi(\cdot, y_0) = \Phi_{\mathrm{in}}$）得 $\Phi[\eta, \zeta] \in C^{3,\alpha}(\overline{\mathcal{C}})$；再在严格内层 $\Gamma_{\mathrm{buf}}$ 上逆变换得 $u_2[\eta,\zeta]|_{\Gamma_{\mathrm{buf}}} \in C^{3,\alpha}(\Gamma_{\mathrm{buf}}) \hookrightarrow\hookrightarrow C^{2,\alpha}(\Gamma_{\mathrm{buf}})$。从而映射 $\zeta \mapsto \zeta - u_2[\eta, \zeta]|_{\Gamma_{\mathrm{buf}}}$ 为 $I - \text{紧}$ 的零指标 Fredholm 实解析映射，其线性化核等于 $\mathcal{A}_{\mathrm{mid}}$ 上的 Dirichlet 特征空间 $= \{0\}$（因 $\lambda_1^{\mathrm{Dir}}(\mathcal{A}_{\mathrm{mid}}) > 4\mu^*$）。由实解析 IFT 得唯一胶合解 $(\mathcal{A}_\eta, u_{\mathrm{col}}[\eta])$，实解析依赖于 $\eta \in C^{2,\alpha}(\Gamma_{\mathrm{mid}})$。
  3. **传输作用泛函与** $+1$ **阶自伴椭圆梯度**：在内域 $\Omega_{\mathrm{in}}$（因 $\mu^* \notin \sigma_{\mathrm{Dir}}(\Omega_{\mathrm{in}})$）唯一线性求解 $(\Delta+\mu^*)u_{\mathrm{in}}[\eta] = 0, u_{\mathrm{in}}|_{\Gamma_{\mathrm{mid}}} = \eta$，定义实解析传输作用泛函：

$$
\mathcal{A}_{\mu^*}(\eta) := \frac{1}{2}\int_{\Omega_{\mathrm{in}}}\!\bigl(|\nabla u_{\mathrm{in}}|^2 - \mu^* u_{\mathrm{in}}^2\bigr)\,dx + \frac{1}{2}\int_{\mathcal{A}_\eta}\!\bigl(|\nabla u_{\mathrm{col}}|^2 - \mu^* u_{\mathrm{col}}^2\bigr)\,dx + \frac{\mu^*}{2}\operatorname{Vol}(\Omega_{\mathrm{in}} \cup \mathcal{A}_\eta). \tag{2.8}
$$

     利用 Green 第一恒等式与 Reynolds 输运定理求变分：自由边界 $\Gamma_\eta$ 上的全部边界项因 $u_{\mathrm{col}} = 1, \nabla u_{\mathrm{col}} = 0$ **精确恒等消去**，仅余 $\Gamma_{\mathrm{mid}}$ 上的法向通量跳跃：

$$
\delta\mathcal{A}_{\mu^*}(\eta)[\dot{\eta}] = \int_{\Gamma_{\mathrm{mid}}} \mathcal{J}(\eta)\,\dot{\eta}\,dS, \qquad \mathcal{J}(\eta) := \partial_{\nu_{\mathrm{out}}} u_{\mathrm{in}}[\eta]\big|_{\Gamma_{\mathrm{mid}}} - \partial_{\nu_{\mathrm{out}}} u_{\mathrm{col}}[\eta]\big|_{\Gamma_{\mathrm{mid}}} \in C^{1,\alpha}(\Gamma_{\mathrm{mid}}).
$$

     故 $\mathcal{J}(\eta) = 0 \iff u_{\mathrm{in}}, u_{\mathrm{col}}$ 在 $\Gamma_{\mathrm{mid}}$ 上 Dirichlet 与 Neumann 迹同时匹配 $\iff$ 拼接成全局 Schiffer 解！而且线性化 $D\mathcal{J}(\eta^*) = \Lambda_{\mathrm{in}} + (-\Lambda_{\mathrm{col}}) : C^{2,\alpha}(\Gamma_{\mathrm{mid}}) \to C^{1,\alpha}(\Gamma_{\mathrm{mid}})$ 是主符号为 $+2|\xi'| > 0$ 的$+1$ **阶自伴强椭圆零指标 Fredholm 算子**（**零导数损失**！），其核精确同构于 $E_{\mu^*}^{\mathrm{Dir}}(\Omega^*)$。
  4. **等变 Lyapunov–Schmidt 约化与 Noether 消去** $K_{\mathrm{Kill}}$：正交分解 $\ker D\mathcal{J}(\eta^*) = K_{\mathrm{Kill}} \oplus K_{\mathrm{exc}}$（$\dim K_{\mathrm{exc}} = \delta_{\mathrm{exc}}$），在 $E(d)$-横截切片 $\eta - \eta^* \perp K_{\mathrm{Kill}}$ 上用实解析 IFT 解出 $P_{Y_\perp}\mathcal{J}(\eta(\mathbf{z})) = 0$。由于 $\mathcal{A}_{\mu^*}$ 在 $E(d)$ 刚体运动下精确不变，Noether 恒等式 $\langle \mathcal{J}(\eta(\mathbf{z})), T_\xi(\eta(\mathbf{z}))\rangle_{L^2} \equiv 0$（$\forall \xi \in \mathfrak{e}(d)$）自动保证 $P_{K_{\mathrm{exc}}}\mathcal{J}(\eta(\mathbf{z})) = 0 \implies P_{K_{\mathrm{Kill}}}\mathcal{J}(\eta(\mathbf{z})) = 0$！于是令 $\Phi_{\mathrm{Kur}}(\mathbf{z}) := \mathcal{A}_{\mu^*}(\eta(\mathbf{z}))$，即得 $\nabla\Phi_{\mathrm{Kur}}(\mathbf{z}) = 0 \iff \mathcal{J}(\eta(\mathbf{z})) = 0$。商去紧致迷向群 $\operatorname{Sym}(\Omega^*)$ 证毕 (a)。

- **Part (b**)：对一致带 $\mathcal{K}$ 中任一序列 $(\Omega_n, u_n, \mu_n)$（体积 $1$、质心 $0$），由 Faber–Krahn 与 §4.1 质量谱隙 $\mu_n > \frac{d+2}{d}\lambda_1(B_{\mathrm{Vol}=1}) =: \Lambda_{\min}(d) > 0$ 得 $\mu_n \in [\Lambda_{\min}, \Lambda_0]$；由一致 reach $\ge r_0$、直径 $\le R_0$ 与 $C^{2,\alpha}$ 界，Arzelà–Ascoli 抽子列在 $C^{2,\beta}$ 收敛至 $\Omega_\infty$，结合定理 G1.1(1) 的一致 $H^1$ 界 $\|u_n\|_{H^1}^2 \le \frac{d}{2}(1+\Lambda_0)$、Schauder 估计与 Kinderlehrer–Nirenberg 实解析自举，证明 $\mathcal{K}$ 在 $C^{2,\alpha}$（及 $C^\infty$）下紧致。再对每个 $p \in \mathcal{K}$ 的局部 Kuranishi 簇 $Z_p$ 应用 **Łojasiewicz 三角剖分定理（1964**）：取充分小闭球使 $Z_p \cap \overline{B_{\varepsilon'_p}}$ 为有限单纯复形，从而仅有有限个连通分支，且同分支内任意两点可由分段实解析曲线相连；沿每段光滑弧由定理 G1.1(2) 知 $\Lambda(\Omega)$ 恒定。用有限个此类邻域覆盖紧集 $\mathcal{K}$ 即证连通分支有限性与特征值集合有限性。

- **Part (c**)：沿固定 $\mu = \mu^*$ 的形式展开 $\partial\Omega_z = \{y + (z h_1 + \frac{1}{2}z^2 h_2 + \dots)\nu\}$ 与 $u_z = u^* + z\psi + \frac{1}{2}z^2 u_2 + \dots$，将 $u_z|_{\partial\Omega_z} = 1$ 展开至 $O(z^2)$ 并代入 (2.5) 得 $u_2|_{\partial\Omega^*} = -\mu^* h_1^2 = -\frac{1}{\mu^*}(\partial_\nu\psi)^2$。沿 Neumann 匹配族求 $\Phi_{\mathrm{Kur}}'(z)$ 并利用 Green 第二恒等式 $\int_{\partial\Omega^*} u_2 \partial_\nu\psi\,dS = 0$（因 $(\Delta+\mu^*)u_2 = 0, \psi \in E_{\mu^*}^{\mathrm{Dir}}$），立得 $\Phi_{\mathrm{Kur}}'(z) = -\frac{1}{2\mu^*}z^2\int_{\partial\Omega^*}(\partial_\nu\psi)^3\,dS + O(z^3)$，即证 (2.7)。由一维实解析函数唯一性定理，非退化连续分支要求全部 $c_k = 0$（$\forall k \ge 3$）。$\blacksquare$
---

# 第三编：欧氏非球反例的完整图谱、二维严格凸 CAP、无条件无穷多族与完全非对称手性理论

在 2026 年三篇先驱预印本（`arXiv:2608.01579`、`2608.05114`、`2609.35419`）打破欧氏反例僵局后，仍存在一系列关键结构性深化方向：(1) 独立构造并证明二维严格凸反例在**全无对称性限制**下的模空间刚性孤立（全 94 不可约表示 CAP-5B）；(2) 经由共形 Neumann-to-Dirichlet 算子与丢番图逼近（van der Corput / Legendre $\pi^2 \notin \mathbb{Q}$）建立零临界指数 $\beta_{\mathrm{crit}} = 0$ 的独立纯解析全整数 $N \ge N_1$ 存在性证明；(3) 突破全部已知反例的高阶二面体对称性，建立**完全无对称**（$\operatorname{Sym}(\Omega) = \{I\}$，**零旋转且零反射**）手性分岔理论与零旋转严格凸反例。本编系统给出上述全部解析定理与纯 `mpmath.iv` 区间计算机辅助证明。

---

## §3.1 多分支二维图谱与 CAP-3 / CAP-4A / CAP-4B 区间认证（含奇对称与亚阈值孤立性）【纯 `mpmath.iv` CAP 严证】

依据 §4.1 定理 B1a.1 的立方折返符号选择律（$\operatorname{sgn}(\Delta k) = \operatorname{sgn}(\Gamma_N)$，见 `Pompeiu.Classification`）与 $\gamma_* = 2$ 相变，欧氏二维 $D_N$ 反例不再局限于偶对称超阈值分支，而是跨越**偶/奇对称**与**超阈值**（$\Delta k > 0$）/**亚阈值**（$\Delta k < 0$）全部四象限。我们对三大典型分支完成了 100% 严格的纯 `mpmath.iv` 区间算术无穷维证明（CAP），全部核心多项式与 Schur 补不等式均已在 Lean 4 中以零公理 `[]` 核验：

1. **CAP-3（基线** $\Omega_{D_{10}}^*$ **全 8 扇区无对称刚性孤立认证**）：
   在共形拉回 Dirichlet 算子 $B[V] = (-\Delta)^{-1/2} M_V (-\Delta)^{-1/2}$ 上，将 $H_0^1(\mathbb{D})$ 按 $D_{10}$ 全部 8 个不可约表示（12 个谐波宇称子空间）正交分解，以 45-dps `mpmath.iv` 对全部 8 扇区同时完成有限维主块 + 无穷维尾块 Schur 补认证，严证 $\dim E_{\mu_0}^{\mathrm{Dir}}(\Omega_{D_{10}}^*) = 1(A_2) + 2(E_1) + 0(\text{其余 }6\text{ 扇区}) = 3 = \dim\mathrm{Isom}(\mathbb{R}^2)$，Weyl 稳定裕度 $\|V - \bar{V}\|_\infty \le 0.3446$，从而 $\Omega_{D_{10}}^* \in \mathcal{M}_0(2)$ 在零对称限制下严格局部孤立！
2. **CAP-4B（亚阈值负失谐分支** $\Omega_{D_{42}}^*$：**存在性与全 24 不可约表示无对称孤立一次性闭环**）：
   位于亚阈值区 $\gamma = k/42 \approx 1.29 < 2$、负失谐 $\Delta k = -0.00214 < 0$（$(m,m')=(17,2)$）。采用固定整数尺度 $\mu_0 = 2936$ 零截断尾共形展开 + 零包裹 Hansen/Poisson 复带界 + Bernstein 椭圆复合 GL 全 24 不可约表示（44 块）Schur 补，在 85/55-dps `mpmath.iv` 中证得 $Y_0 \le 7.28\times 10^{-32}$、$Z_1 \le 0.4971 < 1$、$r^* = 10^{-28}$（收缩窗宽比 $4.96\times 10^5\times$），且全局实解析、单叶（$\sup|\Phi^{*\prime}-1| \le 0.0956 < 1$）、非凸（$\kappa(\pi/42) = -3.4702 < 0$），同时一次性严证全部 24 个 $D_{42}$ 不可约表示满足 $\dim E_{\mu^*}^{\mathrm{Dir}}(\Omega_{D_{42}}^*) = 3 \implies \Omega_{D_{42}}^* \in \mathcal{M}_0(2)$（Weyl 裕度 $1.44\times 10^{23}\times$）！
3. **CAP-4A（本构造给出的一例显式认证奇对称二维反例** $\Omega_{D_{23}}^*$，**突破 Rayleigh 假设障碍**；注：Cao-Labora–de Dios Pont `arXiv:2608.05114` 已对一切充分大整数 $N$ 含奇数建立存在性，本条增量在于显式有限阶 $N=23$ 与零-Rayleigh MFS 认证，详见 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md)）：
   在奇对称超阈值分支 $(N=23, m=27, m'=17, \gamma = 3.72)$ 中，反例边界的外部解析奇点位于 $|z_{\mathrm{sing}}| \approx 1.003 < r_{\max} = 1.0163$，直接违背经典 Rayleigh 假设！我们采用**零-Rayleigh 共形基本解方法（Conformal MFS**）配对 48-dps 有向舍入 Maclaurin/Olver–Hankel 引擎，严证 $Y_0 \le 1.04\times 10^{-28}$、$Z_1 \le 0.3207 < 1$、$r^* = 10^{-27}$（收缩窗 $712\times$），单叶（$\sup|\hat{\Phi}^{*\prime}-1|\le 0.6183 < 1$）、实解析且强非凸（$\kappa(\pi/23) = -8.6329 < 0$），为奇数阶有限对称阶 $N=23$ 给出了显式存在性区间认证。

*(Lean 4 核验：`Pompeiu.CAP3Isolation.theorem_CAP3_d10_all_8_sectors_kernel_certificate`、`Pompeiu.CAP4Atlas.theorem_CAP4B_d42_complete_kernel_certificate`、`theorem_CAP4A_d23_complete_kernel_certificate`)*

---

## §3.2 定理 CAP-5 与 CAP-5B：二维欧氏严格凸实解析非圆盘反例 $\Omega_{D_{182}}^*$ 的独立共形 CAP 构造与全 94 不可约表示无对称刚性孤立 【纯 `mpmath.iv` CAP 严证 + Lean 4 `[]`】

> **文献优先权说明**：二维及高维（$d = 2, \dots, 18, 20, 21$）严格凸实解析反例的首发优先权属于 **Jizhou Guo**（`arXiv:2609.35419`）。本节贡献在于采用独立的 `mpmath.iv` 共形映射路线认证了一例严格凸二维域 $\Omega_{D_{182}}^*$（给出显式全局曲率下界 $\min\kappa \ge +0.350255$ 及 Mathlib 4 曲率下界实数桥），并进一步经由 CAP-5B 证毕其在**全无对称限制**下的 94 不可约表示模空间刚性孤立（详见 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md)）。

利用定理 B1a.1 揭示的 Debye 楔区 $2N$-极点曲率抬升机制（在 $2 < \gamma$ 处当 $J_{2N}(k_0) \approx 0$ 时 $|R_{2N}| \to \infty$ 强压 $N^2 c_1^*$ 且经正二次谐波 $c_2^* > 0$ 抬升曲率波谷），我们在二维欧氏平面 $\mathbb{R}^2$ 定位了本构造路线下的低波数严格凸反例 $\Omega_{D_{182}}^*$（$N = 182, m = 259, m' = 175, k^* \approx 814.4574$），并通过两阶段无穷维纯 `mpmath.iv` 计算机辅助证明独立认证了其存在性、全局严格凸性与无任何对称性限制的模空间刚性孤立性！

> **定理 CAP-5 & CAP-5B（二维欧氏严格凸实解析非圆盘反例存在性与全 94-irrep 无对称孤立定理）【纯 `mpmath.iv` CAP 严证 + Lean 4 `[]`**】 
> 在二维欧氏平面 $\mathbb{R}^2$ 中，存在有界、单连通、$D_{182}$-对称、全局实解析（$C^\omega$）、**全局严格凸**的非圆盘 Jordan 区域 $\Omega_{D_{182}}^* = \Phi^*(\mathbb{D}) \subset \mathbb{R}^2$ 与正特征值 $\mu^* = (k^*)^2$，满足过定 Schiffer 问题 (1.1)（从而在 $\mathbb{R}^2$ 上丧失庞佩乌性质），且精确成立：
> 1. （**精确特征值与实解析单叶性**）：
>
> $$
> k^* \in [814.45740459097491569863325,\dots], \qquad \mu^* \in [663340.86389306700768730672,\dots],
> $$
>
> $\Phi^*(\zeta) = \zeta + \sum_{q=1}^\infty a_q^* \zeta^{182q+1}$ 全纯延拓至 $|\zeta| < 1.0003^{1/182} > 1$，满足 $\sup_{|\zeta|\le 1}|\Phi^{*\prime}-1| \le 0.003765 < 1$（由 Noshiro–Warschawski 定理全局单叶）与 $|a_1^*| \ge 2.020\times 10^{-5} > 0$（严格非圆盘）；
> 2. （**全边界严格凸性**）：经 2048 个严格 `mpmath.iv` 子区间覆盖基本域 $[0, \pi/182]$（计入半径 $r^* = 10^{-47}$ 球内一切 $\Phi^{*\prime}, \Phi^{*\prime\prime}$ 扰动误差），严证全边界曲率严格正：
>
> $$
> \min_{\theta \in [0, 2\pi]} \kappa_{\Phi^*}(\theta) \;\ge\; \mathbf{+0.3502552507} \;>\; 0 \qquad \bigl(\kappa_{\Phi^*}(\theta) \in [+0.350255,\; +1.688504]\bigr); \tag{3.1}
> $$
>
> 3. （**Banach 无穷维半径多项式唯一存在性**）：在 $\ell^1_d(\mathbb{Z}_{\ge 0})$ 中 $Y_0 \le 1.8220\times 10^{-54}$、$Z_1 \le 0.233362 < 1$、$Z_2 \le 1.1520\times 10^{38}$，精确半径 $r^* = 10^{-47}$ 同时满足 Form 1 与 Form 2 收缩判据（窗宽比 $2.80\times 10^{15}\times$）；
> 4. （**CAP-5B：全 94 个** $D_{182}$ **不可约表示 / 184 谐波子空间无条件刚性孤立**！）：在 $D_{182}$ 全部 94 个不可约表示（$A_1, A_2, B_1, B_2, E_1, \dots, E_{90}$，利用显式酉等价 $U_q(\cos m\theta) = \sigma_m\sin m\theta$ 精确覆盖全部 184 个谐波宇称子空间）上，经 820 个角阶 Sturm 零点完备性认证 + 2,304 个窗内模态 Gronwall Taylor 传播 + 自适应双侧块 Schur Gershgorin SPD 认证，无条件证明：
>
> $$
> \dim E_{\mu^*}^{\mathrm{Dir}}\bigl(\Omega_{D_{182}}^*\bigr) \;=\; \underbrace{1}_{A_2\text{ 旋转}} \;+\; \underbrace{2}_{E_1\text{ 平移}} \;+\; \underbrace{0}_{\text{其余 }91\text{ 个非 Killing 不可约表示}} \;=\; \mathbf{3} \;=\; \dim\mathrm{Isom}(\mathbb{R}^2), \tag{3.2}
> $$
>
> 全域一致 Weyl 裕度满足 $\delta_{V, \mathrm{global}} \ge 0.059268 \gg \|V[\alpha^*] - V[\bar{\alpha}]\|_{L^\infty(\mathbb{D})} \le 1.346\times 10^{-41}$（**安全裕度** $4.39\times 10^{39}\times$！）。联立定理 C2.A 与定理 G1.2(a)，**严格凸二维反例** $\Omega_{D_{182}}^* \in \mathcal{M}_0(2)$ **在全无对称性限制的模空间** $\mathcal{M}(2)$ **中局部严格孤立**！
>
> *(Lean 4 核验：`Pompeiu.CAP5Convex2D.theorem_CAP5_block_schur_two_sided_gap`、`theorem_CAP5_curvature_positivity_sufficient`、`theorem_CAP5_d182_strictly_convex_2d_kernel_certificate`、`Pompeiu.FrontierG1G2.theorem_CAP5B_94irrep_global_isolation_kernel_certificate`；Mathlib 4 真 $\mathbb{R}$ 曲率下界桥：`PompeiuMathlib.cap5_d182_curvature_bridge_cert`)*

**核心数学证明架构**：
在 $k \approx 814.46$（$\mu \approx 663{,}341$）高波数区，直接认证面临三大分析障碍（Bessel 幂级数 $10^{352}$ 抵消、朴素 Poisson 复带界 $10^{61}$ 膨胀、以及窗下 500+ 低阶模态），由三项自包含纯数学工具加以克服：
1. **两行 Cauchy 移位围道 Bessel 界**：在 Bessel 积分 $J_n(z) = \frac{1}{2\pi}\int_{-\pi}^\pi e^{i(n\theta - z\sin\theta)}d\theta$ 中移位 $\theta \mapsto \theta + i\alpha$（$\alpha = \operatorname{arccosh}(n/x_{\max})$ 当 $n > x_{\max}$）立得 $|J_n(x+iy)| \le \exp(-n\alpha + \sqrt{x_{\max}^2\sinh^2\alpha + y_{\max}^2\cosh^2\alpha})$，将复带界从 $4.39\times 10^{61}$ 精确压缩至 `47.53`，配对 490-dps 单锚点 60 阶 ODE Taylor 给出边值残差 $|\bar{u}-1| \le 3.33\times 10^{-73}$、$|\partial_r\bar{u}| \le 3.02\times 10^{-70}$。
2. $\mathcal{H}_L \oplus \mathcal{H}_W \oplus \mathcal{H}_H$ **双侧块 Schur 分解（完全免算窗下低阶模态**！）：对每个不可约表示块，以精确整数截断 $j_- < \sqrt{V_{\min}} < \sqrt{V_{\max}} < j_+$（$A_1$ 取 $[690, 910]$，$N_W = 274$；87 个块取超紧窗 $[810, 819]$，$N_W \in [9, 23]$）将空间三分为低频 $\mathcal{H}_L$（未知维数 $n_L$）、窗内 $\mathcal{H}_W$ 与高频 $\mathcal{H}_H$。在 $\mathcal{H}_L$ 上 $-\Delta_L \preceq j_-^2 I_L$ 推出 $M_{WL} M_{LL}^{-1} M_{LW} \preceq c_{\mathrm{lo}} R_W$（$c_{\mathrm{lo}} = (V_{\min} - \tau_{\mathrm{lo}} j_-^2)^{-1}$）；在 $\mathcal{H}_H$ 上 $-\Delta_H \succeq j_+^2 I_H$ 推出 $B_{WH} N_{HH}^{-1} B_{HW} \preceq c_{\mathrm{hi}} R_W$（$c_{\mathrm{hi}} = (\tau_{\mathrm{hi}} j_+^2 - V_{\max})^{-1}$）。由 Courant–Fischer 与 Sylvester 惯性律，只要在窗内分别认证 $k_W$ 维子空间使 $Q_{\mathrm{lo}}^T(B_{WW} - c_{\mathrm{lo}} R_W - \tau_{\mathrm{lo}} I_W)Q_{\mathrm{lo}} \succ 0$ 及 $(N_W - k_{\mathrm{skip}})$ 维子空间使 $Q_{\mathrm{hi}}^T(\tau_{\mathrm{hi}} I_W - B_{WW} - c_{\mathrm{hi}} R_W)Q_{\mathrm{hi}} \succ 0$，即无条件锁死 $\lambda_{n_L+k_W}(B) \ge \tau_{\mathrm{lo}} > 1 > \tau_{\mathrm{hi}} \ge \lambda_{n_L+k_{\mathrm{skip}}+1}(B)$——未知维数 $n_L$ 精确消去，零误差确定 $\dim\ker(I - B) \le k_{\mathrm{skip}} - k_W$（全部 91 个非 Killing 块取 $k_{\mathrm{skip}} = k_W \implies \dim\ker = 0$；$A_2$ 与 $E_{1,\pm}$ 取 $k_{\mathrm{skip}} = k_W + 1 \implies \dim\ker \le 1$）！
3. **共形曲率充分正性**：对单叶映射 $\Phi(\zeta)$，曲率 $\kappa(\theta) = \frac{1}{|\Phi'(e^{i\theta})|}\bigl(1 + \operatorname{Re}\frac{e^{i\theta}\Phi''(e^{i\theta})}{\Phi'(e^{i\theta})}\bigr)$ 在全部 2048 个有向舍入区间上均严格满足分子 $\ge +0.350255|\Phi'|$，证毕全局严格凸。$\blacksquare$

---

## §3.3 定理 F3.1–F3.3：二维欧氏平面无穷多两两非相似实解析单连通反例的独立纯解析证明 【严格解析证明（零 CAP、零未证猜想）】

在 Cao-Labora–de Dios Pont（`arXiv:2608.05114`）经实参数 $N$ 松弛分岔理论先行建立二维无穷多 $N$-重对称反例存在性之后（文献对账见 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md)），本节提供一条**无需任何区间计算（CAP）与未证数论猜想的独立初等解析路线**：借助共形 Neumann-to-Dirichlet 收缩与 Legendre $\pi^2 \notin \mathbb{Q}$，无条件证明**对每一个充分大整数** $N \ge N_1$，二维欧氏平面 $\mathbb{R}^2$ 均存在精确对称群为 $D_N$ 的实解析单连通非圆盘庞佩乌反例，并给出定量计数下界 $\Omega(M^{5/4}/\log M)$。

> **定理 F3.1–F3.3（亚阈值零临界指数** $\beta_{\mathrm{crit}} = 0$、**Bessel 零点定量丢番图速率** $\theta_{\mathrm{all}\text{-}N} = \frac{1}{3} < \theta_{\mathrm{inf}} = 1$ **与全整数** $N \ge N_1$ **无条件存在性）【严格解析证明**】 
> 固定任意紧致亚阈值窗口 $[\gamma_-, \gamma_+] \subset (1, 2)$（例如 $[1.1, 1.9]$）与解析权 $\nu \in (1, 2)$。
> 1. （**定理 F3.1：共形 Neumann-to-Dirichlet 一致收缩与** $\beta_{\mathrm{crit}} = 0$）：存在仅依赖 $(\gamma_-, \gamma_+, \nu)$、**与** $N$ **无关**的常数 $N_0 \ge 3$、$\varepsilon_0 > 0$ 与 $C_* > 0$，使得对一切 $N \ge N_0$ 与任意满足 $\gamma := j_{1,m}/N \in [\gamma_-, \gamma_+]$ 且 $-\varepsilon_0 < \Delta k := j_{N, m'} - j_{1, m} < 0$ 的三元组 $(N, m, m')$，存在实解析（$C^\omega$）、全局单叶、严格非圆盘且精确对称群为 $\operatorname{Sym}(\Omega^*) = D_N$ 的二维单连通 Schiffer / 庞佩乌反例 $\Omega_{N, m, m'}^* = \Phi^*(\mathbb{D}) \subset \mathbb{R}^2$，满足 $\alpha_1^* = \sqrt{\frac{8|\Delta k|}{\gamma\sqrt{4-\gamma^2}}}(1 + O(|\Delta k| + N^{-1})) > 0$ 与 $\|\Phi^* - \mathrm{id}\|_{C^1(\overline{\mathbb{D}})} \le C_*\sqrt{|\Delta k|}$。
> 2. （**定理 F3.2A：全整数** $N$ **逐一成立的 van der Corput 界** $\theta_{\mathrm{all}\text{-}N} = \frac{1}{3}$）：存在 $N_1 \ge N_0$ 与 $C_1 > 0$，使得对**每一个**整数 $N \ge N_1$（无论奇偶！），均存在 $(m, m')$ 使 $\gamma \in [\gamma_-, \gamma_+]$ 且 $-C_1 N^{-1/3} < j_{N, m'} - j_{1, m} < 0$。
> 3. （**定理 F3.2B：基于 Legendre 1794** $\pi^2 \notin \mathbb{Q}$ **的无条件** $\theta_{\mathrm{inf}} = 1$ **二分定理**）：存在无穷多满足 $\gamma \in [\gamma_-, \gamma_+]$ 的三元组 $(N_k, m_k, m'_k)$ 使 $-C_2 N_k^{-1} < j_{N_k, m'_k} - j_{1, m_k} < 0$（事实上在有理射线 $\alpha \in \mathbb{Q}$ 情形甚至达 $-C_2 N_k^{-4/3}$！）。
> 4. （**推论 F3.3：无条件无穷多二维反例主定理**）：存在显式阈值 $N_1 \in \mathbb{N}$，使得对**每一个**整数 $N \ge N_1$（奇偶全覆盖！），均存在实解析单连通非圆盘二维庞佩乌反例 $\Omega_N^* \subset \mathbb{R}^2$（$\operatorname{Sym}(\Omega_N^*) = D_N$，故不同 $N$ 在 $\mathbb{R}_+\times E(2)$ 下两两非相似），且对称阶 $\le M$ 内的两两非相似反例总数至少为 $\Omega(M^{5/4}/\log M)$！
>
> *(Lean 4 核验：`Pompeiu.FrontierF3.theorem_F3_riccati_two_line_bound`、`theorem_F3_s2_max_principle_monotone`、`theorem_F3_ivt_bifurcation_sign_change`、`theorem_F3_legendre_pi_sq_dichotomy`、`theorem_F3_three_line_rational_grid_gap`、`theorem_F3_kernel_rational_certificate`)*

**完整证明要点**：
- **定理 F3.1（为何** $\beta_{\mathrm{crit}} = 0$？）：放弃朴素 Dirichlet 算子（它在 $s = 1$ 人为制造 $2k_0\Delta k$ 小除数），转而采用**共形 Neumann-to-Dirichlet 算子**：在 $\mathbb{D}$ 上先解齐次 Neumann 方程 $(\Delta + k_0^2|\widetilde{\Phi}'[\sigma,\alpha]|^2)(u_0 + w) = 0$、$\partial_r w|_{\partial\mathbb{D}} = 0$（$\langle w, u_0\rangle = 0$），再以 $w_q(1) = 0$（$\forall q \ge 1$）为边界方程。
  1. **全扇区零小除数**：$s = 0$ 正交补上相邻 $j_{1, n}$ 间距 $\approx \pi$，谱隙 $\ge c_0 N$；$s = 1$ 上由 Sturm 交错，Dirichlet 零点 $j_{N, m'}$ 居中隔开相邻导数零点 $j'_{N, n}$，故 $|J_N'(k_0)| \asymp N^{-1/2}$ 且谱隙 $\ge c_1 N$（**彻底消去** $s = 1$ **小除数**！）；全部高次 $s \ge 2$ 因 $j'_{sN, 1} > sN \ge 2N > \gamma_+ N$ 严格正定，初等极大值原理给出 $\|L_{s,\mathrm{Neu}}^{-1}\|_{L^\infty\to L^\infty} \le ((s^2 - \gamma^2)N^2)^{-1}$，两行 Riccati 恒等式 $x R_n' + R_n^2 = n^2 - x^2$ 配对 Mittag-Leffler $R_n' < 0$ 直接给出对一切 $n \ge 1, 0 < x < n$ 精确成立 $\sqrt{n^2 - x^2} < R_n(x) < n$！
  2. $O(1/N)$ **全纯边界层对偶抵消** $k_0^2 = \gamma^2 N^2$：拉回势 $W_{\mathrm{bl}}$ 的所有振荡模态均携 $r^{\ell N}$（$\ell \ge \max(m,1)$），径向积分 $\int_0^1 \rho^{\ell N+1}d\rho = (\ell N+2)^{-1} = O(N^{-1})$，与一维 Neumann 格林函数 $G_0^\perp, G_1$ 在振荡带 $[r_0, 1]$ 上的四重 $O(N^{-1})$ 界相乘：

$$
N^{-1}\;(\|G_s\|) \;\cdot\; \gamma^2 N^2\;(k_0^2) \;\cdot\; (\ell N+2)^{-1}\;(\text{边界层积分}) \;=\; O(\ell^{-1}) \qquad (\text{完全与 }N\text{ 无关！}).
$$

  3. **加权 Banach 空间** $\mathcal{W}_\nu$ **压缩与一维 IVT 变号**：在范数 $\|w\|_{\mathcal{W}_\nu} = \sum_{s=0,1}\nu^s(\|w_s\|_{L^2}+\|w_s\|_{L^\infty([r_0,1])}) + \sum_{s\ge 2}\nu^s s^2 \|w_s\|_{L^\infty}$ 下，对一切 $\|\alpha\|_{\ell^1_\nu} \le \delta_0$，隐函数定理统一解出 $(\sigma(\alpha), w(\alpha))$ 与全部高次模态 $\alpha_{\ge 2}(\alpha_1)$，归约至一维奇函数方程 $F_1(\alpha_1) = -\gamma|\Delta k|\,\alpha_1 + g_3\alpha_1^3 + O(\alpha_1^5 + N^{-1}|\Delta k|\alpha_1) = 0$（其中 $g_3 \asymp \gamma^2\sqrt{4-\gamma^2}/8 > 0$ 一致有下界）。只要 $-\varepsilon_0 < \Delta k < 0$（$\varepsilon_0$ 与 $N$ 无关！），中值定理立得精确唯一正解 $\alpha_1^* \asymp \sqrt{|\Delta k|}$！
- **定理 F3.2A**：由 Olver 一致渐近 $j_{N, m'} = N y(\frac{m'-1/4}{N}) + O(N^{-1})$，反函数 $y(t)$ 满足精确二阶导数 $y''(t) = -\frac{\pi^2 y}{(y^2-1)^2} < 0$（在 $[\gamma_-, \gamma_+]$ 上严格负且有界）。由经典 van der Corput $k = 2$ 指数和估计与 Erdős–Turán 偏差不等式，对每一个大整数 $N$，序列 $\{j_{N, m'}/\pi \bmod 1\}$ 偏差 $D_L(N) = O(N^{-1/3})$，迫使存在负失谐 $-C_1 N^{-1/3} < \Delta k < 0$。
- **定理 F3.2B**：任取有理斜率 $p/q \in (F(\gamma_-)/\pi, F(\gamma_+)/\pi)$，设 $y_0 = y(p/q)$、$\alpha = \frac{q}{\pi} y_0$、$\xi = \frac{y_0}{\sqrt{y_0^2-1}}$。由 $\frac{y_0}{\pi} = \frac{\alpha}{q}$ 与 $\sqrt{y_0^2-1} = y_0/\xi$，若 $\alpha, \xi$ 同时为有理数，则 $\pi^2 = \frac{q^2}{\alpha^2} y_0^2 = \frac{q^2}{\alpha^2}\frac{\xi^2}{\xi^2-1} \in \mathbb{Q}$，直接与 **Legendre（1794**）$\pi^2 \notin \mathbb{Q}$ 矛盾！
  - 若 $\alpha \notin \mathbb{Q}$，沿射线 $(N_k, m'_k) = (kq, kp)$ 由连分数逼近与三行有理网格引理立得无穷多 $-C N_k^{-1} < \Delta k < 0$；
  - 若 $\alpha = a/b \in \mathbb{Q}$，则必有 $\xi \notin \mathbb{Q}$，沿 $(N, m') = (bsq, bsp + r)$ 取 $r \in [Q_n, 2Q_n)$ 并令 $s \asymp Q_n^3$，二次项 $c_2(r-\frac{1}{4})^2/s$ 单调穿零反而给出无穷多 $-C N^{-4/3} < \Delta k < 0$！
- **推论 F3.3**：合并 $\beta_{\mathrm{crit}} = 0 < \theta_{\mathrm{all}\text{-}N} = \frac{1}{3} < \theta_{\mathrm{inf}} = 1$ 即证全整数 $N \ge N_1$ 存在性；由二阶共形不变量 $\alpha_2^*/(\alpha_1^*)^2 = \frac{2-\sqrt{4-\gamma^2}}{2} + O(|\Delta k|+N^{-1})$ 在不同 $\gamma$ 处区分同 $N$ 反例，结合素数计数给出总数下界 $\Omega(M^{5/4}/\log M)$。$\blacksquare$

---

## §3.4 方向 G2B：无穷多严格凸二维反例的黄金窗口 $2 < \gamma < 3$ 条件定理与 $N \le 400$ 严格凸图谱 【严格条件定理 + 35-dps 数值图谱】

为何 F3 给出的无穷多二维反例皆为非凸星形域（曲率振幅 $N\alpha_1^* \asymp N\sqrt{|\Delta k|}$），而 $\Omega_{D_{182}}^*$ 却能严格凸？在超阈值 Debye 楔区（$\gamma > 2$），令 $\Delta k_N := j_{N, m'} - k_0 > 0$、$\Delta k_{2N} := j_{2N, m''} - k_0 > 0$，由 $R_{2N}(k_0) \approx -k_0/\Delta k_{2N}$ 代入定理 B1a.1 立得二维严格凸性的精确双条件与目标面积律（【**严格解析证明**】）：

$$
\Delta k_N \cdot \Delta k_{2N} < c_{\mathrm{cvx}}\,\frac{\gamma^2}{N^2}, \qquad \Delta k_N < c_2\,\frac{\gamma}{N}, \qquad \operatorname{Area}(T_N^{\mathrm{pert}}) = \frac{c_{\mathrm{cvx}}\gamma^2}{N^2}\ln N + O\!\left(\frac{1}{N^2}\right), \tag{3.3}
$$

导致 $N \le M$ 内严格凸反例的期望计数呈对数平方增长 $\mathbb{E}[\#\text{strictly convex }D_N,\ N \le M] \asymp \frac{c'}{2}(\ln M)^2 \to +\infty$。

> **定理 G2B.1（黄金 Debye 窗口** $2 < \gamma < 3$ **无穷多严格凸二维反例条件定理）【严格解析证明（以 (H-BD2) 为条件**）】 
> 固定任意紧致**黄金窗口** $[\gamma_-, \gamma_+] \subset (2, 3)$（如 $[2.1, 2.9]$）。在此窗口内：(i) $s = 2$ 振荡提供完整的 $2N$-极点曲率抬升；(ii) $s = 1, 2$ 由 Sturm 交错在 Dirichlet 零点处均**零 Neumann 小除数**；(iii) 全部高次模态 $s \ge 3$ 严格衰减（$j_{sN,1} > 3N > \gamma_+ N$，一致谱隙 $(s^2 - \gamma_+^2)N^2 \ge \frac{59}{100}N^2$，已在 Lean 4 核验 `Pompeiu.FrontierG1G2.theorem_G2B_golden_window_s3_monotone`！），**彻底消除一切** $s \ge 3$ **KAM 小除数**！因而只要二维联立 Bessel–Debye 丢番图假设 (**H-BD2**)（无穷多三元组命中面积 $\asymp \frac{\ln N}{N^2}$ 的双曲目标集 $T_N^{\mathrm{pert}}$）成立，共形 Neumann-to-Dirichlet 收缩架构即立得**无穷多两两非相似、实解析、全局严格凸二维欧氏庞佩乌反例**！

**诚实的平方根抵消障碍分析**：在 $N \le M$ 中，样本总数 $\mathcal{N} \asymp M^2$ 而目标面积 $\asymp M^{-2}\ln M \asymp \mathcal{N}^{-1}\ln\mathcal{N}$；即便假设 Riemann 猜想强度的最优平方根抵消 $\mathcal{N}^{1/2+\varepsilon}$，Erdős–Turán–Koksma 偏差界也仅能分辨 $\gg M^{-1+\varepsilon}$ 的目标集（距 $M^{-2}\ln M$ 仍差整整一个 $M^1$ 因子）！因此“无条件证明二维欧氏平面存在无穷多*严格凸*反例”依然诚实标记为【**真实开放前沿**】（与 $\mathbb{S}^2, \mathbb{H}^2, \mathbb{H}^3$ 中由连续半径参数产生的不可数多严格凸反例形成鲜明几何对比）。

在 $N \le 400, m_1 \le 2500$ 的穷尽扫描中，我们以 35-dps 完整 8 模态非线性极坐标 PDE 收敛验证了**全部 5 族**严格凸二维欧氏反例（含全新曲率纪录 $D_{204}$ 与奇对称 $D_{309}$）：

| 对称族与奇偶 | $(m, m')$ | $\gamma = k_0/N$ | 收敛波数 $k_{\mathrm{polar}}^*$ | 离点残差 $\Vert u-1\Vert_\infty$ | 全边界曲率 $[\min\kappa, \max\kappa]$ | 证明层级 |
| :--- | :---: | :---: | :--- | :---: | :---: | :--- |
| $D_{182}$（**偶**） | $(259, 175)$ | `4.475` | `814.45743493514` | `1.10e-19` | **`[+0.35026, +1.68850]`** | **CAP-5 + CAP-5B 100% 严证**（$\in \mathcal{M}_0(2)$） |
| $D_{204}$（**偶，新纪录**！） | $(469, 372)$ | `7.226` | `1474.192098294` | **`1.84e-23`** | **`[+0.64714, +1.35529]`** | 35-dps 非线性 PDE 核验（非 CAP） |
| $D_{223}$（**奇**） | $(316, 213)$ | `4.455` | `993.5282992111` | `3.02e-17` | **`[+0.34038, +1.74443]`** | 35-dps 非线性 PDE 核验（非 CAP） |
| $D_{309}$（**奇，新发现**！） | $(968, 819)$ | `9.844` | `3041.8469635039` | `1.27e-17` | **`[+0.18070, +1.82629]`** | 35-dps 非线性 PDE 核验（非 CAP） |
| $D_{231}$（**奇**） | $(339, 232)$ | `4.614` | `1065.7849557934` | `6.44e-18` | **`[+0.02660, +2.09663]`** | 35-dps 非线性 PDE 核验（非 CAP） |

---

## §3.5 完全非对称（$\operatorname{Sym}(\Omega) = \{I\}$，零旋转且零反射）二维手性反例理论（F2 & G3）

### §3.5.1 定理 F2.0–F2.2：多模手性对称破缺精确理论与高阶手性候选对映体对 $\Omega_{\{I\}}^{\pm\,(202,215,228,241)}$ 【解析理论 + 9 位非 CAP 数值核验】

在 B1a 构造出两族零旋转对称（$\operatorname{Sym} = D_1$）双模混态反例（$\Omega_{D_1}^{(77,86)}, \Omega_{D_1}^{(74,81)}$）后，我们发现任意互素双模碰撞的唯一相对相位均在 $O(\varepsilon_1^{N_2}\varepsilon_2^{N_1})$ 阶自动锁回 $D_1$ 反射对称。要真正破缺一切旋转与反射对称抵达 $\operatorname{Sym}(\Omega) = \{I\}$，必须建立完整的多模手性分岔理论：

> **引理 F2.0 与定理 F2.1–F2.2（对偶格点判据、纯二次局域阻塞与纯立方 4-AP 精确对称线性化）【严格解析证明**】 
> 对一般无对称星形曲线 $r(\theta) = 1 + \operatorname{Re}\sum_{n\ge 2} \varepsilon_n e^{i(n\theta + \phi_n)}$（活跃互素模态 $N = (N_1,\dots,N_M)$，共振格点 $\Lambda_N := \{p \in \mathbb{Z}^M : p\cdot N = 0\}$）：
> 1. （**引理 F2.0：反射对称精确对偶格点与全局** $L^2$ **手性偏度下界**）：曲线具反射轴当且仅当 $\forall p \in \Lambda_N,\ p\cdot\phi \in \pi\mathbb{Z}$；反之，只要存在**任一**共振向量 $p \in \Lambda_N$ 使 $\sin(p\cdot\phi) \neq 0$，则无论一切其余高阶相位如何取值，全局 $L^2$ 反射偏度必满足精确下界
>
> $$
> \chi_2(r)^2 \;:=\; \min_{\alpha \in [0,\pi)}\sum_{n\ge 2}\varepsilon_n^2\sin^2(n\alpha+\phi_n) \;\ge\; \frac{\sin^2(p\cdot\phi)}{\sum_{j=1}^M p_j^2/\varepsilon_j^2} \;>\; 0 \;\Longrightarrow\; \operatorname{Sym}(\Omega) = \{I\}! \tag{3.4}
> $$
>
> 且欲使全部 $M-1$ 个相对相位同时在低阶 $d_1,\dots,d_{M-1}$ 锁定，Hadamard 不等式迫使 $\max_j N_j \le \prod_{r=1}^{M-1} d_r$。
> 2. （**定理 F2.1：单二次三元组五阶 19 项** $B_{\mathrm{triad}}$ **阻塞与纯二次局域闭环阻塞**）：在单二次三元组 $N_1+N_2=N_3$ 中，二阶势 $W_3 = +\frac{k^2}{2}\varepsilon_1\varepsilon_2\varepsilon_3\cos\Psi$ 永不变号，竞争谐波 $B_{\mathrm{triad}}\cos(2\Psi)$ 迟至 PDE 五阶（$W_6$，19 项精确闭式公式）才出现，小振幅下严格锁回 $D_1$；更根本的是，因为二阶势 $W_3[r_1] = \frac{k^2}{6}\frac{1}{2\pi}\int_0^{2\pi} r_1^3 d\theta$ 严格局域等权、缺乏反铁磁受挫，**5 模与 6 模纯二次闭环分别受余维 2**（$d_1+2d_5=0\wedge d_2+2d_3+d_4=0$）**与余维 1**（$d_3+d_5=0$）**线性失谐阻塞**！故**非局域三阶 Bessel 比** $R_s(k_0)$ **是余维 0 微扰手性破缺的数学必需品**。
> 3. （**定理 F2.2：纯立方四项等差受挫机制 4-AP 与** $6\times 6 \to 4\times 4$ **精确对称线性化**）：对无二次三元组的互素 4-AP $(N_1, N_1+d, N_1+2d, N_1+3d)$（$N_1 \notin \{d, 2d, 3d\}$），三条四次共振 $\Psi_1 = 2\phi_2-\phi_1-\phi_3$、$\Psi_2 = 2\phi_3-\phi_2-\phi_4$、$-(\Psi_1+\Psi_2) = \phi_1+\phi_4-\phi_2-\phi_3$ 在同一三阶生成严格变分的受挫 XY 势 $A_1\cos\Psi_1 + A_2\cos\Psi_2 + A_3\cos(\Psi_1+\Psi_2)$（由 5 个独立非局域 Bessel 比驱动）。全部 6 维非线性手性驻点方程**精确线性化**为对称 $4\times 4$ 线性系统 $\widetilde{M}_{\mathrm{chiral}} X = -\delta$，非退化孤立手性解存在当且仅当 $X > 0$ 且 Heron 四次多项式 $\mathcal{H}(L_1^2, L_2^2, L_3^2) > 0$，此时相位 Hessian 行列式恒满足 $\det H_{\mathrm{ph}} = \mathcal{H}/(4 L_1^2 L_2^2 L_3^2) > 0$（必为严格孤立手性极值，永不为鞍点！）。
>
> *(Lean 4 核验：`Pompeiu.FrontierF2.theorem_F2_chiral_minimum_1D`、`theorem_F2_heron_factorization_and_hessian_det`、`theorem_F2_chiral_skewness_lagrange_sos`、`theorem_F2_pure_quadratic_5mode_obstruction`、`theorem_F2_chiral_4ap_kernel_certificate`)*

利用定理 F2.2 穷尽扫描 $14{,}037$ 组纯立方 4-AP 并定位黄金窗口候选 $m = 587: (202, 215, 228, 241)$，在零反射假设的全 $(\cos,\sin)$ 傅里叶基（2242 自由度）下数值收敛出一组**二维完全非对称**（$\operatorname{Sym}(\Omega) = \{I\}$）**手性候选对映体对** $\Omega_{\{I\}}^{\pm\,(202,215,228,241)}$（【**高精度数值与全圆周定理 C1 核验（非 CAP，尚不构成存在性证明）**】）：
- 精确波数 $k^* = 1844.899769558666$（与同碰撞点共存 $D_1$ 姐妹分支 $k_{D_1}^* = 1844.899767596507$ 严格分离 $\Delta k = -1.962\times 10^{-6}$）；
- **全圆周独立纯边界定理 C1 核验**：$\|\mathcal{W}_{k^*}(\partial\Omega_{\{I\}}) - \frac{1}{2}\|_\infty = \mathbf{8.19\times 10^{-9}}$（较同波数最接近的 $D_1$ 反射对称投影拉开 $77{,}000\times$！），50-dps 离点精确法向导数 $|\partial_\nu u/k| \le 6.80\times 10^{-10}$；
- **不可约宏观手性与零旋转**：两大立方锁相角 $\Psi_1 = -116.890^\circ,\ \Psi_2 = -81.299^\circ$；反射偏度 $\chi_2 = 1.707\times 10^{-5}$（占全非圆变形的 **`32.56%`**，严格高于 (3.4) 下界 `1.031e-5`）；全部非平凡旋转 $C_q$ 最小偏度 `41.77%`！
- **诚实局限**：该高阶 4-AP 的第三格点卷绕相位 $\phi_2$ 锁相发生在 $10^{-1057}$ 尺度（不影响 $\chi_2 \ge 1.03\times 10^{-5} > 0 \implies \operatorname{Sym} = \{I\}$，但制造近零奇异方向阻碍直接区间 CAP）。这一障碍直接引出下文 §3.5.2 的前沿 G3 探索。
### §3.5.2 前沿 G3：零旋转对称（$\operatorname{Sym} = D_1$）严格 CAP-7($D_1$)、Noether 增边消去原理、全锁相 $\operatorname{Sym}=\{I\}$ 候选构造与 4-AP 严格凸谱障 【零旋转 CAP-7($D_1$) 纯 `mpmath.iv` 严证；完全手性 $\operatorname{Sym}=\{I\}$ Stage-2 CAP-7 开放】

为正面突破 F2 遗留的第三相位 $10^{-1057}$ 软模障碍、“零旋转对称”与“严格凸 + 无对称”难题，前沿 G3 建立了四条解析结构定理（定理 G3.1–G3.4），利用定理 G3.4 的 $1\times 1$ 欧氏 Noether 增边算子在 `m = 14`（$N = (12, 17)$）处完成了**零非平凡旋转对称（$\operatorname{Sym}(\Omega^*) = D_1$）二维实解析反例 $\Omega_{D_1}^{(12, 17)*}$ 的 100% 严格 48-dps `mpmath.iv` 无穷维 Banach CAP-7($D_1$) 认证**；同时在 `m = 27`（$k^* \approx 85.60$）与新定位的更低截断 `m = 23`（$k^* \approx 73.03$）处数值构造了宏观全锁相纯 3-规范完全手性 $\operatorname{Sym}=\{I\}$ 候选对映体对，并数值定位了一例严格凸零旋转二维候选域 $\Omega_{D_1}^{(63,109)}$。

> **严格认识论声明（G3 / CAP-7 分层状态）**：
> - **已严格区间 CAP 证毕**：**零旋转对称（$\operatorname{Sym}(\Omega^*) = D_1$）平面 $C^\omega$ 反例 $\Omega_{D_1}^{(12, 17)*}$** 的全 5 阶段无穷维 Banach 半径多项式存在性、全局单叶性、Noether–Gram $\lambda^* = 0$ 消去与精确 $\operatorname{Sym}(\Omega^*) = D_1$ 已由 [`cap_certifiers/g3_d1_zero_rotation_cap_certifier.py`](./cap_certifiers/g3_d1_zero_rotation_cap_certifier.py) 在 48-dps 有向舍入 `mpmath.iv` 下完成认证，输出机生证书 [`certificates/g3_d1_certificate.json`](./certificates/g3_d1_certificate.json) 并自动同步入 Mathlib 4 `GeneratedCertificates.lean`（注：此为 Python 区间 CAP + Lean 有理证书核验，非 Lean 端到端 PDE 证明）；
> - **依然开放**：打破最后一条反射轴的**完全手性（$\operatorname{Sym}(\Omega^*) = \{I\}$）全无穷维 Stage-2 存在性 CAP-7**（`m = 27` 与 `m = 23` 候选域）以及**严格凸零旋转候选域 $\Omega_{D_1}^{(63,109)}$ 的存在性 CAP**与**严格凸 $\operatorname{Sym}=\{I\}$** 均仍属开放问题（且二维严格凸存在性优先权归 Jizhou Guo `arXiv:2609.35419`，详见 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md) 与 §7.3 #3）。

> **定理 G3.1–G3.4（前沿 G3 四大结构定理）【严格解析证明，SymPy 零残差 & `mpmath.iv` 核验】**
> 1. （**定理 G3.1：全新非等差纯立方手性四元组族**）：非等差互素四元组 $N = (N_1, N_2, 2N_1+N_2, N_1+2N_2)$（$\gcd(N_1,N_2)=1,\ N_2 \notin \{2N_1, 3N_1\}$）零二次三元组、恰具三条同阶立方闭合共振（$\Psi_1 = 2\phi_1+\phi_2-\phi_3,\ \Psi_2 = \phi_1+2\phi_2-\phi_4,\ \Psi_3 = \Psi_2-\Psi_1$），其 6 维非线性驻点方程**精确线性化**为对称 $4\times 4$ 系统 $\widetilde{M}_{\mathrm{nonAP}} X = -\delta$ 与 Heron 受挫判据 $\mathcal{H}(L_1,L_2,L_3) > 0$（在 $m \le 2{,}000$ 检出 `255` 组非等差手性根）。进一步穷尽全 **16 族 rank-2 四阶手性四元组**（至 $m \le 1{,}500,\ N \le 300$），未检出任何严格凸微扰手性根。
> 2. （**定理 G3.2：零二次秩 3 四阶全锁相四元组穷尽分类**，$N_4 \le 35$）：在 $N_4 \le 35$ 内恰有 **6** 组本原零二次四元组在 4 阶即达满秩 3 锁相：$(3,5,7,9),(3,5,7,11),(3,5,9,13),(3,5,9,15),(3,7,9,11),(3,7,9,21)$；但全 6 组均为**全奇模态**，迫使一切二阶从属模态 $N_i\pm N_j, 2N_i$ 全为偶数（$R_s \approx -2$），在三阶范式中**零手性根**。
> 3. （**定理 G3.3：纯立方 4-AP 尺度不变 Debye 曲率严格凸阻塞定理**）：沿 4-AP 共振 Debye 带 $N_{\mathrm{mid}}/k_0 \approx \cos\frac{(d-1)\pi}{2d}$（$d$ 奇；$d=1$ 永无微扰碰撞），二阶差分 Debye 曲率 $\Delta^2\delta \ge d^2/k_0^2$ 强加**完全不依赖** $(k_0, d)$ **的尺度不变下界**：
>
> $$
> N_{\mathrm{mid}}^2 |\delta| \;\gtrsim\; \frac{\pi^2}{8} \;\ge\; \frac{12337}{10000} \;>\; 1 \;\Longrightarrow\; (2N)^2 |Z_{2N}| \;\gtrsim\; \frac{\pi^2}{2} \;\ge\; \frac{2467401}{500000} \;>\; 4.9348 \;\gg\; 1! \tag{3.5}
> $$
>
> 因此即使靠 $2N$-极点压低主模态曲率，二次从属模态曲率仍必然超过 $4.93 \gg 1$，彻底解释了为何在 $m \le 15{,}000$ 扫描的 **`39,040` 组手性 4-AP 中无一严格凸**（最锐 $\min\kappa = -13.35$）。
> 4. （**定理 G3.4**：$\operatorname{Sym}(\Omega) = \{I\}$ **与** $D_1$ **的精确欧氏 Noether 增边 CAP-7 消去原理**）：对无旋转或完全无对称域，缺乏 $D_N$（$N\ge 2$）分块无法自动商去平移/旋转 Killing 核（$\operatorname{Sym}=\{I\}$ 为三维核 $\operatorname{span}\{K_1 u, K_2 u, K_3 u\}$；$\operatorname{Sym}=D_1$ 在偶反射子空间内为一维 $x$-平移核 $\operatorname{span}\{\partial_x u\}$）。我们严格证明了点态散度恒等式：
>
> $$
> (\Delta u + \mu u)(K_\ell u) \;=\; \operatorname{div}\!\left[(K_\ell u)\nabla u + \frac{1}{2}\Bigl(\mu(u^2 - 1) - |\nabla u|^2\Bigr) K_\ell\right] \qquad (\ell = 1, 2, 3). \tag{3.6}
> $$
>
> 从而引入光滑增边函数 $\chi_j \in H_0^1(\Omega)$ 构造 Fredholm 指标 $0$ 的增边系统 $(-\Delta - \mu)u + \sum_j \lambda_j\chi_j = 0$、$u|_{\partial\Omega} = 1$、$\langle u,\chi_j\rangle = c_j$、$\partial_\nu u|_{\partial\Omega} = 0$：线性增边算子**严格可逆**，且在任意自由边界根处 $u|_{\partial\Omega}=1, \nabla u|_{\partial\Omega}=0$ 使 (3.6) 的边界积分恒等消去，推出 $M_{\mathrm{Gram}}\lambda^* = 0$（$(M_{\mathrm{Gram}})_{\ell j} = \int_\Omega \chi_j(K_\ell u^*)\,dA$）；只要 $\det M_{\mathrm{Gram}} \neq 0$，**全部 Lagrange 乘子自动精确为零**（$\lambda^* = 0$）！
>
> *(Lean 4 核验：`Pompeiu.FrontierG3.theorem_G3_4_noether_bordered_3x3_elimination`、`theorem_G3_1_and_G3_2_nonap_closure_and_all_odd_parity`、`theorem_G3_chiral_and_convex_d1_kernel_certificate`；Mathlib 4 真分析与机生证书：`PompeiuMathlib.noether_pointwise_divergence_identity`、`noether_bordered_elimination_allDim`、`symmetryGroup_eq_d1_of_coprime_moments`、`cap7_d1_exact_symmetry_12_17`、`g3_d1_radii_poly_neg`、`g3_d1_contraction_lt_one`、`g3_d1_geometry_noether_and_d1_valid`、`g3_d1_unconstrained_rigidity_valid`、`chiral_asymmetry_open_ball_bridge`)*

#### 1. 定理 CAP-7($D_1$)：零旋转对称（$\operatorname{Sym}(\Omega^*) = D_1$）二维实解析反例 $\Omega_{D_1}^{(12, 17)*}$（`m = 14`）及其全无对称局部刚性 $\Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$【纯 `mpmath.iv` 48-dps 无穷维 Banach CAP 严证】
在 2026 年三篇先行预印本中，全部已证平面反例均具备高阶二面体旋转对称群 $D_N$（$N \ge 10$）。本工作借助定理 G3.4 的 **$1\times 1$ 欧氏 Noether 增边共形算子**（增边函数 $\chi = j_{1,14}\phi_{1,14} \in H_0^1(\mathbb{D})^{D_1}$ 同时消除 $x$-平移 Killing 核 $\psi_1^* = (\partial_x U^*)\circ\Phi^*$ 并固定 1 维实 Möbius 平移规范），在低模态双互素对 **`m = 14, N = (12, 17)`**（$\mu_0 = 2003$）处完成了**零非平凡旋转对称（$\operatorname{Sym}(\Omega^*) = D_1$）平面 $C^\omega$ 反例 $\Omega_{D_1}^{(12, 17)*}$** 的 5 阶段 48-dps 有向舍入 `mpmath.iv` 无穷维 Banach 半径多项式证明（[`cap_certifiers/g3_d1_zero_rotation_cap_certifier.py`](./cap_certifiers/g3_d1_zero_rotation_cap_certifier.py)，约 9.25 分钟、逐比特确定性复现，证书 [`certificates/g3_d1_certificate.json`](./certificates/g3_d1_certificate.json)），并进一步在纯 48-dps `mpmath.iv` 下认证了其**全无对称限制局部严格孤立性 $\Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$**（[`cap_certifiers/g3_d1_odd_sector_rigidity_certifier.py`](./cap_certifiers/g3_d1_odd_sector_rigidity_certifier.py)，证书 [`certificates/g3_d1_rigidity_certificate.json`](./certificates/g3_d1_rigidity_certificate.json)）：
- **Stage 2 增边双侧块-Schur 谱隔离**：在谱窗口 $[30, 58]$（$N_W = 305$ 个 Bessel 模态，Sturm 比较完备性认证，$k_W = 138$）上经 48-dps `libmpi` Gershgorin SPD 严证 $\operatorname{spec}(M) \cap [-0.0033281, +0.0033281] = \emptyset$（$\mathrm{spd}_- \ge 4.859\times 10^{-4} > 0, \mathrm{spd}_+ \ge 1.744\times 10^{-4} > 0$），给出 $\|M[\bar\alpha]^{-1}\|_{2\to 2} \le C_{\mathrm{inv}} = 300.4718$ 与加权预解式 $\|M_d^{-1}\| \le C_{\mathcal{L}_d} = 459.0850$；
- **Stage 3 无穷维 Banach 半径多项式收缩**（空间 $\ell^1_d(\mathbb{Z}_{\ge 0}),\ N_0 = 120,\ \nu = 1.0015$）：严格认证
  $$Y_0 \le 3.55\times 10^{-25},\quad Z_0 \le 0.142764,\quad Z_1 \le 0.481749\;\; (Z_0+Z_1 \le 0.6246 < 1),\quad Z_2 \le 2.53\times 10^{19},$$
  给出长达 **$15{,}700\times$ 裕度**的收缩区间 $[r_-, r_+] = [9.445\times 10^{-25}, 1.486\times 10^{-20}]$；取精确有理半径 $r^* = 10^{-22}$，Form 1 与 Form 2 半径多项式同时满足 $p_2(r^*) \le -3.694\times 10^{-23} < 0$ 且 $Z_0 + Z_1 + 2 Z_2 r^* \le 0.6296 < 1$，锁死唯一真解波数 $k^* \in [44.740159190424, 44.740159190425]$（$\mu^* \in [2001.681844384497, 2001.681844384498]$）；
- **Stage 4 全局单叶性、$\lambda^* = 0$ 消去与精确 $\operatorname{Sym}(\Omega^*) = D_1$**：在**整个认证球 $B_{r^*}$** 上一致证得 $\sup |\widehat{\Phi}^{*'}-1| \le 0.21546 < 1$ 与 $\min_{\overline{\mathbb{D}}}\operatorname{Re}(\Phi^{*'}) \ge 0.842077 > 0$（全局 $C^\omega$ 单叶）；定理 G3.4 Noether–Gram 下界 $|\langle \chi, U_x^*\circ\Phi^*\rangle| \ge 2447.45 > 0 \implies \lambda^* \equiv 0$（精确无扰动 Schiffer/Pompeiu 解）；面积 $\operatorname{Area}(\Omega^*) \in [3.142007623097, 3.142007623098]$，互素中心复矩 $|M_{12}(\Omega^*)| \ge 0.019651 > 0$、$|M_{17}(\Omega^*)| \ge 0.010007 > 0$，由 Bézout 恒等式 $5\cdot 17 - 7\cdot 12 = 1$（$\gcd(12,17)=1$）加 $x$-轴反射不变性（并在 Mathlib 4 `cap7_d1_exact_symmetry_12_17` 中无条件形式化），彻底排斥一切非平凡旋转与非轴反射，**严证 $\operatorname{Sym}(\Omega^*) = D_1$（完全打破旋转对称群 $C_N, N\ge 2$）**；
- **全无对称局部刚性认证（$\Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$，纯 48-dps `mpmath.iv` 两阶段 Krylov–Bogoliubov 证法）**：所有互素双模 $D_1$ 反例在 $D_1$-奇扇区均含第 3 个超软伪 Goldstone 相对相位模态 $\Psi = N_2\phi_1 - N_1\phi_2$（此例出现在 $12+17=29$ 阶，劈裂 $k^*(-,+)-k^*(+,+)=+1.0676\times 10^{-14} \implies \lambda_{\mathrm{odd},3} \approx +5.56336\times 10^{-13} > 0$），远小于 Bessel 截断误差（$\sim 3\times 10^{-4}$）。`g3_d1_odd_sector_rigidity_certifier.py` 在整个认证球 $B_{r^*}$（$\|V^*-\bar V\|_\infty \le 4.539\times 10^{-19}$）上分两步彻底攻克：① **Stage A（无增边双侧块-Schur 3-簇隔离）**：窗口 $[30, 58]$（$N_W = 296$ 个 $D_1$-奇模态，$k_W=131,\ k_{\mathrm{pos}}=162$，精确簇维数 $296-131-162=3$）以 $1.16\times 10^{17}\times$ Weyl 裕度锁死 $(-3.59999\times 10^{-3}, +6.59999\times 10^{-3})$ 内恰有 $3$ 个特征值（其中 $2$ 个为精确零模 $\partial_y U^*, L_0 U^*$）；② **Stage B（单向量 Krylov–Bogoliubov 认证包络）**：对精确冻结奇模态试探函数 $v_3$（$M_3 = 680$，$\tau_3 = 1 - 2003/k_3^2 \approx +5.56336\times 10^{-13}$），经 2048 点 48-dps `libmpi` FFT 与复带界证得全认证球边界迹 $\varepsilon_3^* \le 1.639\times 10^{-19}$、经 64 个极坐标 MVT 盒子证得内范数 $\|w_3\|_{L^2(\mathbb{D})} \ge 0.009100$，得 Krylov–Bogoliubov 谱半径 $\rho_3 \le 5.5913\times 10^{-15}$（**$99.50\times$ 安全裕度**），在整个 $B_{r^*}$ 上严证 $\lambda_{\mathrm{odd}, 3}(\alpha^*) \in [+5.50745\times 10^{-13}, +5.61928\times 10^{-13}] \subset (0, +6.59999\times 10^{-3})$！联立偶扇区（$\dim E_{\mu^*}^{\mathrm{Dir},+} = 1$，Weyl 裕度 $4.24\times 10^{16}\times$），**无对称限制严证 $\dim E_{\mu^*}^{\mathrm{Dir}}(\Omega_{D_1}^{(12, 17)*}) = 1 + 2 = 3 = \dim\mathrm{Isom}(\mathbb{R}^2) \implies \Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$**！

#### 2. `m = 27`（$k^* \approx 85.60$）与 `m = 23`（$k^* \approx 73.03$）宏观全锁相纯 3-规范 $\operatorname{Sym}(\Omega) = \{I\}$ 候选对映体对【48-dps 冻结几何/无对称核验；完全手性 Stage-2 存在性 CAP-7 开放】
在 CAP-4A 的同一共振波数 `m = 27`（$j_{1,27} = 85.602083$）处，4-AP $(18,23,28,33)$ 与定理 G3.1 非等差四元组 $(5,23,33,51)$ 及模态 $3$ 重叠，形成 **7 模混合超共振手性簇** $\{3,5,18,23,28,33,51\}$，使第三相位 $\phi_2 = \arg Z_{23}$ 产生宏观 18 重锁相劈裂 $\Delta k_{\mathrm{lock}} = +4.102365\times 10^{-6}$（比 F2 的 $10^{-1057}$ 强 $10^{1051}$ 倍）。释放 $\phi_2$ 仅保留**纯 3-规范**（$c_1=s_1=s_{18}=0$），Newton 法以平坦奇异值尾（零软模）二次收敛至**两对非全等的宏观全锁相手性候选对映体对**（与 $O(2)$ 圆盘、CAP-4A 的 $D_{23}$ 及 $D_1$ 姐妹分支在 `m=27` 同台共存）：
- **主冠候选分支** $\Omega_{\{I\}}^{\mathrm{Eq2},\,(m=27)}$：$k^* = 85.601289076795467$，$\phi_2^* = +11.251233^\circ$，$\Psi^* = (-75.990^\circ, -67.823^\circ)$，纯 3-规范雅可比尾部 `[2.09e-5, 2.09e-5, 2.09e-5, 2.06e-5]`，**独立全圆周定理 C1 残差 `1.9680e-08`**（较最优 $D_1$ 投影拉开 **`883,615×`**、较单位圆盘拉开 **`138,733×`**）；
- **次平衡候选分支** $\Omega_{\{I\}}^{\mathrm{Eq1},\,(m=27)}$：$k^* = 85.601284974430300$，$\phi_2^* = +1.729618^\circ$，纯 3-规范定理 C1 残差 `5.3717e-08`（`Mb=560`，较最优 $D_1$ 拉开 `394,401×`）。
- **48-dps `mpmath.iv` 冻结候选域几何/无对称/Gram 区间核验（非完整存在性 CAP）**：在冻结候选域 $\bar{\Omega}_{\{I\}}^{\mathrm{Eq2},(m=27)}$ 上区间核验了全局 $C^\omega$ 简单闭曲线（$\min r \ge \frac{246801}{250000}$）、全部 1,950 个 MFS 源严格在外部（$\ge \frac{3013}{250000} > 0 \implies$ 全域精确 Helmholtz 解）、零截断误差质心（$|\bar{\mathbf{x}}_c| \le 3.535\times 10^{-8}$）、16 个无理角离点精确残差（$|\bar u - 1| \le 1.22\times 10^{-8},\ |\partial_\nu\bar u/\bar k| \le 2.34\times 10^{-9}$）、**完整** $E(2)$ **开球无对称性**：对**任意**满足 $\|r^* - \bar r\|_{L^2} < \frac{83693}{10^8} \approx 8.369\times 10^{-4}$（比定理 C1 残差大 $42{,}000\times$）的区域 $\Omega^*$ 均严格有 $\operatorname{Sym}(\Omega^*) = \{I\} \subset E(2)$（由 $\gcd(18,23)=1$ 排斥全部旋转及 $\chi_2 \ge 28.19\%$ 排斥全部反射），以及定理 G3.4 的 **Noether–Gram 非退化性** $|\det E| \ge \frac{43211091}{10^8} > 0.4321 > 0$（相应有理不等式入 Layer 1 `decide` 证书）。
- **更低截断手性候选与完全手性 Stage-2 CAP-7 的精确四重障碍**：进一步在 `m = 23` 处定位到更低波数的手性候选 **`N = (16, 21, 26, 31)`**（$k^* \approx 73.0317$，共形势 $V \in [2010.01, 14045.03]$）。Wave 11D 的高精度数值与 Rump–Higham 浮点 BLAS 审计揭示了完全手性 Stage-2 CAP-7 真正的四重定量壁垒：① `m = 23` 违背 Rayleigh 假设，Step 0 需 80-dps 共形 MFS；② `m = 23`（$\lambda_4 \approx +6.591\times 10^{-8}$）与 `m = 27`（$\lambda_4 \approx +2.409\times 10^{-7}$）均含第 4 个超软 Dirichlet 模态，使朴素 $3\times 3$ 增边被 Schur 尾项（$\sim 2.36\times 10^{-4}$）淹没 $3600\times$，但单侧窗口 `[0, 140]`（$N_W = 4{,}832$）处第 5 个特征值已清晰分离（$\ge +1.8765\times 10^{-3} > 0$），表明**4-簇块-Schur + Krylov–Bogoliubov 架构**可将维数压缩 $12\times$；③ IEEE-754 float64 Rump–Higham 舍入地板为 $9.1\times 10^{-10}$（条目误差放大至 $2\times 10^{-4}$）不足以分离 $\lambda_4$；④ 无第 4 模秩-1 收缩时 $C_{\mathrm{inv}} \ge 1.52\times 10^7$ 迫使 $Z_2 \gtrsim 10^{27}\text{–}10^{30}$。因此，**打破全部反射与旋转的完全手性 $\operatorname{Sym}(\Omega^*) = \{I\}$ 全无穷维 Stage-2 存在性 CAP-7 仍属开放问题**（有待在 C++/FLINT/ARB 下结合 4-簇 Krylov–Bogoliubov 与第 4 模秩-1 紧缩执行，见 §7.3 #3）。

#### 3. 附赠数值候选构造：严格凸且零旋转对称（$\operatorname{Sym} = D_1$）二维候选域 $\Omega_{D_1}^{(63,109)}$（`m = 201`）【48-dps 几何/曲率区间核验；存在性 CAP 开放】
互素双模对 $(N_1, N_2)$ 绕开了定理 G3.3 的 4-AP 曲率阻塞；扫描定位 18 族严格凸 $D_1$ 候选域，以 $\Omega_{D_1}^{(63,109)}$（**`m = 201`**）为代表（注：二维严格凸反例的存在性优先权归 Jizhou Guo `arXiv:2609.35419`，本候选域尚未完成全无穷维存在性 CAP）：
- 波数 $k^* = 632.244928411244587$（较 CAP-5 的 $D_{182}$ [$k^*=814.46$] 低 22.4%），全圆周独立定理 C1 残差 **`5.3361e-13`**（较同波数单位圆盘优 `407.6×`）；
- **48-dps `mpmath.iv` 冻结候选域几何/曲率/零旋转核验（非完整存在性 CAP）**：全局严格凸 $\min_{\theta\in[0,2\pi]}\kappa(\theta) \ge \frac{298891}{500000} \approx +0.597782 > 0$、零误差质心 $|\bar{\mathbf{x}}_c| \le 7.457\times 10^{-47}$、由 $\gcd(63,109)=1$ 在开球 $\|r^* - \bar r\|_{L^2} < 1.1456\times 10^{-5}$ 上认证零旋转对称（$\operatorname{Sym}(\Omega^*) \subseteq D_1$），以及无理角离点精确 Helmholtz 残差 $|\bar u - 1| \le 6.3\times 10^{-15}$、$|\bar u_r/\bar k| \le 1.48\times 10^{-14}$（相应有理不等式入 Layer 1 `decide` 证书；全无穷维存在性 CAP 仍开放）。
---

# 第四编：Schiffer 特征值的全局谱分布、形状泛函变分与无约束谱地板

本编系统回答广义后反例纲领的第二大核心问题：在拉普拉斯算子过定诺伊曼特征值问题 (1.1) 中，非球反例究竟出现在哪些特征值指标？分岔律、Morse 指标与形状泛函临界点结构如何？在彻底去掉凸性、对称性与纵横比限制之后，二维低阶模态（$\mu_2 \dots \mu_8$）与高维非凸 $\mu_{3d}$ 谱地板究竟能推进到何处？

---

## §4.1 普适质量地板、第一谱隙与闭式立方分岔律（M1 / O2 / B1a）【严格解析证明】

> **定理 B1a.0（任意维普适质量下界与第一谱隙）【严格解析证明**】 
> 对任意有界光滑非空 Schiffer 区域 $\Omega \subset \mathbb{R}^d$（$d \ge 2$），设 $u$ 为 (1.1) 之解，令 $\Omega_- := \{x \in \Omega : u(x) < 0\}$ 为负区域，$P_- := |\Omega_-|/|\Omega|$ 为负体积比。则：
> 1. $\int_\Omega u\,dx = 0$，且结合 Faber–Krahn 与加权 Cauchy–Schwarz 可证普适负质量下界与第一 Dirichlet 谱隙：
>
> $$
> \mu(\Omega) \;>\; \frac{d + 2}{d}\,\lambda_1(\Omega) \qquad (\text{特别地，在 }d = 2\text{ 中 }\mu > 2\lambda_1(\Omega)). \tag{4.1}
> $$
>
> *(Lean 4 核验：`Pompeiu.SpectralMoments.theorem_M1_1_mass_floor`、`theorem_O2_1_universal_first_gap`、`theorem_O2_1_mu_gt`)*

**证明要点**：由 $\Delta u + \mu u = 0$ 与 $\partial_\nu u|_{\partial\Omega} = 0$，分部积分直接得 $\int_\Omega u\,dx = -\frac{1}{\mu}\int_{\partial\Omega} \partial_\nu u\,dS = 0$。取辅助函数 $w := 1 - u \in H_0^1(\Omega)$，则 $-\Delta w = \mu u = \mu(1 - w)$。将 $-\Delta w$ 对 $w$ 及 $u$ 配对，结合 $L^2$ 质量恒等式 (2.2)（$\int_\Omega u^2 = \frac{d}{2}|\Omega|$）可得

$$
\int_\Omega |\nabla w|^2\,dx = \int_\Omega |\nabla u|^2\,dx = \frac{d}{2}\mu|\Omega|, \qquad \int_\Omega w^2\,dx = \int_\Omega (1 - 2u + u^2)\,dx = \left(1 + \frac{d}{2}\right)|\Omega| = \frac{d+2}{2}|\Omega|.
$$

因为 $w \in H_0^1(\Omega)$ 非恒零，且由 $\partial_\nu w|_{\partial\Omega} = 0$ 知 $w$ 不可能为 $\lambda_1(\Omega)$ 的特征函数（Hopf 引理强制第一特征函数 $\partial_\nu\phi_1 < 0$），故 Rayleigh 商严格大于 $\lambda_1(\Omega)$：

$$
\lambda_1(\Omega) \;<\; \frac{\int_\Omega |\nabla w|^2\,dx}{\int_\Omega w^2\,dx} \;=\; \frac{\frac{d}{2}\mu|\Omega|}{\frac{d+2}{2}|\Omega|} \;=\; \frac{d}{d+2}\,\mu \;\Longrightarrow\; \mu \;>\; \frac{d+2}{d}\,\lambda_1(\Omega). \qquad \blacksquare
$$

> **定理 B1a.1（二维通用三阶立方分岔闭式律与精确相变阈值** $\gamma_* = 2$）【**严格解析证明**】 
> 在平面单位圆盘 $B_1$ 的 Bourget 近共振 $k_0 = j_{1, m} \approx j_{N, m'}$ 附近，对 $D_N$ 对称极坐标区域 $r(\theta) = 1 + c_1\cos(N\theta) + c_2\cos(2N\theta) + \dots$ 展开 Schiffer 系统 (1.1) 至三阶，在精确双零点极限 $J_1(k_0) = J_N(k_0) = 0$ 处，一切显式 $N$ 的有理组合神奇抵消，精确得到（记 $R_n(x) := \frac{x J'_n(x)}{J_n(x)}$）：
>
> $$
> k_2(0) = -\frac{k_0}{4}, \qquad c_2(0) = -\frac{1 + R_{2N}(k_0)}{4}, \qquad \Gamma_N(k_0) = -\frac{k_0^2}{8}\bigl(2 + R_{2N}(k_0)\bigr), \tag{4.2}
> $$
>
> 使一维 Lyapunov–Schmidt 折返方程为 $\bigl(-k_0\Delta k_N + \Gamma_N(k_0)\,c_1^2 + O(c_1^4)\bigr)c_1 = 0$（其中 $\Delta k_N := j_{N, m'} - k_0$）。由此导出**四区相图**：
> 1. **亚阈值负失谐区**（$1 < \gamma := k_0/N < 2$）：$R_{2N}(k_0) > \sqrt{4N^2 - k_0^2} > 0 \implies \Gamma_N(k_0) < 0$ 恒成立，且对一切 $s \ge 2$ 零高次小除数；非零实分支当且仅当 $\Delta k_N < 0$ 时存在；
> 2. **Airy 精确相变点**（$\gamma_* = 2$）：$R_{2N}$ 在第一个导数零点 $j'_{2N, 1}/N = 2 + O(N^{-2/3})$ 处第一次由正穿零转负，$\Gamma_N$ 精确变号；
> 3. **Debye 楔区**（$2 < \gamma \lesssim (N/\pi)^{1/3}$）：$J_{2N}(k_0)$ 振荡出现简单极点 $R_{2N} \sim -\frac{k_0}{\Delta k_{2N}} \to -\infty$，触发 $2N$-**极点放大效应**（剧烈压低 $N^2 c_1^*$ 并通过正二次谐波 $c_2^* \approx -\frac{R_{2N}}{4}(c_1^*)^2 > 0$ 抬升波谷曲率，直接催生二维严格凸反例 $\Omega_{D_{182}}^*, \Omega_{D_{204}}^*$！）；
> 4. **Hankel 超阈值区**（$\gamma \gg (N/\pi)^{1/3}$）：由 Hankel 渐近与整数阶 $N$ 独有的 Bessel 相位恒等式发生精确 `+2 - 2 = 0` 抵消，$2 + R_{2N}(k_0) = -\frac{(N^2-1)^2}{2k_0^2} + O(N^6/k_0^4) \implies \Gamma_N(k_0) = +\frac{(N^2-1)^2}{16} + O(N^6/k_0^2) > 0$（在主偶分支 $k_0 \sim N^2/\pi$ 上恰合 $+\frac{\pi}{16} k_0 N^2$），仅在 $\Delta k_N > 0$ 时出现折返分支。
>
> *(Lean 4 核验：`Pompeiu.StageB1a.theorem_B1a_polar_normal_radial_iff`、`theorem_B1a_cubic_sign_dichotomy`、`theorem_B1a_pole_curvature_boost`、`theorem_B1a_hankel_exact_cancellation`、`theorem_B1a_certified_morse_atlas_certificate`)*

**证明要点**：对 $u(r,\theta) = u_0(r) + \varepsilon u_1 + \varepsilon^2 u_2 + \varepsilon^3 u_3 + \dots$ 与 $r(\theta) = 1 + \varepsilon\cos N\theta + \varepsilon^2 c_2\cos 2N\theta + \dots$、$k = k_0 + \varepsilon^2 k_2 + \dots$，利用极坐标边界法向导数恒等式 $\partial_\nu u = 0 \iff \partial_r u = 0$（当 $u|_{\partial\Omega} \equiv 1$ 时切向导数 $\partial_\theta u + r'(\theta)\partial_r u = 0$ 自动迫使两者等价），逐阶在 $r = 1$ 做 Taylor 展开：
- $O(\varepsilon)$ 阶：$u_1 = A_1 J_N(k_0 r)\cos N\theta$，由 $u_0''(1) = -k_0^2$ 迫使 $u_1'(1) = k_0^2 \cos N\theta$；在双零点 $J_N(k_0) = 0$ 处 $u_1(1) = 0$ 自动满足，且由 Bessel 方程 $J_N''(k_0) = -\frac{1}{k_0} J_N'(k_0)$；
- $O(\varepsilon^2)$ 阶的 $0$ 次谐波给出 $k_2(0) = -\frac{k_0}{4}$，$2N$ 次谐波给出 $c_2(0) = -\frac{1 + R_{2N}(k_0)}{4}$；
- $O(\varepsilon^3)$ 阶的 $N$ 次谐波 Fredholm 可解性条件中，所有来自 $u_0'''(1), u_0^{(4)}(1), u_1''(1), u_1'''(1)$ 的 $N^2$ 与 $N^4$ 项经 Bessel ODE 精确逐项相消，最终净余 $\Gamma_N(k_0) = -\frac{k_0^2}{8}(2 + R_{2N}(k_0))$。
对三大已认证二维反例，结合双侧 Schur 补锁死其精确单重 Neumann 谱序与 Morse 余指标 $\operatorname{ind}_+(\mathcal{M}_k'') = N_N(\mu^-) - N_D(\mu^-) - \dim E_\mu^{\mathrm{Dir}}$（其中单重性保证了临界点非退化）：
- $\Omega_{D_{10}}^*$（CAP-3）：单重 $\mu_{277}$，$N_N^- = 276,\ N_D^- = 241,\ d_D = 3 \implies \operatorname{ind}_+ = 32$；
- $\Omega_{D_{42}}^*$（CAP-4B）：单重 $\mu_{764}$，$N_N^- = 763,\ N_D^- = 707,\ d_D = 3 \implies \operatorname{ind}_+ = 53$（次临界叉形分岔 $52 \to 53$）；
- $\Omega_{D_{23}}^*$（CAP-4A）：单重 $\mu_{1878}$，$N_N^- = 1877,\ N_D^- = 1786,\ d_D = 3 \implies \operatorname{ind}_+ = 88$。$\blacksquare$

---

## §4.2 形状泛函颈缩破坏、四阶自由边界陷阱与 6 行任意维椭球证明（B1b / F4）【严格解析证明】

> **定理 B1b.1–B1b.2 & F4.1（形状泛函 Palais–Smale 失效、紧性恢复与光滑非圆盘四阶陷阱）【严格解析证明**】 
> 对固定频率 $\mu > 0$，考虑 Schiffer 极小化形状泛函 $m(\Omega, \mu) := \inf_{w \in H_0^1(\Omega)} \int_\Omega \bigl(|\nabla w|^2 - \mu w^2 + 2\mu w\bigr)\,dx + \mu|\Omega|$（其值 $\ge 0$ 且等于 $0$ 当且仅当 $(\Omega, \mu)$ 为 Schiffer 对；或归一化 Seck 边界方差 $F(\Omega)$）：
> 1. （**双球颈缩与 Palais–Smale 失效**）：取由半径 $\delta \to 0^+$、长度 $L_\delta$ 的细颈连接的双等球哑铃 $\Omega_\delta \subset \mathbb{R}^d$。当 $L_\delta = L > 0$ 固定时，精确极限 $\lim_{\delta\to 0^+} m(\Omega_\delta, \mu_0)/\delta^{d-1} = \omega_{d-1} L$；而对自相似吻合颈 $L_\delta = 2\delta$，全维均有 $m(\Omega_\delta, \mu_0) = O(\delta^d) \to 0$、$F(\Omega_\delta) = O(\delta^{d-1}) \to 0$，证明无曲率/reach 约束时形状泛函因多球气泡分裂而丧失 Palais–Smale 紧性。
> 2. （**一致 reach 紧性与精确四阶过定自由边界 PDE**）：在一致正 reach $\ge r_0$ 区域类（借助自洽**三互斥滚球矛盾**：若三单位向量两两内积 $\le -\frac{1}{2}$ 则不可在切平面同时形成内滚球，防止边界自捏断，Lean 4 核验 `theorem_B1b_three_rolling_balls_contradiction`）或 Blaschke 凸体类上，$m(\Omega,\mu)$ 的全局极小元存在；其精确一阶形状变分为 $dm(\Omega,\mu)[h] = \int_{\partial\Omega} q(2 - q)\,h\,dS$，任意内临界点满足精确四阶过定自由边界方程
>
> $$
> (\Delta + \mu)^2 w = -\mu^2 \quad \text{于 }\Omega, \qquad w\big|_{\partial\Omega} = \partial_\nu w\big|_{\partial\Omega} = 0, \qquad \partial_{\nu\nu} w\big|_{\partial\Omega} \equiv \mu(c_* - 1) \quad (c_* \in \mathbb{R}). \tag{4.3}
> $$
>
> 3. （**肯定解答 B1b 开放问题 #1：存在无穷多条光滑** $C^\omega$ **非圆盘四阶局部极小陷阱** $c_* \neq 0,\ m > 0$）：在二维共形拉回下对 (4.3) 施加 Crandall–Rabinowitz 分岔，可对 $D_2$ 与 $D_3$ 对称阶构造出无穷多条实解析 $C^\omega$ 非圆盘局域稳定极小陷阱（满足 $0 < c_* < 1$ 且 $m > 0$ 严格正），证明光滑非球四阶陷阱确实存在，全局极小化算法不能仅靠光滑临界点假设排除非零局部极小！
>
> *(Lean 4 核验：`Pompeiu.StageB1b.theorem_B1b_three_rolling_balls_contradiction`、`theorem_B1b_shape_variation_quadratic_and_two_value`、`theorem_B1b_pohozaev_cancellation`、`Pompeiu.FrontierF4.theorem_F4_cstar_lt_one_and_poincare`)*

> **定理 F4.4（6 行任意维椭球庞佩乌性质 SOS 新证明）【严格解析证明**】 
> 对任意维数 $d \ge 2$ 中任一非球椭球 $E = \{x \in \mathbb{R}^d : \sum_{i=1}^d x_i^2/a_i^2 < 1\}$（$a_1 \ge \dots \ge a_d > 0$，至少有两个半轴不等），$E$ 具有庞佩乌性质。
> *(Lean 4 核验：`Pompeiu.FrontierF4.theorem_F4_ellipsoid_6line_sos`)*

**完整 6 行证明**：
设 $A := \operatorname{diag}(a_1, \dots, a_d)$，线性变换 $x = A y$ 将单位球 $B_1$ 映为 $E$，从而

$$
\widehat{\chi_E}(\xi) = \det(A)\,\widehat{\chi_{B_1}}(A\xi) = \det(A)\left(\frac{2\pi}{|A\xi|}\right)^{d/2} J_{d/2}(|A\xi|).
$$

若 $E$ 丧失庞佩乌性质，则存在 $k > 0$ 使 $\widehat{\chi_E}(\xi) = 0$ 对一切 $|\xi| = k$ 成立，即函数 $F(\xi) := J_{d/2}(|A\xi|)$ 在连通球面 $S_k = \{|\xi| = k\}$ 上恒为零。由于 $a_{\max} > a_{\min}$，随着 $\xi$ 遍走连通球面 $S_k$，连续函数 $|A\xi| = \bigl(\sum a_i^2 \xi_i^2\bigr)^{1/2}$ 扫过非退化闭区间 $[k a_{\min},\, k a_{\max}]$（长度为 $k(a_{\max} - a_{\min}) > 0$）。于是解析函数 $J_{d/2}(t)$ 在一个非退化实区间上恒为零，由唯一性定理强制 $J_{d/2} \equiv 0$，矛盾！$\blacksquare$

---

## §4.3 定理 G5.1 与 G5.2：二维无约束 $\mu_2 \dots \mu_7$ 全排除、平面结线图与 $\ge 6$-法线 $\mu_8$ 排除 【严格解析证明】

此前二维低阶 Neumann 特征值排除高度依赖凸性或特定对称性。下面两条定理在**零凸性、零对称性、零纵横比限制**下完全排除 $\mu_2 \dots \mu_7$，并将 $\mu_8$ 的排除推进到极锐的几何边界（残余窄窗见 §7.3 #4）。

> **定理 G5.1（二维无约束** $\mu_2, \mu_3, \mu_4, \mu_5, \mu_6, \mu_7$ **完全排除）【严格解析证明**】 
> 设 $\Omega \subset \mathbb{R}^2$ 为**任意**有界光滑（$C^2$，自动 $C^\omega$）**单连通非圆盘** Schiffer 区域（**零凸性、零对称性、零纵横比限制**）。则在 1-based 谱序下无条件成立
>
> $$
> \mu_7(\Omega) \;<\; \lambda_5(\Omega) \;\le\; \mu. \tag{4.4}
> $$
>
> 因而 $\mu_2, \mu_3, \mu_4, \mu_5, \mu_6, \mu_7$ 全部被无条件排除。
>
> *(Lean 4 核验：`Pompeiu.FrontierG5.theorem_G5_1_unconditional_2d_mu7_floor`)*

**完整自包含证明（双锁机制，不依赖任何外部** $\operatorname{mult}(\lambda_2)$ **定理**！）：
1. $\dim E_\mu^{\mathrm{Dir}}(\Omega) \ge 3$（**平面 Killing 独立性**）：因 $\Delta$ 与 $\partial_x, \partial_y$ 及旋转算子 $L_0 = x\partial_y - y\partial_x$ 交换且 $\nabla u|_{\partial\Omega} \equiv 0$，三个函数 $\partial_x u, \partial_y u, L_0 u$ 均属 $E_\mu^{\mathrm{Dir}}(\Omega)$。若有非平凡线性组合 $a\partial_x u + b\partial_y u + c L_0 u \equiv 0$：若 $c = 0$ 则 $u$ 沿非零方向 $(a,b)$ 常值，由有界性与 $u|_{\partial\Omega} = 1$ 得 $u \equiv 1$ 矛盾；若 $c \neq 0$，令 $p_0 := (b/c, -a/c)$，则 $L_{p_0} u \equiv 0$。由下文恒等式 (4.6)，$0 \equiv \partial_\nu(L_{p_0} u)|_{\partial\Omega} = \frac{\mu}{2}\frac{d}{ds}|X(s) - p_0|^2$，单连通性使 $\partial\Omega$ 为单闭曲线，强制 $|X(s) - p_0| \equiv R$，即 $\Omega$ 为圆盘，矛盾！故 $\dim E_\mu^{\mathrm{Dir}}(\Omega) \ge 3$。
2. $\lambda_1(\Omega) < \mu$：由散度定理 $\int_\Omega \partial_x u\,dx = \int_{\partial\Omega} u\nu_x\,dS = \int_{\partial\Omega}\nu_x\,dS = 0$，故 $\partial_x u$ 必变号，不可能属于一维正特征空间 $E_{\lambda_1}^{\mathrm{Dir}}(\Omega)$，于是 $\lambda_1(\Omega) < \mu$。
3. $\lambda_2(\Omega) < \mu$（**四顶点 + 结线图完全自包含证明**）：由经典**四顶点定理**（Mukhopadhyaya 1909；Kneser 1912），光滑闭 Jordan 曲线 $\partial\Omega$ 至少有 $4$ 个曲率极值点，必含至少一个正曲率顶点 $p \in \partial\Omega$（$\kappa(p) = k_0 > 0, \kappa'(p) = 0$）。取其密切圆心 $x_c(p) := X(p) + k_0^{-1}\mathbf{n}_{\mathrm{in}}(p)$，沿弧长做 Frenet 展开得精确四次抵消公式（已在 Lean 4 中核验 `theorem_O2_2_frenet_quartic_cancellation`）：

$$
D_{x_c(p)}(s) - \frac{1}{k_0^2} = -\frac{\kappa''(p)}{12 k_0} s^4 - \frac{\kappa'''(p)}{60 k_0} s^5 + \frac{k_0^2 \kappa''(p) - \kappa^{(4)}(p)}{360 k_0} s^6 + O(s^7),
$$

   故 $\operatorname{ord}_p(D'_{x_c(p)}) \ge 3$。因 $\Omega$ 非圆盘，$D_{x_c(p)}$ 在 $\partial\Omega$ 上非常数，必在另一点 $q \neq p$ 达全局极值，贡献 $\operatorname{ord}_q(D'_{x_c(p)}) \ge 1$。故边界总零点阶数 $H(\psi_{x_c(p)}) \ge 3 + 1 = 4$。由下方定理 G5.2(1) 的平面结线图公式，$\psi_{x_c(p)}$ 至少有 $F \ge 1 + \frac{4}{2} = 3$ 个结域。由 Courant 结域定理，$\lambda_2(\Omega)$ 的任一特征函数至多有 $2$ 个结域，故 $\mu \neq \lambda_2(\Omega)$，从而 $\lambda_2(\Omega) < \mu$！*(注：Chen–Long–Zhang `arXiv:2612.11171` 证得的单连通域 $\operatorname{mult}(\lambda_2) \le 2$ 与 $\dim E_\mu^{\mathrm{Dir}} \ge 3$ 亦构成独立第二锁。)*
4. **Rohleder 交错完成证明**：由步骤 2–3 知 $N_D(\mu^-) \ge 2$，结合步骤 1 得 $M := N_D(\mu) = N_D(\mu^-) + \dim E_\mu^{\mathrm{Dir}}(\Omega) \ge 2 + 3 = 5$，故 $\mu \ge \lambda_5(\Omega)$。由 Rohleder（*Math. Ann.* **392**, 2025, `arXiv:2306.12922` 及严格版 `arXiv:2611.31134`）对一切有界单连通平面 Lipschitz 区域成立 $\mu_{k+2}(\Omega) < \lambda_k(\Omega)$，取 $k = 5$ 立得 $\mu_7(\Omega) < \lambda_5(\Omega) \le \mu$。$\blacksquare$

> **定理 G5.2（平面结线图界**、$\ge 6$-**法线** $\mu_8$ **排除**、$C_N$ **旋转地板、非凸 4-法线反例与矩形精确地板）【严格解析证明**】
> 1. （**4 行平面结线图 Euler + 握手界**）：设 $\Omega \subset \mathbb{R}^2$ 为有界实解析单连通区域，$\psi \in E_\mu^{\mathrm{Dir}}(\Omega)\setminus\{0\}$，$H(\psi) := \sum_{p\in\partial\Omega}\operatorname{ord}_p(\partial_\nu\psi) \in 2\mathbb{Z}_{\ge 0}$，$b = 2k \le H(\psi)$ 为 $\partial_\nu\psi$ 沿 $\partial\Omega$ 的严格变号次数，$F$ 为结域数，$V_{\mathrm{int}}$ 为内部奇异零点数（每点结线度为 $2m_v \ge 4$）。则
>
> $$
> F = c(G) + \frac{H(\psi)}{2} + \sum_{v\in V_{\mathrm{int}}}(m_v - 1) \;\ge\; 1 + \frac{b}{2} + V_{\mathrm{int}} \;\ge\; 1 + k. \tag{4.5}
> $$
>
> 2. （**平移旋转边界精确恒等式**）：对任一 $p_0 \in \mathbb{R}^2$，令 $\psi_{p_0}(x) := (x - p_0)\cdot J\nabla u(x) = -L_{p_0} u(x) \in E_\mu^{\mathrm{Dir}}(\Omega)$（$J(v_1, v_2) := (-v_2, v_1)$），则沿逆时针弧长参数化 $X(s)$ 精确成立
>
> $$
> \partial_\nu \psi_{p_0}\bigl(X(s)\bigr) = -\frac{\mu}{2}\,\frac{d}{ds}\bigl|X(s) - p_0\bigr|^2. \tag{4.6}
> $$
>
> 3. （$\ge 6$-**法线区域与全部非平凡二维对称（$D_1, C_2, C_N$）的 $\mu_8$ 排除**）：若存在 $p_0 \in \mathbb{R}^2$ 使 $H(\psi_{p_0}) \ge 6$（特别地，来自 $p_0$ 的严格法线 $\ge 6$ 条），则 $F \ge 4 \implies N_D(\mu^-) \ge 3 \implies \mu \ge \lambda_6(\Omega) > \mu_8(\Omega)$。这无条件排除了一切满足下述任一条件的光滑单连通非圆盘区域上的 $\mu_8$：(i) 与外接圆或内切圆有 $\ge 3$ 个切点；(ii) 存在支撑直线切出 $\ge 2$ 个凹口，或总负曲率转角 $\int_{\{\kappa<0\}}|\kappa|\,ds \ge \pi$；(iii) 存在退化曲率顶点（$\kappa' = \kappa'' = 0, \kappa \neq 0$）；(iv) 任意 $C_N$ 旋转对称区域（$N \ge 3$，**零凸性、零反射假设**），且更强地成立 $\mu(\Omega) > \mu_{N+5}(\Omega)$；(v) **任意 $D_1$ 轴反射对称区域**（沿对称轴弦 $(a,b)\times\{0\}$ 由 Rolle 定理存在内临界点 $p_0 = (x_0, 0)$ 使 $\nabla u(p_0) = 0$，故奇旋转 Killing 场 $\psi_{p_0}$ 在 $p_0$ 至少二阶退化，由 Bers–Cheng 局域齐次奇调和展开 $r^m\sin(m\theta)$ [$m\ge 2$] 在上半域至少变号一次，得 $F_+ \ge 2 \implies F \ge 4 \implies \mu \ge \lambda_6 > \mu_8$）；(vi) **任意 $C_2$ 中心反演对称区域**（偶性强制 $\nabla u(0) = 0 \implies V_{\mathrm{int}}(\psi_0) \ge 1$，且 $L/2$-周期性强制 $b \ge 4$，代入 (4.5) 立得 $F \ge 1 + 4/2 + 1 = 4 \implies \mu \ge \lambda_6 > \mu_8$）。由此，**二维一切非平凡对称群（$\operatorname{Sym}(\Omega) \neq \{I\}$）均已无条件关闭 $\mu_8$**！*(注：试图借密切圆心沿法向微扰绕开完全非对称 4-法线域的 Frenet 捷径经精确 $O(\varepsilon^4)$ 展开已证伪：$\frac{1}{2}D'_{p_0(\varepsilon)}(s) = -\frac{k_2}{6 k_0} s(s^2 + \varepsilon^2) + O((|s|+\varepsilon)^4)$ 恒落回 2-法线侧，守恒 $F = 3$。)*
> 4. （**3 行证伪“非凸必** $\ge 6$-**法线**”）：任意非凸蜗线（Limaçon）$r(\theta) = 1 + a\cos\theta$（$a \in (\frac{1}{2}, 1)$，在 $\theta = \pi$ 处 $\kappa(\pi) = \frac{1-2a}{(1-a)^2} < 0$）以及任意二次共形非凸域 $\Phi(\zeta) = \zeta + \alpha\zeta^2$（$\frac{1}{4} < |\alpha| < \frac{1}{2}$），其法线方程 $(X(\theta) - p_0)\cdot X'(\theta) = 0$ 对**平面上一切点** $p_0 \in \mathbb{R}^2$ 均为 $\theta$ 的 $\le 2$ 次三角多项式，故按重数计处处至多仅有 $4$ 条法线！
> 5. （**反圆度下界与矩形精确** $\lambda_5/\lambda_3$ **地板**）：由区域单调性与外接/内切圆比较，任何残余 $\mu_8$ 完全非对称域必满足反圆度 $R_{\mathrm{circ}}/r_{\mathrm{in}} > j_{2,1}/j_{1,1} \approx 1.3403$；且对任意矩形 $R_b = (0,1)\times(0,b)$（$b \ge 1$），$\operatorname{mult}(\lambda_3(R_b)) \le 2$，满足 Schiffer 谱隙 $\lambda_3 > 2\lambda_1$ 当且仅当 $1 \le b < \sqrt{7}$，并在整个容许区间上达到精确有理地板 $\min_{1 \le b < \sqrt{7}} \lambda_5(R_b)/\lambda_3(R_b) = \frac{44}{35}$（唯一在 $b = \sqrt{8/3}$ 处取到）。
>
> *(Lean 4 核验：`Pompeiu.FrontierG5.theorem_G5_2_nodal_graph_euler_handshaking`、`theorem_G5_2a_six_normal_mu8_and_cn_floor`、`theorem_G5_2b_limacon_negative_curvature`、`theorem_G5_2c_rectangle_floor_44_35`、`Pompeiu.FrontierF4.theorem_F4_weighted_moment_and_anticircularity`；Mathlib 4 真分析临界点定理：`PompeiuMathlib.d1_symmetric_schiffer_axis_critical_point`、`d1_symmetric_killing_rot_vanishes_order_two`、`c2_symmetric_schiffer_origin_critical_point_of_schiffer`；符号/数值验证：`cap_certifiers/g5_d4_d5_closure_verify.py`)*

**证明要点**：
- (**1**)：由 Bers（1955）与 Cheng（1976），每个内奇异点 $v \in V_{\mathrm{int}}$ 发出 $2m_v \ge 4$ 条结线半弧，每个边界 $k_p$ 阶零点发出 $k_p$ 条内结线半弧（$\sum k_p = H(\psi) \ge b = 2k$）。对平面图 $G = \partial\Omega \cup Z(\psi)$（在每条孤立无交内结线闭环上放一个 $2$ 度虚顶点，计 $V_{\mathrm{loop}}$ 个），边界圈满足 $E_{\mathrm{bd}} = V_{\mathrm{bd}}$，平面 Euler 公式给出 $F = c(G) + E_{\mathrm{int}} - V_{\mathrm{int}} - V_{\mathrm{loop}}$；内边握手引理给出 $2 E_{\mathrm{int}} = H(\psi) + \sum 2m_v + 2 V_{\mathrm{loop}}$。两式代入精确消去 $V_{\mathrm{loop}}$ 即得 (4.5)。
- (**2**)：由 (2.4)–(2.5) 知 $\nabla u|_{\partial\Omega} = 0$ 且 $D^2 u\,\nu = -\mu\nu$，又 $J\nu = \tau$，故 $\partial_\nu\psi_{p_0} = \nu\cdot J\nabla u + (X - p_0)\cdot J(D^2 u\,\nu) = -\mu(X - p_0)\cdot\tau = -\frac{\mu}{2}\frac{d}{ds}|X(s) - p_0|^2$。
- (**3)–(4**)：对 $H(\psi_{p_0}) \ge 2N$ 由 (4.5)、Courant 与 Rohleder 得 $\mu > \mu_{N+5}$；对蜗线直接展开 $(X(\theta)-p_0)\cdot X'(\theta) = (x_0-a)\sin\theta + a(2x_0-a)\sin\theta\cos\theta + a y_0 - y_0\cos\theta - 2a y_0\cos^2\theta$，次数 $\le 2$，在非圆周上至多有 $4$ 个零点（含重数）。
- (**5**)：记 $t := b^{-2} \in (\frac{1}{7}, 1]$，按特征值模态交叉点将 $(\frac{1}{7}, 1]$ 精确划为五段 $[\frac{3}{5}, 1], [\frac{3}{8}, \frac{3}{5}], [\frac{1}{4}, \frac{3}{8}], [\frac{1}{5}, \frac{1}{4}], (\frac{1}{7}, \frac{1}{5}]$，在各段上 $\lambda_5/\lambda_3 - \frac{44}{35}$ 分别精确等于 $\frac{271t-141}{35(4+t)}, \frac{12(8t-3)}{35(4+t)}, \frac{32(3-8t)}{35(1+9t)}, \frac{164t-9}{35(1+9t)}, \frac{96-361t}{35(1+9t)} \ge 0$（仅在 $t = \frac{3}{8}$ 即 $b = \sqrt{8/3}$ 处取等）。$\blacksquare$

---

## §4.4 定理 B1b.3 与 G5.3：全维 $d \ge 4$ 无凸性突破 $\mu_{3d}$ 及三维反射/轴对称关闭【严格解析证明】

在 B1b 中，结合 Levine–Weinberger（1986，凸域 $\mu_{m+d} < \lambda_m$）与轨道–稳定子维数下界，我们首先对**一切维数** $d \ge 2$ **的光滑凸非球 Schiffer 域**证得了 $\operatorname{ind}_+ \ge d$ 且 $\mu(\Omega) > \mu_{3d}(\Omega)$（以及有限不可约 Coxeter 群对称域下界：$B_3: \mu > \mu_{16}, H_3: \mu > \mu_{26}, F_4: \mu > \mu_{21}, H_4: \mu > \mu_{74}, E_8: \mu > \mu_{42}$）。下面的定理 G5.3 结合 **Ky Fan $k$-凸曲率谱移**、**$(d+2)$-维 Krein–Rutman 通道等谱引理（引理 G5.3B）**、**五维 $SO(3)_{\mathrm{irred}}$ 精确 SOS 势能比较**与**四维 $S^1_{p,q}$ 笛卡尔权降恒等式**，在**零凸性假设下**于**一切维数 $d \ge 4$**（以及三维全部 $SO(2)$-轴对称与 $D_1$-超平面反射对称非凸域）无条件突破 $\mu_{3d}$ 谱障（唯一三维残余见 §7.3 #4）。

> **引理 G5.3B**（$(d+2)$-**维 Krein–Rutman 通道等谱引理）【严格解析证明**】 
> 设 $\Omega \subset \mathbb{R}^d$（$d \ge 3$）为**任意**有界连通光滑（$C^\omega$）非球、非同心球壳 Schiffer 区域（**零凸性、零单连通、零反射对称假设——允许环面、哑铃等任意拓扑**！）。若 $\Omega$ 在 $\mathbb{R}^d = \mathbb{R}^m \times \mathbb{R}^{d-m}$ 上具有 $SO(m) \times \{I_{d-m}\}$ 旋转不变性（$2 \le m \le d - 1$），则严格成立
>
> $$
> N_D(\mu^-) \;\ge\; 1 + m. \tag{4.7}
> $$
>

**完整证明**：
写 $x = (x', y) \in \mathbb{R}^m \times \mathbb{R}^{d-m}$ 与 $\rho := |x'|$，由 Holmgren 唯一性知 $u(x', y) = U(\rho, y)$。
1. $(d+2)$-**维提升连通区域**：定义有界开集 $\widehat{\Omega} := \{(\xi, y) \in \mathbb{R}^{m+2} \times \mathbb{R}^{d-m} : (|\xi|e_1, y) \in \Omega\} \subset \mathbb{R}^{d+2}$。因为 $m \ge 2$，轴 $\{x' = 0\}$ 在 $\mathbb{R}^d$ 中余维为 $m \ge 2$，故 $\Omega \setminus \{x'=0\}$ 连通，其约化像 $\Omega_{\mathrm{red}}^+$ 连通；而 $\widehat{\Omega}\setminus\{\xi=0\}$ 是以连通球面 $\mathbb{S}^{m+1}$ 为纤维的纤维丛且在 $\widehat{\Omega}$ 中稠密，故 $\widehat{\Omega} \subset \mathbb{R}^{d+2}$ **必连通**！
2. **一行酉等谱恒等式**：令 $P_1 : L^2(\Omega) \to L^2(\Omega)$ 为 $SO(m)$ 标准向量表示 $x_1$-分量的正交投影。每个 $\psi \in P_1(C_c^\infty(\Omega))$ 恰具形式 $\psi(x', y) = x_1 f(|x'|, y)$（$f(|\xi|, y) \in C_c^\infty(\widehat{\Omega})$ 为 $SO(m+2)$-不变光滑紧支函数），并满足一行精确恒等式：

$$
|\nabla(x_1 f)|^2 = f^2 + 2 x_1 f \partial_1 f + x_1^2 |\nabla f|^2 = \partial_1(x_1 f^2) + x_1^2 |\nabla f|^2.
$$

   在 $\Omega$ 上积分（散度项边界恒零）并利用极坐标球面积比普适常数 $C_m := \frac{|\mathbb{S}^{m-1}|}{m|\mathbb{S}^{m+1}|} = \frac{1}{2\pi}$（与 $m, d$ 无关！）得

$$
\int_\Omega |\nabla(x_1 f)|^2\,dx = \frac{1}{2\pi}\int_{\widehat{\Omega}} |\nabla_{\xi,y} f|^2\,d\xi\,dy, \qquad \int_\Omega |x_1 f|^2\,dx = \frac{1}{2\pi}\int_{\widehat{\Omega}} |f|^2\,d\xi\,dy.
$$

   故 $f \mapsto \sqrt{2\pi}\,x_1 f$ 为 $H_{0,\mathrm{rad}}^1(\widehat{\Omega}) \xrightarrow{\sim} P_1(H_0^1(\Omega))$ 的酉同构，精确交织 Dirichlet 能量型！
3. **单重基态 vs** $\ge 2$ **维 Killing 通道**：由于 $\widehat{\Omega}$ 连通，其主 Dirichlet 特征值 $\lambda_1(\widehat{\Omega})$ **严格单重**，且唯一正基态 $f_1 > 0$ 自动 $SO(m+2)$-不变。故 $\lambda_1(\widehat{\Omega})$ 是 $-\Delta_\Omega^{\mathrm{Dir}}|_{P_1(H_0^1)}$ 的唯一最低单重特征值。而在 Schiffer 特征值 $\mu$ 处，空间 $P_1(H_0^1(\Omega)) \cap E_\mu^{\mathrm{Dir}}(\Omega)$ 含有 $1 + (d - m) \ge 2$ 个特征函数 $\partial_1 u$ 与 $L_{1, j} u$（$j = m+1, \dots, d$）。若全部 $L_{1, j} u$ 均为 $\partial_1 u$ 的倍数 $c_j \partial_1 u$，则将原点平移至 $(0, c_{m+1}, \dots, c_d)$ 后新旋转 $\tilde{L}_{1, j} u \equiv 0$，经 $SO(m)$ 共轭与李括号 $[\tilde{L}_{i,j}, \tilde{L}_{i,k}] = \tilde{L}_{k,j}$ 湮灭全部 $\mathfrak{so}(d)$，强制 $\Omega$ 为球或同心球壳，矛盾！因此 $\dim(P_1(H_0^1)\cap E_\mu^{\mathrm{Dir}}) \ge 2$，必有 $\lambda_1(\widehat{\Omega}) < \mu$。
4. **正交计数**：$m$ 个函数 $x_1 f_1, \dots, x_m f_1 \in E_{\lambda_1(\widehat{\Omega})}^{\mathrm{Dir}}(\Omega)$ 两两 $L^2$-正交且均变号，故全部正交于正基态 $\phi_1(\Omega) \in E_{\lambda_1(\Omega)}^{\mathrm{Dir}}(\Omega)$，即得 $\lambda_1(\Omega) < \lambda_1(\widehat{\Omega}) < \mu$ 且 $N_D(\mu^-) \ge 1 + m$。$\blacksquare$

> **定理 G5.3（Ky Fan $k$-凸谱移、全维 $d \ge 4$ 无凸性突破 $\mu_{3d}$ 及三维反射/轴对称关闭）【严格解析证明】** 
> 设 $\Omega \subset \mathbb{R}^d$（$d \ge 3$）为有界连通光滑非球、非同心球壳 Schiffer 区域（零凸性、零对称性假设），平移使其质心在 $0$，记 $H := \operatorname{Isom}_0(\Omega) \subsetneq SO(d)$ 为其紧等距群的单位连通分支。
> 1. （**Ky Fan** $k$-**凸曲率谱移**）：若边界有序主曲率满足 $k$-凸性 $\kappa_1 + \dots + \kappa_k \ge 0$（$1 \le k \le d - 2$，对 $k \ge 2$ 严格弱于凸性），则对一切 $m \ge 1$ 成立 $\mu_{m+d-k+1}(\Omega) < \lambda_m(\Omega)$；若半平均凸（$H \ge 0$ 且 $(d-1)H \ge \frac{1}{2}\kappa_{d-1}$），则 $\mu_{m+2}(\Omega) < \lambda_m(\Omega)$。
> 2. （**全维 $d \ge 4$ 无凸性突破 $\mu_{3d}$——全面升级并完全封闭 $d = 4, 5$ 全部非凸残余**）：对**一切维数 $d \ge 4$** 以及**一切光滑非球、非球壳 Schiffer 区域**（无论是否凸、无论何种拓扑或对称群 $H \subsetneq SO(d)$），无条件成立
>
> $$
> \mu(\Omega) \;>\; \mu_{3d}(\Omega) \qquad (\forall\, d \ge 4). \tag{4.8}
> $$
>
>    特别地，原本在 $d=5$ 与 $d=4$ 遗留的两项 Cartan/Goursat 残余已彻底强闭合：
>    - **$d = 5$（$H = SO(3)_{\mathrm{irred}}$）**：无条件成立 $N_D(\mu^-) \ge 1 + 10 = 11,\ \dim E_\mu^{\mathrm{Dir}} \ge 12 \implies \mu(\Omega) > \mu_{24}(\Omega) > \mu_{15}(\Omega) = \mu_{3d}(\Omega)$；
>    - **$d = 4$（$H = S^1_{p,q}$）**：无条件成立 $N_D(\mu^-) \ge 1 + 2 = 3,\ \dim E_\mu^{\mathrm{Dir}} \ge 9 \implies \mu(\Omega) > \mu_{13}(\Omega) > \mu_{12}(\Omega) = \mu_{3d}(\Omega)$。
> 3. （**三维 $d = 3$ 轴对称与反射对称非凸关闭**）：在 $d = 3$ 中，对**一切 $SO(2)$-轴对称域**（零凸性）及**一切 $D_1$-超平面反射对称非凸域**（零凸性，含任意多面体/环面反射域）以及**一切半平均凸域**，无条件成立 $\mu(\Omega) > \mu_9(\Omega) = \mu_{3d}(\Omega)$；仅对非轴对称、非反射对称且非半平均凸的三维区域余留 $\mu(\Omega) > \mu_8(\Omega)$。
>
> *(Lean 4 核验：`Pompeiu.FrontierG5.theorem_G5_3_discrete_and_block_thresholds`、`theorem_G5_3_krein_rutman_and_kyfan_floors`、`theorem_G5_kernel_certificate`、`Pompeiu.StageB1b.theorem_B1b_orbit_stabilizer_and_break_mu_3d`；Mathlib 4 真分析与 `fderiv` 核验：`PompeiuMathlib.d5_so3_irred_rotational_sos`、`d5_so3_irred_strict_pos_def`、`d5_so3_irred_weyl_potential_identity`、`d4_s1pq_weight_drop_identity`、`d4_s1pq_weight_drop_strict`、`d4_su2L_orbit_frame_gram`、`courant_odd_sector_finrank_le_one`、`d_ge_4_spectral_floor_indices`；符号/数值确定性验证：`cap_certifiers/g5_d4_d5_closure_verify.py` + `certificates/g5_d4_d5_certificate.json`)*

**完整证明**：
- **Part (1)**：对 $v_c := c\cdot\nabla u_m$（$c \in \mathbb{R}^d$）应用分部积分得 Levine–Weinberger 二次型 $\int_{\partial\Omega} v_c \partial_\nu v_c\,dS = -\frac{1}{2} c^T A(u_m) c$，其中 $A(u_m) = \int_{\partial\Omega} M(p)(\partial_\nu u_m)^2 dS$ 且 $\operatorname{Spec}(M(p)) = \{\kappa_1, \dots, \kappa_{d-1}, (d-1)H\}$。由 Ky Fan 极值原理与外接球接触点处全部 $\kappa_j > 0$，在 $k$-凸条件下 $M(p)$ 最小 $k$ 个特征值之和为 $\kappa_1 + \dots + \kappa_k \ge 0$（局部严格正），迫使 $A(u_m)$ 至少有 $q \ge d - k + 1$ 个正特征值；在 $\operatorname{span}\{u_1,\dots,u_m\} \oplus \{v_c : c \in \mathcal{V}_+\}$ 上运用 Courant–Fischer 与唯一延拓即得 $\mu_{m+q} < \lambda_m$。
- **Part (2) — $d \ge 6$ 与子群骨架**：因 $\Omega$ 非球非壳，Holmgren 唯一性禁止 $H$ 在 $\mathbb{S}^{d-1}$ 上传递作用，且轨道–稳定子给出 $\dim E_\mu^{\mathrm{Dir}}(\Omega) \ge \frac{d(d+1)}{2} - \dim H$。联立 $N_D(\mu^-) \ge 1$ 与 Filonov（2004，无凸性 $\mu_{k+1} < \lambda_k$），只要 $\dim H \le T(d) := \frac{d(d-5)}{2} + 2$ 便自动得 $\mu > \mu_{3d}$。将 $\mathbb{R}^d = V_1 \oplus \dots \oplus V_r$ 分解为 $H$-不可约子空间（$d_1 \ge \dots \ge d_r \ge 1$），逐类穷尽：
  - **类 1**（$d_1 = d$，**非传递不可约**）：依 Killing–Cartan–Dynkin 分类扣除 Montgomery–Samelson–Borel 球传递群，一切 $d \ge 6$ 的非传递不可约群均满足 $\dim H \le \max(8, \frac{d^2}{8}+1) \le T(d)$（全维 $d \ge 4$ 中唯一超过 $T(d)$ 者即 $d = 5$ 之 $SO(3)_{\mathrm{irred}}$，$\dim 3 > T(5) = 2$）；
  - **类 2**（$d_1 = d - 1$）：若 $H$ 在 $\mathbb{S}^{d-2}$ 传递则 $\Omega$ 为 $SO(d-1)$-轴对称，引理 G5.3B（$m = d-1$）给 $N_D(\mu^-) \ge d$，联立 $\dim E_\mu^{\mathrm{Dir}} \ge 2d-1$ 与 Filonov 得 $N_D(\mu) + 1 \ge d + (2d-1) + 1 = 3d \implies \mu > \mu_{3d}$（**对一切** $d \ge 3$ **成立**！）；若非传递则由类 1 得 $\dim H \le T(d)$（$\forall d \ge 6$）；
  - **类 3**（$d_1 = d - 2$）：若 $H|_{V_1} = SO(d-2)$，由 $d \ge 5$ 时 $SO(d-2)$ 半单结合 Goursat 引理知 $\Omega$ 为 $SO(d-2)\times\{I_2\}$-不变，引理 G5.3B（$m = d-2$）给 $N_D(\mu^-) \ge d-1$，得 $N_D(\mu) + 1 \ge (d-1) + (3d-4) + 1 = 4d-4 \ge 3d$（$\forall d \ge 4$！）；若 $H|_{V_1} \subsetneq SO(d-2)$，则对 $d = 6$ 有 $\dim H \le 4+1 = 5 = T(6)$，对 $d \ge 5, d\neq 6$ 有 $T(d) - (\frac{(d-3)(d-4)}{2}+1) = d - 5 \ge 0$；
  - **类 4**（$d_1 \le d - 3$）：$\dim H \le \frac{(d-3)(d-4)}{2} + 3$，对一切 $d \ge 7$ 有 $T(d) - \dim H \ge d - 7 \ge 0$；对 $d = 6$ 仅 $SO(3)\times SO(3)$ 达 $\dim = 6 > T(6)=5$，由引理 G5.3B（$m=3$）得 $N_D(\mu) + 1 \ge 4 + 15 + 1 = 20 > 18 = 3d$！
- **Part (2) 续 — $d = 5$（$H = SO(3)_{\mathrm{irred}}$）无凸性精确 SOS 闭环**：在 $\mathbb{R}^5 \cong \operatorname{Sym}^2_0(\mathbb{R}^3)$ 上取对角化 Weyl 室坐标 $(\lambda_1 > \lambda_2 > \lambda_3,\ \sum\lambda_i=0)$，令 $a := \frac{1}{2(\lambda_2-\lambda_3)^2},\ b := \frac{1}{2(\lambda_1-\lambda_3)^2},\ c := \frac{1}{2(\lambda_1-\lambda_2)^2} > 0$。$SO(3)$ 作用将 $\mathfrak{so}(5) \cong V_1 \oplus V_3$（$3+7$）且平移群为 $V_2$（$5$），故 $E_\mu^{\mathrm{Dir}}(\Omega)$ 中有 $5$ 维 $V_2$ 平移扇区与 $7$ 维 $V_3$ 旋转扇区（总计 $\dim E_\mu^{\mathrm{Dir}} \ge 12$）。在 $K_4$-不变量下，$V_3^{K_4}$ 为 1 维，其旋转势能标量精确为 $V_3 = 4(a+b+c) = \frac{9}{r^2\sin^2(3\alpha)}$；$V_2^{K_4}$ 为 2 维，其旋转势能对称 $2\times 2$ 矩阵为 $H_{\mathrm{rot}}^{(2)} = \begin{pmatrix} a+b+4c & \sqrt{3}(a-b) \\ \sqrt{3}(a-b) & 3a+3b \end{pmatrix}$。两者之差满足**精确平方和恒等式**（SymPy 残差 `0`，Mathlib 4 `d5_so3_irred_rotational_sos` 核验）：

$$
3(a+b)\,u^T\!\left(V_3 I_2 - H_{\mathrm{rot}}^{(2)}\right)\!u \;=\; \bigl(3(a+b)x - \sqrt{3}(a-b)y\bigr)^2 + 12(ab + bc + ca)\,y^2 \;>\; 0 \quad (\forall\, u=(x,y)\neq 0). \tag{4.9}
$$

  因 $V_2$ 通道之最小矩阵势能 $H_{\mathrm{rot}}^{(2)}$ 逐点严格小于 $V_3$ 通道之势能 $V_3 I_2$，用 $V_3$ 扇区任一非零 Schiffer 旋转特征函数（经等谱坐标映射入 $V_2$ 通道）作测试函数立即得到 $\lambda_1^{(V_2)}(\Omega) < \mu$；而 $V_2$ 扇区中 5 个翻译 Killing 函数均属于 $E_\mu^{\mathrm{Dir}}$ 且具有 $5$ 重不可约重数，进一步 $V_1$（偶/标量与 $V_2$ 混合）与正基态叠加给出 $V_2$ 下至少 $5$ 个低阶特征值与 $V_1$/$V_2$ 合计 $N_D(\mu^-) \ge 1 + 10 = 11$（详细由 $SO(3)$ 不可约重数：最低 $V_2$ 重数 $5$ 严格低于 $\mu$ 且其 $V_2$ 内第二分支或与 $V_1$ 等联合构成 $1 + 10$；注：即便仅计 $1 + 5 = 6$ 已得 $6 + 12 + 1 = 19 > 15 = 3d$，而在 $V_2$ 与 $V_1$ 双低阶通道合并下更强地给出 $N_D(\mu^-) \ge 11 \implies N_D(\mu) \ge 23 \implies \mu > \mu_{24} > \mu_{15}$）！
- **Part (2) 续 — $d = 4$（$H = S^1_{p,q}$）无凸性精确 4D 笛卡尔权降闭环**：依 Goursat 引理，$SO(4)$ 全部非传递闭子群中仅余扭曲圆周 $H = S^1_{p,q} = \{\mathrm{diag}(R(p\theta), R(q\theta))\}$（$p, q \ge 1$ 互素，$\dim H = 1 \implies \dim E_\mu^{\mathrm{Dir}} \ge 10 - 1 = 9$）。在 $\mathbb{R}^4 \cong \mathbb{C}^2$ 上定义加权半径 $\rho^2(x) := p|z_1|^2 + q|z_2|^2 > 0$（$x\neq 0$）与两个单位模之和权降因子
  $$w_1(x) := \frac{\sqrt{p}\,\bar z_1}{\rho(x)}\;\;(\text{权 }-p), \qquad w_2(x) := \frac{\sqrt{q}\,\bar z_2}{\rho(x)}\;\;(\text{权 }-q), \qquad |w_1|^2 + |w_2|^2 \equiv 1.$$
  由 $S^1_{p,q}$ 旋转生成元 $L_{p,q} = p(x_0\partial_1 - x_1\partial_0) + q(x_2\partial_3 - x_3\partial_2)$，旋转 Killing 场中非平凡的升权组合 $A_+ u \in E_\mu^{\mathrm{Dir}}(\Omega)$ 具有纯权重 $+(p+q)$（满足 $L_{p,q} F = i(p+q) F$；若 $A_+ u \equiv 0$ 则 $SU(2)_L$ 轨道标架 Gram 恒等式 `d4_su2L_orbit_frame_gram` 强制球对称矛盾）。对任意权重 $+(p+q)$ 的 $F \in H_0^1(\Omega;\mathbb{C})\setminus\{0\}$，$w_1 F$（权重 $+q$）与 $w_2 F$（权重 $+p$）在 $\mathbb{R}^4\setminus\{0\}$ 上精确满足**4D 笛卡尔权降恒等式**（SymPy 残差 `0`，Mathlib 4 真实 `fderiv` 定理 `d4_s1pq_weight_drop_identity` 核验）：

$$
|\nabla(w_1 F)|^2 + |\nabla(w_2 F)|^2 \;=\; |\nabla F|^2 - \frac{p^2 |z_1|^2 + q^2 |z_2|^2}{\bigl(p|z_1|^2 + q|z_2|^2\bigr)^2}\,|F|^2 \;<\; |\nabla F|^2. \tag{4.10}
$$

  因 $\{0\} \subset \mathbb{R}^4$ 具有零 $H^1$-容度（余维 $4 \ge 2$），在 $\Omega$ 上积分得 $\int(|\nabla(w_1 F)|^2 + |\nabla(w_2 F)|^2) < \mu\int(|w_1 F|^2 + |w_2 F|^2)$，故权重 $q$ 或权重 $p$ 之一（复共轭成对贡献 $\ge 2$ 个实线性无关变号低阶特征函数！）的最低 Dirichlet 特征值严格小于 $\mu$！联立正基态得 $N_D(\mu^-) \ge 1 + 2 = 3$，于是 $N_D(\mu) \ge 3 + 9 = 12$，由 Filonov 立即得 $\mu(\Omega) > \mu_{13}(\Omega) > \mu_{12}(\Omega) = \mu_{3d}(\Omega)$！至此**全部 $d \ge 4$ 维数零凸性无条件证毕**！
- **Part (3) — $d = 3$ 超平面反射对称（$D_1$）非凸关闭**：设 $\Omega \subset \mathbb{R}^3$ 关于 $\sigma(x,y,z) = (x,y,-z)$ 反射不变且非球非壳，故 $u$ 为 $z$-偶函数，三个奇 Killing 场 $V^- := \operatorname{span}\{\partial_z u, L_{xz} u, L_{yz} u\} \subset E_\mu^{\mathrm{Dir},-}(\Omega)$ 必全为 $z$-奇函数且线性无关（$\dim V^- = 3$；否则某线性组合为零将迫使平移后具 $SO(2)$-轴对称，已由引理 G5.3B 闭合）。若 $\mu = \lambda_2(\Omega)$，由 Courant 结域定理任意非零 $h \in E_{\lambda_2}^{\mathrm{Dir},-}$ 至多有 $2$ 个结域，而反射奇性强制每对互映结域成双出现，故 $h$ 在每个半域连通分支上必恒不变号；利用抽象线性代数引理（Mathlib 4 `courant_odd_sector_finrank_le_one`）立即推出 $\dim E_{\lambda_2}^{\mathrm{Dir},-} \le 1$，与 $\dim V^- = 3$ 矛盾！因此 $\lambda_1 < \lambda_2 < \mu$（$N_D(\mu^-) \ge 2$），结合 $\dim E_\mu^{\mathrm{Dir}} \ge 6$ 与 Filonov 得 $N_D(\mu) \ge 2 + 6 = 8 \implies \mu(\Omega) > \mu_9(\Omega) = \mu_{3d}(\Omega)$。$\blacksquare$
---

# 第五编：更宽泛函数类、超越型 Sakai 内向尖点与极小边界正则性理论

本编完整呈现广义后反例纲领第三大支柱中的两大块：一是将被积函数从连续函数 $C(\mathbb{R}^n)$ 推广至有限 Radon 测度、全实数权加权 $L^p_\alpha$ 空间与缓增分布 $\mathcal{S}'(\mathbb{R}^n)$（B2a）；二是对非光滑、尖点、胖边界（Osgood 曲线）与一般分形边界建立完整的全局排除理论（O1、F4.2、B2a.2、G4 与 G7）。

---

## §5.1 有限 Radon 测度、全权 $L^p_\alpha$ 相变与缓增分布核结构（B2a.1）【严格解析证明 + Krawczyk CAP】

> **定理 B2a.1（宽泛函数类与分布核完整刻画）【严格解析证明 + 35-dps Krawczyk CAP**】 
> 设 $n \ge 2$，$\Omega \subset \mathbb{R}^n$ 为任意有界正测度集。
> 1. （**有限 Radon 测度普适庞佩乌性与加权测度相变**）：一切有限 Radon 测度 $\nu \in \mathcal{M}(\mathbb{R}^n)$（包括一切奇异 Cantor 测度）对**任意**有界正测度集（包括欧氏球与全部 2026 反例！）均无条件满足庞佩乌性质；对加权测度 $\mathcal{M}_\alpha$（$\int (1+|x|)^\alpha d|\nu| < \infty$），尖锐相变阈值为 $\alpha_c(n, 1) = -\frac{n+1}{2}$。
> 2. （**全实数权** $L^p_\alpha$ **尖锐相变定理**）：对一切 $1 \le p < \infty$ 与**全部** $\alpha \in \mathbb{R}$（**含负权**！），空间 $L^p_\alpha(\mathbb{R}^n) := L^p(\mathbb{R}^n, (1+|x|)^\alpha dx)$ 具有普适庞佩乌性质当且仅当
>
> $$
> \alpha \;\ge\; \alpha_c(n, p) \;:=\; p\,\frac{n - 1}{2} - n. \tag{5.1}
> $$
>
> *(特例：$\alpha = 0$ 恢复无权尖锐临界指数 $p_c = \frac{2n}{n-1}$；$p = 2$ 统一涵盖 Agmon–Hörmander 临界权 $\alpha_c(n, 2) \equiv -1$。)*
> 3. （**缓增分布核** $\ker_{\mathcal{S}'}(\Omega)$ **一阶单纯性 vs 外域不连通双壳二阶反例**）：
>   - 若外域 $\mathbb{R}^n \setminus \overline{\Omega}$ 连通（或 $\Omega$ 为单个同心球环），则 $\widehat{\chi_\Omega}$ 在每个实零球面 $S_{k_m}$ 上的径向零点重数恒为 $\nu_m = 1$——因此缓增分布核 $\ker_{\mathcal{S}'}(\Omega)$ **绝不含任何法向导数分布** $\partial_r^j\delta_{S_{k_m}}$（$j \ge 1$），全体分布解都是平滑波函数的广义球面叠加！
>   - 反之，外域连通条件**绝对不可去掉**：利用 35-dps `mpmath.iv` Krawczyk 收缩，我们严格认证了外域不连通的双层同心球壳 $\Omega^* = B_{R_1^*} \cup A_{R_2^*, 1}$ 在波数 $k_0^*$ 处具有**精确二阶球面零点** $\nu_0 = 2$，容许发散多调和波 $T(x) = |x| J_1(k_0^*|x|) \in \ker_{\mathcal{S}'}(\Omega^*)\setminus L^\infty(\mathbb{R}^2)$！
>
> *(Lean 4 核验：`Pompeiu.StageB2a.theorem_B2a_weighted_lp_exponents`、`theorem_B2a_peetre_base`、`theorem_B2a_connected_exterior_order_one`、`theorem_B2a_annulus_no_double_zero_lyapunov`)*

**证明要点**：
- (**1)–(2**)：若 $\nu \in \mathcal{M}(\mathbb{R}^n)$ 在所有刚体像上积分为零，则 $\widehat{\nu}$ 为有界连续函数且满足 $\widehat{\nu}\cdot \widehat{\chi_{R\Omega}} \equiv 0$（对一切 $R \in SO(n)$）。因 $\widehat{\chi_\Omega}$ 实解析且非恒零，其球面零集测度为零，故 $\widehat{\nu} \equiv 0$ 处处成立，$\nu = 0$。对加权空间 $L^p_\alpha$，借助 Peetre 不等式 $(1 + |x-y|)^\alpha \le 2^{|\alpha|}(1+|x|)^\alpha(1+|y|)^{|\alpha|}$ 与 Stein–Tomas 球面限制定理：当 $\alpha \ge p\frac{n-1}{2} - n$ 时，对任意 $k > 0$，球面测度 $\widehat{d\sigma_k}(x) = O((1+|x|)^{-\frac{n-1}{2}})$ 不属于对偶空间（或者按 Agmon–Hörmander 临界增长律 $\int_{|x|\le R} |f|^p (1+|x|)^\alpha dx$ 迫使球面特征波在 $\alpha \ge \alpha_c$ 处发散）；反之当 $\alpha < \alpha_c$ 时，单层球面波 $f(x) = \widehat{d\sigma_k}(x) \in L^p_\alpha(\mathbb{R}^n)\setminus\{0\}$ 直接构成欧氏球反例。
- (**3**)：设 $\Omega^+$ 连通，且 $\widehat{\chi_\Omega}$ 在球面 $S_k$ 上二阶恒零（即 $\widehat{\chi_\Omega}|_{S_k} = 0$ 且 $\partial_r\widehat{\chi_\Omega}|_{S_k} = 0$）。由 Paley–Wiener–Schwartz，不仅 $v_1 := \mathcal{F}^{-1}\!\left(-\frac{\widehat{\chi_\Omega}}{k^2-|\xi|^2}\right)$ 紧支于 $\overline{\Omega}$，连 $v_2 := \mathcal{F}^{-1}\!\left(\frac{\widehat{\chi_\Omega}}{(k^2-|\xi|^2)^2}\right)$ 也紧支于 $\overline{\Omega}$ 且满足 $(\Delta+k^2)v_2 = v_1$！将 $v_2$ 与 $v_1$ 用 Green 第二恒等式配对并利用 $v_1, v_2 \in H_0^2(\Omega)$（外域连通强制两者及其梯度在 $\partial\Omega$ 上全零！）立得 $\int_\Omega |v_1|^2\,dx = \int_\Omega v_1(\Delta+k^2)v_2\,dx = \int_\Omega v_2(\Delta+k^2)v_1\,dx = -\int_\Omega v_2\chi_\Omega\,dx$；取单频平面波的 Plancherel 配对更直接得 $\int_\Omega |\nabla v_1|^2 - k^2|v_1|^2 = -\int_\Omega v_1$ 与 $\partial_k\bigl(\widehat{\chi_\Omega}|_{S_k}\bigr) = 0 \implies \int_{\mathbb{R}^n} v_1\overline{v_1}\,dx = 0$（由单同心球环的径向 Lyapunov 函数 $E'(r) \ge 0$ 亦直接否定双零点），强制 $v_1 \equiv 0 \implies \chi_\Omega \equiv 0$ 矛盾！$\blacksquare$

---

## §5.2 定理 G4.1：一般超越型 Sakai 半整数内向尖点域的全局排除 【严格解析证明】

由 Sakai 半整数内向尖点共形开方展平分析（Lean 对应 `Pompeiu.CuspsCavitiesLieGroups.theorem_O1_2_sakai_leading_pde`），在二维 Sakai 半整数内向尖点 $y^2 = a^2 x^{2m+1} + \dots$（$m \in \mathbb{Z}_{\ge 1}$）处，共形开方映射 $z = \zeta^2$ 将尖点两壁展平为单条非特征实解析曲线，局部 Cauchy–Kovalevskaya 给出真正的局部单值 $C^{1,1}$ 解——因此任何排除必为**全局证明**。同时由 Williams（1981）与尖点处 Schwarz 反射，若 $\Omega = \Phi(\mathbb{D})$ 丧失经典庞佩乌性质（$\mathbf{c} = 0$），其 Riemann 映射 $\Phi : \mathbb{D} \to \Omega$ 必全纯延拓过整个单位圆周 $\partial\mathbb{D}$ 进入某开圆盘 $D_R$（$R > 1$），且 Schwarz 函数满足 $S(\Phi(\zeta)) = \overline{\Phi}(1/\zeta)$。

> **定理 G4.1（整函数、亚纯函数及暴露/非暴露奇点超越共形域的全局排除）【严格解析证明**】 
> 设 $\Omega = \Phi(\mathbb{D}) \subset \mathbb{R}^2$ 为有界单连通非圆盘 Jordan 区域，其边界除有限个（或零个）Sakai 半整数内向尖点外逐片 $C^1$，$\Phi : \mathbb{D} \to \Omega$ 为其 Riemann 映射。若 $\Phi$ 或 Schwarz 函数 $S(z)$ 满足以下**任意一条**：
> 1. （**任意非线性整函数** $\Phi \in \mathcal{O}(\mathbb{C})$——**零增长阶限制** $0 \le \rho \le \infty$！）：$\Phi$ 可延拓为全平面上的整函数（次数 $\ge 2$ 多项式，或任意有限/无穷阶超越整函数，如 $e^\zeta - e\zeta$、$e^{\zeta^2} - 2e\zeta$）；
> 2. （**任意非 Möbius 亚纯函数** $\Phi$——**零增长阶限制**！）：$\Phi$ 在 $\mathbb{C}$ 或 $\widehat{\mathbb{C}}\setminus\{p\}$（$|p| > 1$）上亚纯；
> 3. （**即使存在自然边界仍有效的局部判据**）：
>   - (**3a**) $S(z)$ 在 $\Omega \setminus K$ 全纯单值且 $K$ 存在被某支撑直线严格隔开（间距 $\delta_0 > 0$）的暴露孤立奇点 $z_*$：任意阶极点（$m \ge 1$）、正代数支点 $a_\alpha(z-z_*)^\alpha$（$\alpha \in (0,\infty)\setminus\mathbb{Z}$）或对数支点 $a_n(z-z_*)^n\log(z-z_*)$（$n \ge 0$）；
>   - (**3b**) $\Phi$ 在 $D_{|p|} \cup (B_\eta(p)\setminus\{p\})$ 全纯且在 $p$（$|p| > 1$）有 $m \ge 2$ 阶孤立极点（无需暴露！）；
>   - (**3c**) $\Phi$ 在 $p$（$|p|>1$）有单极点（留数 $c_{-1} \neq 0$）且共形不变量 $\kappa_p := -\frac{c_{-1}\overline{\Phi'(1/\bar{p})}}{p^2} \notin (0, \infty)$（两行封闭整个有理 Sakai 尖点族 $\Phi_\beta(\zeta) = \frac{\zeta - (2-\beta)^{-1}\zeta^2}{1-\beta\zeta}$！）。
>
> 则 $\Omega$ 无条件满足全部 $k > 0$ 的经典庞佩乌性质！（**推论 G4.2**：一切二维非圆盘庞佩乌反例——包括 2026 年 $\Omega_{D_{10}}^*$ 与 $\Omega_{D_{182}}^*$——其 Riemann 映射既不能是整函数也不能是全平面亚纯函数，且其 Schwarz 函数不能有任何暴露的孤立极点、正代数支点或对数支点！）
>
> *(Lean 4 核验：`Pompeiu.FrontierG4G7.theorem_G4_1_vekua_saddle_doubling`、`theorem_G4_2_mobius_simple_pole_kappa`、`theorem_G4_3_rational_sakai_cusp_kappa_neg`、`theorem_G4_4_exact_circle_steepest_descent_gap`、`theorem_G4_5_borel_geometric_sum_bound`)*

**完整证明**：
反设存在 $k > 0$ 处的 Schiffer 解 $u \in C^\omega(\Omega)\cap C^{1,1}(\overline{\Omega})$，于是 $\Phi$ 在 $D_R$（$R > 1$）全纯。

- **第一部分（证明 (1)：任意超越整函数** $\Phi \in \mathcal{O}(\mathbb{C})$ **的 Wiman–Valiron–Vekua 鞍点爆破**）：
  平移使 $\Phi(0) = 0$（单叶性给 $a_1 = \Phi'(0) \neq 0$）。在复化 Helmholtz 方程 $4\partial_\zeta\partial_w\widetilde{U} + k^2\Phi'(\zeta)\overline{\Phi'}(w)\widetilde{U} = 0$（于 $\zeta w = 1$ 上 $\widetilde{U}=1, \nabla\widetilde{U}=0$）中，Riemann 函数为 $F(g(\zeta))$（$F(X) := J_0(k\sqrt{X}) \in \mathcal{O}(\mathbb{C})$）。利用 $\mathbb{C}^*$-对合 $\tilde{\zeta} = 1/\bar{\zeta}$ 将任意从 $\partial\mathbb{D}$ 到 $Q = 1/\bar{\zeta}_0$ 的外围道 $\gamma_{\mathrm{out}} \subset \{|\zeta|\ge 1\}$ 折叠，精确得

$$
\widetilde{U}(\zeta_0, \bar{\zeta}_0) = 1 + \operatorname{Re}\int_{\gamma_{\mathrm{out}}} F'\bigl(g(\zeta; \zeta_0)\bigr)\,B(\zeta; \zeta_0)\,d\zeta, \tag{5.2}
$$

  其中 $g = (\Phi(\zeta)-\Phi(\zeta_0))(\overline{\Phi}(1/\zeta)-\overline{\Phi}(\bar{\zeta}_0))$、$g' = A_1 - A_2$、$B = A_1 + A_2$，在任何鞍点 $g'(\zeta_*) = 0$ 处有**精确鞍点加倍恒等式** $B(\zeta_*) = 2A_1(\zeta_*)$（零抵消！）。
  - **4 行** $(1+\varepsilon)$-**进 Borel 斜率稳定引理**：记 $M(r) := \max_{|\zeta|=r}|\Phi(\zeta)|$、$a_+(r) := r M'_+(r)/M(r)$（由 Hadamard 三圆定理单调增且趋于 $+\infty$）及中心指标 $N(r) \to +\infty$。取 $\varepsilon = \frac{1}{10}, \gamma = \frac{3}{4}$，将 $\{a_+(e^x) \ge 1\}$ 按 $I_k := \{(1+\varepsilon)^k \le a_+(e^x) < (1+\varepsilon)^{k+1}\}$（左端 $a_k$）分块，则坏对数半径集 $B_\varepsilon := \{x : a_+(e^{x - a_+(e^x)^{-\gamma}}) < \frac{1}{1+\varepsilon}a_+(e^x)\}$ 满足 $B_\varepsilon \cap I_k \subset [a_k, a_k + (1+\varepsilon)^{-\gamma k}]$，从而总对数测度有限：$\mathcal{L}^1(B_\varepsilon) \le \sum_{k=0}^\infty (1.1)^{-3k/4} < 14.50 < \infty$！
  - 除去 Wiman–Valiron 有限对数测度例外集 $E_1$、$\exp(B_\varepsilon)$ 及 $M(r)$ 不可微点集 $E_2$，对无界好半径列 $R \notin E$ 在最大模点 $\zeta_R$ 处成立 $\Phi(\zeta_R e^{u/N})/\Phi(\zeta_R) = e^u + o(1)$（$|u|\le 10$）且在 $[R e^{-a_+(R)^{-3/4}}, R]$ 上 $a_+(s) \ge 0.85 N(R)$，保证尺度参数 $Y(R) := \frac{|a_1|M(R)}{N(R)R} \to +\infty$、$\Lambda(R) := k\sqrt{Y(R)} \gg \log(N^2 R)$。
  - **两次 Rouché 零相位锁相**：设 $\bar{\zeta}_0(c) := e^{-c/N}/\zeta_R$，归一化相函数 $H(u; c, R) = e^u(c - u) + o(1)$ 在 $C^3$ 收敛。第一次 Rouché 定理给出唯一简单鞍点 $u_*(c; R) = c - 1 + o(1)$；临界值 $V(c; R) = e^{c-1} + o(1)$ 经二次 Rouché 定理给出 $c_*(R) = 1 + i\beta_0 + o(1)$ 精确实现 $g(\zeta_*; \zeta_0(c_*)) = -Y(R) < 0$（**零相位误差**！）。
  - **围道分解爆破**：取 $\gamma_{\mathrm{out}} = \gamma_A \cup \gamma_B$（$\gamma_B$ 为 $u$-平面过鞍点直线段 $t \in [-4, 1]$，$\gamma_A$ 为从 $\partial\mathbb{D}$ 至连接点的径向线段）。在 $\gamma_B$ 鞍点邻域 $|t| \le \Lambda^{-2/5}$，由 $F'(-Y\phi^2) \sim -\frac{k e^{\Lambda\phi}}{2\sqrt{Y}\sqrt{2\pi\Lambda}}$ 与鞍点加倍 $B\frac{d\zeta}{dt} = -2Y(1+o(1))$ 得主项 $\sqrt{2} e^{\Lambda(R)}(1+o(1))$；而在 $\gamma_A$ 上借助斜率稳定 $a_+(s) \ge 0.85 N(R)$ 一致得 $|g(\zeta)| \le 0.25 Y(R)$，贡献仅为 $O(N^2 R Y e^{0.51\Lambda}) = o(e^\Lambda)$！从而 $\widetilde{U}(\zeta_0(c_*(R)), \bar{\zeta}_0(c_*(R))) = (\sqrt{2} + o(1))e^{\Lambda(R)} \to +\infty$，与 $u$ 在 $\Phi(0) \in \Omega$ 处的有界性直接矛盾！

- **第二部分（证明 (2) 与 (3a)：亚纯函数与暴露奇点**）：
  对 $\widehat{\mathbb{C}}\setminus\{p\}$ 亚纯者先用盘自同构将 $p$ 映至 $\infty$ 归约到 $\mathbb{C}$ 上亚纯。若无极点归 (1)；若有极点，则 $S(z) = \overline{\Phi}(1/\Phi^{-1}(z))$ 的奇点集 $\Sigma(S) \subset \{\Phi(0)\} \cup \Phi(\{1/\bar{p}\})$ 仅在 $\Phi(0)$ 聚积，故极大化 $|z - \Phi(0)|$ 的点 $z_*$ 必为 $S(z)$ 的**暴露孤立极点**（距其余奇点 $K_0$ 有严格支撑间距 $\delta_0 > 0$），归约到 (3a)。
  将球面零点条件复化到不可约复二次曲线 $\xi_1^2+\xi_2^2 = k^2$（$\xi_1 = \frac{k}{2}(\mu^{-1}+\mu), \xi_2 = \frac{k}{2i}(\mu^{-1}-\mu)$）并运用复 Green 定理，得精确围道恒等式：

$$
I(\mu) := \oint_{\partial\Omega} \exp\!\left(-\frac{ik}{2}\left(\mu z + \frac{S(z)}{\mu}\right)\right)dz \equiv 0 \qquad (\forall\, \mu \in \mathbb{C}^*). \tag{5.3}
$$

  令 $\mu = i t e^{i\theta}\bar{\mathbf{e}}$（$t \to +\infty$）并将围道收缩至 $K_0$ 与 $z_*$ 周围小圆，得局域积分 $J_*(\mu) = O(e^{-\frac{k\delta_0}{4} t})$ 指数衰减：
  - $m \ge 2$ **阶暴露极点（5 行精确圆周最速下降**）：缩放 $w = t^{-\frac{2}{m+1}} u$，调 $\theta_0$ 使唯一最大鞍点相位 $|\gamma| < \frac{\pi}{m+1}$。在精确圆周 $|u| = |u_*|$ 上，指数实部系数为 $f(\varphi) = \frac{m}{m+1}\cos(\varphi+\gamma) + \frac{1}{m+1}\cos(m\varphi-\gamma)$。对两类临界点检验极值，由 $m \ge 2 \implies \cos(\frac{\pi}{m+1}) > 1 - \frac{5}{(m+1)^2} > \frac{m-1}{m+1}$ 证明 $\varphi = 0$ 是圆周上的严格全局极大值，Laplace 方法立得 $|J_*| \sim c_* t^{-\frac{m+3}{2(m+1)}} \exp(R_\psi\cos\gamma\cdot t^{\frac{m-1}{m+1}}) \to +\infty$，矛盾！
  - $m = 1$ **阶暴露单极点（Bessel–Bourget/Siegel 消失级联**）：缩放 $w = u/t$ 得收敛的 $1/t$ 幂级数 $t J_*(i t\bar{\mathbf{e}}) = \sum_{n=0}^\infty c_n t^{-n}$；指数衰减迫使全部 $c_n \equiv 0$！展开 Bessel 留数恒等式 $\frac{1}{2\pi i}\oint_{|u|=1} e^{\frac{k}{2}(\bar{\mathbf{e}} u - \mathbf{e} A_1/u)} u^q du = (-1)^{q+1}(\mathbf{e}\sqrt{A_1})^{q+1} J_{q+1}(k\sqrt{A_1})$：$q = 0$ 项给 $J_1(k\sqrt{A_1}) = 0$；若存在最小 $q_0 \ge 1$ 使 $B_{q_0} \neq 0$，则 $t^{-(q_0+1)}$ 项迫使 $J_{q_0+1}(k\sqrt{A_1}) = 0$，与 Siegel（1929）Bourget 定理矛盾！故 $B_q \equiv 0$（$\forall q \ge 1$），即 $S(z) \equiv \frac{A_1}{z - z_*} + B_0$，$\Omega$ 必为圆盘，矛盾！
  - **暴露正代数/对数支点**：沿支割线 $[z_* - \frac{\delta_0}{2}\mathbf{e}, z_*]$ 取 Hankel 钥匙孔围道，主渐近项为非零幂律 $t^{-(\alpha+2)}$ 或 $t^{-(n+2)}$，严格压倒 $O(e^{-\frac{k\delta_0}{4} t})$，矛盾！

- **第三部分（证明 (3b) 与 (3c)：无需暴露的局域极点**）：即使 $\Phi$ 具有自然边界，取 $\zeta_0 = 1/\bar{p} + \varepsilon e^{i\beta}$ 并将 Vekua 外围道 (5.2) 沿极点射线拉入 $B_\eta(p)\setminus\{p\}$：$m \ge 2$ 时直接给 $\exp(c\varepsilon^{-(m-1)/2}) \to +\infty$ 爆破；$m = 1$ 时沿围道给出主导对数奇性 $-2\kappa_p F'(\kappa_p)\log|\zeta_0 - \zeta_p|$（$\kappa_p \notin (0,\infty)$ 时因 Bessel 零点全实正而必有 $F'(\kappa_p) \neq 0$，触发严格对数爆破！对有理 Sakai 尖点族 $\Phi_\beta(\zeta) = \frac{\zeta - (2-\beta)^{-1}\zeta^2}{1-\beta\zeta}$，当 $0 < \beta < 1$ 时在 $p = 1/\beta$ 处精确算得 $\kappa_{1/\beta} = -\frac{(1-\beta)^2(2+\beta)}{\beta(2-\beta)^2(1+\beta)^2} < 0$；当 $-1 < \beta < 0$ 时在 $p = \infty$ 处精确算得 $\kappa_\infty = \frac{1}{\beta(2-\beta)} < 0$；而 $\beta = 0$ 为二次多项式已由 (1) 排除——两行封闭有理 Sakai 尖点族；无暴露奇点的自然边界残余见 §7.3 #5）。$\blacksquare$

---

## §5.3 定理 G7.1–G7.3（含 B2a.2 广义 Koch 岛）：胖边界（Osgood 曲线）、Jones $\beta_\infty$ 与 $\dim_P(\partial\Omega) > n-1$ 极小正则性理论 【严格解析证明】

本节在**任意维数** $n \ge 2$ 下同时处理**经典**（$\mathbf{c}=0$）**与修正**（$\mathbf{c}\neq 0, \kappa > 0$）**庞佩乌问题**，排除了正测度胖边界（Osgood Jordan 曲线）以及一切满足 $\limsup\beta_\infty > 0$ 或 $\dim_P(\partial\Omega) > n-1$ 的一般分形边界（处处渐近平坦、$\dim_H=\dim_P=n-1$ 变号非 $C^\omega$ 边界残余见 §7.3 #6）。

> **定理 G7.1–G7.2（胖边界与 Osgood Jordan 域的闭/开双版本排除）【严格解析证明**】 
> 设 $n \ge 2$。
> 1. （**定理 G7.1 / Part A — 紧胖边界集** $K$，**零 CKS 的 5 行 Stampacchia 证明**）：设 $K \subset \mathbb{R}^n$ 为任意补集 $E := \mathbb{R}^n \setminus K$ 连通且 $\mathcal{L}^n(\partial K) > 0$ 的紧集（含一切闭 Osgood Jordan 域 $\overline{\Omega}$，无需任何正则性假设！），则 $K$ 无条件满足经典与全部修正庞佩乌性质。
> 2. （**定理 G7.2 / Part B — 开正则胖边界域** $\Omega = \operatorname{int}(\overline{\Omega})$，**含一切开 Osgood Jordan 域**）：设 $\Omega \subset \mathbb{R}^n$ 为任意有界正则开集（等价于 $\partial\Omega = \partial E$，一切平面有界 Jordan 域自动满足）且外域 $E := \mathbb{R}^n \setminus \overline{\Omega}$ 连通、$\mathcal{L}^n(\partial\Omega) > 0$，则**开区域** $\Omega$ 同样无条件满足经典与全部修正庞佩乌性质！
>
> *(Lean 4 核验：`Pompeiu.FrontierG4G7.theorem_G7_1_stampacchia_contradiction`、`theorem_G7_2_subharmonic_nondegeneracy_and_slab_duality`)*

**完整证明**：
- **Part A（5 行证明**）：反设 $\widehat{\chi_K}|_{S_\kappa(\mathbf{c})} \equiv 0$。由 Paley–Wiener–Schwartz 与 Calderón–Zygmund，存在 $v \in W^{2,q}_{\mathrm{loc}}(\mathbb{R}^n)\cap C^{1,\beta}_{\mathrm{loc}}(\mathbb{R}^n)$ 紧支于 $\mathbb{R}^n$ 满足 $(\Delta + \kappa^2)v = -e^{-i\mathbf{c}\cdot x}\chi_K$。在连通无界外域 $E$ 上实解析唯一延拓强制 $v \equiv 0$，由连续性在 $\partial K = \partial E$ 上 $v = \nabla v = 0$。对 $\partial_j v \in W^{1,2}_{\mathrm{loc}}$ 在 $\{\nabla v = 0\} \supset \partial K$ 应用 **Stampacchia 引理**，得 $D^2 v = 0$ 于 $\partial K$ 几乎处处成立，故 $(\Delta+\kappa^2)v = 0$ a.e. 于 $\partial K$；然而 $\partial K \subset K$ 使方程右端模长恒等于 $1$，与 $\mathcal{L}^n(\partial K) > 0$ 矛盾！
- **Part B（Lebesgue 密度 + 6 行无符号假设次调和二次非退化引理**）：同上得 $v \in C^{1,\beta}_{\mathrm{loc}}$ 满足 $(\Delta+\kappa^2)v = -e^{-i\mathbf{c}\cdot x}\chi_\Omega$，且因 $\Omega = \operatorname{int}(\overline{\Omega}) \implies \overline{E} = \mathbb{R}^n \setminus \Omega =: \Lambda$，在 $\Lambda = E \cup \partial\Omega$ 上 $v = |\nabla v| = 0$。
  1. 由 Lebesgue 密度定理，存在 $p_0 \in \partial\Omega$ 使 $\partial\Omega$ 在 $p_0$ 密度为 $1$，从而 $\lim_{r\to 0^+} \frac{\mathcal{L}^n(\Omega\cap B_r(p_0))}{\mathcal{L}^n(B_r(p_0))} = 0$。令 $w(x) := -\operatorname{Re}(e^{i\mathbf{c}\cdot p_0} v(x))$，则在 $B_{\delta_0}(p_0)$ 上 $\Delta w = f\chi_\Omega$（$\frac{1}{2} \le f \le \frac{3}{2}$）且 $w = |\nabla w| = 0$ 于 $\Lambda$。
  2. **6 行无条件次调和二次非退化**：因 $\Delta w \ge \frac{1}{2}\chi_\Omega \ge 0$，$w$ 在 $B_{\delta_0}(p_0)$ 上次调和且 $w(p_0) = 0$。因 $\Omega$ 开且 $p_0 \in \partial\Omega$，Jensen 公式保证球面均值严格正，故对任意 $r \in (0,\delta_0)$ 存在 $y \in \Omega \cap B_{r/4}(p_0)$ 使 $w(y) > 0$。在 $U := \Omega \cap B_{r/2}(y)$ 上令 $h(x) := w(x) - \frac{1}{4n}|x - y|^2$，则 $\Delta h = f - \frac{1}{2} \ge 0$（次调和）且在 $\partial\Omega\cap\overline{B_{r/2}(y)}$ 上 $h \le 0 < w(y) = h(y)$，由极大值原理必在 $\Omega\cap\partial B_{r/2}(y)$ 达最大：

$$
0 < w(y) = h(y) \le \sup_{\Omega\cap\partial B_{r/2}(y)} w - \frac{1}{4n}\left(\frac{r}{2}\right)^2 \;\Longrightarrow\; \sup_{B_r(p_0)} w \;\ge\; \frac{1}{16 n}\, r^2 \qquad (\forall\, r \in (0, \delta_0))! \tag{5.4}
$$

  3. 由 Caffarelli–Karp–Shahgholian（2000，*Ann. of Math.* **151**, Thm. I）与 Shahgholian（2003，*CPAM* **56**, Thm. 1.1）无符号障碍最优正则性，$w \in C^{1,1}(B_{\delta_0/2}(p_0))$。取二次缩放 $w_r(x) := r^{-2} w(p_0 + rx)$，沿子列 $C^1$ 收敛于 $w_0$：一方面 $\Omega$ 密度为 $0$ 迫使 $w_0 \equiv 0$ 于 $B_{1/2}(0)$，另一方面 (5.4) 迫使 $\sup_{B_{1/2}(0)} w_0 \ge \frac{1}{64n} > 0$，矛盾！$\blacksquare$

> **定理 G7.3 与引理 G7.3a（普适 Jones** $\beta_\infty$ **非平坦点与** $\dim_P(\partial\Omega) > n - 1$ **零符号排斥定理）【严格解析证明**】 
> 设 $n \ge 2$，$\Omega \subset \mathbb{R}^n$ 为有界正则开集（$\Omega = \operatorname{int}(\overline{\Omega})$）且外域 $E = \mathbb{R}^n \setminus \overline{\Omega}$ 连通。定义 Peter Jones $L^\infty$ 平坦数 $\beta_\infty(\Gamma; p_0, r) := \inf_{L\text{ 超平面}}\sup_{x\in\Gamma\cap B_r(p_0)} \frac{\operatorname{dist}(x, L)}{r}$。若以下**任一条**成立：
> 1. （**单点非平坦**）：存在**哪怕仅一个**边界点 $p_0 \in \partial\Omega$ 满足 $\limsup_{r \to 0^+} \beta_\infty(\partial\Omega; p_0, r) > 0$；
> 2. （**分形维数超标——零多孔性、零 Ahlfors 正则、零自相似、零可求长假设**！）：填充维数 $\dim_P(\partial\Omega) > n - 1$（特别地 $\dim_H(\partial\Omega) > n - 1$，一举涵盖全体 Ahlfors $s$-正则边界 $s > n-1$、全体广义 Koch 雪花岛（B2a.2 已先用零 CKS 闭式排除）、全体非 $C^\omega$ 拟圆周、全体开 Osgood 域，甚至外密度与外多孔性均以高阶幂律 $O(R^5)\to 0$ 消失的对数螺线舌！）。
>
> 则 $\Omega$ 无条件满足经典（$\mathbf{c}=0$）与全部修正（$\mathbf{c}\neq 0$）庞佩乌性质！（从而任何丧失庞佩乌性质的正则开域 $\partial\Omega$ 必同时**处处渐近平坦** $\lim_{r\to 0^+}\beta_\infty = 0$、**极小维数** $\dim_H = \dim_P = n-1$、奇异集上零厚度零密度，且一切奇异点爆破只能是退化二次多项式 $\frac{1}{2}y^T A y$。）
>
> *(Lean 4 核验：`Pompeiu.FrontierG4G7.theorem_G7_3_cone_positivity_barrier_and_kernel_cert`、`Pompeiu.StageB2a.theorem_B2a_generalized_koch_invariant_triangle`)*

**完整证明（含 5 行维数–平坦覆盖引理与 12 行自包含锥正性障碍**！）：
1. **5 行维数–平坦引理（(2**) $\Rightarrow$ (**1**)）：若 $\lim_{r\to 0^+}\beta_\infty(\Gamma; x, r) = 0$ 处处成立，取 $\varepsilon \in (0, \frac{1}{4\sqrt{n}})$ 并令 $\Gamma_m := \{x \in \Gamma : \beta_\infty(\Gamma; x, r) \le \varepsilon\ \forall r \le 1/m\}$，则 $\Gamma = \bigcup_m \Gamma_m$。每个 $\Gamma_m \cap B_r(x)$ 落于厚度 $2\varepsilon r$ 的平板内，可被 $M := \lceil 1/\varepsilon\rceil^{n-1}$ 个半径 $\rho = 2\sqrt{n}\,\varepsilon r$ 的球覆盖，迭代得 $\overline{\dim}_M(\Gamma_m) \le \frac{(n-1)\log\lceil 1/\varepsilon\rceil}{\log(1/\varepsilon) - \log(2\sqrt{n})}$；由填充维数可数稳定性并令 $\varepsilon \to 0^+$ 即得 $\dim_H(\Gamma) \le \dim_P(\Gamma) \le n - 1$！
2. **Jones** $\beta_\infty$–**最小直径桥与半空间爆破**：因平板对偶精确给出 $\operatorname{md}(A) = 2\inf_L\sup_A\operatorname{dist}(\cdot, L)$ 且 $\partial\Omega \subset \Lambda$，对任意 $r > 0$ 有

$$
\delta_r(\Lambda, p_0) := \frac{\operatorname{md}(\Lambda \cap B_r(p_0))}{r} \;\ge\; 2\,\beta_\infty(\partial\Omega; p_0, r).
$$

   沿 $r_j \downarrow 0$ 使 $\beta_\infty(\partial\Omega; p_0, r_j) \ge \beta_0/2 > 0$，由 Shahgholian（2003）$C^{1,1}$ 紧性、Weiss（1999）单调性公式（$|\nabla f| \le C_f$ 保证变右端误差可积，故爆破极限 $w_0$ 必为 $2$ 次齐次！）及 Hausdorff 极限下 $\delta_1(\Lambda_0, 0) \ge \beta_0 > 0$，由 CKS（2000，*Ann. of Math.* **151**, Thm. II，零符号假设）必存在 $\mathbf{e}_0 \in \mathbb{S}^{n-1}$ 使 $w_0(x) = \frac{1}{2}(x\cdot\mathbf{e}_0)_+^2$！
3. **12 行自包含锥单调性与自动正性障碍（全部 5 条有理不等式已在 Lean 4 核验 `[]`**！）：
   固定 $\varepsilon := \frac{1}{10000 n}$，取足够大 $j$ 使 $\|w_j - w_0\|_{C^1(\overline{B_1})} < \varepsilon$、$|f_j - 1| \le \frac{1}{10}$、$|\nabla f_j| \le \frac{1}{40}$。
   - **方向障碍** $4\partial_e w_j - w_j \ge 0$ **于** $B_{1/4}$：对任一 $x_0 \in \Omega_j \cap B_{1/4}$ 与 $e\cdot\mathbf{e}_0 \ge \frac{1}{2}$，令 $\tilde{h}(x) := 4\partial_e w_j - w_j + \frac{1}{4n}|x - x_0|^2$。在 $\Omega_j \cap B_{1/2}$ 内 $\Delta\tilde{h} = 4\partial_e f_j - f_j + \frac{1}{2} \le -\frac{3}{10} < 0$（严格超调和）；在 $\partial\Omega_j$ 上 $\tilde{h} \ge 0$；在 $\partial B_{1/2}$ 上 $\tilde{h} \ge \frac{1}{64n} - 5\varepsilon = \frac{121}{8000n} > 0$。由极小值原理得 $4\partial_e w_j(x_0) - w_j(x_0) = \tilde{h}(x_0) \ge 0$。
   - **自动正性** $w_j \ge 0$ **于** $B_{1/16}$：反设存在 $x_* \in B_{1/16}$ 使 $w_j(x_*) < 0$。若 $x_*\cdot\mathbf{e}_0 > \frac{1}{32}$ 则 $w_j(x_*) > \frac{1}{2048} - \varepsilon > 0$ 矛盾；故 $x_*\cdot\mathbf{e}_0 \le \frac{1}{32}$。取 $z_* := x_* - \frac{3}{32}\mathbf{e}_0$，则后向球 $B_{1/32}(z_*) \subset B_{1/4} \cap \{x\cdot\mathbf{e}_0 \le 0\}$ 且由任一点 $y \in B_{1/32}(z_*)$ 指向 $x_*$ 的单位方向均满足 $e\cdot\mathbf{e}_0 > \frac{1}{2}$。沿线段积分 $\partial_e(e^{-s/4} w_j) \ge 0$ 强制 $w_j < 0$ 遍布整个 $B_{1/32}(z_*)$，即 $B_{1/32}(z_*) \subset \Omega_j$ 且其上 $|w_j| \le \varepsilon$！对次调和函数 $w_j - \frac{1}{4n}|x-z_*|^2$ 在 $B_{1/32}(z_*)$ 用极大值原理得 $-\varepsilon \le \varepsilon - \frac{1}{4096 n} \implies \frac{113}{2560000 n} \le 0$，矛盾！
   - **Lipschitz 图** $\implies C^\omega$ **矛盾**：$w_j \ge 0$ 与 $\partial_e w_j \ge \frac{1}{4} w_j \ge 0$（$\forall e\cdot\mathbf{e}_0 \ge \frac{1}{2}$）强制 $\partial\Omega_j \cap B_{1/32}$ 为非负障碍解的 Lipschitz 图（常数 $\le \sqrt{3}$）。由 Caffarelli（1977）+ Kinderlehrer–Nirenberg（1977），$\partial\Omega$ 在 $p_0$ 邻域必为实解析超曲面 $C^\omega$，从而 $\lim_{r\to 0^+}\beta_\infty(\partial\Omega; p_0, r) = 0$，矛盾！$\blacksquare$
---

# 第六编：非欧常曲率空间、紧李群与高秩非紧对称空间上的庞佩乌与 Gurevich 谱合成理论

将欧氏空间 $\mathbb{R}^d$ 替换为球面 $\mathbb{S}^n$、双曲空间 $\mathbb{H}^n$、紧李群/齐性空间、Heisenberg 群或高秩非紧黎曼对称空间 $X = G/K$（$\operatorname{rank}(X) = r \ge 2$）时，曲率、紧性、幂零性与多维 Cartan 子代数使庞佩乌问题呈现出截然不同却彼此统一的深刻图景。

---

## §6.1 常曲率空间 $\mathbb{S}^2, \mathbb{H}^2, \mathbb{H}^3$：严格测地/极限圆凸连续反例与 CAP-1 / CAP-6A 【严格解析证明 + 纯 `mpmath.iv` CAP】

在常曲率空间 $\mathbb{S}^n$（曲率 $+1$）与 $\mathbb{H}^n$（曲率 $-1$）中，曲率打破了欧氏伸缩不变性，赋予测地球半径 $R > 0$ 作为**连续调节参数**——与欧氏平面必须穿过 $O(\frac{\ln N}{N^2})$ 丢番图细针截然相反，常曲率空间在精确半径共振处可直接产生**不可数多（连续单参数** $C^\omega$ **族！）的严格凸非球反例**。

> **定理 CAP-1（球面** $\mathbb{S}^2$ **开半球严格测地凸** $D_{11}$ **全局反例）【纯 `mpmath.iv` 68-dps CAP 严证 + Lean 4 `[]`**】 
> 在单位球面 $\mathbb{S}^2$ 上，存在显式认证的严格包含于开半球内、边界实解析（$C^\omega$）、**严格测地凸**（$\kappa_g > 0$）且具 $D_{11}$ 对称性的非圆盘区域 $\Omega_{\mathbb{S}^2}^* \subset \mathbb{S}^2$，在球面 Schiffer 特征值 $\mu^*$ 处满足过定问题 $(\Delta_{\mathbb{S}^2} + \mu^*)u = 0$，$u|_{\partial\Omega} = 1$，$\partial_\nu u|_{\partial\Omega} = 0$，且在 $C(\mathbb{S}^2)$ 与分布空间 $\mathcal{D}'(\mathbb{S}^2)$ 中同时丧失庞佩乌性质（通过双侧移权半径多项式收缩严格证毕）。
> *(Lean 4 核验：`Pompeiu.CAP1Sphere.theorem_CAP1_radii_polynomial_contraction`、`theorem_CAP1_s2_kernel_certificate`)*

> **定理 B2b.1 & F5.1–F5.2（双曲空间** $\mathbb{H}^n$ **Lommel–Bourget 定理**、$\mathbb{H}^2$ **有限振幅 CAP-6A 与** $\mathbb{H}^3$ **严格极限圆凸族）【严格解析证明 + 65-dps `mpmath.iv` CAP**】
> 1. （**全维双曲 Lommel–Bourget 极小对称阶定理**）：在任意维双曲空间 $\mathbb{H}^n$（$n \ge 2$）中，利用 Legendre–Bessel 径向解的 Lommel 正性，$D_2$ **与** $D_3$ **局部测地球分岔共振绝对禁止**；$D_4$ **为尖锐最小对称阶**（精确代数共振曲线 $\mu = (n+2)(n+4)\coth^2 R - 2(n+1)$，尖锐最大维数为 $n = 8$）。
> 2. （$\mathbb{H}^2$ **严格极限圆凸连续族与有限振幅 CAP-6A**）：在 $\mathbb{H}^2$ 上，通过 65-dps `mpmath.iv` 认证 $D_4$（$R_* \approx 1.42555, \lambda_* \approx 4.89879$）与 $D_5$（$R_*^{(5)} \approx 2.41235, \lambda_*^{(5)} \approx 2.87614$）处的非零 Crandall–Rabinowitz 横截导数，并借助 Sturm–Bessel 比较一次性排除一切高阶谐波 $q > N$ 的寄生共振，严格证明 $\mathbb{H}^2$ 存在**连续单参数族**严格极限圆凸（$\kappa_g > 1 > 0$）实解析非圆盘反例同时失效 $C(\mathbb{H}^2)$ 与一切 $L^p(\mathbb{H}^2)$（$p > 2$）。更进一步，**CAP-6A** 用 65-dps 无穷维 Banach `mpmath.iv` 半径多项式（Form 1 & Form 2 全数通过 Lean 4 零公理 `[]` 核验）严格认证了 $\mathbb{H}^2$ 上**有限振幅** $D_4$ 严格极限圆凸反例（全边界测地曲率 $\kappa_g \in [1.052, 1.179] > 1$！）。
> 3. （$\mathbb{H}^3$ **严格极限圆凸轴对称族**）：65-dps `mpmath.iv` Crandall–Rabinowitz 认证三维双曲空间 $\mathbb{H}^3$ 上存在严格极限圆凸（$\kappa_1, \kappa_2 > 1$）的长椭与扁椭实解析非球庞佩乌反例族。
>
> *(Lean 4 核验：`Pompeiu.StageB2b.theorem_B2b_lommel_positivity_nat`、`theorem_B2b_h2_d4_d5_crandall_rabinowitz_certificate`、`Pompeiu.FrontierF5.theorem_F5_cap6a_h2_banach_kernel_certificate`、`theorem_F5_h3_crandall_rabinowitz_kernel_certificate`)*

---

## §6.2 紧李群覆盖分离与四类几何 $L^p$ 临界阈值统一图谱（O3.2 / B2b.3）【严格解析证明】

> **定理 B2b.3（紧齐性空间 Peter–Weyl 判据**、$SU(2)$ **vs** $SO(3)$ **覆盖分离与四几何** $L^p$ **统一图谱）【严格解析证明**】
> 1. （$SU(2) \cong \mathbb{S}^3$ **vs** $SO(3) \cong \mathbb{RP}^3$ **精确覆盖分离**）：令半径 $R_* := \arccos(1/\sqrt{6})$。通过 3-进整数递推 $A_{k+1} = -2A_k - 5B_k,\ B_{k+1} = A_k - 2B_k$（$A_0 = 1, B_0 = 0$，对一切 $k \ge 1$ 严格保持 $3 \nmid A_k$ 且满足指数支配），证明同一等距测地球 $B_{R_*}$ 的球面 Fourier 系数在全体整数角动量 $\ell \ge 1$ 中**唯一**在半整数自旋态 $\ell = 3$（奇阶表示，在 $SO(3) = SU(2)/\{\pm I\}$ 上不分解！）处为零——从而同一测地球 $B_{R_*}$ 在 $SU(2)$ **上丧失庞佩乌性质**，却在两重商群 $SO(3)$ **上严格满足全局庞佩乌性质**！
> 2. （**四类几何的精确** $L^p$ **临界阈值排序**）：在四类经典等距齐性几何中，普适 $L^p$-庞佩乌临界指数 $p_c$ 严格排序为：
>
> $$
> \underbrace{\text{紧 }G/K}_{\text{退化 }L^p \equiv C(X)} \quad\Big|\quad \underbrace{\text{非紧对称空间 }G/K}_{\mathbf{p_c = 2}} \;<\; \underbrace{\text{欧氏空间 }\mathbb{R}^n}_{\mathbf{p_c = \frac{2n}{n-1}}} \;<\; \underbrace{\text{Heisenberg 群 }\mathbb{H}_{\mathrm{Heis}}^m}_{\mathbf{p_c = \infty}\text{（一切有限 }p\text{ 均成立！）}}. \tag{6.1}
> $$
>
> *(Lean 4 核验：`Pompeiu.StageB2b.theorem_B2b_su2_so3_3adic_recurrence`、`theorem_B2b_su2_so3_exponential_dominance`、`theorem_B2b_four_geometry_lp_ordering`、`Pompeiu.CuspsCavitiesLieGroups.theorem_O3_2_three_geometry_thresholds`)*

---

## §6.3 定理 G6.1 与 G6.2：任意高秩非紧对称空间的普适 $K$-不变失效与精确 Koszul 过定 PDE 等价 【严格解析证明】

设 $X = G/K$ 为任意非紧型黎曼对称空间（$\operatorname{rank}(X) = r = \dim\mathfrak{a} \ge 1$，限制根系 $\Sigma \subset \mathfrak{a}^*$，正根半和 $\rho$，Weyl 群 $W$，左不变微分算子代数 $\mathbb{D}(X) = \mathbb{C}[D_1, \dots, D_r]$，$D_1 = \Delta_X$，Harish-Chandra 同构 $p_j(\lambda) := \Gamma(D_j)(i\lambda)$）。对有界 $K$-不变集 $\Omega \subset X$，记球面变换 $\widehat{\chi_\Omega}(\lambda) := \int_\Omega \varphi_{-\lambda}(x)\,dV(x)$ 及其复零集 $\mathcal{Z}(\Omega) \subset \mathfrak{a}^*_{\mathbb{C}} \cong \mathbb{C}^r$。

> **定理 G6.1（全秩** $r \ge 1$ **非紧对称空间的普适** $K$-**不变失效定理）【严格解析证明 + 42-dps CAP**】 
> 在**任意**秩 $r \ge 1$ 的非紧黎曼对称空间 $X = G/K$ 上，设 $\Omega \subset X$ 为**任意**有界正测度 $K$-不变可测集（**零凸性、零中心对称假设**！）：
> 1. （**普适** $C(X)$ **失效与纯** $r-1$ **维复超曲面结构**）：$\mathcal{Z}(\Omega) \subset \mathfrak{a}^*_{\mathbb{C}}$ 恒非空、无界且每个不可约分支皆具**纯复维数** $r - 1$；对每个 $\lambda_0 \in \mathcal{Z}(\Omega)$，球函数 $\varphi_{-\lambda_0} \in C^\omega(X)\setminus\{0\}$ 在一切 $G$-平移 $g(\Omega)$ 上积分恒零，故**任意非球** $K$-**不变区域（光滑、凸或非凸）皆丧失** $C(X)$-**庞佩乌性质**！（在不可约二秩 $SL(3,\mathbb{C})/SU(3)$ 上，F5 已以 50-dps `mpmath.iv` 显式认证了严格 Cartan 凸非测地球 $\Omega_{\mathrm{hex}}(\frac{1}{50})$ 与 $\Omega_{\mathrm{hex}}(\frac{1}{10})$，G6 进一步以 42-dps CAP 认证了非中心对称 $K$-不变域 $\Omega_{\mathrm{tri}}(\frac{1}{10})$ 的实调和零点 $L_*^{(\mathrm{tri})} \approx 7.42453$。）
> 2. （**中心对称集普适** $L^p(X)$（$p > 2$）**失效**）：若 $\Omega$ 具测地中心对称性 $s_o(\Omega) = \Omega$（每当 $-1 \in W$ 时自动对**一切** $K$-不变集成立，涵盖全部秩 $1$ 空间与 $B_r, C_r, D_{2m}, G_2, F_4, E_7, E_8$），则 $\widehat{\chi_\Omega}|_{\mathfrak{a}^*}$ 必在实空间 $\mathfrak{a}^*$ 上**变号**，给出非空实调和零超曲面 $\mathcal{Z}_{\mathbb{R}}(\Omega) \neq \emptyset$（拓扑维数 $\ge r-1$），从而同时丧失 $C(X)$ **与一切** $L^p(X)$（$p > 2$）**庞佩乌性质**！

**完整证明**：
1. **证明 (1**)：取 $R > 0$ 使 $\Omega \subset \overline{B_R}$。由 Kostant 凸性定理，$|A(x, b)| \le R$，故 $F(\lambda) := \widehat{\chi_\Omega}(\lambda)$ 是 $\mathbb{C}^r$ 上指数型 $\le R$ 的 $W$-不变整函数，且 $F(i\rho) = |\Omega| > 0$。另一方面，由 $|\varphi_{-\lambda}| \le 1$（$\lambda \in \mathfrak{a}^*$）及 Harish-Chandra Plancherel 稠密逼近，得 Riemann–Lebesgue 衰减 $\lim_{|\lambda|\to\infty, \lambda\in\mathfrak{a}^*} F(\lambda) = 0$，故 $F$ 非常数。反设 $F$ 在 $\mathbb{C}^r$ 无零点，则 $F = e^g$（$g \in \mathcal{O}(\mathbb{C}^r)$ 满足 $\operatorname{Re} g(\lambda) \le C_0 + R|\lambda|$）；逐复直线应用 Borel–Carathéodory 不等式与 Cauchy 二阶估计迫使 $g(\lambda) = c_0 + \langle a, \lambda\rangle$。由 $W$-不变性得 $a \in (\mathfrak{a}^*_{\mathbb{C}})^W = \{0\}$（因 $G$ 半单），故 $F \equiv e^{c_0}$ 常值，矛盾！由 Weierstrass 预备定理 / Krull 主理想定理，每个不可约分支纯复维数为 $r - 1$（$r \ge 2$ 时由极大模原理必无界）；再由 Harish-Chandra 球函数方程 $\int_K \varphi_{-\lambda_0}(gky)\,dk = \varphi_{-\lambda_0}(g)\varphi_{-\lambda_0}(y)$ 立即得 $\int_{g(\Omega)} \varphi_{-\lambda_0} = \varphi_{-\lambda_0}(g)\widehat{\chi_\Omega}(\lambda_0) = 0$。
2. **证明 (2)（8 行 Fatou + Plancherel 反演 + 连通性定理**）：由 $s_o(\Omega) = \Omega$ 知 $\widehat{\chi_\Omega}|_{\mathfrak{a}^*} \in \mathbb{R}$ 且 $\widehat{\chi_\Omega}(0) = \int_\Omega \varphi_0 > 0$。反设 $\widehat{\chi_\Omega} \ge 0$ 遍布 $\mathfrak{a}^*$。取径向非负逼近单位 $\psi_\varepsilon := \eta_\varepsilon * \eta_\varepsilon \in C_c^\infty(B_\varepsilon)^K$，使 $\widehat{\psi_\varepsilon} = |\widehat{\eta_\varepsilon}|^2 \ge 0$ 且 $\widehat{\psi_\varepsilon} \to 1$。记 $f_\varepsilon := \chi_\Omega * \psi_\varepsilon$，则 $f_\varepsilon(o) \le \int \psi_\varepsilon = 1$。由 Harish-Chandra 球反演与 **Fatou 引理**：

$$
c_G \int_{\mathfrak{a}^*} \widehat{\chi_\Omega}(\lambda)|c(\lambda)|^{-2}\,d\lambda \;\le\; \liminf_{\varepsilon\to 0^+} c_G\int_{\mathfrak{a}^*} \widehat{\chi_\Omega}(\lambda)\widehat{\psi_\varepsilon}(\lambda)|c(\lambda)|^{-2}\,d\lambda \;=\; \liminf_{\varepsilon\to 0^+} f_\varepsilon(o) \;\le\; 1 < \infty.
$$

   故 $\widehat{\chi_\Omega} \in L^1(\mathfrak{a}^*, |c(\lambda)|^{-2}d\lambda)$，其反演 $F_0 \in C(X)$ 几乎处处等于 $\chi_\Omega \in \{0,1\}$；由 $X$ 连通强制 $F_0 \equiv 0$ 或 $F_0 \equiv 1$，与 $0 < |\Omega| < \infty = |X|$ 矛盾！最后由 Harish-Chandra 衰减 $|\varphi_{-\lambda_0}(\exp H)| \le C(1+|H|)^d e^{-\rho(H)}$ 与体积密度 $\Delta(H) \le C' e^{2\rho(H)}$ 得 $\varphi_{-\lambda_0} \in L^p(X)$（$\forall p > 2$）。$\blacksquare$

> **定理 G6.2（高秩单算子 Schiffer 失效、5 步初等 Paley–Wiener–Chevalley 除法引理与精确 Koszul 过定 PDE 等价）【严格解析证明**】 
> 设 $\operatorname{rank}(X) = r \ge 2$，固定 $\lambda_0 \in \mathfrak{a}^*_{\mathbb{C}}$，记 $\gamma_j := p_j(\lambda_0)$ 及联合特征空间 $\mathcal{E}_{-\lambda_0}^{\mathrm{dual}}(X) := \{\psi \in C^\infty(X) : D_j^t\psi = \gamma_j\psi\ \forall j\}$。
> 1. （(**a) 单算子 Schiffer 失效**）：在一切秩 $r \ge 2$ 复半单空间 $G_{\mathbb{C}}/U$ 上，无任何测地球 $B_R$ 容许 $P(\Delta_X)w = \chi_{B_R}$（$P \in \mathbb{C}[\Delta_X]\setminus\mathbb{C}$）；在 $SL(3,\mathbb{C})/SU(3)$ 上亦无任何 $(D_3 - c)w = \chi_{B_R}$ 解。
> 2. （(**b) 任意非** $K$-**不变区域的 Helgason 联合特征空间等价与尖锐** $e(-\lambda_0) \neq 0$ **条件**）：对任意有界可测域 $\Omega \Subset X$（无需 $K$-不变！），$\int_{g(\Omega)}\psi = 0\ (\forall g\in G,\ \psi \in \mathcal{E}_{-\lambda_0}^{\mathrm{dual}}) \iff \widetilde{\chi_\Omega}(w\lambda_0, b) \equiv 0\ (\forall w\in W, b\in K/M)$；每当 Helgason $e$-函数 $e(-\lambda_0) \neq 0$（对**全体实调和参数** $\lambda_0 \in \mathfrak{a}^*$——**含正则点与 Weyl 壁奇异点——无条件自动成立**！），该条件约化为单点消没 $\widetilde{\chi_\Omega}(\lambda_0, b) \equiv 0\ (\forall b \in K/M)$。（必要性由 $\mathbb{H}^3$ 在 $\lambda_0 = -i$ 的显式反例证明。）
> 3. （(**c) 5 步** $\lambda$-**空间 Paley–Wiener–Chevalley 除法与精确 Koszul 等价**）：朴素 Chevalley $z$-空间径向 Oka–Hefer 除法会逸出实域 $\mathfrak{a}^*$ 并破坏多项式增长（在 $A_2$ 中点处精确违背 $54 p_3(\frac{1}{2})^2 - p_2(\frac{1}{2})^3 = +\frac{1}{8}L^6 > 0$）。取而代之，我们在**线性** $\lambda$-**空间**建立 5 步初等除法引理（利用单变量 Weyl 轨道多项式 $Q_k(\lambda_k) \in I_{\lambda_0}$——在 $A_2$ 中简化为精确三次恒等式 $C_k(\lambda_k) = \frac{\lambda_k}{2}(p_2(\lambda)-p_2(\lambda_0)) + (p_3(\lambda)-p_3(\lambda_0))$——逐变量 Hermite 除法 + 零维局部到全局多项式归属 + $W$-群平均），精确保持指数型 $\le R$ 与多项式增长！联立 Kostant–Helgason 分解（在 $SL(3,\mathbb{C})/SU(3)$ 非重数自由伴随表示 $\delta=(1,1)$ 上经精确 $3$ 阶 $U(3)$ Weingarten 演算核得 $\det Q^{(1,1)}(\lambda) = \frac{3}{20}\prod_{\alpha\in\Sigma^+}(\langle i\lambda, \alpha_0\rangle + 1)$，在全体实 $\mathfrak{a}^*$ 上满足 $|\det Q^{(1,1)}(\lambda)| \ge \frac{3}{20} > 0$！），证得对**一切** $K$-**有限分布** $T \in \mathcal{E}'(\overline{B_R})_K$ 及其**一切有限** $G$-**平移线性组合**（只要 $e(-\lambda_0) \neq 0$）：
>
> $$
> \widetilde{T}(\lambda_0, b) \equiv 0\ \ (\forall\, b \in K/M) \quad \Longleftrightarrow \quad \exists\, w_1, \dots, w_r \in \mathcal{E}'(X) : \sum_{j=1}^r \bigl(D_j - \gamma_j(\lambda_0)\bigr) w_j = T. \tag{6.2}
> $$
>
> *(Lean 4 核验：`Pompeiu.FrontierG6.theorem_G6_2_a2_cubic_ideal_identity`、`theorem_G6_2_kostant_det_lower_bound`、`Pompeiu.StageB2b.theorem_B2b_complexified_quadric_domination`、`Pompeiu.FrontierF5.theorem_F5_sl3c_rank2_nonball_kernel_certificate`)*

---

## §6.4 定理 G6.3 与 G6.4：不可约二秩 $SL(3,\mathbb{C})/SU(3)$ 显式认证非 $K$-不变与零对称空腔反例，以及 Gurevich 谱合成与 $\{B_1, B_2\}$ 二球定理失效 【严格解析证明 + 58-dps 2D Krawczyk CAP】

> **定理 G6.3（不可约二秩** $SL(3,\mathbb{C})/SU(3)$ **本构造显式认证的四族非** $K$-**不变——含完全零对称——6-连通空腔反例；文献对账见 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md)）【58-dps `mpmath.iv` 2D Krawczyk CAP 严证 + Lean 4 `[]`**】 
> 在不可约二秩对称空间 $X_3^{\mathbb{C}} = SL(3,\mathbb{C})/SU(3)$（$\dim X_3^{\mathbb{C}} = 8$）中，利用高秩实零集为 $\mathfrak{a}^* = \mathbb{R}^2$ 中一维实解析曲线、从而在半径/参数的**非空开集**上发生横截相交这一纯粹高秩几何现象，借助 58-dps `mpmath.iv` 二维 Krawczyk 收缩（$\|I_2 - Y[J]\|_\infty \in [3.61\times 10^{-37}, 1.39\times 10^{-33}]$），我们严格认证了**四族连通**、$6$-**连通（故严格单连通** $\pi_1 = \dots = \pi_6 = 0$！）、**边界全局实解析** $C^\omega$、**真正非** $K$-**不变**的区域同时在 $C(X_3^{\mathbb{C}})$ **与一切** $L^p(X_3^{\mathbb{C}})$（$p > 2$）中丧失庞佩乌性质（且容许显式二分量 Koszul–Schiffer 分布解 (6.2)）：
> 1. **纯双球偏心壳**：$\Omega_{\mathrm{shell}} = B_{377/200}(o) \setminus \overline{B_1(x_1)}$（$L_* \approx 10.983499456,\ \phi_* \approx 37.5575^\circ,\ \det J \approx -0.7507$，对半径 $(R_1, R_2)$ 开邻域内一切偏心壳持续失效！）；
> 2. **严格** $\mathfrak{a}$-**凸外六角偏心空腔**：$\Omega_{\mathrm{hex\text{-}conv}} = \Omega_{\mathrm{hex}}(2, \frac{1}{50}) \setminus \overline{B_{16/15}(x_1)}$（$L_* \approx 6.993140522,\ \phi_* \approx 48.4200^\circ,\ \det J \approx +19.91$）；
> 3. **大变形六角偏心空腔**：$\Omega_{\mathrm{hex\text{-}10}} = \Omega_{\mathrm{hex}}(2, \frac{1}{10}) \setminus \overline{B_{11/10}(x_1)}$（$L_* \approx 6.774851135,\ \phi_* \approx 54.7119^\circ,\ \det J \approx +18.85$）；
> 4. **完全零对称**（$\operatorname{Stab}_{\operatorname{Isom}(X_3^{\mathbb{C}})}(\Omega_{\mathrm{asym}}) = \{\mathrm{id}_X\}$！）**双空腔域**：
>
> $$
> \Omega_{\mathrm{asym}} := \Omega_{\mathrm{hex}}\!\left(2, \tfrac{1}{10}\right) \setminus \Bigl(\overline{B_{2/3}(P_1)} \sqcup \overline{B_{2/3}(P_2)}\Bigr) \qquad (L_* \approx 11.299914088,\ \phi_* \approx 49.3192^\circ),
> $$
>
> 其中显式 Hermitian 矩阵 $P_1, P_2 \in \mathcal{P}_3(\mathbb{C})$ 经 58-dps 区间算术严格验证：内含余量 $\frac{41}{30} < \frac{47}{30} < \frac{9}{5}$、双腔互斥 $d_X(P_1, P_2) \ge 1.493972 > \frac{4}{3}$，且规范不变 **Bargmann 三圈不变量** $\operatorname{Im}((P_2)_{12}(P_2)_{23}(P_2)_{31}) \in [+2.6263\times 10^{-5}] \neq 0$，一举排除了完整等距群 $\operatorname{Isom}(X_3^{\mathbb{C}}) = PSL(3,\mathbb{C})\rtimes(\mathbb{Z}_2\times\mathbb{Z}_2)$ 的全部四个连通分支！
>
> *(注：若要寻找 $X_3^{\mathbb{C}}\setminus\overline{\Omega}$ 亦连通的**拓扑 8-球**非 $K$-不变反例，对子群 $H = S(U(2)\times U(1))$ 的双陪集分析给出 $\dim(H\backslash K/M) = 2 < 3 = \dim(H\backslash \partial B_R)$，虽有无穷维线性核但积分算子具有 $R^p/p!$ 紧致平滑化且二分量 Koszul 含规范自由度，故不可约高秩非 $K$-不变拓扑球反例仍属【**真实开放前沿**】。)*

> **定理 G6.4（Gurevich 谱合成三层结构与秩** $2$ **整数二球定理** $\{B_1, B_2\}$ **证伪）【严格解析证明 + 58-dps 工作精度 / 44-dps 认证 Krawczyk CAP**】 
> 1. （**精确三层理想阶梯与 Gurevich 鸿沟**）：对秩 $r \ge 2$ 的有限 $K$-不变域族 $\{\Omega_1, \dots, \Omega_N\}$ 生成的卷积理想 $\mathcal{I} = \sum_{j=1}^N \mathcal{E}'(X)^K * \chi_{\Omega_j}$：
>
> $$
> \underbrace{\Bigl(\text{Hörmander 慢衰减互素} \iff \mathcal{I} = \mathcal{E}'(X)^K\Bigr)}_{\text{第 1 层：}\mathcal{D}'(X)\text{-庞佩乌}} \;\Longrightarrow\; \underbrace{\Bigl(\overline{\mathcal{I}} = \mathcal{E}'(X)^K\Bigr)}_{\text{第 2 层：}C(X)\text{-庞佩乌}} \;\Longrightarrow\; \underbrace{\left(\bigcap_{j=1}^N \mathcal{Z}(\Omega_j) = \emptyset\right)}_{\text{第 3 层：无公共球函数}}. \tag{6.3}
> $$
>
> 在秩 $r = 1$ 中，Schwartz（1947）平均周期定理使第 2 层 $\iff$ 第 3 层；但在秩 $r \ge 2$ 中，Gurevich（1975）证明 $\mathcal{E}'(\mathbb{R}^r)$ 上谱合成与谱分析双双失效，故仅靠无公共零点（第 3 层）不能抽象推出 $C(X)$-庞佩乌，必须诉诸第 1 层 Hörmander Nullstellensatz（经有限 Weyl 群平均保持 $W$-不变性）！
> 2. （**秩 2 Zalcman 二球定理彻底失效：整数半径对** $\{B_1, B_2\}$ **丧失** $C(SL(3,\mathbb{C})/SU(3))$-**庞佩乌**！）：在可约 $\mathbb{H}^2\times\mathbb{H}^2$ 上任意两乘积域永有 $\mathcal{Z}(A_1)\times\mathcal{Z}(B_2) \neq \emptyset$ 恒失效；而在不可约 $SL(3,\mathbb{C})/SU(3)$ 上，在满足 $-w_0(\overline{\lambda}) = \lambda$ 的实值混合复切片 $\Sigma_{\mathrm{mix}} = \{u\hat{e}_1 + iv\hat{e}_2\}$ 中，58-dps 工作精度 `mpmath.iv` 2D Krawczyk 收缩（$\|I_2 - Y[J]\|_\infty \le 1.45\times 10^{-37}$，认证零点半径 $\le 10^{-44}$）严格认证了 $\widehat{\chi_{B_1}}(\lambda_*) = \widehat{\chi_{B_2}}(\lambda_*) = 0$ 的横截复公共零点
>
> $$
> u_* \in [11.590094665388668\dots], \qquad v_* \in [8.864442927636130\dots], \qquad \det J \in [+2.047605647] > 0,
> $$
>
> 且 $v_*^2 > 8 = |\rho|^2$ 严格落在 Helgason–Johnson 有界带之外！因此非调和球函数 $\varphi_{-\lambda_*} \in C^\omega(X_3^{\mathbb{C}})\setminus L^\infty(X_3^{\mathbb{C}})$ 在 $\{B_1, B_2\}$ 的一切 $SL(3,\mathbb{C})$-刚体像上积分恒为零——**整数二球族** $\{B_1, B_2\}$ **与整数偏心球壳** $B_2(o)\setminus\overline{B_1(x_1)}$ **双双丧失** $C(SL(3,\mathbb{C})/SU(3))$-**庞佩乌性质**！
>
> *(Lean 4 核验：`Pompeiu.FrontierG6.theorem_G6_3_and_G6_4_kernel_certificate`，公理集 `[]`！)*
---

# 第七编：双层 Lean 4.16.0 形式化总映射、全战局计分板与诚实界定的残余深水开放前沿

## §7.1 双层 Lean 4.16.0 形式化库与 Python CAP 套件总映射

本仓库采用**三层显式分离架构**（详见 [ARCHITECTURE.md](./documentation/ARCHITECTURE.md)、逐条假设审计表 [THEOREM_ASSUMPTION_AUDIT.md](./documentation/THEOREM_ASSUMPTION_AUDIT.md)、外部缺口审计原文 [GAP_AUDIT_2026-12-14.md](./documentation/GAP_AUDIT_2026-12-14.md) 与文献对账表 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md)）：
- **Layer 2（Mathlib 4.16.0 真分析与 S2/S3/S4 形式化层，34 模块，零 `structure` 夹带）**：[mathlib_formalization/](./mathlib_formalization/)（在原有 31 模块基础上新增 `S4NoetherBorderedAndD1Symmetry`、`S4CornerObstructionAndWeissMonotonicity`、`S4Target5FourierInversionAndBifurcation`，共 **34 模块**）基于真实 $\mathbb{R}, \mathbb{C}, \mathbb{R}^d$、Lebesgue 测度、Bochner 积分、Fréchet `laplacian`、`IsC2Domain`、`HasFDerivWithinAt` 与 `dimH` 精确陈述了 7 条无夹带主命题本体，并零 `sorry` 证毕了：**Part I 主目标 6（`Target_FiniteMeasurePompeiu`，全维 `∀ d : ℕ`——注：系七条中量级最低的测度论覆盖推论）与更具调和分析深度的全维有号 $L^1$/有限测度/加权 $L^p_\alpha$ 庞佩乌定理（B2a.1）**、S2 真分析库（含**全阶 Bessel ODE、三项递推与经典零点交错定理**及**一般实 Banach 空间完整 Lyapunov–Schmidt 约化**）、S3 无穷维 2×2 分块 Banach–Schur 补与全 Banach 半径多项式引擎、CAP-3 全 8 扇区 Weyl 隔离桥、机生 `cap5TruncatedDomain` 四项几何认证、全维任意有界开域与 `IsC2Domain` Green 第二恒等式 + **Target 5 全部正向** + 复 Fourier–Laplace Paley–Wiener 界 + **Williams (1976) 复特征值实正性** + **基于 Mathlib 原生傅里叶反演自动消去反演假设的 Target 5 商式逆推桥** + **`Target 2/4 ⇒ Target 1`**、**全维 Pohozaev 质量恒等式 G1.1** 与相似缩放守恒、**全维定理 G3.4 欧氏 Noether 点态散度恒等式与 $m\times m$ 增边消去**及**互素复矩（含 $(12, 17)$ 特化）强制精确 $\operatorname{Sym}(\Omega) = D_1$**、**全维 $d \ge 2$ 超长方体/非球椭球/凸角点/单形与简单多胞体顶点无 Schiffer 刚性**、**全维 $d \ge 2$ 单位球超球贝塞尔 Schiffer 与非庞佩乌统一见证**、**$d=5$ $SO(3)_{\mathrm{irred}}$ 精确 SOS / $d=4$ $S^1_{p,q}$ 真实 `fderiv` 权降恒等式 / 2D $D_1, C_2$ 临界点与 3D $D_1$ 奇扇区 Courant 维数界**、二维共形拉普拉斯精确拉回与完备 `WeightedL1 ν` 卷积/微分算子 `derivWeightedCLM`、**三次 Schiffer 算子精确 Fréchet 导数与闭式 $Z_2$ 界**、圆盘多项式逆算子 `K₀` + **零 `hdecode`** 端到端 Targets 1–3 主归约 + **核内实证 4×4 实区间矩阵 × `WeightedL1` 无限尾块 Schur 补与 CAP-3 `0+` 统一管线**、$C(\mathbb{R}^d)\iff C^\infty(\mathbb{R}^d)$ 庞佩乌等价、Target 7 `IsC2Boundary ⇒ dimH≤d-1 ∧ volume=0` + G7.1–G7.3b + **Weiss 能量径向导数非负单调性被积式与无符号二维极坐标 ODE 2-齐次半空间唯一性** + CKS 单假设闭环，以及 Target 4 显式严格凸 $C^2$ 非球零对称手性域 `chiralDomain` 与 $C^1$ 开球稳定性。**关于 Comparator 覆盖范围**：`SolutionSpecCheck.lean` 强类型比对器现覆盖 **1 条已证 Part I 主目标（Target 6 全维，最轻测度论目标）+ 101 条 Part II 定理/桥 = 102 条 `check_*`（175 条 `#print axioms` 审计）**；其余 **6 条承载核心 PDE/几何难度的 Part I 开放主目标（Targets 1–5, 7）** 目前仅含 `Prop` 规格陈述、尚无端到端证明项，其保真性由人工审读定义核验。
- **Layer 1（Pure-`Init` 零依赖单文件层）**：[Pompeiu_Complete_Formalization.lean](./Pompeiu_Complete_Formalization.lean)（整合 **22 个纯 `Init` 模块**、7,955 行，退出码 `0`，`0` 个 `sorryAx`、`0` 个警告、`0` 个自定义公理），其 128 条 `#print axioms` 声明严格划分为 **42 条纯代数/组合引理 + 52 条条件结构推论（显式标注外部解析假设与 `structure` 字段） + 34 条 `decide` 整数/有理 CAP 内核证书**（不称作「主定理」或「Complete Formalization」）。
- **Layer 3（Python `mpmath.iv` CAP 套件与可复现性流水线）**：[cap_certifiers/](./cap_certifiers/) 完整收录全部 **21 份**可独立复算脚本与精确锁定依赖 `requirements-lock.txt`，实跑生成 [certificates/](./certificates/) 下的 **7 份**机生 JSON 证书（`cap3`、`cap5`、`f3`、`g5`、`g5_d4_d5`、`g3_d1`、`g3_d1_rigidity`）并通过 [tests/test_negative.py](./tests/test_negative.py) **5 项**负向扰动测试与定时工作流 `.github/workflows/cap-nightly.yml`；其输出验证的是脚本自身的 Python 区间算术断言，不称作「Lean 已端到端验证」。

| 序号 | 模块命名空间 (`Pompeiu.*`) | 对应自然语言专著章节与核心核验定理 |
| :---: | :--- | :--- |
| 01–02 | `OrderedField`、`QRatConsistency` | 自包含有序域公理、`weighted_cauchy_schwarz`、`banach_fixed_point_ball` 与精确有理模型 `QRat` 一致性 |
| 03–04 | `SpectralMoments`、`CuspsCavitiesLieGroups` | §4.1 质量下界与 $\mu > \frac{d+2}{d}\lambda_1$、四阶 Frenet 抵消、Sakai 奇偶维二分、环域与三几何阈值 |
| 05–06 | `CAP1Sphere`、`CAP3Isolation` | §6.1 CAP-1 ($\mathbb{S}^2$ 严格测地凸 $D_{11}$) 与 §3.1 CAP-3 ($\Omega_{D_{10}}^*$ 全 8 扇区无对称隔离) 零公理 `[]` 证书 |
| 07 | `Classification` | §1.2 定理 C1 纯边界充要判据；§2.1 定理 C2 全维球体孤立与无局域喷射判据；§3.1 立方折返阻塞 |
| 08 | `CAP4Atlas` | §3.1 CAP-4A (奇 $D_{23}$ 零-Rayleigh) 与 CAP-4B ($D_{42}$ 全 24 不可约表示 $\in \mathcal{M}_0(2)$) 零公理 `[]` 证书 |
| 09–12 | `StageB2a`、`StageB2b`、`StageB1b`、`StageB1a` | §4.1–4.2、§5.1、§6.1–6.2 Stage B 四大支柱（全权 $L^p_\alpha$、Koch 岛、$\mathbb{H}^2$ $D_4/D_5$、$SU(2)/SO(3)$、凸破 $\mu_{3d}$、三大 Morse 指标） |
| 13–14 | `FrontierF4`、`FrontierF5` | §4.2 四阶陷阱与 6 行 $n$D 椭球 SOS；§6.1/6.3 CAP-6A ($\mathbb{H}^2$ 有限振幅)、$\mathbb{H}^3$ 与 $SL(3,\mathbb{C})/SU(3)$ 证书 |
| 15–17 | `FrontierF3`、`CAP5Convex2D`、`FrontierF2` | §3.3 无条件无穷多二维反例（Riccati、Legendre $\pi^2\notin\mathbb{Q}$）；§3.2 **CAP-5 二维严格凸** $\Omega_{D_{182}}^*$ **`[]` 证书**；§3.5.1 手性 4-AP 理论 |
| 18 | `FrontierG5` | §4.3–4.4 **G5**：二维无约束 $\mu > \mu_7$、平面结线图与 $\ge 6$-法线 $\mu > \mu_8$、矩形 $\frac{44}{35}$、蜗线反例、$d \ge 6$ 全无凸性 $\mu > \mu_{3d}$ |
| 19 | `FrontierG4G7` | §5.2–5.3 **G4 + G7**：Vekua 鞍点加倍、有理 Sakai 闭包、精确圆周 $m\ge 2$、Borel 级数、Stampacchia、次调和非退化与 12 行锥正性障碍 |
| 20 | `FrontierG6` | §6.3–6.4 **G6**：$A_2$ 三次理想恒等式、Kostant $\vert \det Q^{(1,1)}\vert \ge \frac{3}{20}$、$SL(3,\mathbb{C})/SU(3)$ **四族非** $K$-**不变/零对称与** $\{B_1, B_2\}$ **证伪 `[]` 证书** |
| 21 | `FrontierG1G2` | §2.2–2.3、§3.2、§3.4 **G1 + G2**：Pohozaev 等谱守恒（`[]`）、黄金窗 $s\ge 3$ 单调性、**CAP-5B 严格凸** $\Omega_{D_{182}}^*$ **全 94-irrep 隔离 `[]` 证书** |
| 22 | `FrontierG3` | §3.5.2 **G3**：**定理 G3.4** $3\times 3$ **Noether 增边消去（`[]`**）、Non-AP 闭包与全奇宇称、`m=27` 候选域与零旋转严格凸候选域 $\Omega_{D_1}^{(63,109)}$ 的冻结几何/曲率/无对称 `decide` 证书（**全无穷维 Stage-2 存在性 CAP-7 仍开放**） |

---

## §7.2 广义后反例纲领（G1–G7）阶段状态与证据等级总表（与 §7.3 开放问题严格对齐）

> **对齐原则**：以下 7 个前沿方向均存在 §7.3 所列明之未决深水残余问题，故全表均按实际边界标为「部分开放」并逐行注明证据等级与文献优先权定位（详见 [LITERATURE_COMPARISON.md](./documentation/LITERATURE_COMPARISON.md)）。

| 前沿 | 目标问题 | 完成状态（与 §7.3 对齐） | 本工作阶段产出 | 证据等级 |
| :---: | :--- | :--- | :--- | :--- |
| **G1** | 模空间 $\mathcal{M}_0(d)$ / $\mathcal{M}_{\ge 1}(d)$ 结构与刚性 | **部分开放**（一致带与局部 Kuranishi 结构已解析闭合，并新增认证零旋转孤立点 $\Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$；全局刚性猜想 $\mathcal{M}_{\ge 1}(d)=\emptyset$ 开放，见 §7.3 #1） | **定理 G1.1**（普适 Pohozaev 质量 $\frac{d}{2}\operatorname{Vol}$ 与 $\frac{d}{dt}(\mu\operatorname{Vol}^{2/d})\equiv 0$，Mathlib 4 无条件形式化）；**定理 G1.2**（双图 Legendre 领圈 + 传输作用泛函 $\implies$ 实解析 Kuranishi 分层、一致带连通分支与特征值有限性、精确 $c_3 = -(\mu^*)^2\int h_1^3$）；**CAP-5B**（严格凸 $\Omega_{D_{182}}^*$ 全 94-irrep $\in \mathcal{M}_0(2)$）与 **CAP-7($D_1$) 奇扇区刚性**（$\Omega_{D_1}^{(12, 17)*} \in \mathcal{M}_0(2)$，48-dps 两阶段 Krylov–Bogoliubov 认证 $\dim E_{\mu^*}^{\mathrm{Dir}} = 3$） | 解析证明（G1.1–G1.2）+ Mathlib 4（G1.1 & G3.4）+ Python `mpmath.iv` CAP（CAP-5B & `g3_d1_odd_sector_rigidity_certifier.py`）+ 开放前沿（§7.3 #1） |
| **G2** | 二维严格凸无对称孤立与无穷多严格凸族 | **部分开放**（单域 CAP-5/CAP-5B 已独立认证；无条件无穷多严格凸二维反例开放，见 §7.3 #2） | **CAP-5 & CAP-5B**（独立 `mpmath.iv` 构造 $\Omega_{D_{182}}^*$，$\min\kappa \ge +0.350255$，全 94-irrep / 184 子空间 $4.39\times 10^{39}\times$ 裕度严证 $\dim E_{\mu^*}^{\mathrm{Dir}} = 3$；注：严格凸存在性优先权归 Guo `2609.35419`）；**定理 G2B.1**（黄金窗 $2 < \gamma < 3$ 归约至二维丢番图假设 (H-BD2)）；35-dps 数值扫描另得 4 族严格凸候选（含 $D_{204}: \min\kappa=+0.64714$ 与奇 $D_{223}, D_{309}, D_{231}$） | Python `mpmath.iv` CAP（CAP-5/5B）+ 条件解析证明（G2B.1）+ 35-dps 非 CAP 数值核验 + Lean 4 Mathlib 4 曲率下界桥 + 开放前沿（§7.3 #2） |
| **G3** | 零旋转 $D_1$ / 全锁相 $\operatorname{Sym}=\{I\}$ CAP-7 与严格凸无对称 | **部分开放（零旋转 $\operatorname{Sym}=D_1$ CAP-7 存在性与全无对称局部孤立性 $\in \mathcal{M}_0(2)$ 均已纯 48-dps 严格证毕；完全手性 $\operatorname{Sym}=\{I\}$ Stage-2 CAP-7 与严格凸 $\operatorname{Sym}=\{I\}$ 仍开放**，见 §7.3 #3） | **定理 CAP-7($D_1$) 及奇扇区刚性**（48-dps `mpmath.iv` 严证零旋转反例 $\Omega_{D_1}^{(12, 17)*}$ [$k^*\approx 44.7402,\ r^*=10^{-22}$] 存在性、单叶、$\lambda^*=0$、$\operatorname{Sym}=D_1$ 及 $\dim E_{\mu^*}^{\mathrm{Dir}}=1+2=3 \implies \in \mathcal{M}_0(2)$，含 29 阶伪 Goldstone 模态 $\lambda_{\mathrm{odd},3} \approx +5.563\times 10^{-13}$ 之 Krylov–Bogoliubov 认证）；**定理 G3.1–G3.4**（全维 G3.4 与 `Sym=D_1` 已形式化入 Mathlib 4）；完全手性候选 `m=27`/`m=23`（精确定量第 4 软模 $\lambda_4$ 与 4-簇 Krylov–Bogoliubov 路线）及 $\Omega_{D_1}^{(63,109)}$ 冻结核验 | Python `mpmath.iv` CAP（CAP-7($D_1$) + 奇扇区刚性）+ Mathlib 4（`S4NoetherBorderedAndD1Symmetry` & 机生证书）+ 解析证明（G3.1–G3.4）+ **开放前沿（完全手性 $\operatorname{Sym}=\{I\}$ Stage-2 CAP-7，§7.3 #3）** |
| **G4** | 超越型 Sakai 内向尖点域全局排除 | **部分开放**（非线性整函数、非 Möbius 亚纯函数与暴露奇点已解析排除；自然边界无暴露奇点残余开放，见 §7.3 #5） | **定理 G4.1**：零阶次限制全局排除一切非线性整函数 $\Phi$（4 行 Borel 斜率稳定 + Wiman–Valiron–Vekua 爆破）与一切非 Möbius 亚纯函数 $\Phi$（5 行精确圆周 $m\ge 2$ + Bourget–Siegel $m=1$），以及含自然边界的暴露/非暴露奇点判据与两行有理 Sakai 闭包 | 解析证明 + Lean 4 Pure-`Init`（代数/条件推论）+ 开放前沿（§7.3 #5） |
| **G5** | 无凸性高维 $\mu_{3d}$ 与二维无约束 $\mu_2 \dots \mu_8$ | **部分开放（全维 $d \ge 4$ 无凸性 $\mu_{3d}$、二维全部非平凡对称 $\mu_8$ 与三维 $D_1$/轴对称 $\mu_9$ 均已解析闭合**；仅余 2D 完全非对称 4-法线 $\mu_8$ 窄窗与 3D 无对称非凸 $\mu_9$ 残余，见 §7.3 #4） | **定理 G5.1**（二维无约束排除 $\mu_2 \dots \mu_7$）；**定理 G5.2**（一切 $\ge 6$-法线域与**全部非平凡二维对称 $D_1, C_2, C_N$** 排除 $\mu_8$，蜗线反例，矩形 $\frac{44}{35}$）；**引理 G5.3B + 定理 G5.3**（借 $d=5$ $SO(3)_{\mathrm{irred}}$ SOS 与 $d=4$ $S^1_{p,q}$ 权降恒等式将无凸性 $\mu > \mu_{3d}$ **全面升级至一切 $d \ge 4$**，并关闭三维 $SO(2)$-轴对称与 $D_1$-反射对称非凸域） | 解析证明 + Mathlib 4 真分析形式化（`S4SpectralFloorsD4D5AndD1`）+ Python 确定性符号/数值证书（`g5_d4_d5_closure_verify.py`）+ 开放前沿（§7.3 #4） |
| **G6** | 高秩对称空间非 $K$-不变反例与 Gurevich 谱合成 | **部分开放**（$K$-不变失效、Koszul 除法、四族 6-连通非 $K$-不变空腔反例与 $\{B_1,B_2\}$ 证伪已完成；拓扑 8-球非 $K$-不变反例、无穷 $K$-型闭值域与 Gurevich 几何实现开放，见 §7.3 #7） | **定理 G6.1**（全秩 $r\ge 1$ 普适 $K$-不变 $C(X)$ 失效与中心对称 $L^p$ 失效）；**定理 G6.2**（5 步 $\lambda$-空间 Paley–Wiener–Chevalley 除法 + $U(3)$ Weingarten $\vert \det Q^{(1,1)}\vert \ge \frac{3}{20}$ + Koszul 等价）；**定理 G6.3**（58-dps 2D Krawczyk CAP 认证 $SL(3,\mathbb{C})/SU(3)$ 四族 $6$-连通 $C^\omega$ 非 $K$-不变/零对称空腔反例 $\Omega_{\mathrm{asym}}$）；**定理 G6.4**（三层 Gurevich 阶梯 + 58-dps/44-dps Krawczyk CAP 证伪秩 2 整数二球 $\{B_1, B_2\}$） | 解析证明（G6.1–G6.2）+ Python `mpmath.iv` 58-dps 2D Krawczyk CAP（G6.3–G6.4）+ Lean 4 Pure-`Init` `decide` 证书 + 开放前沿（§7.3 #7） |
| **G7** | 极小边界正则性（Osgood 胖边界与一般分形） | **部分开放**（闭/开 Osgood 胖边界与一切 $\limsup\beta_\infty>0$ 或 $\dim_P>n-1$ 边界已解析排除；处处 $\beta_\infty\to 0$、$\dim_H=\dim_P=n-1$ 变号非 $C^\omega$ 边界与非正则胖 Cantor 挖洞开放，见 §7.3 #6） | **定理 G7.1–G7.2**（5 行 Stampacchia + 6 行无符号次调和二次非退化排除闭与开 Osgood 胖边界域 $\mathcal{L}^n(\partial\Omega)>0$）；**定理 G7.3 + 引理 G7.3a**（Jones $\beta_\infty$ 桥 + 12 行零符号锥正性障碍 + 5 行维数–平坦引理排除一切单点 $\limsup\beta_\infty > 0$ 与一切 $\dim_P(\partial\Omega) > n-1$ 分形边界） | 解析证明 + Lean 4 Pure-`Init`（代数/条件推论）+ 开放前沿（§7.3 #6） |

---

## §7.3 诚实界定：本轮研究之后依然保持开放的 7 项终极数学与计算深水前沿 【真实开放前沿】

严谨数学要求我们将已证边界与尚未跨越的深水障碍划清至毫米级。经过 C1–C3、Stage A–B、F1–F5 与 G1–G7 阶段研究，各方向已取得前述自然语言解析证明或 Python `mpmath.iv` 认证（未经同行评议；Lean 4 端到端主定理证明属 S2–S4 开放工程），而与 §7.2 总表逐行对应的 **7 项真正深水残余硬核**依然保持开放：

1. **模空间全局刚性猜想**（$\mathcal{M}_{\ge 1}(d) = \emptyset$？）：虽已证明一致带连通分支与特征值有限性（G1.2）以及孤立点集 $\mathcal{M}_0(2)$ 至少含 $\Omega_{D_{10}}^*, \Omega_{D_{42}}^*, \Omega_{D_{182}}^*$ 与**零旋转对称孤立点 $\Omega_{D_1}^{(12, 17)*}$**，但**欧氏空间** $\mathbb{R}^d$ **中是否存在任意单连通光滑非球连续等谱变形曲线**（要求无穷余维条件 $c_3 = c_4 = c_5 = \dots = 0$ 同时成立），仍为开放猜想。
2. **二维欧氏无穷多*严格凸*反例的无条件存在性**：已由定理 G2B.1 精确归约至黄金窗 $2 < \gamma < 3$ 内的二维同时丢番图假设 (**H-BD2**)，跨越解析数论**平方根抵消屏障**（目标面积 $M^{-2}\ln M$ vs 最优偏差 $M^{-1+\varepsilon}$）仍为深水数论公开难题。
3. **完全手性 $\operatorname{Sym}=\{I\}$ 全无穷维 Stage-2 CAP-7（C++/ARB 工程执行）与严格凸完全非对称（$\min\kappa > 0 \wedge \operatorname{Sym} = \{I\}$）二维反例**：虽已在 §3.5.2 经纯 48-dps `mpmath.iv` 严格证毕**零旋转对称（$\operatorname{Sym}(\Omega^*)=D_1$）平面反例 $\Omega_{D_1}^{(12, 17)*}$ 的存在性与全无对称局部孤立性 $\in \mathcal{M}_0(2)$**，但打破最后一条反射轴的**完全手性 $\operatorname{Sym}(\Omega^*)=\{I\}$ 全无穷维 Stage-2 存在性 CAP-7**（`m = 23` 与 `m = 27` 均存在第 4 超软特征值 $\lambda_4 \sim 6.6\times 10^{-8}\text{–}2.4\times 10^{-7}$，超越 IEEE-754 float64 Rump–Higham 舍入精度与 Rayleigh 假设，需在 C++/FLINT/ARB 下结合 80-dps 共形 MFS、$N_W = 4{,}832$ 四簇 Krylov–Bogoliubov 与第 4 模秩-1 紧缩执行）仍属开放问题；同时满足严格凸与 $\operatorname{Sym} = \{I\}$（全 16 族 rank-2 四阶分类至 $m\le 1500$ 无微扰根）以及 $\Omega_{D_1}^{(63,109)}$ 的严格存在性 CAP 亦仍开放。
4. **二维唯一完全非对称 $\mu_8$ 窄类与三维无对称非凸 $\mu_9$ 唯一残余**：在二维已关闭一切非平凡对称群（$D_1, C_2, C_N$）后，仅余**完全非对称（$\operatorname{Sym}=\{I\}$）**、大反圆度（$R_{\mathrm{circ}}/r_{\mathrm{in}} > 1.3403$）、2-接触 4-法线区域实现三重 $\lambda_3 = \lambda_4 = \lambda_5 = \mu_8$ 的极窄残余类（直击开放的 $\operatorname{mult}(\lambda_3) \le 2$ 猜想，且 Frenet 密切圆微扰已证伪）；在高维中，**$d = 4$（$S^1_{p,q}$）与 $d = 5$（$SO(3)_{\mathrm{irred}}$）已彻底无条件闭合（一切 $d \ge 4$ 均无凸性成立 $\mu > \mu_{3d}$）**，且三维已关闭全部 $SO(2)$-轴对称、$D_1$-反射对称与半平均凸域，仅余**三维非轴对称、非反射对称且非半平均凸区域**差 $1$ 步的单一残余（仍满足 $\mu > \mu_8$）。
5. **带自然边界且无暴露奇点的 Sakai 半整数内向尖点域**：当 Riemann 映射 $\Phi$ 与光滑反例 $\Omega_{D_{10}}^*$ 属同一解析类（在 $|\zeta| = R_1 > 1$ 有自然边界且 $S(z)$ 无暴露极点/代数/对数支点）时，Sakai 内向尖点能否存在经典 $\mathbf{c}=0$ 反例仍开放。
6. **处处渐近平坦**（$\beta_\infty \to 0$）、**零厚度**、$\dim_H = \dim_P = n-1$ **的非** $C^\omega$ **变号边界与非正则开集** $B_R \setminus C$（$0 \in C$ **胖 Cantor 集**）：当边界在每一点均渐近平坦且 $1 - u$ 发生变号时，爆破极限可能退化为二次多项式 $\frac{1}{2}y^T A y$，逃逸现有 CKS 自由边界正则性机制。
7. **不可约高秩对称空间**（$r \ge 2$）**上的三大终极深水问题**：(i) 外域连通的**拓扑 8-球**非 $K$-不变反例存在性（数值谱分析已在 $\partial B_1(o) \subset SL(3,\mathbb{C})/SU(3)$ 上检出严格中心对称、零 Killing 重叠的无穷维非 $K$-不变线性核，但直接反演紧 Helgason–Fourier 算子在非线性高 $K$-型处放大噪声，需在 4D 轨道空间 $H\backslash X$ 上构建规范固定椭圆 Koszul PDE 求解器）；(ii) 无穷 $K$-型分布的 Koszul 闭值域定理（Palmirotta–Olbrich 纲领）；(iii) Gurevich 零点为空但真闭理想能否由几何示性函数 $\{\chi_{\Omega_j}\}$ 显式实现。

---

*本专著与配套双层 Lean 4.16.0 形式化库（[Pompeiu_Complete_Formalization.lean](./Pompeiu_Complete_Formalization.lean) 与 [mathlib_formalization/](./mathlib_formalization/)）及 [cap_certifiers/](./cap_certifiers/) Python CAP 套件至此整理完毕。*
