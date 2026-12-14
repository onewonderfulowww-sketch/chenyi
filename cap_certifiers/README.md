# Python `mpmath.iv` CAP 认证脚本与数值/符号复核套件

本目录包含 `Pompeiu_Complete_Proofs_Monograph.md` 与 `Pompeiu_Complete_Formalization.lean` 中全部外部 `mpmath.iv` 区间算术计算机辅助证明（CAP）与高精度数值/符号复核脚本，实现**源码可审计、可独立复算**。

## 环境安装

```bash
pip install -r cap_certifiers/requirements.txt
```

## 1. 核心纯 `mpmath.iv` 区间算术 CAP 认证脚本

| 脚本 | 认证对象 | 对应 Lean 证书模块 |
|---|---|---|
| `cap1_s2_rigorous_certifier.py` | 球面 $\mathbb{S}^2$ 开半球严格测地凸 $D_{11}$ 反例（68-dps） | `Pompeiu.CAP1Sphere` |
| `cap3_d10_rigorous_certifier.py` | 欧氏二维基线 $D_{10}$ 反例全 8 不可约表示无对称隔离（45-dps） | `Pompeiu.CAP3Isolation` |
| `cap4a_d23_rigorous_certifier.py` | 欧氏二维奇对称 $D_{23}$ 零-Rayleigh 共形 MFS 反例（48-dps） | `Pompeiu.CAP4Atlas` |
| `cap4b_d42_rigorous_certifier.py` | 欧氏二维亚阈值负失谐 $D_{42}$ 存在性与全 24 不可约表示隔离（85/55-dps） | `Pompeiu.CAP4Atlas` |
| `cap5_convex_2d_rigorous_certifier.py` | 欧氏二维严格凸 $D_{182}$ 反例存在性与 2048 区间曲率正性（490-dps） | `Pompeiu.CAP5Convex2D` |
| `g1_g2_cap5b_92irrep_certifier.py` | 欧氏二维严格凸 $D_{182}$ 全 94 不可约表示无对称隔离 | `Pompeiu.FrontierG1G2` |
| `g3_cap7_chiral_certifier.py` | $m=27$ 手性 $\mathrm{Sym}=\{I\}$ 几何/无对称/Noether–Gram 与零旋转严格凸 $D_1$ 认证（48-dps） | `Pompeiu.FrontierG3` |

## 2. 配套高秩/非欧/谱分布/分布核复核脚本

| 脚本 | 验证内容 |
|---|---|
| `b1a_spectral_bifurcation_atlas.py` | 立方分岔相图与三大反例 Morse 指标 |
| `b1b_shape_functionals_verify.py` | 形状泛函哑铃颈缩与高维凸域谱地板 |
| `b2a_distributions_and_fractals.py` | 双层同心球壳二阶零点 Krawczyk CAP（35-dps）与分形边界核验 |
| `b2b_hyperbolic_and_liegroups.py` | $\mathbb{H}^2$ $D_4/D_5$ Crandall–Rabinowitz CAP（65-dps）与 $SU(2)/SO(3)$ 3-adic 核验 |
| `f2_chiral_asymmetric_search.py` | 纯立方 4-AP 手性机制与 $m=587$ 全圆周 C1 核验 |
| `f3_infinite_families_scaling.py` | 共形 Neumann-to-Dirichlet 收缩与 Bessel 丢番图标度核验 |
| `f4_pde_obstructions_verify.py` | 四阶自由边界陷阱与反圆度下界核验 |
| `f5_noneuclidean_final_closures.py` | $\mathbb{H}^2$ CAP-6A、$\mathbb{H}^3$ 严格极限圆凸与 $SL(3,\mathbb{C})/SU(3)$ 50-dps CAP |
| `g4_g7_cusps_regularity_verify.py` | 超越型 Sakai 尖点与极小边界正则性符号/数值检验 |
| `g5_spectral_floors_verify.py` | 二维无约束 $\mu_2\dots\mu_8$ 与高维非凸 $\mu_{3d}$ 谱障核验 |
| `g6_higher_rank_non_k_inv_verify.py` | $SL(3,\mathbb{C})/SU(3)$ 四族非 $K$-不变/零对称与 $\{B_1,B_2\}$ 二球 58-dps 2D Krawczyk CAP |

## 3. 快速流水线一致性检查

```bash
python scripts/verify_cap_pipeline.py
```

> **诚实边界说明**：上述 Python 脚本使用 `mpmath.iv` 执行有向舍入区间运算，其导出的通分整数/有理不等式在 `Pompeiu_Complete_Formalization.lean` 中由 Lean 内核以零公理 `decide` 核验；同时 `mathlib_formalization/PompeiuMathlib/IntervalArithmetic.lean` 与 `KrawczykAndCurvatureBridge.lean` 已在真 `ℝ` 上形式化了区间算术包容性与 Krawczyk / 曲率下界桥接定理。但将 `mpmath.iv` 浮点/多精度 Bessel 计算步骤本身逐行替换进 Lean 内核（S3 全闭环）仍属后续大型工程。
