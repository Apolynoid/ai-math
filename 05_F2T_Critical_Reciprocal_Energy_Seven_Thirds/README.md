# 05 — $\mathbb{F}_2[T]$ 半次数临界长度模倒数加性能量突破 $5/2$ 屏障（统一 $7/3$ 指数界）与零行列式轨迹显式计数

> **查新状态：** 原创未发表无条件定理簇（经 `goldbach.tech` 全站 21,194 条公开引理/43 个专题工作台/25 篇论文/14 个社区项目、已发表文献与 arXiv 预印本全面核验无任何冲突或重叠）。作为 [`01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/README.md) 与 [`04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/README.md) 的独立第三篇论文（Paper III），围绕 $\mathbb{F}_2[T]$（严格固定小基域 $q = 2$）上 $2m$ 次三大自对偶模数族（分歧素平方模 $M = Q_0^2$、平衡半素数模 $M = q_1 q_2$ 与惰性素模 $M \in \mathcal{P}_{2m}$）建立半次数临界壳 $\mathcal{M}_{m'}'$（$1 \le m' \le m$）四阶模倒数加性能量 $E_{+,4}^{\bmod M}(\overline{\mathcal{M}_{m'}'})$（等价于短 Kloosterman 和四阶矩均值）的无条件 $\frac{7}{3}m$ 底指数上界，全面突破多项式环几何数的 $\frac{5}{2}m$ 基准屏障，并给出全局无模零行列式轨迹 $\mathcal{Z}_{D = 0}(m')$ 的显式 $O((m')^8 2^{2m'})$ 上界。  
> **核心交付物：**
> 1. 自包含英文 `amsart` 期刊投稿版 LaTeX 论文手稿 [`paper_f2_critical_reciprocal_energy.tex`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/paper_f2_critical_reciprocal_energy.tex)（*Breaking the $5/2$ Barrier for Critical-Length Reciprocal Additive Energy over $\mathbb{F}_2[T]$ and Explicit Counting of the Zero-Determinant Locus*，涵盖 Theorems 1.1–1.3、Proposition 1.4、**Theorem 1.5**（Gabidulin 线性化图子空间码 $\frac{7}{3}m$ 紧下界定理）、Lemmas 2.1–2.3、Lemma 3.1 与 Lemma 4.1）。
> 2. 独立 **纯 `Init`（零 `Mathlib` 依赖）Lean 4 (`v4.37.1`)** 五模块机器验真工程 [`f2_critical_reciprocal_energy_init/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/AllTheorems.lean)（涵盖 `Char2Decoupling`、`CartierDeterminantAndDerivative`、`UFDSquareProductCounting`、`CarlitzMooreRecurrence`、`GabidulinTightness` 及公理审计 `AxiomAudit`，**零外部依赖、零 `sorry`、零自定义 `axiom`、零警告**）。
> 3. 配套 **Lean 4 (`v4.37.1`) + Mathlib4** 形式化验证工程 [`f2_critical_reciprocal_energy/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy.lean)（**零 `sorry`、零自定义 `axiom`、开启 Mathlib 标准 Linter 零警告**，涵盖 Theorems 1.1–1.3 与 Proposition 1.4）。

---

## 文件夹结构

- [`paper_f2_critical_reciprocal_energy.tex`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/paper_f2_critical_reciprocal_energy.tex)：正式英文期刊投稿版 LaTeX 源码（涵盖 Theorems 1.1–1.3、Proposition 1.4、Theorem 1.5 及全部支撑引理）。
- [`f2_critical_reciprocal_energy_init/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/lakefile.lean)：纯 `Init`（零 `Mathlib` 依赖）Lean 4 (`v4.37.1`) 五模块形式化验真库（含 [`AllTheorems.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/AllTheorems.lean) 与 [`AxiomAudit.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/AxiomAudit.lean)）。
- [`f2_critical_reciprocal_energy/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/lakefile.toml)：基于 Mathlib4 (`v4.37.1`)、`F2PrimeShellKloosterman` 与 `F2ShortKloosterman` 的配套 Lean 4 形式化验证库（总导出入口 [`F2CriticalReciprocalEnergy.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy.lean) 及 `F2CriticalReciprocalEnergy/` 下 5 个模块化文件）。
- [`AUDIT_R21_R22.md`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/AUDIT_R21_R22.md)：投稿前逐行数学审计报告（覆盖特征 2 代数恒等式、零因子与互素边界、显式 $s$-常数、UFD 平方积分解与 Parseval 归一五类高风险检查点）。
- [`LEAN4_VERIFICATION_PLAN.md`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/LEAN4_VERIFICATION_PLAN.md)：纯 `Init` 核心代数与组合骨架形式化设计蓝图（已由 [`f2_critical_reciprocal_energy_init/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/AllTheorems.lean) 五模块完整落地编译通过）。
- [`notes/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/notes/THEORY_ROUND22_UNIFIED_SEVEN_THIRDS_CARLITZ_MOORE_AND_GLOBAL_SQUARE_PRODUCT.md)：Rounds 18–22 完整探索与黑板推导专论。
- [`verification/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/verification/verify_r22_01.py)：纯标准库有限尺度零误差穷举核验脚本（[`verify_r18_01.py`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/verification/verify_r18_01.py) 至 [`verify_r22_01.py`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/verification/verify_r22_01.py)）。

---

## 纯 `Init`（零 `Mathlib`）五模块 Lean 4 定理对照表（`f2_critical_reciprocal_energy_init/`）

| 模块文件 | 对应论文结论 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| [`Char2Decoupling.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/Char2Decoupling.lean) | **Lemma 2.2(i)–(ii)** 特征 2 四点倒数交叉项消去、纯平方解耦同余与 7 分支退化边界完备分类 | `F2Poly`, `char2_decoupled_ring_identity`, `four_reciprocal_congr_iff_decoupled_sq`, `offDiagonal_iff_linIndep3` |
| [`CartierDeterminantAndDerivative.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/CartierDeterminantAndDerivative.lean) | **Lemma 2.3 & Theorem 1.3(i)** Cartier 唯一分解、$f' = 0 \iff f \in \mathbb{F}_2[T]^2$、$D(u,\delta,h)^2 = (u\delta h(u+\delta+h))'$ 与商恒等式 | `cartier_decomp`, `cartier_unique`, `deriv_eq_zero_iff_isPolySquare`, `cartierDet3_sq_eq_deriv_prod4`, `cartier_universal_quotient_identity`, `cartierDet3_eq_zero_iff_isPolySquare` |
| [`UFDSquareProductCounting.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/UFDSquareProductCounting.lean) | **Theorem 1.3(ii)** 构造性 $\gcd(y, y') = s^2$ 核分解、6-对 UFD 平方积分解与显式组合计数上界 $|\mathcal{Z}_{D=0}(m')| < \binom{2m'+6}{8} 2^{2m'}$ | `ordP_gcd_deriv`, `sqfree_sq_decomp`, `encodeZeroDet_reconstruct_and_deg`, `zeroDetTriples_length_lt` |
| [`CarlitzMooreRecurrence.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/CarlitzMooreRecurrence.lean) | **Lemma 4.1, Theorem 1.2(i) & Proposition 1.4(i)** Carlitz–Moore $2s$-移位递推、$(T^4+T)Z^2=W^2$ 坍缩、分层 Padé 几何级数界与商行列式分解 | `carlitzMooreCoeff_structure`, `carlitzMooreCoeff_frob_recurrence`, `universal_cartier_t4_collapse`, `gcd_stratified_pade_sum_bounds`, `cartierDet3_quotient_decomposition` |
| [`GabidulinTightness.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/GabidulinTightness.lean) | **Theorem 1.5(i)–(iii)** 特征 2 线性化二次方程 $\le 2$ 根、Gabidulin 子空间两两交集 $\le 2$（维数 $\le 1$）、$T_{\mathrm{inc}} \le \langle |V|^2 \rangle$、切片秩 $\le |V|-1$ 及精确非共线三元组计数 $2^{4K}(2^K-1)(2^K-2)(2^K-4)$ | `f2QuotField_isChar2Field`, `char2_linearized_quad_roots_le_two`, `gabidulin_intersection_card_le_two`, `gabidulin_unique_subspace_for_pair`, `disjoint_pairs_tensor_restriction`, `slice_rank_bound_along_leg2`, `nonCollinearTriples_card`, `gabidulin_family_total_triples_and_seven_thirds` |

---

## Lean 4 + Mathlib4 配套形式化定理对照表（`f2_critical_reciprocal_energy/`）

| 论文编号与结论 | Lean 4 模块文件 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| **Lemma 2.1 & Eq. (2.2)** 短倒数和四阶矩 Parseval 恒等式 $2^{-d_M}\sum_{b \in \mathcal{P}_{< d_M}} |S_M(\mathcal{S}; b)|^4 = E_{+,4}^{\bmod M}(\overline{\mathcal{S}})$ 及对角四元组精确计数 $3|\mathcal{S}|^2 - 2|\mathcal{S}|$ | [`DecouplingAndWronskian.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/DecouplingAndWronskian.lean) | `coprimeMonicShell`, `subsetReciprocalSum`, `lemma_2_1_fourth_moment_parseval`, `fourth_moment_kloosterman_eq_energy`, `IsDiagonal4`, `diagonalQuadruples`, `card_diagonalQuadruples` |
| **Lemma 2.2(i)–(ii)** 特征 2 四点倒数交叉项全湮灭恒等式 $(x_1 + x_2)y_1 y_2 + (y_1 + y_2)x_1 x_2 = \delta x_1^2 + u h(u + \delta + h)$、单平方解耦同余 $\delta x_1^2 \equiv u h(u + \delta + h) \pmod M$ 及自对偶模下 7 分支线性相关全坍缩为对角解 | [`DecouplingAndWronskian.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/DecouplingAndWronskian.lean) | `HasMinPrimeFactorDeg`, `F2LinIndep3`, `char2_clearing_ring_identity`, `lemma_2_2_i_decoupled_ring_identity`, `four_reciprocal_congr_iff_decoupled_sq`, `lemma_2_2_ii_decoupled_congr_and_offDiagonal` |
| **Lemma 2.3(i)–(iii)** 特征 2 导数核平方判据 $F' = 0 \iff F \in \mathcal{A}^2$、首一模平方可除判据 $M \mid F \land M \mid F' \iff M^2 \mid F$、$3 \times 3$ Cartier 行列式 $D(u, \delta, h)$ 与 Cartier–Wronskian 恒等式 $D(u,\delta,h)^2 = (u\delta h(u+\delta+h))'$ 及普遍商恒等式（Eq. (2.8)） | [`DecouplingAndWronskian.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/DecouplingAndWronskian.lean) | `cartierMinor2`, `cartierMinor0`, `cartierMinor1`, `cartierDet3`, `cartierDet3_eq_matrix_det`, `lemma_2_3_i_deriv_zero_iff_sq`, `lemma_2_3_ii_monic_sq_mod_criterion`, `cartierMinor2_mul_left`, `lemma_2_3_iii_cartier_wronskian`, `cartierDet3_natDegree_le`, `lemma_2_3_iii_universal_quotient_id` |
| **Lemma 3.1(i)–(ii)** 分歧素平方模 $M = Q_0^2$ 非对角碰撞向 Cartier 整除轨迹 $\mathcal{D}_{Q_0}(m')$ 的单射、临界壳 $m' = m$ 精确双射恒等式（Eq. (1.7)）、退化层 $|\mathcal{D}_{Q_0}^{(0)}(m')| \le 2 \cdot 2^{2m'}$ 与 $M_2 \ne 0$ 时唯一 Cramér 子空间 $\mathcal{W}_{m'}(\lambda_0, \lambda_1)$ 归约 | [`RamifiedPrimeSquare.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/RamifiedPrimeSquare.lean) | `cartierDivisibleLocus`, `cartierDivisibleM2Zero`, `cartierSubspace`, `cartierSubmodule`, `lemma_3_1_i_offDiagonal_inj_and_bijection`, `lemma_3_1_ii_M2_zero_and_cramer_subspace` |
| **Theorem 1.1(i)–(ii)** 偶 $3$-位移核消元统一维数上界 $\dim_{\mathbb{F}_2} \mathcal{W}_{m'}(\lambda_0, \lambda_1) \le \lfloor(m'+13)/3\rfloor$（Eq. (1.8)）、分圆倍乘轨道空间 $\mathcal{W}_{2k}(1, \alpha^k)$ 精确维数 $1 + \#(\langle 2 \rangle \backslash (\mathbb{Z}/(2k-1)\mathbb{Z}))$（达到 $\frac{m}{\log_2 m}(1+o(1))$）及零次指数损耗上界 $E_{+,4}^{\bmod Q_0^2}(\overline{\mathcal{S}}) \le 24 \cdot 2^{\frac{7}{3}m'}$（Eq. (1.9)） | [`RamifiedPrimeSquare.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/RamifiedPrimeSquare.lean) | `card_cartierSubspace_le`, `thm_1_1_i_bijection_and_dim_bound`, `mulTwoOrbit`, `mulTwoOrbits`, `thm_1_1_i_cyclotomic_attainment`, `thm_1_1_ii_ramified_seven_thirds_bound` |
| **Lemma 4.1(i)–(iii)** Carlitz–Moore 多项式 $A_{k,i}(T)$ 显式二项式与 Frobenius 差递推（Eq. (4.9)）、$(T^4 + T)Z^2 = W^2 \implies Z = W = 0$ 无平方因子性及 $2s$-位移单射核坍缩 $\dim_{\mathbb{F}_2} \mathcal{K}_{0,s} \le \lfloor m/(2s) \rfloor + 1$ | [`SemiprimeAndInertPrime.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/SemiprimeAndInertPrime.lean) | `carlitzMooreCoeff`, `lemma_4_1_i_carlitz_moore_poly`, `lemma_4_1_ii_X4_add_X_no_sq`, `innerDegenerateKernel`, `innerDegenerateSubmodule`, `lemma_4_1_iii_inner_kernel_collapse` |
| **Theorem 1.2(i)–(iii)** 平衡半素数 $M = q_1 q_2$ 与惰性素模 $M \in \mathcal{P}_{2m}$ 的外层 $3$-位移多项式比例恒等式 $P_{w_1} Q_{w_2} = P_{w_2} Q_{w_1}$、GCD 分层 Padé 射线估计 $N_M(d)$（Eq. (1.10)）、纯幂次节省谱系 $2^{15 + \frac{5}{6}2^s} \cdot 2^{(\frac{7}{3} + \frac{1}{6s})m}$（Eq. (1.11)）、下壳单位缩放不变性及最优 $s$ 统一 $\frac{7}{3}m$ 上界（Eqs. (1.12)–(1.13)，显式常数 $C = 1700$） | [`SemiprimeAndInertPrime.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/SemiprimeAndInertPrime.lean) | `IsSemiprimeOrInertModulus`, `semiprimeOrInert_properties`, `diffSubspace`, `outerShiftKernel_card_and_proportionality`, `padeLocus`, `thm_1_2_i_pade_ray_estimate`, `thm_1_2_ii_semiprime_inert_power_saving`, `lower_shell_unit_scaling_energy_le`, `thm_1_2_iii_optimal_s_unified_bounds` |
| **Theorem 1.3(i)–(ii)** 全局平方积等价 $D(u,\delta,h) = 0 \iff u\delta h(u+\delta+h) \in \mathcal{A}^2$（Eqs. (1.14)–(1.15)）、无回绕有理碰撞与 $\mathcal{W}_{2k}(1,\alpha^k)^3$ 线性无关三元组包含性及六对无平方因子唯一分解显式上界 $|\mathcal{Z}_{D=0}(m')| < \binom{2m'+6}{8} 2^{2m'}$（Eq. (1.17)） | [`ZeroDeterminantLocus.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/ZeroDeterminantLocus.lean) | `thm_1_3_i_square_product_equiv`, `zeroDetLocus`, `thm_1_3_ii_zero_det_locus_bound` |
| **Proposition 1.4(i)–(ii)** $\mathcal{W}_{m'}(\lambda_0,\lambda_1)\setminus\{0\}$ 非退化性 $M_2(u,\delta) = 0 \iff u = \delta$、全局二阶矩上界 $< 2^{2m'}$（Eq. (1.18)）、精确商行列式分解（Eq. (1.19)）、奇数 $m$ 自动非自共轭性 $q_1(T+1) \ne q_1(T)$、Artin–Schreier 共轭半素数 $q_1(T)q_1(T+1)$ 单域迹坍缩公式（Eq. (1.20)）与线性化多项式唯一性及指数级 Frobenius 次数下界 $\deg_u L_{q_1}(u) \ge 2^{\lceil m/2 \rceil - 1}$（Eq. (1.21)） | [`QuotientAndConjugate.lean`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/F2CriticalReciprocalEnergy/QuotientAndConjugate.lean) | `prop_1_4_i_quotient_det_and_second_moment`, `prop_1_4_ii_odd_deg_ne_comp_X_add_one`, `asConjFieldBij`, `prop_1_4_ii_artin_schreier_conjugate_semiprime` |

---

## 编译与机器核验说明

### 1. 纯 `Init` 五模块 Lean 4 库核验（零 `Mathlib` 依赖）
在 [`f2_critical_reciprocal_energy_init/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy_init/lakefile.lean) 目录下执行 `lake build`（工具链 `leanprover/lean4:v4.37.1`）：
```powershell
cd f2_critical_reciprocal_energy_init
lake build
```
全库无任何外部依赖，仅依赖 Lean 标准内核公理（`propext`、`Classical.choice`、`Quot.sound`），零 `sorry`、零自定义 `axiom`、零警告。

### 2. Mathlib4 配套形式化库核验
在 [`f2_critical_reciprocal_energy/`](file:///d:/projects/ai-math/05_F2T_Critical_Reciprocal_Energy_Seven_Thirds/f2_critical_reciprocal_energy/lakefile.toml) 目录下执行 `lake build`：
```powershell
cd f2_critical_reciprocal_energy
lake build
```
全库仅依赖 Lean 标准经典逻辑三条基础公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零自定义 `axiom`、零警告。

### 3. Python 有限尺度零误差核验
```powershell
python verification/verify_r18_01.py
python verification/verify_r19_01.py
python verification/verify_r20_01.py
python verification/verify_r21_01.py
python verification/verify_r22_01.py
```

### 4. LaTeX 论文编译
在安装有标准 TeX Live / MiKTeX 的环境中执行两次 `pdflatex` 即可生成带超链接的审稿 PDF：
```powershell
pdflatex paper_f2_critical_reciprocal_energy.tex
pdflatex paper_f2_critical_reciprocal_energy.tex
```
