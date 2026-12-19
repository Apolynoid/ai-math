# 01 — $\mathbb{F}_2[T]$ 短不完全 Kloosterman 和（直抵 $|M|^{1/4+\varepsilon}$）与特征 2 Hankel / Galois–Moore 结构恒等式

> **查新状态：** 100% 原创未发表无条件定理簇（详见上级 [`PRIOR_ART_AND_NOVELTY_AUDIT.md`](file:///d:/projects/ai-math/PRIOR_ART_AND_NOVELTY_AUDIT.md)）。  
> **核心交付物：**
> 1. 可直接编译送审 *Mathematika* / *Acta Arithmetica* / *J. Number Theory* 的自包含英文 `amsart` LaTeX 论文手稿 [`paper_f2_short_kloosterman_sums.tex`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/paper_f2_short_kloosterman_sums.tex)（零内部项目代号、零外部黑盒、100% 初等完整证明）。
> 2. 完整 **Lean 4 (`v4.37.1`) + Mathlib4** 机器形式化验证工程 [`f2_short_kloosterman/`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman.lean)（**零 `sorry`、零自定义 `axiom`、零编译/Linter 警告**，100% 覆盖全文所有定义、引理、命题、推论与主定理）。

---

## 文件夹结构

- [`paper_f2_short_kloosterman_sums.tex`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/paper_f2_short_kloosterman_sums.tex)：正式英文期刊投稿版 LaTeX 源码（涵盖 Theorems 1.1, 1.2, 1.4, 1.5, 1.6, Corollary 1.3, Proposition 1.7 及完整证明）。
- [`f2_short_kloosterman/`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/lakefile.toml)：基于 Mathlib4 (`v4.37.1`) 的 Lean 4 完整形式化验证库（总导出入口 [`F2ShortKloosterman.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman.lean) 及 `F2ShortKloosterman/` 下 8 个模块化文件）。
- `notes/`：原始黑板推导与微审计专论（`THEORY_ROUND15_CRITICAL_SHELL_BARE_MODEL.md`, `THEORY_ROUND16_AFFINE_SHIFT_AND_PRIME_SHELL.md`）。
- `verification/`：有限尺度零误差恒等式核验脚本（`verify_r15_01.py`, `verify_r16_01.py`）。

---

## Lean 4 + Mathlib4 形式化定理对照表

| 论文编号与结论 | Lean 4 模块文件 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| **§1.2 / Eq. (2.1)** $\mathbb{F}_2[T]$ 壳层、莫比乌斯函数 $\mu$、留数特征 $\psi_M$ 与正交性 | [`Preliminaries.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/Preliminaries.lean) | `polySpace`, `monicShell`, `primeShell`, `ultrametricBox`, `polyMu`, `resInf`, `psi`, `char_orthogonality`, `modInv` |
| **Lemma 2.1(i)–(ii)** 双模部分分式互反与半次数 CRT 坍缩恒等式 | [`Preliminaries.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/Preliminaries.lean) | `lemma_2_1_two_modulus_reciprocity`, `lemma_2_1_crt_dual_field_collapse` |
| **Lemma 2.2** 移位 $m$ 次超度量盒上的自包含零余项 Selberg 筛 | [`SelbergSieve.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/SelbergSieve.lean) | `card_polySpace_dvd_shift`, `sieveConst`, `lemma_2_2_zero_remainder_selberg_sieve` |
| **Lemma 3.1** 特征 2 四点倒数加性能量界 $E_{+,4}^{\bmod M}(\overline{Y''}) \le (6 + m_Y^4)|Y|^2$ | [`ReciprocalEnergies.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/ReciprocalEnergies.lean) | `modReciprocalEnergy`, `lemma_3_1_four_point_reciprocal_energy` |
| **Lemma 3.2** 特征 2 素倒数 $2s_0$ 阶和偶重数 Wick 配对界 $(2s_0-1)!! |\mathcal{Q}|^{s_0}$ | [`ReciprocalEnergies.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/ReciprocalEnergies.lean) | `oddDoubleFactorial`, `lemma_3_2_prime_reciprocal_wick` |
| **Lemma 4.1** 单超度量盒三项 Hölder 素双线性放大上界 | [`BilinearAmplification.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/BilinearAmplification.lean) | `lemma_4_1_single_box_holder_bound`, `ultrametricBox_partition`, `multi_box_prime_bilinear_bound` |
| **Theorem 1.1** 直抵四分之一次根阈值 $m \le d_M \le (4-\varepsilon_0)m$ 的短不完全 Kloosterman / 莫比乌斯和相消 | [`MainTheorems.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/MainTheorems.lean) | `thm_1_1_short_kloosterman_quarter_root`, `thm_1_1_critical_shell` |
| **Theorem 1.2(i)–(ii)** 仿射移位次线性悬垂相消与宏观悬垂顶比特商桶严格单射相变 | [`MainTheorems.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/MainTheorems.lean), [`DualFieldAndAffine.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/DualFieldAndAffine.lean) | `thm_1_2_affine_shift`, `thm_1_2_i_affine_sublinear_overhang`, `thm_1_2_ii_quotient_bucket_injectivity` |
| **Corollary 1.3** 大次数移位线性模族上的均方相消（无需 Weyl 差分） | [`MainTheorems.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/MainTheorems.lean) | `cor_1_3_linear_modulus_family_mean_square`, `cor_1_3_monomial_shift` |
| **Theorem 1.4** 临界壳素双线性 Type-II 倒数和的幂次节省与 $2^{\frac{29}{30}m}$ 端点界 | [`BilinearAmplification.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/BilinearAmplification.lean) | `thm_1_4_prime_typeII_power_saving`, `thm_1_4_endpoint_29_30` |
| **Theorem 1.5(i)–(iii)** 连续两阶 $\mathbb{F}_2$-Hankel 主子式、Cramer 留数公式与连分数末偏商 $\deg a_s = 1$ 等价定理 | [`HankelContinuedFraction.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/HankelContinuedFraction.lean) | `hankelMatrix`, `thm_1_5_i_hankel_coprime`, `thm_1_5_ii_hankel_cramer_residue`, `thm_1_5_iii_hankel_cf_and_critical_sum` |
| **Theorem 1.6(i)–(ii)** 不可约素壳 $\mathcal{P}_m$ 的 $\mathbb{F}_{2^m}$ Galois–Moore 判别式迹公式 | [`GaloisMoore.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/GaloisMoore.lean) | `mooreDiscriminant`, `thm_1_6_i_galois_moore_pointwise`, `thm_1_6_ii_galois_moore_prime_sum` |
| **Proposition 1.7(i)–(ii)** 孪生不可约最小移位 $\Delta_{\min}(T) = T^2 + T$ 与双域复合求逆全普适无不动点错排 | [`DualFieldAndAffine.lean`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/F2ShortKloosterman/DualFieldAndAffine.lean) | `prop_1_7_i_twin_shift_parity`, `prop_1_7_ii_dual_field_derangement`, `prop_1_7_ii_irreducible_full_derangement` |

---

## 编译与机器核验说明

### 1. Lean 4 形式化库全库核验
在 [`f2_short_kloosterman/`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/f2_short_kloosterman/lakefile.toml) 目录下执行 `lake build`（本机工具链 `leanprover/lean4:v4.37.1`）：
```powershell
cd f2_short_kloosterman
lake build
```
全库仅依赖 Lean 标准经典逻辑三条基础公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零自定义 `axiom`。

### 2. LaTeX 论文编译
在安装有标准 TeX Live / MiKTeX 的环境中执行两次 `pdflatex` 即可生成带超链接的审稿 PDF：
```powershell
pdflatex paper_f2_short_kloosterman_sums.tex
pdflatex paper_f2_short_kloosterman_sums.tex
```
