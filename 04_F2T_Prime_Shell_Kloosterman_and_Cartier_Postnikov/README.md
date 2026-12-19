# 04 — $\mathbb{F}_2[T]$ 半次数临界壁垒处的素分母短 Kloosterman 和：平衡半素数全破壁、Cartier–Postnikov 导数核同余与对偶结构化身

> **查新状态：** 原创未发表无条件定理簇（详见上级 [`PRIOR_ART_AND_NOVELTY_AUDIT.md`](file:///d:/projects/ai-math/PRIOR_ART_AND_NOVELTY_AUDIT.md)）。作为 [`01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities`](file:///d:/projects/ai-math/01_F2T_Short_Kloosterman_and_Hankel_Moore_Identities/README.md) 的独立续篇（Paper II），正面围绕 $\mathbb{F}_2[T]$（严格固定小基域 $q = 2$）上 $2m$ 次模数 $M \in \mathcal{M}_{2m}$ 的不可约素壳倒数和 $S_{\mathrm{prime}}(M; a) = \sum_{P \in \mathcal{P}_m, P \nmid M} \psi_M(a\,\overline{P}_M)$（平凡界 $|\mathcal{P}_m| \sim \frac{2^m}{m}$）建立五大无条件主定理，并诚实标注剩余开放前沿（单个素模 $M \in \mathcal{P}_{2m}$、等次双素积 $q_1 q_2$ 与素平方 $Q_0^2$ 上的逐点 $o(2^m/m)$）。  
> **核心交付物：**
> 1. 可直接编译送审 *Mathematika* / *Acta Arithmetica* / *J. Number Theory* / *Finite Fields Appl.* 的自包含英文 `amsart` LaTeX 论文手稿 [`paper_f2_prime_shell_kloosterman.tex`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/paper_f2_prime_shell_kloosterman.tex)（零内部项目黑话、完整证明、诚实前沿划分）。
> 2. 完整 **Lean 4 (`v4.37.1`) + Mathlib4** 机器形式化验证工程 [`f2_prime_shell_kloosterman/`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman.lean)（**零 `sorry`、零自定义 `axiom`、开启 Mathlib 标准 Linter `weak.linter.mathlibStandardSet = true` 零警告**，直接引用 `01` 的 `F2ShortKloosterman` 基础库而不对 `01` 做任何改动）。

---

## 文件夹结构

- [`paper_f2_prime_shell_kloosterman.tex`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/paper_f2_prime_shell_kloosterman.tex)：正式英文期刊投稿版 LaTeX 源码（涵盖 Theorems 1.1–1.5、Lemma 3.1、Lemma 5.1 及第 7 节三项结构最优性/重整化守恒评注）。
- [`f2_prime_shell_kloosterman/`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/lakefile.toml)：基于 Mathlib4 (`v4.37.1`) 与 `F2ShortKloosterman` 的 Lean 4 完整形式化验证库（总导出入口 [`F2PrimeShellKloosterman.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman.lean) 及 `F2PrimeShellKloosterman/` 下 5 个模块化文件）。
- [`notes/THEORY_ROUND17_PRIME_SHELL_OPEN_ATTACK.md`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/notes/THEORY_ROUND17_PRIME_SHELL_OPEN_ATTACK.md)：Round 17（Wave 1 + Wave 2）完整黑板推导专论。
- [`verification/`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/verification/verify_r17_01.py)：有限尺度零误差代数恒等式与计数界核验脚本（[`verify_r17_01.py`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/verification/verify_r17_01.py)、[`verify_r17_02.py`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/verification/verify_r17_02.py)）。

---

## Lean 4 + Mathlib4 形式化定理对照表

| 论文编号与结论 | Lean 4 模块文件 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| **Theorem 1.1(i)** 跨越回绕阈值（$3k \le d_M$）的特征 2 六阶素倒数能量精确界（半拆 Bézout 首一 $T^{5k}$ 抵消与 $V_2$ 唯一性，零 $\tau$ 损耗） | [`WraparoundSemiprime.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/WraparoundSemiprime.lean) | `oddSupport`, `thm_1_1_i_six_fold_wraparound_energy` |
| **Theorem 1.1(ii)–(iii)** 任意互素集三项 Hölder 界、平衡带 $k \in (\frac{2}{5}m, \frac{1}{2}m]$ 素双线性 Type-II 幂次节省（$C_1 = 32$）及全体模 $M \in \mathcal{M}_{2m}$ 平衡半素数无条件破壁 $O(\frac{\log_2 m}{m^2} 2^m) = o(\frac{2^m}{m})$（$C_2 = 512$） | [`WraparoundSemiprime.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/WraparoundSemiprime.lean) | `general_three_term_holder_sq_bound`, `thm_1_1_ii_balanced_typeII_prime`, `thm_1_1_ii_balanced_typeII_monic`, `balancedSemiprimeSum`, `thm_1_1_iii_balanced_semiprime_bound` |
| **Lemma 3.1 & Theorem 1.2(i)–(ii)** 帕斯卡交错二项式截断引理、零畸变互素小素数筛等价、阶乘子集乘积不等式、Pascal–Bonferroni 无权短壳向素壳正向传递不等式与反向对数等价层上界 | [`BonferroniEquivalence.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/BonferroniEquivalence.lean) | `pascal_alternating_sum_eq`, `lemma_3_1_pascal_bonferroni`, `rough_cond_iff_no_small_prime_factor`, `factorial_mul_sum_powersetCard_le`, `thm_1_2_i_bonferroni_rough_transfer`, `thm_1_2_i_bonferroni_prime_shell_transfer`, `thm_1_2_ii_converse_large_prime_stratum_bound` |
| **Theorem 1.3(i)** 纯多项式 Cartier 留数伴随恒等式、四次 Cartier–Leibniz 形式导数核同余 $C^2 h^4 + C Q_0' h \equiv R_h^2 \pmod{Q_0}$ 及素底/素幂底核维数上界 | [`CartierPostnikov.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/CartierPostnikov.lean) | `polyEvenPart`, `polyOddPart`, `cartier_resInf_adjoint`, `cartierForm`, `cartierKernel`, `thm_1_3_i_cartier_leibniz_kernel_congruence`, `thm_1_3_i_prime_kernel_card_le`, `thm_1_3_i_prime_power_kernel_card_le` |
| **Theorem 1.3(ii)** 特征 2 四项 Postnikov 模逆截断、三次分歧模 $u$-Weyl Cartier 相位坍缩恒等式与混合四次模 $M_{\mathrm{co}} Q_0^4$ Weyl 差分幂次节省上界 | [`CartierPostnikov.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/CartierPostnikov.lean) | `postnikov_quartic_inv_congr`, `cubic_postnikov_u_weyl_phase_identity`, `quartic_postnikov_bucket_weyl_sq`, `thm_1_3_ii_mixed_quartic_prime_base_sq` |
| **Theorem 1.4(i)–(ii)** 子空间 Fourier 正交完备化、完备 Kloosterman 和 CRT 乘性、正密度（$> 28.77\%$）非对称分解模族 $M_1 P_2$ 规约上界（显式以 1D 双极点 Artin–Schreier Weil 界为前提，零自定义公理）及微观短邻域 $M_0 + \mathcal{P}_{< d_W}$ 素模平均色散不等式 | [`AsymmetricAndDispersion.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/AsymmetricAndDispersion.lean) | `subspace_fourier_orthogonality`, `completeKloosterman`, `short_window_subspace_completion`, `completeKloosterman_mul_coprime`, `thm_1_4_i_asymmetric_crt_prime_factor_sq`, `tildePrime_sub_prime_abs_le_one`, `thm_1_4_ii_short_window_dispersion` |
| **Theorem 1.5(i)** 等差数列 $m$ 次素除子/首一除子带号恒等式（DFI 同余化身）与半次数临界壳无扭 Voronoi Kloosterman 差公式 | [`DualAvatars.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/DualAvatars.lean) | `omegaPrimeShell`, `tauMonicShell`, `thm_1_5_i_dfi_divisor_sign`, `thm_1_5_i_monic_divisor_sign`, `thm_1_5_i_untwisted_voronoi` |
| **Theorem 1.5(ii)(a)–(b)** 二次素平方模 $M = Q_0^2$ 的 Cartier 对偶数形式导数迹公式与自互反模 $\operatorname{rev}_{2m}(M) = M$ 反转对偶恒等式 | [`DualAvatars.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/DualAvatars.lean) | `derivative_eq_polyOddPart_sq`, `resInf_sq_eq_resInf_polyOddPart`, `thm_1_5_ii_a_dual_number_trace`, `polyRev`, `thm_1_5_ii_b_self_reciprocal_reversal` |
| **Theorem 1.5(iii)(a)–(b)** 素模 $M \in \mathcal{P}_{2m}$ 半次数子域 $\mathbb{F}_{2^m}$ 相对范数商还原、Artin–Schreier 塔素模 $Q(T^2 + T)$ 笛卡尔二维拆分及 $\mathcal{P}_{< m}(\theta)$ 子域线全排斥定理 | [`DualAvatars.lean`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/F2PrimeShellKloosterman/DualAvatars.lean) | `subfieldTrace`, `thm_1_5_iii_a_relative_norm_sum`, `thm_1_5_iii_a_artin_schreier_split`, `thm_1_5_iii_b_subfield_line_exclusion` |

---

## 编译与机器核验说明

### 1. Lean 4 形式化库全库核验
在 [`f2_prime_shell_kloosterman/`](file:///d:/projects/ai-math/04_F2T_Prime_Shell_Kloosterman_and_Cartier_Postnikov/f2_prime_shell_kloosterman/lakefile.toml) 目录下执行 `lake build`（本机工具链 `leanprover/lean4:v4.37.1`）：
```powershell
cd f2_prime_shell_kloosterman
lake build
```
全库仅依赖 Lean 标准经典逻辑三条基础公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零自定义 `axiom`。

### 2. Python 有限尺度零误差核验
```powershell
python verification/verify_r17_01.py
python verification/verify_r17_02.py
```

### 3. LaTeX 论文编译
在安装有标准 TeX Live / MiKTeX 的环境中执行两次 `pdflatex` 即可生成带超链接的审稿 PDF：
```powershell
pdflatex paper_f2_prime_shell_kloosterman.tex
pdflatex paper_f2_prime_shell_kloosterman.tex
```
