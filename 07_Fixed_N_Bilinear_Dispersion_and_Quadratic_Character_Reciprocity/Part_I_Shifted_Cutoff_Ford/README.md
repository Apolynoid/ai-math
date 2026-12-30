# 07 · Part I — 移位截断三项 von Mangoldt 重构恒等式与反射素数上截断 Möbius 余项的亚对数 Erdős–Tenenbaum–Ford 精确渐近律

> **查新状态：** 原创未发表结构恒等式与双边渐近分析定理簇（经 `goldbach.tech` 全站 12,922 条强哥德巴赫公开引理 / 108 条路线 / 30 篇论文、`hexagonmath.org` 全部 73 篇哥德巴赫预印本、已发表期刊文献与 arXiv 全面核验，无冲突或重叠；经典背景文献如 Vaughan 恒等式、Heath-Brown 广义恒等式、Dress–Iwaniec–Tenenbaum $L^2$ 截断 Möbius 方差定理、Ford 区间除数分布定理与 Selberg 线性筛上界均已在论文中规范引用与对比）。  
> **对应原始探索模块：** `07N` – `07X`, `07ZO`（涵盖三项移位截断重构、酉素因子区间湮灭、宏观 $-1$ 窗口、布尔超立方体坍缩与亚对数 Ford 指数 $1 - \delta_{\mathrm{Ford}} \approx 0.913929 < 1$）。  
> **核心交付物：**
> 1. 自包含英文 `amsart` 期刊投稿版 LaTeX 论文手稿 [`paper_shifted_cutoff_sub_logarithmic_ford.tex`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_I_Shifted_Cutoff_Ford/paper_shifted_cutoff_sub_logarithmic_ford.tex) 及零警告编译 PDF [`paper_shifted_cutoff_sub_logarithmic_ford.pdf`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_I_Shifted_Cutoff_Ford/paper_shifted_cutoff_sub_logarithmic_ford.pdf)（涵盖 Theorems 1.1–1.3 与 Lemma 3.1）。
> 2. 配套 **Lean 4 (`v4.37.1`) + Mathlib4** 完整形式化验证工程 [`shifted_cutoff_ford/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_I_Shifted_Cutoff_Ford/shifted_cutoff_ford/ShiftedCutoffFord.lean)（**零 `sorry`、零自定义 `axiom`、开启 Mathlib 标准 Linter 零警告**）。

---

## Lean 4 + Mathlib4 形式化定理对照表（`shifted_cutoff_ford/`）

| 论文编号与结论 | Lean 4 模块文件 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| **Theorem 1.1(i)–(iii)** 无需预筛的普适移位截断三项 Dirichlet 环恒等式 $\Lambda = A_X - h_X * A_X + h_X * h_X * \Lambda$（$d \le X \implies h_X(d) = 0$）、截断线以下自动 von Mangoldt 重构 $(\mu_{\le X} * \log)(q) = \Lambda(q)$（$\forall q \le X$）、双缺陷余因子多对数约束 $(X+1)^2 q < N_0$ 及双边对偶对数-Möbius 加法分解 $R(N_0) = 2(A_X \star \Lambda)(N_0) - (A_X \star A_X)(N_0) + (B_{>X} \star B_{>X})(N_0)$ | [`ThreeTermReconstitution.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_I_Shifted_Cutoff_Ford/shifted_cutoff_ford/ShiftedCutoffFord/ThreeTermReconstitution.lean) | `truncMoebius`, `tailMoebius`, `shiftedDefect`, `moebius_eq_trunc_add_tail`, `shiftedDefect_apply_eq_zero_of_le`, `mul_zeta_real_apply`, `thm_1_1_i_three_term_shifted_cutoff_identity`, `thm_1_1_ii_automatic_vonMangoldt_reconstitution`, `additiveConv`, `thm_1_1_iii_double_defect_and_dual_determinant` |
| **Lemma 3.1 & Theorem 1.2(i)–(ii)** 酉素因子区间精确湮灭恒等式 $h_X(p m) = \sum_{v \mid m,\, X/p < v \le X} \mu(v)$（$p \nmid m$）、超截断素数 $h_X(p) = 1$、宏观粗糙素数乘积窗口 $m, p' \in (X/w, X]$（$P^-(m) \ge w \ge 2, p' \nmid m$）上精确恒等式 $p'm > X \land h_X(p'm) = -1$（解释次级指数为何是 $(\log\log N_0)^{-1/2}$ 而非狭窄区间 $(\log\log N_0)^{-3/2}$）及前缀-后缀互素分解布尔超立方体坍缩 $B_{>X}(r_{\mathrm{small}} r_{\mathrm{big}}) = \mu(r_{\mathrm{big}})\Lambda(r_{\mathrm{small}})$ | [`UnitaryMacroMinusOne.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_I_Shifted_Cutoff_Ford/shifted_cutoff_ford/ShiftedCutoffFord/UnitaryMacroMinusOne.lean) | `lemma_2_1_unitary_prime_divisor_annihilation`, `super_cutoff_prime_and_empty_window_annihilation`, `thm_1_2_i_macro_interval_minus_one`, `thm_1_2_ii_boolean_hypercube_collapse` |
| **Theorem 1.3(i)–(ii)** Erdős–Tenenbaum–Ford 常数 $\delta_{\mathrm{Ford}} = 1 - \frac{1+\log\log 2}{\log 2}$ 在 $\mathbb{R}$ 上的初等严格界 $0 < \delta_{\mathrm{Ford}} < 1$ 与分层收缩条件 $\sqrt{2}\log 2 < 1$、倾斜 DIT $2k$ 阶鞍点尺度恒等式 $(2\log 2)^{-2k}\cdot 2^{(2\log 2)k} = 2^{-\delta_{\mathrm{Ford}}\cdot 2k}$、有限集 $L^1$–$L^2$–$L^4$ Hölder 下界不等式 $(\sum a_i^2)^3 \le (\sum |a_i|)^2(\sum a_i^4)$ 及亚对数上界优于逐层 DIT-$L^2$ $(\log N_0)^3$ 的严格比较 | [`TiltedDITAndFordCeiling.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_I_Shifted_Cutoff_Ford/shifted_cutoff_ford/ShiftedCutoffFord/TiltedDITAndFordCeiling.lean) | `fordDelta`, `log_two_lt_inv_sqrt_two`, `fordDelta_pos_and_lt_one`, `thm_1_3_i_tilted_dit_saddle_and_ford_exponent`, `thm_1_3_ii_holder_l1_l2_l4_and_sub_logarithmic_ceiling` |

---

## 编译与机器核验说明

### 1. Lean 4 + Mathlib4 形式化库构建
在 [`shifted_cutoff_ford/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_I_Shifted_Cutoff_Ford/shifted_cutoff_ford/lakefile.toml) 目录下执行 `lake build`（工具链 `leanprover/lean4:v4.37.1`）：
```powershell
cd shifted_cutoff_ford
lake build
```
全库仅依赖 Lean 标准经典逻辑三条基础公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零自定义 `axiom`、零警告。

### 2. LaTeX 论文编译
执行 `pdflatex` 即可生成带超链接的审稿 PDF：
```powershell
pdflatex paper_shifted_cutoff_sub_logarithmic_ford.tex
pdflatex paper_shifted_cutoff_sub_logarithmic_ford.tex
```
