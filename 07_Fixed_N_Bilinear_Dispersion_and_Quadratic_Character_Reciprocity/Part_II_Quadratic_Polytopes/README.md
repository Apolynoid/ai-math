# 07 · Part II — 无模逆二次特征 Kloosterman 对偶、紧致多线性 Kuznetsov 多胞形与布尔封顶零哥德巴赫反例坍缩

> **查新状态：** 原创未发表代数对偶恒等式、非凸素数多胞形充要界与反例坍缩定理簇（经 `goldbach.tech`、`hexagonmath.org`、已发表期刊文献与 arXiv 全面核验，无冲突或重叠；单素数二次判别式 Kloosterman 表示溯源引用 Salié 1931 / Davenport 1933 / Tolev 2010，多线性尖点切换与谱界规范引用 Deshouillers–Iwaniec 1982、Heath-Brown 1982/1986、Kim–Sarnak 2003、Bettin–Chandée 2018 与 Deligne 1977）。  
> **对应原始探索模块：** `07` – `07M`, `07U` – `07V`, `07ZZ` – `07ZZM`, `07ZZZG`（涵盖合数模四次方清逆 Kloosterman–Legendre 对偶、$23/560$ 与 $5/112$ 紧致非凸素数六边形、四重奏 $3/16$ 解耦赤字、布尔 $[0,1]$ 五层假权重反例坍缩、部分二维矩阵 Poisson 变换与 $\mathrm{Kl}_3$ 归约）。  
> **核心交付物：**
> 1. 自包含英文 `amsart` 期刊投稿版 LaTeX 论文手稿 [`paper_quadratic_duality_polytopes_countermodels.tex`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_II_Quadratic_Polytopes/paper_quadratic_duality_polytopes_countermodels.tex) 及零警告编译 PDF [`paper_quadratic_duality_polytopes_countermodels.pdf`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_II_Quadratic_Polytopes/paper_quadratic_duality_polytopes_countermodels.pdf)（涵盖 Theorems 1.1–1.3 与 Lemma 2.1）。
> 2. 配套 **Lean 4 (`v4.37.1`) + Mathlib4** 完整形式化验证工程 [`quadratic_polytopes/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_II_Quadratic_Polytopes/quadratic_polytopes/QuadraticPolytopes.lean)（**零 `sorry`、零自定义 `axiom`、开启 Mathlib 标准 Linter 零警告**）。

---

## Lean 4 + Mathlib4 形式化定理对照表（`quadratic_polytopes/`）

| 论文编号与结论 | Lean 4 模块文件 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| **Lemma 2.1 & Theorem 1.1(i)–(iii)** `ZMod p` 上复指数 Kloosterman Gram 正交恒等式 $\sum_a S(a,b_1;p)\overline{S(a,b_2;p)} = p(p\delta_{b_1,b_2}-1)$ 与固定模酉算子屏障 $N_0^{4/3} < N_0^{5/3}$、圆锥参数化双射与单素数二次判别式公式 $S(1,b;p)=\sum_x \chi_p(x^2-4b)e_p(x)$、奇素数模无模逆 Kloosterman 乘积恒等式（Eq. (1.3)）及互素合数模 $p_1 p_2$ 四次方清逆二次特征因子化恒等式（Eq. (1.5)） | [`InverseFreeKloosterman.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_II_Quadratic_Polytopes/quadratic_polytopes/QuadraticPolytopes/InverseFreeKloosterman.lean) | `stdAddChar`, `zmodAddChar`, `sum_zmodAddChar_mul`, `kloostermanZMod`, `quadCharZMod`, `thm_1_1_i_kloosterman_gram_and_unitary_barrier`, `card_sq_eq_one_add_quadChar`, `sum_quadChar_disc_eq_units`, `lemma_2_1_single_prime_quadratic_kloosterman`, `thm_1_1_ii_inverse_free_kloosterman_product`, `kloostermanZMod_crt_mul`, `inverseFreeQuadFactor`, `thm_1_1_iii_composite_fourth_power_inverse_free` |
| **Theorem 1.2(i)–(iii)** Hecke $4=2+2$ `Split II*` 乘积-水平比不变性与 $\nu < 39/64$ Kim–Sarnak 跨越阈值、五线性 $(1/3)^6$ 双 $\delta$ 守恒律 $\frac{3}{2}E_{\mathrm{diag}}(r)+E_{\mathrm{off}}(r)=\frac{31}{12}$（唯一整点极小值 $\frac{13}{12}>1$）、实连续指数下紧致非凸素数六边形 $6\alpha_1+7\alpha_2 < 1 \land 3\alpha_1+\alpha_2 < \frac{1}{4}$（占 $[0,\frac{1}{2}]^2$ 面积比 $\frac{23}{560}$）的充分性与对偶刻面紧性及 `Split III*` 扩张 $\frac{5}{112}$、`List ℝ` 归纳证明的 $[\frac{5}{19},\frac{1}{2}]$ 平衡 Type-II 贪心子集和投影与 $(1/4)^4$ 四重奏平移解耦赤字 $\frac{3}{16} > 0$ | [`PolytopesAndQuartet.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_II_Quadratic_Polytopes/quadratic_polytopes/QuadraticPolytopes/PolytopesAndQuartet.lean) | `splitTwoStarClosesReal`, `splitThreeStarClosesReal`, `thm_1_2_i_hecke_crossover_and_pentilinear_double_delta`, `thm_1_2_ii_sharp_hexagons_and_boomerang_iff`, `greedy_prefix_type2_window_aux`, `thm_1_2_iii_hb4_greedy_type2_and_quartet_deficit` |
| **Theorem 1.3(i)–(ii)** 亚 $\sqrt{N_0}$ 单素数筛 $z \ge N_0^{1/3}$ 下 $\Omega \ge 3$ 灭绝、Buchstab–布尔临界阈值 $\log(\frac{1-\alpha}{\alpha}) < 1 \iff \alpha > \frac{1}{e+1}$、布尔封顶 $0 \le w_n \le 1$ 抽屉原理哥德巴赫正性下界 $\sum_{n, N_0-n \in P} w_n w_{N_0-n} \ge 2\sum_{S} w_n - |S| - 2|C|$（击穿五层无界重数反例）、`ZMod q` 上二维部分矩阵 Poisson 精确求值 $\mathcal{P}_2(h,\xi_a,\xi_d;q) = q e_q(-\xi_a\xi_d h^{-1})$（分离 Ramanujan 壳与 $\frac{127}{128}<1$ Kloosterman 谱）及任意模 $m \ge 1$ 非零对偶模态向 Deligne 三阶超 Kloosterman 和 $\mathrm{Kl}_3(n_0\beta c^*;m)$ 的精确归约 | [`BooleanCapAndPoisson.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_II_Quadratic_Polytopes/quadratic_polytopes/QuadraticPolytopes/BooleanCapAndPoisson.lean) | `thm_1_3_i_boolean_cap_sub_sqrt_countermodel_collapse`, `ramanujanZMod`, `hyperKloosterman3`, `partialMatrixPoisson`, `partialMatrixPoisson_eval`, `thm_1_3_ii_partial_matrix_poisson_and_kl3_isolation` |

---

## 编译与机器核验说明

### 1. Lean 4 + Mathlib4 形式化库构建
在 [`quadratic_polytopes/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_II_Quadratic_Polytopes/quadratic_polytopes/lakefile.toml) 目录下执行 `lake build`（工具链 `leanprover/lean4:v4.37.1`）：
```powershell
cd quadratic_polytopes
lake build
```
全库仅依赖 Lean 标准经典逻辑三条基础公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零自定义 `axiom`、零警告。

### 2. LaTeX 论文编译
执行 `pdflatex` 即可生成带超链接的审稿 PDF：
```powershell
pdflatex paper_quadratic_duality_polytopes_countermodels.tex
pdflatex paper_quadratic_duality_polytopes_countermodels.tex
```
