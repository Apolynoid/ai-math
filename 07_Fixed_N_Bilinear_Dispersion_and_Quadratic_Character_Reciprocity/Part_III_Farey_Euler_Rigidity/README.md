# 07 · Part III — 亚平方根 Farey 剩余图、总解析导子守恒律与欧拉乘积 Dirichlet 卷积刚性门

> **查新状态：** 原创未发表组合筛结构、相空间导子守恒与无乘法性假设 Dirichlet 卷积环刚性定理簇（经 `goldbach.tech`、`hexagonmath.org`、已发表期刊文献与 arXiv 全面核验，无冲突或重叠；经典背景规范引用 Franel 1924 / Landau 1924、Cashwell–Everett 1959、Tao 2016、Helfgott–Radziwiłł 2021 与 Matomäki–Radziwiłł–Tao–Teräväinen–Ziegler 2023）。  
> **对应原始探索模块：** `07ZZZI` – `07ZZZZZZN`（涵盖亚 $\sqrt{N_0}$ 合数幸存者分类、带符号 Farey 预算、Erlang-$r$ 零半素数损耗预解核、Bézout 倒数互反与 $\mathrm{GL}_1$ 总解析导子守恒、二次 Weyl 与二点 Chowla 对偶，以及 `EP₁`–`EP₈₂` 欧拉乘积唯一性与特征 $p$ Frobenius 整除塔）。  
> **核心交付物：**
> 1. 自包含英文 `amsart` 期刊投稿版 LaTeX 论文手稿 [`paper_sub_sqrt_farey_conductor_euler_rigidity.tex`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_III_Farey_Euler_Rigidity/paper_sub_sqrt_farey_conductor_euler_rigidity.tex) 及零警告编译 PDF [`paper_sub_sqrt_farey_conductor_euler_rigidity.pdf`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_III_Farey_Euler_Rigidity/paper_sub_sqrt_farey_conductor_euler_rigidity.pdf)（涵盖 Theorems 1.1–1.3）。
> 2. 配套 **Lean 4 (`v4.37.1`) + Mathlib4** 完整形式化验证工程 [`farey_euler_rigidity/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_III_Farey_Euler_Rigidity/farey_euler_rigidity/FareyEulerRigidity.lean)（**零 `sorry`、零自定义 `axiom`、开启 Mathlib 标准 Linter 零警告**）。

---

## Lean 4 + Mathlib4 形式化定理对照表（`farey_euler_rigidity/`）

| 论文编号与结论 | Lean 4 模块文件 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| **Theorem 1.1(i)–(iii)** 普适 $\{0,1\}$ 亚 $\sqrt{N_0}$ 合数幸存者分类定理（$\forall N_0 \ge 9$，一切素因子 $> \lfloor\sqrt{N_0}\rfloor - 1$ 的合数 $1 < m < N_0$ 必唯一等于 $\lfloor\sqrt{N_0}\rfloor^2$ 且 $\lfloor\sqrt{N_0}\rfloor$ 为素数）、三维抽屉带符号 Farey 穷尽界、亚素数行列式碰撞消没 $|d_1 c_2' - d_2 c_2| \le 2H^2 < p_1 \implies d_1 c_2' = d_2 c_2$、精确 Gauss 二项式 Farey 预算 $\sum_{d=2}^H \varphi(d)\lfloor H/d\rfloor = \binom{H}{2}$ 及 Erlang-$r$ 零半素数惩罚预解核（$E_r(0)=1, E_r(1)=0, -\frac{1}{2^r-1} < E_r(K) < 0$）与零松弛 Liouville 上界 | [`FareyAndErlangSieve.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_III_Farey_Euler_Rigidity/farey_euler_rigidity/FareyEulerRigidity/FareyAndErlangSieve.lean) | `thm_1_1_i_sub_sqrt_composite_survivor_classification`, `sum_totient_mul_div_icc_one`, `thm_1_1_ii_signed_farey_exhaustion_and_gauss_budget`, `erlangKernel`, `thm_1_1_iii_erlang_kernel_and_liouville_ceiling` |
| **Theorem 1.2(i)–(ii)** $\mathbb{Q}$ 上精确 Bézout 分数互反恒等式、秩-$1$ Lagrange 解耦、总 $\mathrm{GL}_1$ 解析导子守恒 $\mathcal{C}_{\mathrm{tot}}(k,a,b;M) = (ka)\cdot\frac{N_0 b}{kaM} = \frac{N_0 b}{M}$ 与稳相屏障 $M \le \sqrt{\mathcal{C}_{\mathrm{tot}} M}$、任意阶几何喷流伸缩恒等式、$U^3 \to U^2$ 啁啾线性化 $H$-无关 AM–GM 下界 $(1/\sqrt{H}+\sqrt{\alpha_2 H})^2 \ge 4\sqrt{\alpha_2}$ 及短窗口二次 Weyl 均方能量向对角 $H$ 加非对角二点二元 Chowla 相关的精确分解 | [`ConductorAndWeylChowla.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_III_Farey_Euler_Rigidity/farey_euler_rigidity/FareyEulerRigidity/ConductorAndWeylChowla.lean) | `finiteConductor`, `archimedeanHeight`, `thm_1_2_i_bezout_reciprocity_and_conductor_conservation`, `unitExp`, `thm_1_2_ii_jet_coherence_chirp_barrier_and_weyl_chowla` |
| **Theorem 1.3(i)–(iii)** 整环 $R$ 上算术函数 Dirichlet 环 `ArithmeticFunction R` 无零因子定理、无需 $f(1)\neq 0$ 或乘法性假设的完整奇偶次欧拉乘积唯一性层级 $f^{*2m} = \tau_2^{*(2m-1)} * f \iff f \in \{0,\tau_2\}$ 与 $f^{*(2m+1)} = \tau_2^{*2m} * f \iff f \in \{0,\pm\tau_2\}$、素数幂 Nicomachus 除数立方恒等式 $\sum_{d\mid p^k}\tau_2(d)^3 = \tau_3(p^k)^2$ 及任意（不必乘性）整数算术函数 $f$ 上的特征 $p$ 迭代 Dirichlet Frobenius 整除塔 $p \mid f^{*p^r}(n)$（$\forall n \neq m^{p^r}$）与互素合数 $pq \mid f^{*(pq)}(n)$ | [`EulerRigidityGates.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_III_Farey_Euler_Rigidity/farey_euler_rigidity/FareyEulerRigidity/EulerRigidityGates.lean) | `arithmeticFunction_mul_eq_zero_iff`, `tau2Int`, `tau3Int`, `thm_1_3_i_euler_rigidity_uniqueness_hierarchy`, `thm_1_3_ii_nicomachus_divisor_cube_ep6`, `modpArithHom`, `zmod_dirichlet_frobenius_prime_pow_vanishing`, `thm_1_3_iii_dirichlet_frobenius_divisibility_tower` |

---

## 编译与机器核验说明

### 1. Lean 4 + Mathlib4 形式化库构建
在 [`farey_euler_rigidity/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_III_Farey_Euler_Rigidity/farey_euler_rigidity/lakefile.toml) 目录下执行 `lake build`（工具链 `leanprover/lean4:v4.37.1`）：
```powershell
cd farey_euler_rigidity
lake build
```
全库仅依赖 Lean 标准经典逻辑三条基础公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零自定义 `axiom`、零警告。

### 2. LaTeX 论文编译
执行 `pdflatex` 即可生成带超链接的审稿 PDF：
```powershell
pdflatex paper_sub_sqrt_farey_conductor_euler_rigidity.tex
pdflatex paper_sub_sqrt_farey_conductor_euler_rigidity.tex
```
