# 07 · Part IV — 奇特征分数区间类数塔、亚平方根范数锥与单点二元哥德巴赫的单对数对偶 Kloosterman 等价律

> **查新状态：** 原创未发表半素数靶标 $N_0 = 2p_0$ 模奇素数 $p_0$ 奇特征对偶、奇分裂 Kloosterman 二阶矩、零三次矩负均值多项式反例见证与单对数闭合等价定理簇（经 `goldbach.tech`、`hexagonmath.org`、已发表期刊文献与 arXiv 全面核验，无冲突或重叠；经典分数区间 Legendre 类数背景规范引用 Lerch 1905、Holden 1906 与 Berndt 1976，并与模偶数靶标特征和路线明确区分）。  
> **对应原始探索模块：** `07ZZZZZZO` – `07ZZZZZZZZP`（第 `#197` – `#224` 模块，涵盖第 `478` 至第 `511` 条精确数学定律：$\mathbb{F}_{p_0}^\times$ 零混叠、Eisenstein 七分之几区间扭转灭绝与 `{3, 7}` 唯一性、亚 $\sqrt{2p_0}$ 范数锥、奇分裂 Kloosterman 核 $2p_0^2$ Parseval 恒等式、第 500 条定律区间不相交与 $6p_0$ 宽谱零寄生间隙、38 点零三次矩负均值多项式见证 $\mathcal{W}(t)$、模 $60$ 普适 $3/60=1/20$ 通道存活及第 510/511 条收官单对数等价闭合）。  
> **核心交付物：**
> 1. 自包含英文 `amsart` 期刊投稿版 LaTeX 论文手稿 [`paper_odd_characters_class_numbers_single_log.tex`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_IV_Odd_Char_Single_Log/paper_odd_characters_class_numbers_single_log.tex) 及零警告编译 PDF [`paper_odd_characters_class_numbers_single_log.pdf`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_IV_Odd_Char_Single_Log/paper_odd_characters_class_numbers_single_log.pdf)（涵盖 Theorems 1.1–1.3）。
> 2. 配套 **Lean 4 (`v4.37.1`) + Mathlib4** 完整形式化验证工程 [`odd_char_single_log/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_IV_Odd_Char_Single_Log/odd_char_single_log/OddCharSingleLog.lean)（**零 `sorry`、零自定义 `axiom`、开启 Mathlib 标准 Linter 零警告**）。

---

## Lean 4 + Mathlib4 形式化定理对照表（`odd_char_single_log/`）

| 论文编号与结论 | Lean 4 模块文件 | 核心形式化定理 / 定义标识符 |
| :--- | :--- | :--- |
| **Theorem 1.1(i)–(ii)** 奇数区间 $1 \le u, v < 2p_0$ 上 $\mathbb{F}_{p_0}^\times$ 零混叠等价（$p_0 \mid u+v \iff u+v = 2p_0$ 与 $p_0 \mid u-v \iff u=v$）、$1/p_0$ 精确抵消的差分范数恒等式、Gauss–Mellin 奇特征二阶矩正性充要判据 $R_{\mathrm{ord}} > 0 \iff 2E_- < V_1 \iff E_- - E_+^{\neq\chi_0} < \frac{V_1^2}{p_0-1}$、$\omega = e^{2\pi i/3}$ 七分之几区间三次扭转灭绝充要条件 $\zeta - (-1)(1+\zeta^{-1}) = 0 \iff \zeta^2+\zeta+1=0$（在 $p_0 \equiv 3 \pmod 8$ 处同时湮灭 $\omega, \omega^2$）、$2\times 2$ Eisenstein 循环行列式平方 $(\omega^2-\omega^4)^2 = -3 \neq 0$ 闭式求逆及素数模 `{3, 7}` 扭转灭绝唯一性 $(q \mid 2^3-1 \lor q \mid 2^3+1) \iff q \in \{3,7\}$ | [`OddCharAndClassNumbers.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_IV_Odd_Char_Single_Log/odd_char_single_log/OddCharSingleLog/OddCharAndClassNumbers.lean) | `thm_1_1_i_zero_aliasing_and_odd_character_energy`, `eisensteinOmega`, `eisensteinOmega_pow_three`, `eisensteinOmega_ne_one`, `eisensteinOmega_cyclotomic`, `eisenstein_circulant_det_sq`, `thm_1_1_ii_eisenstein_seventh_interval_and_uniqueness` |
| **Theorem 1.2(i)–(iii)** 移位 $\mathbb{Z}[\sqrt{2}]$ 正定范数锥 $(u+2b)^2-2b^2 = u^2+4ub+2b^2 \ge 1$、模 $8$ 平方数禁戒 $m^2 \bmod 8 \notin \{3,7\}$、亚立方根自动素性定理、紧支集亚 $\sqrt{2p_0}$ Möbius 平方截断、`ZMod p₀` 上复奇分裂 Kloosterman 核 $\mathcal{K}_-(B;p_0) = S(1,B;p_0) - S(1,-B;p_0)$ 的反对称性、实数性与精确二阶矩 $\sum_{B \in \mathbb{F}_{p_0}} \mathcal{K}_-(B;p_0)^2 = 2p_0^2$、第 500 条定律 $2 < e < 3 \implies (0,\frac{1}{4}) \cap (\frac{1}{e+1},\frac{1}{2}) = \varnothing$ 及 $p_0 \equiv 3 \pmod 4$ 下 $(1 \bmod 4)^2$ 宽谱 $a+b < 6p_0$ 零寄生间隙 $p_0 \mid a+b \iff a+b = 2p_0$ | [`NormConesAndKloosterman.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_IV_Odd_Char_Single_Log/odd_char_single_log/OddCharSingleLog/NormConesAndKloosterman.lean) | `thm_1_2_i_sub_sqrt_norm_cones_and_auto_primality`, `kloostermanZMod`, `oddSplitKloosterman`, `star_kloostermanZMod`, `thm_1_2_ii_odd_split_kloosterman_duality`, `thm_1_2_iii_historic_500th_law_and_wide_spectrum` |
| **Theorem 1.3(i)–(ii)** 复单位圆三轮换三次对角精确湮灭 $(z_1-1)(z_2-1)(z_3-1)+(\bar{z}_1-1)(\bar{z}_2-1)(\bar{z}_3-1)=0$、显式 38 点整系数多项式零三次矩负均值反例见证 `witness38 (t : ℤ)`（$\forall t \in \mathbb{Z}$，长度 $38$、和 $-6 < 0$、平方和 $2t^6+18t^4+72$、立方和恒为 $0$、四次矩 $< M_2^2$）、对偶 Kloosterman $(L^p,L^q)$ Hölder 单对数指数守恒、$(\mathbb{Z}/60\mathbb{Z})^\times$ 全部 $16$ 个单位类上普适 $3/60 = 1/20$ 粗糙高斯通道存活、第 510 条定律双向（`iff`）单对数中心化余项正性判据及第 511 条收官端到端条件哥德巴赫正性闭合定理 | [`CubicWitnessAndClosure.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_IV_Odd_Char_Single_Log/odd_char_single_log/OddCharSingleLog/CubicWitnessAndClosure.lean) | `witness38`, `thm_1_3_i_cubic_annihilation_witness38_and_holder`, `isMod60RoughGaussianChannel`, `countMod60RoughGaussianChannels`, `thm_1_3_ii_mod60_cushion_and_capstone_single_log_closure` |

---

## 编译与机器核验说明

### 1. Lean 4 + Mathlib4 形式化库构建
在 [`odd_char_single_log/`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/Part_IV_Odd_Char_Single_Log/odd_char_single_log/lakefile.toml) 目录下执行 `lake build`（工具链 `leanprover/lean4:v4.37.1`）：
```powershell
cd odd_char_single_log
lake build
```
全库仅依赖 Lean 标准经典逻辑三条基础公理 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`、零自定义 `axiom`、零警告。

### 2. LaTeX 论文编译
执行 `pdflatex` 即可生成带超链接的审稿 PDF：
```powershell
pdflatex paper_odd_characters_class_numbers_single_log.tex
pdflatex paper_odd_characters_class_numbers_single_log.tex
```
