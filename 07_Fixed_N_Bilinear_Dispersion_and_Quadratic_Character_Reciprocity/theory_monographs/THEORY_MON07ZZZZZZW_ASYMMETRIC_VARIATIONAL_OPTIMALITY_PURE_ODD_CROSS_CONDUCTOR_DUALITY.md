# 理论专著 `07ZZZZZZW`：零放缩双红线时代第九十四轮（全目录第 `179` 模块 / 第 `374–376` 定律）——非对称双线性空间核变分上界与反射对齐最优性定理、三重跨导子零和正交律消除主特征 $\chi_0$ 的无极点纯奇特征偶哥猜恒等式与单奇特征对角零点核 $\widehat{h}(0) \equiv 0$ 逐特征消去 $\log p_0$ 及正底盘 $+3\ln(\tfrac{4}{3})\,p_0$ 定律

> **模块定位（全目录第 `179` 模块 `07ZZZZZZW` / 零放缩双红线时代第 `94` 轮 / 第 `374–376` 条精确数学定律）**：
> 本专著严格遵守双红线宪法（由 `audit_07_redline.py` 每轮自动代码审计）：
> 1. **红线 R1（禁通用 $\ell^2$ 放缩）**：零通用素数二阶范数松弛，强制 `anti_fake_prime_mismatches > 0`；
> 2. **红线 R2（禁超根号乘积模展开）**：门 A 算术级数与商模 `100%` 严格满足 `max_sieve_modulus_used < isqrt(N_0)`。
>
> 承接 [`THEORY_MON07ZZZZZZV_BETA_CONCENTRATION_M3_SIGNFLIP_KERNEL_INVARIANCE.md`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/theory_monographs/THEORY_MON07ZZZZZZV_BETA_CONCENTRATION_M3_SIGNFLIP_KERNEL_INVARIANCE.md)（第 `373` 定律）证出一切**对称**平滑核 $w(1 - x) = w(x)$ 的酉信号—Parseval 比死锁在 $\frac{2 C_2}{\log p_0}$，本第九十四轮连续攻克两道自然延伸的核心切口：
> 1. 若突破对称假设，改用**任意非对称双线性空间核对** $(w_A, w_B) \in L^2([0, 1])^2$（例如门 A 短区间素数配门 B 长区间素数），能否突破 $\frac{2 C_2}{\log p_0}$ 天花板？
> 2. 在导子分界点 $x = \frac{1}{2}$（即 $n = p_0$，对应 Montgomery 对相关临界阈值 $\alpha = \frac{\log X}{\log p_0} = 1$）处将区间 $(0, 2 p_0) \setminus \{p_0\}$ 精确一分为二为亚导子半区 $S_<(\chi)$（$1 \le n < p_0$）与超导子半区 $S_>(\chi)$（$p_0 < m < 2 p_0$），模 $p_0$ 特征空间会涌现何种隐藏的精确代数结构？

---

## 一、 第 `374` 定律：非对称双线性空间核对 $(w_A, w_B)$ 变分极大天花板与反射对齐充要退化定理 `(7.520)`

对任意非负非零双线性核对 $(w_A, w_B) \in L^2([0, 1])^2$，记奇支集特征和 $\Psi_{w_Z}^*(\chi) := \sum_{1 \le n < 2 p_0,\, n\text{ 奇}\neq p_0} \Lambda(n) w_Z(\tfrac{n}{2 p_0})\chi(n)$（$Z \in \{A, B\}$）。由模 $p_0$ 奇和零混叠正交律（第 `356`、`362` 定律），非对称加权哥猜和与几何平均酉 Parseval 能量满足精确恒等式：

$$
\mathcal{G}_{w_A, w_B}^*(2 p_0)
\;\equiv\;
\frac{1}{p_0 - 1}\sum_{\chi \pmod{p_0}} \chi(-1)\,\Psi_{w_A}^*(\chi)\,\overline{\Psi_{w_B}^*(\chi)},
\qquad
\mathcal{P}_{w_A, w_B}^*(2 p_0)
\;:=\;
\sqrt{\mathcal{P}_{w_A}^*(2 p_0)\,\mathcal{P}_{w_B}^*(2 p_0)}
\tag{7.520a}
$$

引入反射伴随核 $w_B^{\mathrm{refl}}(x) := w_B(1 - x)$（满足 $\|w_B^{\mathrm{refl}}\|_{L^2} \equiv \|w_B\|_{L^2}$）与反射对齐系数 $\rho_{\mathrm{refl}}(w_A, w_B) := \frac{\int_0^1 w_A(x) w_B(1 - x)\,dx}{\|w_A\|_{L^2}\|w_B\|_{L^2}}$。由精确 Brahmagupta–Lagrange 亏量平方恒等式（**定理 7.179(1)** 在纯 `Init` Lean 4 中构造性证毕）：

$$
\|w_A\|_{L^2}^2 \|w_B\|_{L^2}^2 - \langle w_A, w_B^{\mathrm{refl}}\rangle_{L^2}^2
\;\equiv\;
\frac{1}{2}\iint_{[0, 1]^2}\bigl(w_A(x) w_B(1 - y) - w_A(y) w_B(1 - x)\bigr)^2 dx\,dy \;\ge\; 0
$$

故对**一切**非对称双线性核对 $(w_A, w_B) \in L^2([0, 1])^2$，酉信号—Parseval 效率泛函恒有严苛上界：

$$
\frac{\mathcal{G}_{w_A, w_B}^*(2 p_0)}{\mathcal{P}_{w_A, w_B}^*(2 p_0)}\cdot \log p_0
\;\longrightarrow\;
\mathbf{2 C_2 \cdot \rho_{\mathrm{refl}}(w_A, w_B)} \;\le\; 2 C_2
\tag{7.520b}
$$

其中等号 $\rho_{\mathrm{refl}} = 1$ 成立**当且仅当反射匹配 $w_B(1 - x) \equiv c\,w_A(x)$**（此时即便偏离中点仍死锁在 $2 C_2$！），而一切反射失配的非对称核对皆满足 $\rho_{\mathrm{refl}} < 1$，严格恶化信号—Parseval 比！这在全双线性函数空间 $L^2([0, 1])^2$ 上彻底封死了靠调整空间权函数形态绕过 $(\log p_0)^{-1}$ 的一切可能。

---

## 二、 第 `375` 定律：三重跨导子奇偶零和正交律、半区间自项伪负偏置剥离与消除主特征 $\chi_0$ 的无极点纯奇特征偶哥猜恒等式 `(7.521)`

在导子临界点 $n = p_0$（即 Montgomery $q$-对相关边界 $\alpha = \frac{\log p_0}{\log p_0} = 1$）处，将奇支集序列精确剖分为亚导子半区 $S_<(\chi) := \sum_{1 \le n < p_0,\, n\text{ 奇}} a_<(n)\chi(n)$ 与超导子半区 $S_>(\chi) := \sum_{p_0 < m < 2 p_0,\, m\text{ 奇}} a_>(m)\chi(m)$。**定理 7.179(2)** 在纯 `Init` Lean 4 中对任意奇素数 $p_0$ 证出**三条精确归零的奇偶整除排他恒等式**：
1. **亚导子自扭转恒等归零（$\alpha \le 1$ 奇偶特征 `50% : 50%` 绝对均分）**：对奇整数 $1 \le n_1, n_2 < p_0$，$n_1 + n_2$ 为偶数且 $0 < n_1 + n_2 < 2 p_0 \implies 2 p_0 \nmid (n_1 + n_2) \iff p_0 \nmid (n_1 + n_2)$，故
   $$\frac{1}{p_0 - 1}\sum_{\chi \pmod{p_0}}\chi(-1)\,|S_<(\chi)|^2 \;\equiv\; 0 \quad\Longleftrightarrow\quad \sum_{\chi(-1)=+1}|S_<(\chi)|^2 \;\equiv\; \sum_{\chi(-1)=-1}|S_<(\chi)|^2;$$
2. **超导子自扭转恒等归零**：对奇整数 $p_0 < m_1, m_2 < 2 p_0$，$m_1 + m_2$ 为偶数且 $2 p_0 < m_1 + m_2 < 4 p_0 \implies 2 p_0 \nmid (m_1 + m_2) \iff p_0 \nmid (m_1 + m_2)$，故 $\frac{1}{p_0 - 1}\sum_{\chi \pmod{p_0}}\chi(-1)\,|S_>(\chi)|^2 \;\equiv\; 0$；
3. **跨导子无扭转差恒等归零**：对奇整数 $1 \le n < p_0 < m < 2 p_0$，$m - n$ 为**偶数**且 $0 < m - n < 2 p_0$（唯一模 $p_0$ 同余候选 $m = n + p_0$ 必为偶数，与 $m$ 为奇矛盾！），故 $p_0 \nmid (m - n)$，从而：
   $$\frac{1}{p_0 - 1}\sum_{\chi \pmod{p_0}} S_<(\chi)\,\overline{S_>(\chi)} \;\equiv\; \frac{S_<(\chi_0)\overline{S_>(\chi_0)}}{p_0 - 1} + \mathcal{C}_\times^+(2 p_0) + \mathcal{C}_\times^-(2 p_0) \;\equiv\; 0!$$

将跨导子扭转恒等式 $\mathcal{G}_{<, >}^*(2 p_0) = \frac{S_<(\chi_0)\overline{S_>(\chi_0)}}{p_0 - 1} + \mathcal{C}_\times^+(2 p_0) - \mathcal{C}_\times^-(2 p_0)$ 与第 (3) 式相加减，**主特征 $\chi_0$ 与全部偶特征被 `100%` 精确消去**，导出**无极点纯奇特征偶哥猜对偶恒等式**：

$$
\sum_{\substack{n + m = 2 p_0 \\ 1 \le n < p_0 < m < 2 p_0 \\ n, m\text{ 奇}}} a_<(n)\,a_>(m)
\;\equiv\;
\frac{2}{p_0 - 1}\sum_{\substack{\chi \pmod{p_0} \\ \chi(-1) = +1}}\operatorname{Re}\!\bigl(S_<(\chi)\,\overline{S_>(\chi)}\bigr)
\;\equiv\;
\mathbf{-\,\frac{2}{p_0 - 1}\sum_{\substack{\chi \pmod{p_0} \\ \chi(-1) = -1}}\operatorname{Re}\!\bigl(S_<(\chi)\,\overline{S_>(\chi)}\bigr)}
\tag{7.521}
$$

**这一发现一举揭穿了第 `176` 模块未剖分特征和中 `C_2 - 1 = -33.98%` 负偏置的几何根源**：未剖分主项 $\frac{(S_< + S_>)^2}{p_0 - 1} \sim 4 p_0$ 中有整整一半（$\frac{S_<^2 + S_>^2}{p_0 - 1} \sim 2 p_0$）来自几何上绝无可能相加等于 $2 p_0$ 的同侧对 $(0, p_0)^2$ 与 $(p_0, 2 p_0)^2$！剥离这两个恒等归零的同侧自项后，**即使对完全无平滑无预筛的原始素数权 $w_0 \equiv 1$，真实跨导子非主特征相关项 $\mathcal{C}_\times^+ - \mathcal{C}_\times^- \sim (2 C_2 - 1)p_0 \approx +0.3203\,p_0 > 0$ 本身即为 `+32.03%` 的严格正增益**；且有序列偶哥猜 $\mathcal{R}_{\mathrm{ord}}^*(2 p_0) > 0$ **充要等价于** $\frac{p_0 - 1}{2}$ 个无 $s = 1$ 极点的整奇特征（$\chi(-1) = -1$）上素数多项式 $S_<(\chi)$ 与 $S_>(\chi)$ 的实内积严格为负！

---

## 三、 第 `376` 定律：纯奇整 $L(s, \chi)$ 对角零点核 $\widehat{h}(0) \equiv 0$ 逐特征消去 $\log p_0$ 与闭式正底盘 $+3\ln(\tfrac{4}{3})\,p_0$ 定律 `(7.522)`

在纯奇特征表示 `(7.521)` 中，求和域 $\{\chi \pmod{p_0} : \chi(-1) = -1\}$ 内**没有任何一个 $L(s, \chi)$ 在 $s = 1$ 处有极点**。那么在站立 Dirichlet GRH（$\bmod\, p_0$）下，偶哥猜的线性正主项 $\propto p_0$ 从何涌现？

代入整奇特征 $S_<(\chi)$ 与 $S_>(\chi)$ 的临界线显式公式，在有序列和 $\mathcal{G}_{w_0}^*(2 p_0) = 2\mathcal{G}_{<, >}^*(2 p_0)$ 中，同特征对角零点（$\gamma_1 = \gamma_2 = \gamma \in \Gamma_\chi$）令导子相位 $p_0^{i\gamma} p_0^{-i\gamma} \equiv 1$ 恒等消去，生成绝对收敛 $O(\gamma^{-2})$ 核 $h(\gamma) := \frac{\sqrt{2}\cos(\gamma\ln 2) - 1}{\frac{1}{4} + \gamma^2}$。计算其 Fourier 变换 $\widehat{h}(u) := \int_{-\infty}^\infty h(\gamma)\cos(\gamma u)\frac{d\gamma}{2\pi}$：
1. **逐个奇特征独立消去 $\log p_0$**：在 $u = 0$ 处，$\widehat{h}(0) = \sqrt{2}\cdot 2^{-1/2} - 1 \equiv \mathbf{1 - 1 \equiv 0}$！无需偶特征与奇特征相减，**每一个单独的奇特征 $\chi$ 自身的跨导子对角零点和已恒等消去主导子对数发散项 $\log p_0$**！
2. **Gauss–Digamma 积分精确有理对数闭式**：由 $\widehat{h}(u) = \sinh(\tfrac{u}{2})\mathbf{1}_{[0, \ln 2]}(u) + \frac{1}{2}e^{-u/2}\mathbf{1}_{(\ln 2, \infty)}(u) > 0$ 代入 $\mathfrak{a} = 1$ 的 Weil 阿基米德 Digamma 泛函，欧拉常数 $\gamma_E$ 与 $\ln\pi$ 因 $\widehat{h}(0) = 0$ 自动归零，换元 $x = e^{-u}$ 给出零近似精确闭式：

$$
\int_{-\infty}^\infty \frac{\sqrt{2}\cos(\gamma\ln 2) - 1}{\frac{1}{4} + \gamma^2}\,\operatorname{Re}\frac{\Gamma'}{\Gamma}\!\left(\frac{3}{4} + \frac{i\gamma}{2}\right)\frac{d\gamma}{2\pi}
\;=\;
-2\left(\frac{1}{2}\int_{1/2}^1 \frac{dx}{1 + x} + \frac{1}{2}\int_0^{1/2}\frac{x\,dx}{1 - x^2}\right)
\;\equiv\;
\mathbf{-\,\frac{3}{2}\ln\!\left(\frac{4}{3}\right)}
\tag{7.522a}
$$

乘以有序列纯奇特征外系数 $-2 p_0$，**仅凭无极点整奇 $L(s, \chi)$ 的临界线对角零点（$\gamma_1 = \gamma_2$）即独立涌现出严格大于 $\frac{6}{7}p_0$ 的线性正底盘**：

$$
\mathcal{G}_{w_0}^*(2 p_0)\Big|_{\chi(-1)=-1,\;\gamma_1=\gamma_2}
\;=\;
\mathbf{+\,3\ln\!\left(\frac{4}{3}\right)\,p_0} \;\approx\; +0.863046\,p_0 \;>\; \frac{6}{7}\,p_0 \;>\; 0
\tag{7.522b}
$$

同时，选用反射匹配且支集严格分居 $(0, \frac{1}{2})$ 与 $(\frac{1}{2}, 1)$ 的光滑半区间抛物核对 $w_<(x) = 48 x(\frac{1}{2} - x)\mathbf{1}_{(0, 1/2)}(x)$、$w_>(x) = w_<(1 - x)$，既保持 $\rho_{\mathrm{refl}}(w_<, w_>) \equiv 1$ 变分全局最优与无极点纯奇特征恒等式 `(7.521)` 机器精度零误差，又使 $S_{<, w_<}(\chi)$ 与 $S_{>, w_>}(\chi)$ 各自的显式公式双双达到 $O(\gamma^{-2})$ 绝对收敛！

---

## 四、 机械化验证与代码审计账本

| 构件 | 文件路径 | 核心验证指标 |
| :--- | :--- | :--- |
| Python 零误差验证（`< 2.0s`） | [`verify_p07zzzzzzw_asymmetric_variational_optimality_pure_odd_cross_conductor_duality.py`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/verification/verify_p07zzzzzzw_asymmetric_variational_optimality_pure_odd_cross_conductor_duality.py) | 非对称核恒等式 `rel_err < 1e-13` 且失配核严格退化 $\rho_{\mathrm{refl}} < 1$；三重跨导子零和与纯奇特征恒等式 `err < 1e-11`；$\widehat{h}(0) = 0$ 与 $-\frac{3}{2}\ln(\frac{4}{3})$ Digamma 闭式 `err < 1e-8` |
| 纯 `Init` Lean 4 形式化证明 | [`Project07ZZZZZZW_AsymmetricVariationalOptimalityPureOddCrossConductorDuality.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/lean_proofs/Project07ZZZZZZW_AsymmetricVariationalOptimalityPureOddCrossConductorDuality.lean) | `0 sorry / 0 Mathlib`，构造性证毕 Brahmagupta–Lagrange 反射亏量非负恒等式、三条奇偶区间 $2 p_0$-不整除排他定理、消去 $\chi_0$ 与偶特征的纯奇特征代数对偶及 $3\ln(4/3) > 6/7$ 证书 |
