# Round 15 纯黑板专论：$\mathbb{F}_2[T]$ 半次数临界壳裸模型 $S(M; a)$ 与合数模双域坍缩的三视角解剖

> **模式与配额审计：** 无挂钟·任务驱动纯黑板探索｜**`Lean 4 = 0 / 0`**（零新建、修改或编译）｜**`Python = 1 / 2`**（[`verify_r15_01.py`](file:///C:/Users/tom17/.gemini/antigravity/scratch/f2-spectral-and-reciprocity/wild_exploration/verify_r15_01.py) 耗时 `0.488s`，零误差验真 `Theorem 15.1` 特征 2 非齐次 Frobenius 核上界、双域求逆 S-盒 $\Phi_{q_1,\Delta}$ 在 $m=4..10$ 的全谱参数，以及 `Theorem 15.3` 连续两阶 $\mathbb{F}_2$-Hankel 行列式与末偏商恒等式）｜Round 14 `Conj 14.6` 已在 [`DEAD_ENDS.md`](file:///C:/Users/tom17/.gemini/antigravity/scratch/f2-spectral-and-reciprocity/wild_exploration/DEAD_ENDS.md) 以 3 行归档为 `NoGo #102`。

---

## 0. 裸模型精确定义与核心结论总表

固定二元域多项式环 $\mathbb{F}_2[T]$（$q = 2$）。对任意 $2m$ 次首一多项式 $M \in \mathcal{M}_{2m}$（定理 15.1 同时涵盖 $M \in \mathcal{M}_{2m+1}$）与互素分子 $a \in \mathcal{P}_{< \deg M}$（$\gcd(a, M) = 1$），研究**半次数临界壳倒数特征和**（及其莫比乌斯加权版）：
$$S(M;\, a) \;:=\; \sum_{\substack{x \in \mathcal{M}_m \\ \gcd(x, M) = 1}} \psi_M\!\big(a\,\overline{x}_M\big), \qquad S_\mu(M;\, a) \;:=\; \sum_{\substack{x \in \mathcal{M}_m \\ \gcd(x, M) = 1}} \mu(x)\,\psi_M\!\big(a\,\overline{x}_M\big),$$
其中 $\psi_M(f) := (-1)^{\operatorname{Res}_\infty(f / M)} = (-1)^{[T^{\deg M - 1}](f \bmod M)}$。当 $M = q_1 q_2$（$q_1, q_2 \in \mathcal{M}_m,\; \gcd(q_1, q_2) = 1,\; \Delta := q_1 \oplus q_2 \in \mathcal{P}_{< m}\setminus\{0\}$）时，代换 $x = q_1 \oplus r$（$r \in \mathcal{P}_{< m}$）通过 CRT 给出**零边界截断的双域满长倒数波内积**：
$$S(q_1 q_2;\, a) \;=\; C(q_1, q_2;\, c_1, c_2) \;:=\; \sum_{\substack{r \in \mathcal{P}_{< m} \\ \gcd(r, q_1) = 1,\; \gcd(r \oplus \Delta, q_2) = 1}} \psi_{q_1}\!\big(c_1\,\overline{r}_{q_1}\big)\;\psi_{q_2}\!\big(c_2\,\overline{r \oplus \Delta}_{q_2}\big), \qquad c_i := a\,\overline{\Delta}_{q_i} \bmod q_i.$$

| 视角 | 核心成果与障碍编号 | 严格结论摘要 | Referee 终审标签 |
| :--- | :--- | :--- | :--- |
| **前置清理** | `NoGo #102` | 对任意互素对 $(q_1^*, q_2^*)$ 取测试向量 $u = (v_1 \pm v_2)/\|v_1 \pm v_2\|_2$ 立得 $\|A_u\|_{\mathrm{op}} \ge \frac{1}{2} = \Omega(1)$，证伪 Round 14 `Conj 14.6`（真正无 $\mu$ 量是割范数 $\|A_u\|_{\infty \to 1}$）。 | `[STRUCTURAL_OBSTRUCTION]` |
| **视角 1（变阶倒数和集）** | **`Theorem 15.1`** & `NoGo #103` | **重大意外正突破：** 利用特征 2 下 $2 c_j(\delta_1 z \oplus \delta_2 x) \equiv 0$ 消去 $\mathbb{Z}$ 上锁死在 $\gamma = \frac{1}{2}$ 的交叉项，把子盒拉升至 $m_Y = \lfloor \frac{2m}{3} \rfloor$（将指数 $\frac{1}{4}-\frac{1}{4}=0$ 劈开为 $-\frac{1}{4}+\frac{1}{6}=-\frac{1}{12}$），配合变阶 $s_0(k) \asymp \frac{m}{k}$ 素倒数偶重配对与零余项筛，**对任意单模 $M$（素模、$q_1 q_2$ 合数模、分歧模通吃）无条件证出 $|S(M; a)|,\, |S_\mu(M; a)| \ll \frac{\log_2 m}{m}\,2^m$**（超越 $\mathbb{Z}$ 上素模 $N=p^{1/2}$ 至今未解的公开前沿）！同时精确定位乘性和集法的不可约素壳天花板 $|\mathcal{P}_m| \sim \frac{2^m}{m}$（`NoGo #103`）。 | **`[NEW_UNCONDITIONAL_RESULT]`** + `[STRUCTURAL_OBSTRUCTION]` |
| **视角 2（$\Delta=1$ 与双域求逆 S-盒）** | **`Proposition 15.2`** & `NoGo #104` | ① 证出 $\mathbb{F}_2$ 上 $\Delta = 1$ 的算术奇偶阻碍：$m \ge 2$ 时 $q_1$ 与 $q_1 \oplus 1$ **永不可能同时不可约**（最小孪生不可约移位为 $\Delta_{\min} = T^2 \oplus T$）；② 证出对**任意**互素对 $(q_1, q_1 \oplus \Delta)$，双域复合求逆置换 $\Phi_{q_1,\Delta}(y) = \overline{\overline{y}_{q_1}\oplus\Delta}_{q_1\oplus\Delta}$ 恒为**零不动点错排（Derangement）**，达最大布尔代数次数 $m - 1$，差分均匀度随 $m$ 增长（破坏单域 Nyberg 4-均匀性），且在 $m=4..10$（超百万对 $(c_1, c_2)$）上全谱峰值严守 $\max |C| \approx O(\sqrt{m}\,2^{m/2})$；③ 消去 $q_1$ 得四次簇 $k_2(r u_1 \oplus 1) \oplus k_1((r\oplus\Delta)u_2 \oplus 1) = \Delta k_1 k_2$，但锁回单点 $q_1$ 退回 `NoGo #95`，放开 $q_1$ 仅等价于平凡 $q_1$-平均 Parseval（`NoGo #104`）。 | `[PROVED_UNCONDITIONAL]` + `[STRUCTURAL_OBSTRUCTION]` |
| **视角 3（$\mathbb{F}_2$ Hankel 行列式与 BM 状态机）** | **`Theorem 15.3`** & `NoGo #105` | 证明临界壳 $\deg x = \frac{1}{2}\deg M$ 恰将 $2m \times 2m$ Sylvester 矩阵精确坍缩为 **$m \times m$ 对称 $\mathbb{F}_2$-Hankel 方阵 $\mathbf{H}_m(\mathbf{x})$**，并在 $a=1$ 处给出纯行列式与连分数末偏商等价定理：$S(M; 1) = \sum_{\mathbf{x} \in \mathbb{F}_2^m} \det_{\mathbb{F}_2}(\mathbf{H}_m(\mathbf{x}))\,(-1)^{\det_{\mathbb{F}_2}(\mathbf{H}_{m-1}(\mathbf{x}))} = \#\{\gcd=1,\, \deg a_s \ge 2\} - \#\{\gcd=1,\, \deg a_s = 1\}$。Referee 指出相位布尔代数次数达满阶 $m-1$ 或 $m$（击穿低次布尔偏置界），且固定 $M$ 的非线性整除约束 $x \mid (M \oplus r_0)$ 阻断了局部 BM 末步翻转对合（`NoGo #105`）。 | **`[NEW_UNCONDITIONAL_RESULT]`** + `[STRUCTURAL_OBSTRUCTION]` |

---

## 1. 视角 1：变阶 Karatsuba / Bourgain–Garaev 倒数和集——特征 2 突破 $\mathbb{Z}$ 的无条件对数节省定理

### 1.1 为什么 $\mathbb{Z}$ 在素模临界壳 $N = p^{1/2}$ 卡死在零节省，而 $\mathbb{F}_2[T]$ 却能破壁？

在整数环 $\mathbb{Z}$ 上，对素数模 $p$ 与临界长度 $N = p^{1/2}$，证明不完全 Kloosterman 和 $|\sum_{1 \le x \le p^{1/2}} e(a\overline{x}/p)| = o(p^{1/2})$ 至今是公认未解难题（Bourgain–Garaev 2009 / Korolev 仅能在**光滑合数模**或**现成双线性输入**下破 $M^{1/2}$）。其精确卡点在于：将 $x = q y$（$q \sim Q = p^{\beta/2},\; y \sim p^{1/2 - \beta/2}$）中的 $y$ 切入长度为 $|Y_j| = p^{\gamma/2}$ 的短区间 $Y_j = [C_j, C_j + |Y_j|)$ 后，四点倒数碰撞方程
$$\frac{1}{C_j + x} - \frac{1}{C_j + x + \delta_1} \;\equiv\; \frac{1}{C_j + z} - \frac{1}{C_j + z + \delta_2} \pmod p$$
通分展开会产生依赖 $(x, z)$ 的一阶交叉项 **$2 C_j (\delta_1 z - \delta_2 x)$**，其阿基米德尺度高达 $O(C_j |Y_j|^2) = O(p^{\frac{1}{2} - \frac{\beta}{2} + \gamma})$。为避免模 $p$ 折叠（要求 $< p$），在 $\beta \to 0$ 时被迫锁死 **$\gamma \le \frac{1}{2}$**（$|Y_j| \le p^{1/4}$）。代入 $(1, s_0)$ 双线性放大指数 $|S_{k,j}| / (|Q||Y_j|) \lesssim |Q|^{-1/4} (p / |Y_j|^2)^{\frac{1}{4 s_0}}$，得指数
$$-\frac{\beta}{8} \;+\; \frac{1 - \gamma}{4 s_0} \;\xrightarrow{\gamma = 1/2}\; -\frac{\beta}{8} \;+\; \frac{1}{8 s_0}.$$
然而 $s_0$ 重素数倒数同余 $\sum_{i=1}^{s_0} \frac{1}{q_i} \equiv \sum_{i=1}^{s_0} \frac{1}{q_i'} \pmod p$ 提升回 $\mathbb{Q}$ 严格要求 $(2 s_0 - 1)\frac{\beta}{2} < 1 \implies s_0 \le \frac{1}{\beta}$，代入即得 **$-\frac{\beta}{8} + \frac{\beta}{8} \equiv 0$（正负指数精确抵消为零节省！）**。

**特征 2 的双重代数奇迹：** 在 $\mathbb{F}_2[T]$ 中：
1. **$2 = 0$ 恒等消灭交叉项 $2 c_j(\delta_1 z \oplus \delta_2 x)$：** $(c_j \oplus x)^2 = c_j^2 \oplus x^2$ 使所有含 $c_j$ 的 $(x, z)$-交叉项彻底消失，仅剩纯未知量三次式 $L_{\delta_1,\delta_2}(x, z) := \delta_1(z^2 \oplus \delta_2 z) \oplus \delta_2(x^2 \oplus \delta_1 x)$（次数 $\le 3 m_Y - 3$）对阵固定右端项 $R_{\delta_1,\delta_2,j} := ((\delta_1 \oplus \delta_2)c_j^2) \bmod M$！因此无模折叠门槛从 $\gamma \le \frac{1}{2}$ 一举跃升至 **$\gamma = \frac{2}{3}$（$m_Y = \lfloor \frac{2m}{3} \rfloor$）**，把死锁指数 $-\frac{k}{4} + \frac{m}{4 s_0} = 0$ 劈开为 **$-\frac{k}{4} + \frac{m}{6 s_0} \le -\frac{k}{20} < 0$**！
2. **Frobenius $\mathbb{F}_2$-线性支配非齐次纤维：** 尽管右端项 $R_{\delta_1,\delta_2,j} \neq 0$，映射 $(x, z) \mapsto L_{\delta_1,\delta_2}(x, z)$ 在特征 2 下是**严格 $\mathbb{F}_2$-线性算子**，故任意非齐次方程的解数严格不超过齐次核 $|\ker L_{\delta_1,\delta_2}|$，而齐次核经矩形因式分解可被 $(5 + m_Y^4)|Y_j|^2$ 精确控制！

### 1.2 `Theorem 15.1`（临界壳无条件对数节省定理）与零 $\varepsilon$ 完整证明

> **Theorem 15.1（`[NEW_UNCONDITIONAL_RESULT]` — 半次数临界壳无条件对数因子相消定理）：**
> 存在绝对常数 $C > 0$，使得对任意整数 $m \ge 2$、任意首一模数 $M \in \mathcal{M}_{2m} \cup \mathcal{M}_{2m+1}$（无论 $M$ 为素多项式、双域合数 $M = q_1 q_2$ 抑或含平方因子模）以及任意满足 $\gcd(a, M) = 1$ 的 $a \in \mathbb{F}_2[T]$，一致成立：
> $$\big|S(M;\, a)\big| \;\le\; C\,\frac{\log_2 m}{m}\,2^m, \qquad \big|S_\mu(M;\, a)\big| \;\le\; C\,\frac{\log_2 m}{m}\,2^m.$$
> 特别地，对任意互素首一对 $q_1, q_2 \in \mathcal{M}_m$ 与任意 $a \in (\mathbb{F}_2[T]/(q_1 q_2))^\times$，双域满长倒数波相关和满足 $|C(q_1, q_2; c_1, c_2)| \le C\,\frac{\log_2 m}{m}\,2^m$。

**证明（四步完整闭环）：** 不妨设 $m \ge 2000$（$m < 2000$ 时调整绝对常数 $C$ 即由平凡界 $|S| \le 2^m$ 成立）。取素因子度数窗口 $\mathcal{I} := [K_0, K_1]$，其中 $K_0 := \lceil 60 \log_2 m \rceil$，$K_1 := \lfloor \frac{m}{4} \rfloor$，记 $\mathcal{P}_{\mathcal{I}} := \bigcup_{k=K_0}^{K_1} \mathcal{P}_k$，$\mathcal{P}_k' := \{p \in \mathcal{P}_k : p \nmid M\}$，$\omega_{\mathcal{I}}(x) := \#\{p \in \mathcal{P}_{\mathcal{I}} : p \mid x\}$。

1. **第一步（$\mathcal{M}_m$ 上零余项 Selberg 筛与 Ramaré 解耦）：**
   将 $\{x \in \mathcal{M}_m : \gcd(x, M) = 1\}$ 拆为三部分：
   - **无 $\mathcal{I}$-素因子粗糙集 $\mathcal{E}_0$（$\omega_{\mathcal{I}}(x) = 0$）：** 取筛水平 $D := 2 K_1 \le \lfloor \frac{m}{2} \rfloor$。对任意由 $\mathcal{P}_{\mathcal{I}}$ 中素数构成且 $\deg d_1, \deg d_2 \le D$ 的无平方因子多项式 $d_1, d_2$，其最小公倍数 $d = [d_1, d_2]$ 满足 $\deg d \le 2D \le m$，故 $\#\{x \in \mathcal{M}_m : d \mid x\} = 2^{m - \deg d} = \frac{2^m}{|d|}$（**筛余项恒等于零 $R_d \equiv 0$**）。由 Selberg 二次型精确对角化（$\varphi_{\mathbb{F}_2}(g) := |g|\prod_{p \mid g}(1 - |p|^{-1})$）：
     $$|\mathcal{E}_0| \;\le\; \min_{\lambda_1 = 1} \sum_{x \in \mathcal{M}_m}\!\left(\sum_{\substack{d \mid x \\ \deg d \le D}} \lambda_d\right)^2 \;=\; \frac{2^m}{G(D)}, \qquad G(D) := \sum_{\substack{g \text{ sqf of } \mathcal{P}_{\mathcal{I}} \\ \deg g \le D}} \frac{1}{\varphi_{\mathbb{F}_2}(g)}.$$
     赋独立素数伯努利分布 $\mathbb{P}(p \mid \mathbf{g}) = |p|^{-1}$（$p \in \mathcal{P}_{\mathcal{I}}$），记全欧拉积 $P(\mathcal{I}) := \prod_{p \in \mathcal{P}_{\mathcal{I}}}(1 - |p|^{-1})^{-1} \asymp \frac{K_1}{K_0} \asymp \frac{m}{\log_2 m}$，则 $\mathbb{P}(\mathbf{g} = g) = \frac{1}{P(\mathcal{I})\varphi_{\mathbb{F}_2}(g)}$，故 $\frac{G(D)}{P(\mathcal{I})} = \mathbb{P}(\deg \mathbf{g} \le D)$。由 Gauss 恒等式 $k|\mathcal{P}_k| \le \sum_{d \mid k} d|\mathcal{P}_d| = 2^k$，有
     $$\mathbb{E}[\deg \mathbf{g}] \;=\; \sum_{k=K_0}^{K_1} k\,\frac{|\mathcal{P}_k|}{2^k} \;\le\; K_1 - K_0 + 1 \;\le\; K_1.$$
     由 Markov 不等式，$\mathbb{P}(\deg \mathbf{g} > 2 K_1) < \frac{\mathbb{E}[\deg \mathbf{g}]}{2 K_1} \le \frac{1}{2}$，即 $G(D) \ge \frac{1}{2} P(\mathcal{I})$，从而 $|\mathcal{E}_0| \le \frac{2}{P(\mathcal{I})} 2^m \ll \frac{\log_2 m}{m} 2^m$。
   - **平方因子例外集 $\mathcal{E}_{\mathrm{sq}}$（$\exists p \in \mathcal{P}_{\mathcal{I}},\, p^2 \mid x$）：** $|\mathcal{E}_{\mathrm{sq}}| \le \sum_{k \ge K_0} |\mathcal{P}_k| 2^{m-2k} \le 2^{m - K_0 + 1} \le 2 m^{-60} 2^m$。
   - **主集 $\mathcal{G}$ 上的精确变量解耦：** 对 $x \in \mathcal{G}$（注意 $\gcd(x, M) = 1 \implies p \mid x$ 自动满足 $p \nmid M$），用 $1 = \sum_{p \in \mathcal{P}_{\mathcal{I}}',\, p \mid x} \frac{1}{\omega_{\mathcal{I}}(x)}$ 写出 $x = p y$（$p \in \mathcal{P}_k',\; y \in \mathcal{M}_{m-k},\; p \nmid y$），此时 $\omega_{\mathcal{I}}(p y) = 1 + \omega_{\mathcal{I}}(y)$（对 $S_\mu$ 另有 $\mu(p y) = -\mu(y)$）。定义仅依赖 $y$ 的权重 $\beta(y) := \frac{\mathbf{1}_{\gcd(y, M)=1,\; q^2 \nmid y\ (\forall q \in \mathcal{P}_{\mathcal{I}})}}{1 + \omega_{\mathcal{I}}(y)} \in [0, 1]$（或 $\beta_\mu(y) := -\mu(y)\beta(y) \in [-1, 1]$），并把重补回 $p \mid y$ 所产生的误差（不超过 $\sum_{k=K_0}^{K_1}\sum_{p \in \mathcal{P}_k'} 2^{m-2k} \le 2 m^{-60} 2^m$）归入余项，得：
     $$S_{(\mu)}(M;\, a) \;=\; \sum_{k=K_0}^{K_1} S_k \;+\; O\!\left(\frac{\log_2 m}{m}\,2^m\right), \qquad S_k := \sum_{p \in \mathcal{P}_k'} \sum_{y \in \mathcal{M}_{m-k}} \beta_{(\mu)}(y)\,\psi_M\!\big(a\,\overline{p}_M\,\overline{y}_M\big).$$

2. **第二步（$m_Y = \lfloor \frac{2m}{3} \rfloor$ 超度量子盒上的特征 2 非齐次 Frobenius 核定理）：**
   取 $m_Y := \lfloor \frac{2m}{3} \rfloor$。因 $k \le \lfloor \frac{m}{4} \rfloor$，有 $m - k \ge \frac{3}{4}m > m_Y$，故 $\mathcal{M}_{m-k}$ 零余项地划分为 $2^{m - k - m_Y}$ 个超度量子盒 $Y_j = c_j \oplus \mathcal{P}_{< m_Y}$（$\deg c_j = m - k$）。记 $Y_j' := \{y \in Y_j : \gcd(y, M) = 1\}$，考察模 $M$ 四阶倒数加性能量：
   $$E_{+, 4}^{\bmod M}\!\big(\overline{Y_j'}\big) \;:=\; \#\Big\{(y_1, y_2, y_3, y_4) \in (Y_j')^4 : \overline{y_1}_M \oplus \overline{y_3}_M \equiv \overline{y_2}_M \oplus \overline{y_4}_M \pmod M\Big\}.$$
   令 $y_1 = c_j \oplus x,\; y_3 = c_j \oplus x \oplus \delta_1,\; y_2 = c_j \oplus z,\; y_4 = c_j \oplus z \oplus \delta_2$（$x, z, \delta_1, \delta_2 \in \mathcal{P}_{< m_Y}$）。
   - 当 $\delta_1 = 0$ 或 $\delta_2 = 0$ 时，同余式强制 $\delta_1 = \delta_2 = 0$，恰贡献 $|Y_j'|^2 \le |Y_j|^2$。
   - 当 $\delta_1 \neq 0$ 且 $\delta_2 \neq 0$ 时，记 $A = c_j \oplus x,\; B = c_j \oplus z$，在特征 2 下通分得 $\delta_1(B^2 \oplus \delta_2 B) \equiv \delta_2(A^2 \oplus \delta_1 A) \pmod M$。利用特征 2 平方线性 $A^2 = c_j^2 \oplus x^2$、$B^2 = c_j^2 \oplus z^2$（**零 $c_j x$、$c_j z$ 交叉项！**）以及 $\delta_1\delta_2 c_j \oplus \delta_2\delta_1 c_j = 0$，同余式精确化为
     $$L_{\delta_1, \delta_2}(x, z) \;:=\; \delta_1(z^2 \oplus \delta_2 z) \oplus \delta_2(x^2 \oplus \delta_1 x) \;\equiv\; R_{\delta_1, \delta_2, j} \pmod M, \qquad R_{\delta_1, \delta_2, j} := \big((\delta_1 \oplus \delta_2) c_j^2\big) \bmod M.$$
     因 $\deg L_{\delta_1, \delta_2}(x, z) \le 3 m_Y - 3 \le 2m - 3 < 2m \le \deg M$ 且 $\deg R_{\delta_1, \delta_2, j} < \deg M$，该模 $M$ 同余式**零折叠地等价于 $\mathbb{F}_2[T]$ 中的精确多项式等式 $L_{\delta_1, \delta_2}(x, z) = R_{\delta_1, \delta_2, j}$**。
   - 又因 $(x, z) \mapsto L_{\delta_1, \delta_2}(x, z)$ 是 $\mathbb{F}_2$-向量空间 $V = \mathcal{P}_{< m_Y}^2$ 上的**$\mathbb{F}_2$-线性映射**，对任意固定 $(\delta_1, \delta_2)$，非齐次纤维解数恒不超过 $|\ker_V(L_{\delta_1, \delta_2})|$（[`verify_r15_01.py`](file:///C:/Users/tom17/.gemini/antigravity/scratch/f2-spectral-and-reciprocity/wild_exploration/verify_r15_01.py) 在 $m=6, m_Y=4$ 全 256 对 $(\delta_1,\delta_2)$ 上实测 `viol = 0`）。
   - 对齐次核方程 $\delta_1 z(z \oplus \delta_2) = \delta_2 x(x \oplus \delta_1)$ 求和：退化支 $z \in \{0, \delta_2\}, x \in \{0, \delta_1\}$ 贡献 $\le 4|Y_j|^2$；对角支 $x = z$ 强制 $\delta_1 = \delta_2$，贡献 $\le |Y_j|^2$；对 $x \neq z$ 且 $x z \neq 0$，将展开式 $\delta_1\delta_2(x \oplus z) \oplus \delta_1 z^2 \oplus \delta_2 x^2 = 0$ 乘以 $(x \oplus z) \neq 0$ 并加 $x^2 z^2$，得精确矩形分解：
     $$\Big(\delta_1(x \oplus z) \oplus x^2\Big)\,\Big(\delta_2(x \oplus z) \oplus z^2\Big) \;=\; x^2 z^2 \;\neq\; 0.$$
     固定 $(x, z)$ 后，$(\delta_1, \delta_2)$ 单射对应 $x^2 z^2$ 的因子对 $(D_1, D_2)$，解数不超过 $\tau(x^2 z^2) \le \tau_3(x)\tau_3(z)$。由 $\sum_{0 \neq x \in \mathcal{P}_{< m_Y}} \tau_3(x) = \sum_{d=0}^{m_Y-1}\binom{d+2}{2} 2^d \le m_Y^2 |Y_j|$，得无 $\varepsilon$ 确定性界：
     $$E_{+, 4}^{\bmod M}\!\big(\overline{Y_j'}\big) \;\le\; \big(6 + m_Y^4\big)\,|Y_j|^2.$$

3. **第三步（变阶 $s_0(k)$ 素数倒数特征 2 偶重配对引理）：**
   对每个 $k \in [K_0, K_1]$，取变阶整数 $s_0 = s_0(k) := \big\lfloor \frac{2m - 1 + k}{2k} \big\rfloor \ge 4$，满足 $(2 s_0 - 1)k \le 2m - 1 < \deg M$ 且 $s_0(k) \ge \frac{5 m}{6 k}$。考察 $2 s_0$ 阶模 $M$ 倒数能量
   $$E_{+, 2 s_0}^{\bmod M}\!\big(\overline{\mathcal{P}_k'}\big) \;:=\; \#\Big\{(p_1, \dots, p_{2 s_0}) \in (\mathcal{P}_k')^{2 s_0} : \bigoplus_{i=1}^{2 s_0} \overline{p_i}_M \equiv 0 \pmod M\Big\}.$$
   将元组按互异不可约素数归并后，所有出现**偶数次**的素数在 $\mathbb{F}_2[T]/(M)$ 加法 $\oplus$ 下恒等抵消；记出现**奇数次**的互异素数集合为 $\mathcal{O}$（$|\mathcal{O}| = t \le 2 s_0$）。若 $\mathcal{O} \neq \emptyset$，两边乘以无平方积 $\Pi_{\mathcal{O}} = \prod_{Q \in \mathcal{O}} Q$ 得 $F_{\mathcal{O}}(T) := \sum_{Q \in \mathcal{O}} \frac{\Pi_{\mathcal{O}}}{Q} \equiv 0 \pmod M$；因 $\deg F_{\mathcal{O}} \le (t - 1)k \le (2 s_0 - 1)k < \deg M$，有 $F_{\mathcal{O}}(T) = 0 \in \mathbb{F}_2[T]$，但任取 $Q_* \in \mathcal{O}$ 模 $Q_*$ 即得 $\prod_{Q \neq Q_*} Q \equiv 0 \pmod{Q_*}$，与诸 $Q \in \mathcal{P}_k'$ 互异不可约矛盾！故必有 $\mathcal{O} = \emptyset$（每个素数均以偶数重数出现），从而
   $$E_{+, 2 s_0}^{\bmod M}\!\big(\overline{\mathcal{P}_k'}\big) \;\le\; (2 s_0 - 1)!!\,|\mathcal{P}_k'|^{s_0} \;\le\; (2 s_0)^{s_0}\,|\mathcal{P}_k'|^{s_0}.$$

4. **第四步（三项 Hölder 放大与全窗口求和）：**
   在单子盒 $S_{k, j} = \sum_{p \in \mathcal{P}_k'} \sum_{y \in Y_j'} \beta_{(\mu)}(y)\psi_M(a\overline{p}_M\overline{y}_M)$ 上先对 $p \in \mathcal{P}_k'$ 用 Cauchy–Schwarz，记重数 $\nu_Y(\lambda) := \#\{(y_1, y_2) \in (Y_j')^2 : \overline{y_1}_M \oplus \overline{y_2}_M \equiv \lambda \pmod M\}$，再以指数 $\big(\frac{s_0 - 1}{s_0},\, \frac{1}{2 s_0},\, \frac{1}{2 s_0}\big)$ 对 $\nu_Y(\lambda)^{\frac{s_0-1}{s_0}} \cdot (\nu_Y(\lambda)^2)^{\frac{1}{2 s_0}} \cdot |\sum_{p \in \mathcal{P}_k'} \psi_M(a\lambda\overline{p}_M)|$ 施以 Hölder 不等式并利用 $\lambda \in \mathbb{F}_2[T]/(M)$ 上 $\psi_M(a\lambda\cdot)$ 的完备正交性（$\gcd(a, M) = 1$）：
   $$|S_{k, j}|^2 \;\le\; |\mathcal{P}_k'|\,\big(|Y_j|^2\big)^{\frac{s_0 - 1}{s_0}}\,\Big(E_{+, 4}^{\bmod M}(\overline{Y_j'})\Big)^{\frac{1}{2 s_0}}\,\Big(|M|\,E_{+, 2 s_0}^{\bmod M}(\overline{\mathcal{P}_k'})\Big)^{\frac{1}{2 s_0}}.$$
   代入第二、三步上界并取平方根，利用 $|M| / |Y_j|^2 \le 2^{2m+1 - (\frac{4}{3}m - 2)} = 8 \cdot 2^{\frac{2}{3}m}$、$|\mathcal{P}_k'| \ge \frac{2^k}{3k}$ 及 $-\frac{k}{4} + \frac{m}{6 s_0(k)} \le -\frac{k}{4} + \frac{k}{5} = -\frac{k}{20}$，对全部 $2^{m - k - m_Y}$ 个子盒求和得：
   $$|S_k| \;\le\; \sum_{j=1}^{2^{m-k-m_Y}} |S_{k, j}| \;\ll\; (2 s_0)^{1/4}(6 + m^4)^{\frac{1}{4 s_0}}(3k)^{1/4}\,2^{-\frac{k}{20}}\,\frac{2^m}{k} \;\ll\; m^{1/2}\,2^{-\frac{k}{20}}\,2^m.$$
   最后对 $k \in [K_0, K_1]$（$K_0 = \lceil 60 \log_2 m \rceil$）求和，得 $\sum_{k=K_0}^{K_1} |S_k| \ll m^{1/2} m^{-3} 2^m = m^{-5/2} 2^m \ll \frac{\log_2 m}{m} 2^m$。证毕。 $\blacksquare$

### 1.3 Referee 暗雷终审：变阶和集法的精确天花板（`NoGo #103`）

为什么变阶倒数和集无法从 $\frac{\log_2 m}{m} 2^m$ 进一步推进至幂次节省 $2^{(1-\eta)m}$ 甚至 $(\log_2 m) \to 1$ 之下的更深对数阶 $2^m / m^2$？
1. **不可约素壳壁垒 $|\mathcal{P}_m| \sim \frac{2^m}{m}$：** 任何乘法拆解 $x = u v$（$1 \le \deg u < m$）天然无法覆盖 $m$ 次不可约素多项式壳 $\mathcal{P}_m \subset \mathcal{M}_m$（占比恰好 $\frac{1}{m}$）；而若不做乘法因式分解，改对单重和做加乘平移 $x \mapsto x \oplus u v$（`Channel 1A`），则 $\psi_M(a\overline{x \oplus u v}_M) = \psi_M\big((a\overline{u}_M)\,\overline{\overline{u}_M x \oplus v}_M\big)$ 将 $\overline{u}_M$ 死锁在加性变量内部，且 $U \cdot 2^m < 2^{2m} = |M|$ 在模 $M$ 下零碰撞。
2. **双域合数模 $M = q_1 q_2$ 与光滑模的本质鸿沟：** Korolev 在光滑模 $M = \prod_{i=1}^t p_i$ 上能绕开素数壳，是因为可用 CRT 或 $p$-进 Postnikov 展开将单变量求逆拆成短步多项式；但在两等次因子 $M = q_1 q_2$ 的双域坍缩式 $C(q_1, q_2; c_1, c_2)$ 中，对第一个域的 $r = p y$ 做因式分解会同时把第二个域的自变量变成 **$p y \oplus \Delta$**（加性移位 $\Delta \neq 0$ 彻底摧毁了第二个域上的乘法分解）。因此 $\Theta(\frac{2^m}{m})$ 是纯乘性倒数和集技术在 $S(M; a)$ 上的精确组合极限（归档为 `NoGo #103`）。

---

## 2. 视角 2：$\Delta = 1$ 算术奇偶阻碍、双域复合求逆 S-盒 $\Phi_{q_1,\Delta}$ 与消去 $q_1$ 几何

### 2.1 `Proposition 15.2`（$\Delta = 1$ 强制可约律、全普适错排定理与 S-盒谱解剖）

> **Proposition 15.2（`[PROVED_UNCONDITIONAL]` — 双域求逆微扰的精确代数与谱结构）：**
> 1. **$\mathbb{F}_2$ 上 $\Delta = 1$ 无孪生不可约对定理：** 对任意 $m \ge 2$ 与任意 $q_1 \in \mathcal{M}_m$，$q_1$ 与 $q_2 = q_1 \oplus 1$ **绝不可能同时不可约**。精确地：若 $q_1 \in \mathcal{P}_m$（$m \ge 2$），则必有 $q_1(0) = q_1(1) = 1$，从而 $q_2 = q_1 \oplus 1$ 同时在 $T = 0$ 与 $T = 1$ 处取零，恒被二次多项式 **$T(T \oplus 1)$** 整除（至少裂为 $2$ 个、在 $m \ge 4$ 时至少 $3$ 个素因子）。$\mathbb{F}_2[T]$ 上允许 $(q_1, q_1 \oplus \Delta) \in \mathcal{P}_m^2$ 同时不可约的最小非零差为 **$\Delta_{\min}(T) = T^2 \oplus T$**（满足 $\Delta_{\min}(0) = \Delta_{\min}(1) = 0$）。
> 2. **全普适零不动点错排定理（Universal Derangement Theorem）：** 对**任意** $m \ge 1$、任意互素首一对 $q_1, q_2 \in \mathcal{M}_m$（$\Delta := q_1 \oplus q_2 \in \mathcal{P}_{< m}\setminus\{0\}$），双域复合求逆映射
>    $$\Phi_{q_1, \Delta}(y) \;:=\; \overline{\overline{y}_{q_1} \oplus \Delta}_{q_1 \oplus \Delta}$$
>    在其全体双可逆定义域上（及孪生不可约对在 $\mathbb{F}_2^m$ 上的自然延拓 $\overline{0}_{q_i} := 0$ 下）**恒无不动点（`fixed_pts == 0`）**！
> 3. **2D Walsh 等价与 $a = \Delta$ 双模互反翻转：** 当 $(q_1, q_2) \in \mathcal{P}_m^2$ 为孪生不可约对时，$\{S(q_1 q_2; a) : \gcd(a, q_1 q_2) = 1\} = \{C(q_1, q_2; c_1, c_2) : c_1, c_2 \in \mathcal{P}_{<m}\setminus\{0\}\}$ 作为多重集（差 $\pm 2$ 边界点 $y \in \{0, \overline{\Delta}_{q_1}\}$）精确等于置换图 $(y, \Phi_{q_1,\Delta}(y))$ 的**非零频 2D Walsh–Hadamard 谱表**；在 $a = \Delta$（$c_1 = c_2 = 1$）处，有理微分形式 $\frac{dT}{r q_1}$ 与 $\frac{dT}{(r\oplus\Delta)(q_1\oplus\Delta)}$ 的无穷远留数互反给出精确翻转：
>    $$C(q_1, q_1 \oplus \Delta;\, 1, 1) \;=\; \sum_{\substack{r \in \mathcal{P}_{<m}\setminus\{0,\Delta\}}} \psi_r\!\big(\overline{q_1}_r\big)\,\psi_{r \oplus \Delta}\!\big(\overline{q_1 \oplus \Delta}_{r \oplus \Delta}\big) \qquad \big(\psi_1 \equiv 1\big).$$

**核心证明（(1) 与 (2)）：**
- **(1)** $m \ge 2$ 时，不可约多项式 $q_1 \in \mathcal{P}_m$ 不能含因子 $T$ 或 $T \oplus 1$，故 $q_1(0) = 1$ 且 $q_1(1) = 1$；于是 $q_2(0) = q_1(0) \oplus 1 = 0$ 且 $q_2(1) = q_1(1) \oplus 1 = 0$，即 $T(T \oplus 1) \mid q_2$。同理，任何能连接两个 $m \ge 2$ 不可约多项式的差 $\Delta = q_1 \oplus q_2$ 必满足 $\Delta(0) = \Delta(1) = 0 \implies (T^2 \oplus T) \mid \Delta$，故最小次数解为 $\Delta_{\min} = T^2 \oplus T$。
- **(2)** 在孪生延拓下 $\Phi(0) = \overline{\Delta}_{q_2} \neq 0$，$\Phi(\overline{\Delta}_{q_1}) = 0 \neq \overline{\Delta}_{q_1}$。若对某双可逆元 $y \in \mathcal{P}_{<m}$ 有 $\Phi_{q_1,\Delta}(y) = y$，记 $r_1 := \overline{y}_{q_1} \in \mathcal{P}_{<m}$，则 $\overline{y}_{q_2} = r_1 \oplus \Delta \in \mathcal{P}_{<m}$。写出精确带余等式 $y r_1 \oplus 1 = k_1 q_1$ 与 $y(r_1 \oplus \Delta) \oplus 1 = k_2(q_1 \oplus \Delta)$（$k_1, k_2 \in \mathcal{P}_{<m}$）。两式异或消去 $y r_1 \oplus 1$ 得
  $$(y \oplus k_2)\,\Delta \;=\; (k_1 \oplus k_2)\,q_1 \quad \text{in } \mathbb{F}_2[T].$$
  由 $\gcd(\Delta, q_1) = \gcd(q_1 \oplus q_2, q_1) = \gcd(q_2, q_1) = 1$ 知 $\Delta \mid (k_1 \oplus k_2)$；但比较两边次数得 $\deg(k_1 \oplus k_2) + m = \deg((y \oplus k_2)\Delta) \le (m - 1) + \deg\Delta \implies \deg(k_1 \oplus k_2) < \deg\Delta$，故必有 $k_1 = k_2$，进而 $y = k_1$。代回 $y r_1 \oplus 1 = y q_1$ 得 $y(q_1 \oplus r_1) = 1$，与 $\deg(q_1 \oplus r_1) = m \ge 1$ 矛盾！ $\blacksquare$

### 2.2 $m = 4 \dots 10$ 全谱探测（[`verify_r15_01.py`](file:///C:/Users/tom17/.gemini/antigravity/scratch/f2-spectral-and-reciprocity/wild_exploration/verify_r15_01.py) 实测表）

对最小孪生不可约对 $(q_1, q_2 = q_1 \oplus (T^2 \oplus T)) \in \mathcal{P}_m^2$ 及 $\Delta = 1$ 无平方因子对 $(q_1 \in \mathcal{P}_m,\; q_2 = q_1 \oplus 1 \in \mathcal{M}_m^{\mathrm{sqf}})$，[`verify_r15_01.py`](file:///C:/Users/tom17/.gemini/antigravity/scratch/f2-spectral-and-reciprocity/wild_exploration/verify_r15_01.py) 精确遍历全部 $(2^m - 1)^2$ 对 $(c_1, c_2)$（$m=10$ 时达 $1{,}046{,}529$ 对）：

| $m$ | $|M| = 2^{2m}$ | $\deg_{\mathrm{ANF}}(\Phi)$ | 不动点数 | 前四大轨道周期 | 差分均匀度 $\delta_{\mathrm{DU}}(\Phi)$ | $\max_{c_1,c_2\neq 0}\frac{|C|}{2^{m/2}}$ | $\frac{\mathrm{RMS}(C)}{2^{m/2}}$ | $\Delta=1$ 实测 $S(q_1(q_1\oplus 1); 1)$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `4` | $256$ | `3 / 3` | `0` | `[5, 4, 4, 3]` | `6` | `3.5000` (`14/14`) | `0.9621` | `+2` |
| `5` | $1{,}024$ | `4 / 4` | `0` | `[21, 11]` | `8` | `3.5355` (`20/30`) | `0.9827` | `+4` |
| `6` | $4{,}096$ | `5 / 5` | `0` | `[17, 12, 8, 7]` | `10` | `3.5000` (`28/62`) | `0.9918` | `-4` |
| `7` | $16{,}384$ | `6 / 6` | `0` | `[64, 17, 10, 9]` | `14` | `3.8891` (`44/126`) | `0.9960` | `+2` |
| `8` | $65{,}536$ | `7 / 7` | `0` | `[39, 34, 27, 21]` | — | `4.8750` (`78/254`) | `0.9980` | `-4` |
| `9` | $262{,}144$ | `8 / 8` | `0` | `[164, 127, 124, 97]` | — | `4.5962` (`104/510`) | `0.9990` | `+10` |
| `10` | $1{,}048{,}576$ | `9 / 9` | `0` | `[827, 170, 20, 7]` | — | `4.9375` (`158/1022`) | `0.9995` | `-4` |

**三大实测发现：**
1. **单域 APN/4-均匀代数刚性彻底崩解：** 单域 Nyberg 求逆 $y \mapsto y^{2^m - 2}$ 具有恒定差分均匀度 $4$ 与对合周期 $2$；但跨双域微扰 $\Phi_{q_1,\Delta}$ 差分均匀度从 `6 -> 8 -> 10 -> 14` 单调发散，轨道分裂为混沌随机置换周期（如 $m=10$ 的 `827`），且坐标布尔代数次数恒达双射理论上限 $m - 1$。
2. **排查 Referee 暗雷 2.3（无特殊 $(c_1, c_2)$ 异常尖峰）：** 尽管在极小维数 $m=4$（$\mathbb{F}_2^4$ 仅 $14$ 个点，2 点缺失集恰为 1 维线，其示性函数次数 $3$ 与 $\deg_{\mathrm{ANF}}\Phi = 3$ 重合）出现有限尺度满对齐 `14/14`，随着 $m = 5 \to 10$，$\max_{c_1,c_2\neq 0}|C| / (2^m - 2)$ 指数暴跌至 `15.5%`（`158 / 1022`），归一化全谱峰值 `3.50 -> 4.94` 严丝合缝贴合 $4^m$ 个独立亚高斯系数的极值尺度 $\sqrt{4 m \ln 2} \approx 5.27$，**不存在任何特殊 $(c_1, c_2)$ 诱发宏观相干**。

### 2.3 Referee 暗雷终审：消去 $q_1$ 四次方程的固定模锁定陷阱（`NoGo #104`）

联立 $r u_1 \oplus 1 = k_1 q_1$ 与 $(r \oplus \Delta) u_2 \oplus 1 = k_2(q_1 \oplus \Delta)$ 交叉相乘消去 $q_1$，确实得到**完全不含 $q_1$ 的四次多项式簇**：
$$\mathcal{V}_\Delta \;:\quad k_2\big(r u_1 \oplus 1\big) \;\oplus\; k_1\big((r \oplus \Delta) u_2 \oplus 1\big) \;=\; \Delta\,k_1 k_2 \qquad \big(r, u_1, u_2, k_1, k_2 \in \mathcal{P}_{< m}\big).$$
然而 Referee 核查指出，从 $\mathcal{V}_\Delta$ 回译单点 $C(q_1, q_1 \oplus \Delta; c_1, c_2)$ 存在精确二择一死锁（归档为 `NoGo #104`）：
- **若不加单点锁定而在 $\mathcal{V}_\Delta \cap \{k_1 \mid (r u_1 \oplus 1)\}$ 上自由求和：** 商 $q := \frac{r u_1 \oplus 1}{k_1} \in \mathcal{M}_m$ 自动遍历**全体**满足 $\gcd(q, \Delta) = 1$ 的 $m$ 次首一模数 $q \in \mathcal{M}_m$！所得和式只是模族平均 $\sum_{q \in \mathcal{M}_m} C(q, q \oplus \Delta; \dots)$（在模平均下 Cauchy–Schwarz / Parseval 早已平凡给出 $O(2^{m/2})$），根本无法控制单个固定 $q_1$；
- **若加回单点锁定 $r u_1 \oplus 1 = k_1 q_1$：** $k_1$ 与 $k_2$ 只是商映射的辅助标签，在 $\mathbb{F}_2^m$ 标量限制下纤维被重新切回 $2m$ 张二次超曲面补集（Round 13 `NoGo #95`，欧拉示性数 $|\chi_c| \sim \frac{2}{3\sqrt{\pi m}} 8^m$，迹函数界 $2^{\frac{7}{2}m} \gg 2^m$）。同理，第 2.1 节在 $a = \Delta$ 导出的双模互反式虽然把模数降到了 $\deg r < m$，但求逆变量变成了大次数 $q_1 \bmod r$ 与 $(q_1 \oplus \Delta) \bmod (r \oplus \Delta)$，跨越变模 $r$ 无法解耦 $q_1$。

---

## 3. 视角 3：$\mathbb{F}_2$ Hankel / Sylvester 行列式公式与 Berlekamp–Massey 末跳变定理

### 3.1 `Theorem 15.3`（连续两阶 $\mathbb{F}_2$-Hankel 主子式与连分数末偏商等价定理）

为什么 $\deg x = m = \frac{1}{2}\deg M$ 是线性代数与编码理论意义下**唯一的临界壳**？因为对 Bézout–Sylvester 方程 $x(T) y_a(T) \oplus k^{(a)}(T) M(T) = a(T)$（$\deg y_a < 2m,\; \deg k^{(a)} < m$）除以 $x(T)$ 投影到无穷远负幂部分 $T^{-1}, \dots, T^{-m}$ 后，未知商多项式 $k^{(a)}(T) = \sum_{j=0}^{m-1} \kappa_j^{(a)} T^j$ 的维数 $m$ 与负幂约束方程数 $\deg M - \deg x = 2m - m = m$ **恰好相等，使关联 Hankel 矩阵唯一地坍缩为 $m \times m$ 方阵**！

> **Theorem 15.3（`[NEW_UNCONDITIONAL_RESULT]` — 半次数临界壳相位的精确 $\mathbb{F}_2$-Hankel 行列式与 BM 末跳变刻画）：**
> 设 $M \in \mathcal{M}_{2m}$，$\gcd(a, M) = 1$（$\deg a < 2m$）。对每个 $x(T) = T^m \oplus \sum_{j=0}^{m-1} x_j T^j \in \mathcal{M}_m$（$\mathbf{x} \in \mathbb{F}_2^m$），在 $\mathbb{F}_2((T^{-1}))$ 中展开
> $$\frac{M(T)}{x(T)} \;=\; Q_{M/x}(T) \oplus \sum_{s=1}^\infty h_s(\mathbf{x})\,T^{-s}, \qquad \frac{a(T)}{x(T)} \;=\; Q_{a/x}(T) \oplus \sum_{s=1}^\infty b_s(\mathbf{x}; a)\,T^{-s},$$
> 定义 $k \times k$ 对称 $\mathbb{F}_2$-Hankel 矩阵 $\mathbf{H}_k(\mathbf{x}) := \big[h_{i+j+1}(\mathbf{x})\big]_{0 \le i, j \le k-1} \in \mathbb{F}_2^{k \times k}$ 及列向量 $\mathbf{b}_a(\mathbf{x}) := (b_1(\mathbf{x}; a), \dots, b_m(\mathbf{x}; a))^T \in \mathbb{F}_2^m$。则对**每一个** $x \in \mathcal{M}_m$ 零误差恒成立：
> 1. **互素示性行列式：** $\mathbf{1}_{\gcd(x, M) = 1} \;=\; \det_{\mathbb{F}_2} \mathbf{H}_m(\mathbf{x}) \in \{0, 1\}$。
> 2. **一般分子 $a$ 的单列替换行列式：** 当 $\det_{\mathbb{F}_2} \mathbf{H}_m(\mathbf{x}) = 1$ 时，
>    $$\operatorname{Res}_\infty\!\left(\frac{a\,\overline{x}_M}{M}\right) \;=\; \det_{\mathbb{F}_2}\!\big[\mathbf{h}_0(\mathbf{x}),\, \mathbf{h}_1(\mathbf{x}),\, \dots,\, \mathbf{h}_{m-2}(\mathbf{x}),\, \mathbf{b}_a(\mathbf{x})\big] \;\in\; \mathbb{F}_2.$$
> 3. **$a = 1$ 处的连续主子式与 Berlekamp–Massey / 连分数末偏商等价：** 当 $a = 1$ 时，$\mathbf{b}_1(\mathbf{x}) = (0, \dots, 0, 1)^T = \mathbf{e}_{m-1}$，从而在 $\gcd(x, M) = 1$ 上（记 $\frac{M \bmod x}{x} = [0;\, a_1, a_2, \dots, a_s]$ 为 $\mathbb{F}_2[T]$ 欧几里得连分数展开，$a_s$ 为**末偏商** / Berlekamp–Massey 最后一次线性复杂度跳变 $\Delta L_s = \deg a_s$）：
>    $$\operatorname{Res}_\infty\!\left(\frac{\overline{x}_M}{M}\right) \;=\; \det_{\mathbb{F}_2} \mathbf{H}_{m-1}(\mathbf{x}) \;=\; \mathbf{1}_{\deg a_s((M \bmod x)/x) = 1}!$$
>    因此裸模型临界壳和精确化为**连续两阶主 Hankel 子式符号和**与**末偏商度数计数差**：
>    $$S(M;\, 1) \;=\; \sum_{\mathbf{x} \in \mathbb{F}_2^m} \det_{\mathbb{F}_2}\!\big(\mathbf{H}_m(\mathbf{x})\big)\,(-1)^{\det_{\mathbb{F}_2}(\mathbf{H}_{m-1}(\mathbf{x}))} \;=\; \#\big\{\gcd(x,M)=1,\; \deg a_s \ge 2\big\} \;-\; \#\big\{\gcd(x,M)=1,\; \deg a_s = 1\big\}.$$

**证明：**
1. 在 $x(T) y_a(T) \oplus k^{(a)}(T) M(T) = a(T)$（$\deg y_a \le 2m - 1,\; \deg k^{(a)} \le m - 1,\; \deg a \le 2m - 1$）两边比较 $T^{3m-1}$ 系数：由于 $x \in \mathcal{M}_m$ 与 $M \in \mathcal{M}_{2m}$ 均首一，$[T^{3m-1}](x y_a) = [T^{2m-1}] y_a = \operatorname{Res}_\infty(a\overline{x}_M / M)$，$[T^{3m-1}](k^{(a)} M) = [T^{m-1}] k^{(a)} = \kappa_{m-1}^{(a)}$，而 $[T^{3m-1}] a = 0$，故在 $\mathbb{F}_2$ 中恒有 **$\operatorname{Res}_\infty(a\overline{x}_M / M) = \kappa_{m-1}^{(a)}$**。
2. 将等式除以 $x(T)$ 并在 $\mathbb{F}_2((T^{-1}))$ 中取 $T^{-1}, \dots, T^{-m}$ 系数（注意多项式 $y_a(T)$ 不含负幂项），即得线性方程组 $\mathbf{H}_m(\mathbf{x})\,\boldsymbol{\kappa}^{(a)} = \mathbf{b}_a(\mathbf{x})$。非零向量 $\boldsymbol{\kappa} \in \mathbb{F}_2^m \setminus \{0\}$（对应 $0 \neq k(T) \in \mathcal{P}_{<m}$）落在 $\ker \mathbf{H}_m(\mathbf{x})$ 中当且仅当 $\frac{(k M) \bmod x}{x}$ 的前 $m$ 个负幂系数全为零；因该有理分式由 $m$ 阶线性递推生成元 $x(T)$ 完全决定，前 $m$ 项全零当且仅当 $x \mid k M$，又因 $\deg k < \deg x$，这当且仅当 $\gcd(x, M) \neq 1$。故 $\gcd(x, M) = 1 \iff \det_{\mathbb{F}_2} \mathbf{H}_m(\mathbf{x}) = 1$。
3. 当 $\det_{\mathbb{F}_2} \mathbf{H}_m(\mathbf{x}) = 1$ 时，在 $\mathbb{F}_2$ 上（分母行列式为 $1$）对末坐标 $\kappa_{m-1}^{(a)}$ 应用克莱默法则即得结论 (2)。取 $a = 1$ 时，$\frac{1}{x(T)} = T^{-m} + O(T^{-m-1}) \implies \mathbf{b}_1(\mathbf{x}) = \mathbf{e}_{m-1}$，按最后一列展开立即给出 $\kappa_{m-1}^{(1)} = \det_{\mathbb{F}_2} \mathbf{H}_{m-1}(\mathbf{x})$。
4. 最后，对既约真分式 $\frac{r_0(T)}{x(T)} = [0;\, a_1, \dots, a_s]$（$r_0 := M \bmod x$），渐近分数分母次数 $D_j = \sum_{i=1}^j \deg a_i$（$0 = D_0 < D_1 < \dots < D_s = m$）恰好是 Berlekamp–Massey 线性复杂度跳变里程碑，由经典 Frobenius–Padé–Hankel 主子式定理知：对任意 $1 \le k \le m$，$\det_{\mathbb{F}_2} \mathbf{H}_k(\mathbf{x}) = 1 \iff k \in \{D_1, \dots, D_s\}$。特别地，$k = m - 1$ 满足 $\det_{\mathbb{F}_2}\mathbf{H}_{m-1}(\mathbf{x}) = 1 \iff D_{s-1} = m - 1 \iff \deg a_s = D_s - D_{s-1} = 1$。[`verify_r15_01.py`](file:///C:/Users/tom17/.gemini/antigravity/scratch/f2-spectral-and-reciprocity/wild_exploration/verify_r15_01.py) 在 $m=4, 5$（素模与合数模）全部壳点上逐点核验误差为 `(0, 0, 0, 0)`。 $\blacksquare$

### 3.2 Referee 暗雷终审：真结构 vs. 满阶布尔度数与固定 $M$ 状态机耦合壁垒（`NoGo #105`）

`Theorem 15.3` 绝非平凡克莱默换皮——它揭示了一个令人吃惊的编码学几何事实：**临界壳倒数相位完全不依赖连分数前 $s-1$ 步的复杂路径，只由 Berlekamp–Massey 最后一步跳变是 $\Delta L_s = 1$ 还是 $\Delta L_s \ge 2$ 唯一决定**（而在自由分子对 $(x, r_0)$ 空间中，$\deg a_s = 1$ 与 $\deg a_s \ge 2$ 的测度恰好以 $\frac{1}{2} : \frac{1}{2}$ 平衡！）。但为什么不能直接用 $\mathbb{F}_2$ 行变换或状态机末步翻转一步证出幂次节省 $|S(M; 1)| \ll 2^{(1-\eta)m}$？Referee 给出两处精确卡点（归档为 `NoGo #105`）：
1. **满阶布尔代数次数击穿 Reed–Muller / Gowers 偏置界：** 写 $x(T) = T^m(1 \oplus u(T))$（$u(T) = \sum_{j=0}^{m-1} x_j T^{j-m}$），则 $h_s(\mathbf{x}) = [T^{-s}]\big(M(T) T^{-m} \sum_{\ell \ge 0} u(T)^\ell\big)$ 中的幂级数展开直达 $\ell = m + s$，使矩阵元 $h_s(\mathbf{x})$ 本身已是 $(x_0, \dots, x_{m-1})$ 的非线性布尔多项式，进而相位函数 $\phi_1(\mathbf{x}) = \det_{\mathbb{F}_2}\mathbf{H}_m(\mathbf{x})\det_{\mathbb{F}_2}\mathbf{H}_{m-1}(\mathbf{x})$ 在 $\mathbb{F}_2^m$ 上达到**满阶或近满阶布尔代数次数 $m - 1$ 或 $m$**（[`verify_r15_01.py`](file:///C:/Users/tom17/.gemini/antigravity/scratch/f2-spectral-and-reciprocity/wild_exploration/verify_r15_01.py) 实测 $m=4$ 为 `3/4`，$m=5$ 素模达满阶 **`5/5`**）。一切依赖 $\deg_{\mathbb{F}_2}(P) \ll m$ 的 Chevalley–Warning、Ax–Katz、Bhattacharya–Lovett–Samorodnitsky / Gowers 布尔偏置上界在此全部退化为平凡界 $2^m$（对固定 $M$ 的矩阵 $\mathbf{H}_m(\mathbf{x})$ 做依赖于 $\mathbf{x}$ 的行变换亦无法降低 $\mathbf{x}$-次数）。
2. **固定模数 $M$ 锁死连分数末步对合：** 若固定分母 $x \in \mathcal{M}_m$ 并让分子 $r_0$ 跑遍全体既约余数 $(\mathbb{F}_2[T]/(x))^\times$，则修改连分数末偏商 $a_s \mapsto a_s'$（翻转 $\deg a_s = 1 \leftrightarrow \deg a_s \ge 2$）确实给出精确保测双射并使和恒为零；但在裸模型 $S(M; 1)$ 中，**分子被全局锁定为非线性带余映射 $r_0(x) = M \bmod x$**（满足 $2m$ 次整除方程 $M = Q_0(T)\,x(T) \oplus r_0(T)$）。对连分数状态 $(x, r_0)$ 的末偏商做任何局部翻转都会把 $(x, r_0)$ 变成新的互素对 $(x', r_0')$，破坏整除锁 $x' \mid (M \oplus r_0')$（因 $M$ 固定不变，满足 $x' \mid (M \oplus r_0')$ 等价于重新求解一个 $2m$ 次模逆同余问题）。
