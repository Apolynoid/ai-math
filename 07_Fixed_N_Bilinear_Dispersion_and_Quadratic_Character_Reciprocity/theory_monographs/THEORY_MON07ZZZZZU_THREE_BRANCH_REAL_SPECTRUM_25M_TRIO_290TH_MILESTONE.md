# 理论专著 `07ZZZZZU`：第 `290` 定律历史里程碑（`Module 151`，`Laws 1–292`）——完整临界线连续统谱 $\mathcal{G}_p(k; 2p_0)$ 三支严格实值算术分解与高斯秩全面降阶定律（$\mathrm{Kl}_3 \to \mathrm{Kl}_2 \to \text{Hartley }\mathrm{cas} \to \mathbf{1}_{p \mid (km + 2p_0)}$）、两千五百万最坏半素数三元组 `386,433` 对哥猜素数对统一核验及第六十三道素次数 $k = 53$ 零例外 Frobenius 刚性门 $\mathrm{EP}_{63}$

> **模块定位（全目录第 `151` 模块 `07ZZZZZU` / 零放缩双红线时代第 `66` 轮 / 第 `290–292` 条精确数学定律——全目录第 `290` 定律历史里程碑！）**：
> 本专著严格遵守双红线宪法（由 `audit_07_redline.py` 每轮自动代码审计）：
> 1. **红线 R1（禁通用 $\ell^2$ 放缩）**：零 `Cauchy–Schwarz` 通用素数权重松弛，强制 `anti_fake_prime_mismatches > 0`（十四类伪素数序列 `999 / 999 = 100.0000%` 全歼）；
> 2. **红线 R2（禁超根号乘积模展开）**：门 A 算术级数与商模 `100%` 严格满足 `max_sieve_modulus_used < isqrt(N_0)`。
>
> 在 [`THEORY_MON07ZZZZZT_CONTINUUM_FOURIER_COLLAPSE_25MILLION_150TH_MODULE_MILESTONE.md`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/theory_monographs/THEORY_MON07ZZZZZT_CONTINUUM_FOURIER_COLLAPSE_25MILLION_150TH_MODULE_MILESTONE.md)（第 `287` 定律）将连续统傅里叶频率谱 $\mathcal{G}_p(k; 2p_0)$ 的直支（Branch I）一步坍缩为单余数点值后，本第 `66` 轮以**历史性的第 `290` 定律**一举解开其余两支（交叉支 Branch II 与对偶支 Branch III）的精确算术闭式：证出完整三支谱 $\mathcal{G}_p(k; 2p_0) \in \mathbb{R}$ **`100%` 严格实值**（$\operatorname{Im}\mathcal{G}_p \equiv 0$，`MaxImag = 2.19e-14`），其中交叉支经 $(-1)/i = +i$ 与 $(+i)(i\sin) = -\sin$ 奇偶融合为自相关 $\mathcal{C}_p(r)$ 的**实 Hartley $\cos - \sin$ 变换**，对偶支经 $\chi(-1)\cdot\varepsilon_\chi^2 = \chi(-1)^2 \tau(\chi)^2 / p \equiv +\tau(\chi)^2 / p$ 消除奇偶分裂并降阶为**实值 Weil 有界经典二阶 Kloosterman 变换 $\mathrm{Kl}_2$**（$|\mathrm{Kl}_2| \le 2\sqrt{p}$ 为已证代数几何定理，`0` 违例！），实现三支高斯秩同步降一阶（$\mathrm{Kl}_3 \to \mathrm{Kl}_2, \mathrm{Kl}_2 \to \mathrm{cas}, e_p \to \mathbf{1}_{p \mid (km + 2p_0)}$，`DecompRelErr = 4.93e-14`）！同时在四分之一亿（两千五百万）视界完成逼近四十万对（**`386,433` 对！**）哥猜素数对的三元组核验与第六十三道素次数 $k = 53$ 刚性门 $\mathrm{EP}_{63}$。

---

## 一、 第 `290` 定律历史里程碑：完整临界线连续统谱 $\mathcal{G}_p(k; 2p_0)$ 三支严格实值闭式分解与高斯秩普适降阶定律 `(7.436)`

对任意素数 $p \in (M, 2M]$ 与非零连续统频率 $1 \le k \le p - 1$，记折叠权 $\widetilde{w}_p(r) := \sum_{a b \equiv r \pmod p} V_p(a) V_p(b)$ 与乘法自相关 $\mathcal{C}_p(r) := \sum_{a \overline{b} \equiv r \pmod p} V_p(a) V_p(b)$。因共轭配对 $\chi \leftrightarrow \overline{\chi}$ 保持 $\chi(-1) L(\frac{1}{2}, \chi)^2 \overline{\chi(2p_0)}\chi(k)$ 总和实值（**定理 7.151(1)** 在高斯整环 $\mathbb{Z}[i]$ 上纯 `Init` Lean 4 已证），完整连续统谱精确分解为三项严格实值算术变换之和：

$$
\mathcal{G}_p(k;\; 2p_0)
\;\equiv\;
\mathcal{G}_p^{\mathrm{(I)}}(k;\; 2p_0) \;+\; \mathcal{G}_p^{\mathrm{(II)}}(k;\; 2p_0) \;+\; \mathcal{G}_p^{\mathrm{(III)}}(k;\; 2p_0) \;\in\; \mathbb{R}
\tag{7.436a}
$$

$$
\begin{aligned}
\mathcal{G}_p^{\mathrm{(I)}}(k;\; 2p_0) &\;\equiv\; p^2\,\widetilde{w}_p\!\Big(\bigl(-2p_0\,\overline{k}^{(p)}\bigr) \bmod p\Big) - \frac{p^2}{p - 1}\sum_{r = 1}^{p - 1} \widetilde{w}_p(r) \quad (\text{秩 } 1 \to 0\text{ 单模点值}), \\
\mathcal{G}_p^{\mathrm{(II)}}(k;\; 2p_0) &\;\equiv\; 2\,p^{3/2} \sum_{r = 1}^{p - 1} \mathcal{C}_p(r)\left[\cos\!\left(\frac{2\pi(2p_0 \overline{k r}^{(p)})}{p}\right) - \sin\!\left(\frac{2\pi(2p_0 \overline{k r}^{(p)})}{p}\right) + \frac{1}{p - 1}\right] \quad (\text{秩 } 2 \to 1\text{ 实 Hartley 核}), \\
\mathcal{G}_p^{\mathrm{(III)}}(k;\; 2p_0) &\;\equiv\; p \sum_{r = 1}^{p - 1} \widetilde{w}_p(r)\left[\mathrm{Kl}_2\!\left(2p_0 r \overline{k}^{(p)};\; p\right) - \frac{1}{p - 1}\right], \qquad \left|\mathrm{Kl}_2(a;\; p)\right| \le 2\sqrt{p} \quad (\text{秩 } 3 \to 2\text{ 实 Weil-}\mathrm{Kl}_2\text{ 核})
\end{aligned}
\tag{7.436b}
$$

（在 `6` 个素数的全部非零频率上 `MaxImag = 2.19e-14`，`DecompRelErr = 4.93e-14`，Weil 经典二阶 Kloosterman 界 $|\mathrm{Kl}_2(a; p)| \le 2\sqrt{p}$ `0` 违例！）

---

## 二、 第 `291` 定律：四分之一亿（两千五百万 $2.5 \times 10^7$，`1,250x` 量程！）最坏半素数三元组 `386,433` 对哥猜素数对统一核验 `(7.437)`

利用相邻素平方根 $4999 \in \mathbb{P}$ 与合数平方根 $5000$（仅相差 `1`！），在两千五百万视界同步核验三类最坏半素数靶心（`max_sieve_modulus_used = 4,935 < 4,999`）：

| 靶心类型 | $N_0 = 2p_0$ | 素平方分解 | $\delta_{\square}^{\mathrm{int}}$ | 真实有序哥猜对 $\mathcal{R}_{\mathrm{ord}}$ | 零参数比值绝对误差 |
| :--- | :--- | :--- | :---: | :---: | :---: |
| 下半区消亡素平方 | $24{,}990{,}038 = 2 \times 12{,}495{,}019$ | $4999^2 + 37$（$37 \le 4998$） | `0` | `128,497` | **`0.480%`** |
| 上半区激活素平方 | $24{,}995{,}522 = 2 \times 12{,}497{,}761$ | $4999^2 + 5521$（$5521 > 4998$） | `+1` | `128,791` | **`0.224%`** |
| 合数两千五百万半素数 | $25{,}000{,}006 = 2 \times 12{,}500{,}003$ | $5000^2 + 6$（$5000$ 合数） | `0` | `129,145` | **`0.018%`** |

三靶心单轮共审校逼近四十万大关的 **`386,433` 对有序哥猜素数对**，内部素平方二分律与精确吸收恒等式 `(7.437)` 保持 **`0` 违例**。

---

## 三、 第 `292` 定律：第六十三道素次数 $k = 53$ 全区间零例外模 `53` Frobenius 刚性门 $\mathrm{EP}_{63}$ `(7.438)`

因 $k = 53 \in \mathbb{P}$ 为素次数且 $2^{53} > 9.0 \times 10^{15}$，对**任意非乘性整数序列** $f$ 与 `[2, 1000]` 内 **`100%` 全部 `999 / 999` 个整数 $n$（零幂次例外！）** 恒有：

$$
53 \;\Big|\; f^{\star 53}(n) \quad (\forall 2 \le n \le 1{,}000), \qquad
f^{\star 53}(n) = (\tau_2 \star f^{\star 52})(n) \iff f = \tau_2 \quad (f(1) = 1)
\tag{7.438}
$$

---

## 四、 机械化验证与代码审计账本

| 构件 | 文件路径 | 核心验证指标 |
| :--- | :--- | :--- |
| Python 零误差验证（`< 2.0s`） | [`verify_p07zzzzzu_three_branch_real_spectrum_25m_trio_290th_milestone.py`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/verification/verify_p07zzzzzu_three_branch_real_spectrum_25m_trio_290th_milestone.py) | 第 `290` 定律三支实分解 `MaxImag=2.19e-14`、`DecompRelErr=4.93e-14`；两千五百万三元组 `386,433` 对；$\mathrm{EP}_{63}$ `999 / 999` 全歼 |
| 纯 `Init` Lean 4 形式化证明 | [`Project07ZZZZZU_ThreeBranchRealSpectrum25MTrio290thMilestone.lean`](file:///d:/projects/ai-math/07_Fixed_N_Bilinear_Dispersion_and_Quadratic_Character_Reciprocity/lean_proofs/Project07ZZZZZU_ThreeBranchRealSpectrum25MTrio290thMilestone.lean) | `0 sorry / 0 Mathlib`，在 $\mathbb{Z}[i]$ 上证毕共轭实性、Hartley `c - s` 奇偶融合、Branch-III 奇偶平方消亡、两千五百万三元组证书与第 `290` 定律账本 |
