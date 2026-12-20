# Devil's Advocate Line-by-Line Mathematical Audit Report (`AUDIT_R21_R22.md`)

**Scope:** Pre-publication referee audit of all proofs entering the third standalone paper (`paper_f2_critical_reciprocal_energy.tex`), covering the characteristic-$2$ decoupled-square reduction, the ramified prime-square $24 \cdot 2^{\frac{7}{3} m'}$ theorem, the balanced semiprime and inert prime Carlitz–Moore $2s$-shift / stratified Padé $\frac{7}{3} m$ theorem, the explicit zero-determinant UFD count $\binom{2 m' + 6}{8} 2^{2 m'}$, and the fourth-moment Parseval bridge.

---

## Executive Sign-Off Table (5 High-Risk Landmines)

| Landmine # | Audit Target | Verdict | Key Finding / In-Place Tightening |
| :---: | :--- | :---: | :--- |
| **1** | Ramified prime-square modulus $M = Q_0^2$: decoupled congruence, all 7 linear-dependence / $\delta = 0$ / non-coprime branches, $3\times 3$ Cartier determinant bijection, 3-shift kernel, and explicit constant `24` | **`SOLID`** | All 7 nonzero $\mathbb{F}_2$-linear dependencies $c_1 u \oplus c_2 \delta \oplus c_3 h = 0$ (including $\delta = 0 \implies Q_0 \mid u h(u \oplus h) \implies u h(u \oplus h) = 0$) collapse to the $3 N^2 - 2 N < 3 \cdot 2^{2 m'}$ diagonal quadruples; $\deg z < m' \le m = \deg Q_0$ forces $\gcd(z, Q_0) = 1$ for every nonzero difference $z$; for $m' \ge 4$, $(3 \cdot 2^{-4/3} + 10 \cdot 2^{-10/3} + 2^{13/3}) = 22.3414\ldots < 24$, and for $1 \le m' \le 3$, $2^{3 m'} \le 4 \cdot 2^{\frac{7}{3} m'} < 24 \cdot 2^{\frac{7}{3} m'}$. Zero hidden $m^{O(1)}$ or $2^{o(m)}$ factors. |
| **2** | Balanced semiprime ($M = q_1 q_2$) & inert prime ($M \in \mathcal{P}_{2m}$): zero-divisor safety in $\mathbb{F}_2[T]/(q_1 q_2)$, Carlitz–Moore $2s$-shift zero-wraparound degrees, and GCD-stratified Padé bound $N(d) < 6 \cdot 2^{m + d}$ | **`SOLID`** | Because $D_s = 2^{s-1} + 6 \ge 7$ ($\forall s \ge 1$), every polynomial inverted modulo $M$ ($\delta$, $u$, $v$, $T^4 \oplus T$ for $m \ge D_s + 4 \ge 11$, $c_{\mathbf{w}_*}$, $A_0$, $B_0$) is nonzero of degree $\le m - 4 < m = \deg q_1 = \deg q_2$, hence **strictly coprime to $M = q_1 q_2$** (a unit in $R$, never a zero-divisor!). Moreover, $A_0 \neq 0$ and $B_0 \neq 0$ because $\gamma \in R^\times$ forces $P_{\mathbf{w}_*} = 0 \iff Q_{\mathbf{w}_*} = 0$. We also supply a 10-line self-contained continued-fraction proof that $\mathcal{L}_{A_0, B_0} \cap (\mathcal{P}_{<m})^2 = \{c_1(q_j, r_j)\}$ with $\gcd(q_j, r_j) = 1$. |
| **3** | Explicit $s$-dependent constant in $E_{+,4}^{\bmod M}(\overline{\mathcal{M}_m'}) \ll_s 2^{(\frac{7}{3} + \frac{1}{6s}) m}$ and anti-blowup audit under optimal $s = s(m)$ | **`REPAIRED & SOLID`** | **Closed-form $s$-constant derived:** $E_{+,4}^{\bmod M}(\overline{\mathcal{M}_m'}) \le 2^{15 + \frac{5}{6}\cdot 2^s} \cdot 2^{(\frac{7}{3} + \frac{1}{6 s}) m}$ for **all** $m \ge 2$ and **all** $s \ge 1$ ($E_{M_2=0} < 2 m \cdot 2^{2m} < 4 \cdot 2^{\frac{7}{3} m}$ has zero $s$-dependence). **Subtle rounding bug caught & fixed:** choosing *floor* $s = \lfloor \frac{1}{2}\log_2 m \rfloor$ introduces a rounding remainder $\frac{m}{6s} - \frac{m}{3\log_2 m} = \Theta\!\left(\frac{m}{(\log_2 m)^2}\right) \gg 3\sqrt{m}$. Switching to **ceiling** $s = \lceil \frac{1}{2}\log_2 m \rceil$ ensures $s \ge \frac{1}{2}\log_2 m$ and $2^s < 2\sqrt{m}$, giving the **100% explicit bound $2^{15} \cdot 2^{\frac{7}{3} m + \frac{m}{3\log_2 m} + \frac{5}{3}\sqrt{m}}$** ($\forall m \ge 2$); furthermore, choosing $s = \lceil \log_2(m / (\log_2 m)^2) \rceil$ ($m \ge 16$) sharpens the leading subexponential term by a factor of $2$ to $2^{\frac{7}{3} m + \frac{m}{6\log_2 m} + O(m \log_2\log_2 m / (\log_2 m)^2)}$. |
| **4** | Zero-determinant locus $\mathcal{Z}_{D=0}(m')$: polynomial identity $D^2 = (u\delta h(u\oplus\delta\oplus h))'$, 3-way/4-way prime divisors in UFD 6-pair decomposition, and $\binom{2 m' + 6}{8} 2^{2 m'}$ count | **`SOLID`** | Extracting $g = \gcd(x_1, x_2, x_3, x_4) \in \mathcal{M}_\gamma$ first yields $y_i = x_i / g$ with $\gcd(y_1, y_2, y_3, y_4) = 1$, $y_1 \oplus y_2 \oplus y_3 \oplus y_4 = 0$, and $2 v_P(S) - 4 v_P(g) = \sum_{i=1}^4 v_P(y_i) \ge 0$ always **even** ($g^2 \mid S$ always holds). No prime $P$ can divide 4 of the $y_i$ (by $\gcd = 1$) nor 3 of the $y_i$ (since $y_4 = y_1 \oplus y_2 \oplus y_3$ would force $P \mid y_4$ as well!). Thus at most two $v_P(y_i)$ are $\ge 1$, forcing $\{i : 2 \nmid v_P(y_i)\}$ to have size $0$ or $2$ at every prime $P$. Eliminating $s_4$ leaves 9 degree parameters with sum $S_9 \le 2(m' - 1 - \gamma)$, giving $|\mathcal{Z}_{D=0}(m')| < \binom{2 m' + 6}{8} 2^{2 m'}$ strictly for **all** $m' \ge 1$ (even at $m' = 1$: $1 < 4$). |
| **5** | Fourth-moment Parseval identity $\frac{1}{2^{2m}} \sum_{b \in \mathcal{P}_{<2m}} |S^{(m')}(M; b)|^4 = E_{+,4}^{\bmod M}(\overline{\mathcal{M}_{m'}'})$ | **`SOLID`** | Exact equality holds when summing over **all** $b \in \mathcal{P}_{< 2m}$ for any monic $M \in \mathcal{M}_{2m}$ (since $S^{(m')}(M; b) \in \mathbb{Z}$ is real and $\sum_{b \in \mathcal{P}_{<2m}} \psi_M(b z) = 2^{2m}\mathbf{1}_{M \mid z}$ via shift $b \mapsto b \oplus T^{2m-1-\deg(z \bmod M)}$). By non-negativity $|S^{(m')}(M; b)|^4 \ge 0$, the coprime sum $\frac{1}{2^{2m}}\sum_{\gcd(b, M) = 1} |S^{(m')}(M; b)|^4$ is immediately bounded above by the exact same quantity. |

---

## Detailed Line-by-Line Audit Notes

### 1. Audit of Landmine 1 (Ramified Prime-Square Moduli $M = Q_0^2$, $Q_0 \in \mathcal{P}_m$, $m \ge 3$)

1. **Coprimality and Domain Definition:**
   For $1 \le m' \le m$, $\mathcal{M}_{m'}' = \{x \in \mathcal{M}_{m'} : \gcd(x, Q_0^2) = 1\} = \{x \in \mathcal{M}_{m'} : Q_0 \nmid x\}$ has cardinality $N = 2^{m'}$ if $m' < m$ and $N = 2^m - 1$ if $m' = m$ ($\mathcal{M}_m' = \mathcal{M}_m \setminus \{Q_0\}$). For any quadruple $(x_1, x_2, y_1, y_2) \in (\mathcal{M}_{m'}')^4$, all four polynomials are monic of the same degree $m'$, so
   $$u := x_1 \oplus x_2, \qquad \delta := x_1 \oplus x_2 \oplus y_1 \oplus y_2, \qquad h := x_1 \oplus y_1$$
   all belong to $\mathcal{P}_{< m'}$. Since $m' \le m = \deg Q_0$ and $Q_0$ is irreducible, **every nonzero element of $\mathcal{P}_{< m'}$ is automatically coprime to $Q_0$**.
2. **Exact Algebraic Identity Before Division:**
   Multiplying $\overline{x_1}_{Q_0^2} \oplus \overline{x_2}_{Q_0^2} \oplus \overline{y_1}_{Q_0^2} \oplus \overline{y_2}_{Q_0^2} \equiv 0 \pmod{Q_0^2}$ by the unit $x_1 x_2 y_1 y_2 \bmod{Q_0^2}$ yields
   $$(x_1 \oplus x_2) y_1 y_2 \;\oplus\; (y_1 \oplus y_2) x_1 x_2 \;\equiv\; 0 \pmod{Q_0^2}.$$
   Substituting $x_2 = x_1 \oplus u$, $y_1 = x_1 \oplus h$, $y_2 = x_1 \oplus u \oplus \delta \oplus h$ gives the exact ring identity in $\mathbb{F}_2[T]$:
   $$(x_1 \oplus x_2) y_1 y_2 \;\oplus\; (y_1 \oplus y_2) x_1 x_2 \;=\; \delta\,x_1^2 \;\oplus\; u\,h\,(u \oplus \delta \oplus h)$$
   (the degree-1 cross-term $u(u \oplus \delta) x_1 \oplus (u \oplus \delta) u x_1$ vanishes identically in characteristic $2$, and the $x_1^3$ terms vanish because $u \oplus (u \oplus \delta) \oplus \delta = 0$? More precisely, $(x_1 \oplus x_2) = u$ and $(y_1 \oplus y_2) = u \oplus \delta$, so $u (x_1 \oplus h)(x_1 \oplus u \oplus \delta \oplus h) \oplus (u \oplus \delta) x_1 (x_1 \oplus u) = u(x_1^2 \oplus (u \oplus \delta) x_1 \oplus h(u \oplus \delta \oplus h)) \oplus (u \oplus \delta)(x_1^2 \oplus u x_1) = \delta x_1^2 \oplus u h(u \oplus \delta \oplus h)$ — no $x_1^3$ term even appears!).
3. **Complete Exhaustion of All 7 Nonzero $\mathbb{F}_2$-Linear Dependencies $c_1 u \oplus c_2 \delta \oplus c_3 h = 0$:**
   - $u = 0 \iff x_1 = x_2 \implies \overline{y_1} \equiv \overline{y_2} \pmod{Q_0^2} \implies Q_0^2 \mid (y_1 \oplus y_2) \implies y_1 = y_2$ (since $\deg(y_1 \oplus y_2) < m' < 2m$).
   - $u \oplus \delta = 0 \iff y_1 = y_2 \implies x_1 = x_2$.
   - $h = 0 \iff x_1 = y_1 \implies x_2 = y_2$.
   - $\delta \oplus h = 0 \iff x_2 = y_2 \implies x_1 = y_1$.
   - $u \oplus \delta \oplus h = 0 \iff x_1 = y_2 \implies x_2 = y_1$.
   - $u \oplus h = 0 \iff x_2 = y_1 \implies x_1 = y_2$.
   - $\delta = 0$: substituting $\delta = 0$ into $\delta x_1^2 \equiv u h(u \oplus \delta \oplus h) \pmod{Q_0^2}$ gives $Q_0^2 \mid u h(u \oplus h)$, hence $Q_0 \mid u h(u \oplus h)$; since $Q_0$ is prime and $\deg u, \deg h, \deg(u \oplus h) < m$, one of $u, h, u \oplus h$ equals $0$, reducing to the diagonal cases above!
   Thus **100% of solutions with $\dim_{\mathbb{F}_2}\operatorname{span}\{u, \delta, h\} < 3$ are diagonal**, numbering $N^2 + 2 N(N - 1) = 3 N^2 - 2 N < 3 \cdot 2^{2 m'}$ (and $3 \cdot 2^{2m} - 8 \cdot 2^m + 5$ at $m' = m$).
4. **Reversibility of the Bijection at $m' = m$ and Explicit Constant `24`:**
   - Separability of irreducible $Q_0 \in \mathcal{P}_m$ over $\mathbb{F}_2$ ensures $Q_0' \neq 0$ ($\deg Q_0' < m$), so $\gcd(\delta Q_0', Q_0) = 1$, making Hensel lifting from $\delta(\alpha) x_1(\alpha)^2 = R(\alpha)$ ($\bmod\, Q_0$) to $\delta x_1^2 \equiv R \pmod{Q_0^2}$ equivalent to $Q_0 \mid D(u, \delta, h)$.
   - In the 3-shift elimination on $\mathcal{W}_{m'}(\lambda_0, \lambda_1)$, the condition $m \ge 3$ ensures $\alpha \notin \mathbb{F}_2$ ($\alpha^2 + \alpha \neq 0$) and $\alpha^3 \neq 1$ (so $(\gamma_0, \gamma_1) = (\alpha^2 \lambda_0 + \lambda_1, \alpha^2 \lambda_1 + \alpha \lambda_0) \neq (0, 0)$ whenever $(\lambda_0, \lambda_1) \neq (0, 0)$).
   - Constant ledger:
     - For $1 \le m' \le 3$: $E_{+,4}^{\bmod Q_0^2}(\overline{\mathcal{M}_{m'}'}) \le |\mathcal{M}_{m'}'|^3 \le 2^{3 m'} = 2^{\frac{2}{3} m'} \cdot 2^{\frac{7}{3} m'} \le 4 \cdot 2^{\frac{7}{3} m'} \le 24 \cdot 2^{\frac{7}{3} m'}$.
     - For $4 \le m' \le m$: $M_2(u, \delta) = 0$ triples satisfy $u = g_u^2 P, \delta = g_\delta^2 P, h = g_h^2 P$ with count $< \sum_{p=0}^{m'-1} 2^p (2^{\lceil(m'-p)/2\rceil})^3 \le \frac{2\sqrt{2}}{1 - 2^{-1/2}} 2^{\frac{3}{2} m'} = 9.6568\ldots \cdot 2^{\frac{3}{2} m'} < 10 \cdot 2^{\frac{3}{2} m'}$ (or even simpler, $\le 2 \cdot 2^{2 m'}$ via the coordinate projection $(u, \delta_{i_1}, h_{i_2}) \in \mathcal{P}_{< m'} \times \mathcal{P}_{< \lceil m'/2 \rceil}^2$!). Either way, at $m' \ge 4$:
       $$3 \cdot 2^{2 m'} + 2 \cdot 2^{2 m'} + 2^{\frac{13}{3}} \cdot 2^{\frac{7}{3} m'} \;\le\; \big(5 \cdot 2^{-4/3} + 16 \cdot 2^{1/3}\big)\,2^{\frac{7}{3} m'} \;=\; 22.1430\ldots \cdot 2^{\frac{7}{3} m'} \;<\; 24 \cdot 2^{\frac{7}{3} m'}.$$

---

### 2. Audit of Landmines 2 & 3 (Semiprime $M = q_1 q_2$ and Inert Prime $M \in \mathcal{P}_{2m}$: Zero-Divisors, Carlitz–Moore Cascade, Padé Rays, and Explicit $s$-Constants)

1. **Zero-Divisor Audit on $M = q_1 q_2$ ($q_1 \neq q_2 \in \mathcal{P}_m$):**
   Every irreducible divisor of $M$ has degree $m$ (for $M = q_1 q_2$) or $2m$ (for $M \in \mathcal{P}_{2m}$). Hence:
   $$\forall\, F \in \mathbb{F}_2[T] \setminus \{0\}, \qquad \deg F < m \;\Longrightarrow\; \gcd(F, M) = 1 \;\Longleftrightarrow\; (F \bmod M) \in (\mathbb{F}_2[T]/(M))^\times.$$
   Checking every element inverted modulo $M$ across Section 4 when $m \ge D_s + 4 = 2^{s-1} + 10 \ge 11$:
   - $u, \delta, v = u \oplus \delta \in \mathcal{P}_{< m} \setminus \{0\}$: $\deg \le m - 1 < m \implies$ units mod $M$;
   - $T^4 \oplus T$: $\deg = 4 < 11 \le m \implies$ unit mod $M$;
   - $c_{\mathbf{w}_*}$ in $(P_{\mathbf{w}_*}, Q_{\mathbf{w}_*}) = c_{\mathbf{w}_*}(A_0, B_0)$ with $Q_{\mathbf{w}_*} \neq 0$: $\deg c_{\mathbf{w}_*} \le \deg Q_{\mathbf{w}_*} \le m + 3 - D_s \le m - 4 < m \implies$ unit mod $M$;
   - $A_0, B_0$: since $\gamma = \widehat{u}\widehat{\delta}^{-1} \in R^\times$ is a unit and $P_{\mathbf{w}_*}(\theta) = \gamma Q_{\mathbf{w}_*}(\theta)$, $Q_{\mathbf{w}_*} \neq 0$ ($\deg < m$) forces $Q_{\mathbf{w}_*}(\theta) \in R^\times$, hence $P_{\mathbf{w}_*}(\theta) \in R^\times$, so $A_0 \neq 0$ and $B_0 \neq 0$ with $\deg A_0, \deg B_0 \le d \le m + 3 - D_s \le m - 4 < m \implies \gcd(A_0^2, M) = \gcd(B_0^2, M) = 1$;
   - $g = \gcd(u, \delta) \in \mathcal{M}_\gamma$: $\gamma \le m - 1 < m \implies \gcd(g, M) = 1$.
   **Conclusion:** Not a single zero-divisor of $\mathbb{F}_2[T]/(q_1 q_2)$ is ever inverted or cancelled!

2. **Self-Contained Continued-Fraction Proof of Primitive Padé Ray Uniqueness:**
   Since $\gcd(B_0^2, M) = 1$, $\tilde{\delta} A_0^2 \equiv \tilde{u} B_0^2 \pmod M \iff \tilde{u} \equiv \rho \tilde{\delta} \pmod M$ with $\rho := (A_0^2\,\overline{B_0^2}_M) \bmod M \neq 0$. Let $(p_j, q_j, r_j)$ be the Euclidean convergent sequence for $\rho / M$ ($q_j \rho \oplus p_j M = r_j$, $q_j p_{j+1} \oplus q_{j+1} p_j = 1$, $\deg q_0 = 0 < \dots < \deg q_t = 2m$, $\deg r_j + \deg q_{j+1} = 2m$), and choose the unique index $j$ with $\deg q_j < m \le \deg q_{j+1}$. Since $\det\!\binom{q_j\ p_j}{q_{j+1}\ p_{j+1}} = 1$, every $(\tilde{\delta}, \tilde{u}) \in \mathcal{L}_{A_0, B_0}$ equals $c_1(q_j, r_j) \oplus c_2(q_{j+1}, r_{j+1})$ for unique $c_1, c_2 \in \mathbb{F}_2[T]$. If $c_2 \neq 0$:
   - Either $\deg(c_1 q_j) < \deg(c_2 q_{j+1})$, giving $\deg \tilde{\delta} = \deg c_2 + \deg q_{j+1} \ge m$;
   - Or $\deg(c_1 q_j) \ge \deg(c_2 q_{j+1})$, giving $\deg c_1 \ge \deg c_2 + \deg q_{j+1} - \deg q_j > \deg c_2$ and hence (as $\deg r_j > \deg r_{j+1}$) $\deg \tilde{u} = \deg c_1 + \deg r_j \ge \deg c_2 + 2m - \deg q_j > m$.
   Thus $\mathcal{L}_{A_0, B_0} \cap (\mathcal{P}_{< m})^2 \subseteq \{c_1(q_j, r_j)\}$. Moreover, $\deg q_j < m \implies \gcd(q_j, M) = 1$, and $\gcd(q_j, p_j) = 1$ implies $\gcd(q_j, r_j) = \gcd(q_j, p_j M) = 1$. Hence $(q_j, r_j)$ is the **unique** primitive pair in $\mathcal{L}_{A_0, B_0} \cap (\mathcal{P}_{< m})^2$!

3. **Exact Closed-Form $s$-Constant and Ceiling Optimization Repair:**
   - $E_{\mathrm{diag}} + E_{M_2 = 0} < (3 + 2 m) 2^{2 m} < 7 \cdot 2^{\frac{7}{3} m}$ for all $m \ge 2$.
   - For $m \ge D_s + 4 = 2^{s-1} + 10$:
     - Branch $\ker(\Theta_3) = \mathcal{K}_{0, s}$: $< 2^{12 + \frac{5}{6}\cdot 2^s} \cdot 2^{(\frac{7}{3} + \frac{1}{6s}) m}$;
     - Branch $\ker(\Theta_3) \neq \mathcal{K}_{0, s}$, $d \le \lfloor \frac{2}{3} m \rfloor$: $< 5 \cdot 2^{11 + \frac{2}{3}\cdot 2^s} \cdot 2^{(\frac{19}{9} + \frac{1}{6s}) m}$;
     - Branch $\ker(\Theta_3) \neq \mathcal{K}_{0, s}$, $d > \lfloor \frac{2}{3} m \rfloor$: $< 17 \cdot 2^{9 + \frac{1}{3}\cdot 2^s} \cdot 2^{(\frac{7}{3} + \frac{1}{6s}) m}$.
     Since $4096 + 10240 + 8704 + 7 = 23047 < 2^{15}$, and for $2 \le m \le 2^{s-1} + 9$ one trivially has $2^{3 m} \le 64 \cdot 2^{\frac{1}{3}\cdot 2^s} \cdot 2^{\frac{7}{3} m} < 2^{15 + \frac{5}{6}\cdot 2^s} \cdot 2^{(\frac{7}{3} + \frac{1}{6s}) m}$, we obtain unconditionally for **every $m \ge 2$ and every $s \ge 1$**:
     $$E_{+, 4}^{\bmod M}\!\big(\overline{\mathcal{M}_m'}\big) \;\le\; 2^{15 + \frac{5}{6}\cdot 2^s} \cdot 2^{\left(\frac{7}{3} + \frac{1}{6 s}\right) m}.$$
   - **Optimal-$s$ evaluations (repaired from floor to ceiling):**
     - Taking $s = \lceil \frac{1}{2}\log_2 m \rceil$ ($m \ge 2$) satisfies $s \ge \frac{1}{2}\log_2 m$ and $2^s < 2\sqrt{m}$, giving
       $$E_{+, 4}^{\bmod M}\!\big(\overline{\mathcal{M}_m'}\big) \;\le\; 2^{15} \cdot 2^{\frac{7}{3} m + \frac{m}{3 \log_2 m} + \frac{5}{3}\sqrt{m}} \qquad (\forall\, m \ge 2).$$
     - Taking $s = \lceil \log_2(m / (\log_2 m)^2) \rceil$ ($m \ge 16$) satisfies $2^s < \frac{2 m}{(\log_2 m)^2}$ and $s \ge \log_2 m - 2\log_2\log_2 m$, giving the even sharper asymptotic exponent
       $$E_{+, 4}^{\bmod M}\!\big(\overline{\mathcal{M}_m'}\big) \;\le\; 2^{\frac{7}{3} m + \frac{m}{6 \log_2 m} + O\!\left(\frac{m \log_2\log_2 m}{(\log_2 m)^2}\right)}.$$

---

### 3. Audit of Landmines 4 & 5 (Zero-Determinant UFD Counting & Fourth-Moment Parseval Identity)

- **Landmine 4:** Verified across all primes $P \in \mathbb{F}_2[T]$ by first factoring out $g = \gcd(x_1, x_2, x_3, x_4) \in \mathcal{M}_\gamma$. Because $y_1 \oplus y_2 \oplus y_3 \oplus y_4 = 0$ and $\gcd(y_1, y_2, y_3, y_4) = 1$, no prime divides 3 or 4 of $(y_1, y_2, y_3, y_4)$, and $\sum_{i=1}^4 v_P(y_i) = 2(v_P(S) - 2 v_P(g))$ is always non-negative and even. Hence $y_i = (\prod_{j \neq i} g_{ij}) s_i^2$ is unique and exhaustive, and eliminating $s_4$ yields $|\mathcal{Z}_{D=0}(m')| < \binom{2 m' + 6}{8} 2^{2 m'}$ for every $m' \ge 1$.
- **Landmine 5:** Direct character orthogonality $\sum_{b \in \mathcal{P}_{<2m}} \psi_M(b z) = 2^{2m} \mathbf{1}_{M \mid z}$ yields $\frac{1}{2^{2m}} \sum_{b \in \mathcal{P}_{<2m}} |S^{(m')}(M; b)|^4 = E_{+,4}^{\bmod M}(\overline{\mathcal{M}_{m'}'})$ with exact equality for every $M \in \mathcal{M}_{2m}$, and upper-bounds the coprime-restricted fourth moment by positivity.
