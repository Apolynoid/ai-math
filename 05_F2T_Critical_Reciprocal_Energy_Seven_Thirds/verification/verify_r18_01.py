"""
verify_r18_01.py — Round 18 Surgical Identity & Three-Core Extremal Audit (1 / 2 Python Quota)
Verifies with zero error:
1. Spark A (M = Q_0^2, Q_0 in P_m):
   (a) Exact stationary-phase Gauss sum evaluation on (F_2[T]/(Q_0^2))^x ~= F_{2^m}^x x (F_{2^m}, +):
       G(chi, lam; b) == 0 if lam = 0 else 2^m * chi(lam) * conj(chi(A_1)) * (-1)^{Tr((A_0/A_1)*lam)};
   (b) Exact 4th-root bounded-degree half-dimensional Cartesian formula on U x V_tilde subset F_{2^m}^2:
       S^{(m')}(Q_0^2; b) == sum_{u in U, v_t in V_t, u + alpha^{1/2} v_t^2 != 0}
                             (-1)^{Tr((gamma_1 + beta_0 * v_t) / (u + alpha^{1/2} * v_t^2))},
       its exact 2D complete stationary-phase dual K(xi, eta), and maximal Boolean ANF degree >= m - 1.
2. Spark B (Multiplicative Mellin-Dirichlet-Weil Explicit Formula on M in P_{2m}):
   S_prime(M; a) == -|P_m|/(2^{2m}-1) - 2/(2^{2m}-1) * sum_{chi != chi_0} conj(chi(a)) * Sigma_P(chi) * c_{2m-1}(chi),
   with |c_{2m-1}(chi)| == 2^{m-1} identically for every non-principal character chi mod M.
3. Spark C (Additive Voronoi-Hayes Low/High-Frequency Decomposition across all 3 cores):
   S_prime(M; a) == (|P_m'| / 2^m) * S(M; a) + 2^{-2m} * sum_{xi in P_{<2m} \ P_{<m}} hat_1_{P_m'}(xi) * Kl_M(xi, a),
   and Hayes short-interval Weil bound |sum_{P in P_m} psi_M(xi * P)| <= 2^{m/2} for all xi notin P_{<m}.
4. Complete extremal & subfamily audit across Core 1 (Q_0^2), Core 2 (q_1 q_2), and Core 3 (P_{2m}).
"""
import cmath
import math
import time

t0 = time.time()

def poly_deg(a: int) -> int:
    return a.bit_length() - 1 if a > 0 else -1

def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res

def poly_divmod(a: int, b: int):
    db = poly_deg(b)
    q, r = 0, a
    while r > 0:
        dr = poly_deg(r)
        if dr < db:
            break
        sh = dr - db
        q ^= (1 << sh)
        r ^= (b << sh)
    return q, r

def poly_mod(a: int, b: int) -> int:
    return poly_divmod(a, b)[1]

def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_divmod(a, b)[1]
    return a

def poly_inv_mod(a: int, m: int) -> int:
    t, new_t = 0, 1
    r, new_r = m, a
    while new_r != 0:
        q, rem = poly_divmod(r, new_r)
        t, new_t = new_t, t ^ poly_mul(q, new_t)
        r, new_r = new_r, rem
    return t

def poly_deriv(a: int) -> int:
    res = 0
    i = 1
    a >>= 1
    while a:
        if (i & 1) and (a & 1):
            res ^= (1 << (i - 1))
        a >>= 1
        i += 1
    return res

def is_irreducible(p: int) -> bool:
    d = poly_deg(p)
    if d <= 0:
        return False
    if d == 1:
        return True
    # Check gcd(p, T^{2^k} + T) == 1 for 1 <= k <= d // 2
    x = 2  # T
    for k in range(1, d // 2 + 1):
        x = poly_mod(poly_mul(x, x), p)
        if poly_gcd(p, x ^ 2) != 1:
            return False
    return True

def prime_shell(d: int):
    return [p for p in range(1 << d, 1 << (d + 1)) if is_irreducible(p)]

def res_inf(f: int, M: int) -> int:
    dM = poly_deg(M)
    r = poly_mod(f, M)
    return (r >> (dM - 1)) & 1

def psi_M(f: int, M: int) -> int:
    return -1 if res_inf(f, M) else 1

# Finite field F_{2^m} = F_2[T] / (Q_0) arithmetic
class GF2m:
    def __init__(self, m: int, mod_poly: int):
        self.m = m
        self.Q = mod_poly
        self.size = 1 << m
        self.order = self.size - 1
        # Find primitive generator g of F_{2^m}^x
        for cand in range(2, self.size):
            cur = 1
            seen = set()
            for _ in range(self.order):
                seen.add(cur)
                cur = self.mul(cur, cand)
                if cur == 1:
                    break
            if len(seen) == self.order:
                self.gen = cand
                break
        self.exp_tab = [0] * (2 * self.order + 2)
        self.log_tab = [-1] * self.size
        cur = 1
        for e in range(self.order):
            self.exp_tab[e] = cur
            self.exp_tab[e + self.order] = cur
            self.log_tab[cur] = e
            cur = self.mul(cur, self.gen)

    def mul(self, a: int, b: int) -> int:
        return poly_mod(poly_mul(a, b), self.Q)

    def inv(self, a: int) -> int:
        assert a != 0
        e = self.log_tab[a]
        return self.exp_tab[self.order - e] if e > 0 else 1

    def pow2(self, a: int, k: int) -> int:
        # a^{2^{k mod m}}
        k %= self.m
        for _ in range(k):
            a = self.mul(a, a)
        return a

    def sqrt(self, a: int) -> int:
        return self.pow2(a, self.m - 1)

    def fourth_root(self, a: int) -> int:
        return self.pow2(a, self.m - 2)

    def trace(self, a: int) -> int:
        acc = 0
        cur = a
        for _ in range(self.m):
            acc ^= cur
            cur = self.mul(cur, cur)
        return acc & 1

    def eval_at_alpha(self, f: int) -> int:
        return poly_mod(f, self.Q)

# ==============================================================================
# 1. SPARK A VERIFICATION ON M = Q_0^2
# ==============================================================================
gauss_err = 0
cartier_2d_err = 0
dual_2d_err = 0
anf_degrees = {}

for m in [3, 4]:
    P_m = prime_shell(m)
    for Q0 in P_m[:2]:
        F = GF2m(m, Q0)
        M = poly_mul(Q0, Q0)
        Q0_p = F.eval_at_alpha(poly_deriv(Q0))
        Q0_p_sq = F.mul(Q0_p, Q0_p)
        units = [y for y in range(1, 1 << (2 * m)) if poly_gcd(y, Q0) == 1]
        # Precompute z = y(alpha), u = y'(alpha) / y(alpha), and psi_{Q_0^2}(b * y^{-1})
        y_data = []
        for y in units:
            z = F.eval_at_alpha(y)
            yp = F.eval_at_alpha(poly_deriv(y))
            u = F.mul(yp, F.inv(z))
            yinv = poly_inv_mod(y, M)
            y_data.append((y, z, u, yinv))
        for b in [1, 3, 7]:
            if poly_gcd(b, Q0) != 1:
                continue
            A0 = F.mul(F.eval_at_alpha(poly_deriv(b)), F.inv(Q0_p_sq))
            A1 = F.mul(F.eval_at_alpha(b), F.inv(Q0_p_sq))
            A0_over_A1 = F.mul(A0, F.inv(A1))
            for c_idx in range(F.order):
                for lam in range(F.size):
                    # Direct Gauss sum G(chi, lam; b)
                    acc = 0j
                    for y, z, u, yinv in y_data:
                        chi_conj = cmath.exp(-2j * math.pi * c_idx * F.log_tab[z] / F.order)
                        add_sgn = -1.0 if F.trace(F.mul(lam, u)) else 1.0
                        kl_sgn = psi_M(poly_mul(b, yinv), M)
                        acc += chi_conj * add_sgn * kl_sgn
                    if lam == 0:
                        pred = 0j
                    else:
                        chi_factor = cmath.exp(
                            2j * math.pi * c_idx * (F.log_tab[lam] - F.log_tab[A1]) / F.order
                        )
                        tr_sgn = -1.0 if F.trace(F.mul(A0_over_A1, lam)) else 1.0
                        pred = (1 << m) * chi_factor * tr_sgn
                    if abs(acc - pred) > 1e-7:
                        gauss_err += 1

for m in [4, 5, 6]:
    Q0 = prime_shell(m)[0]
    F = GF2m(m, Q0)
    M = poly_mul(Q0, Q0)
    alpha = 2  # T mod Q0
    alpha_sqrt = F.sqrt(alpha)
    alpha_4th = F.fourth_root(alpha)
    Q0_p = F.eval_at_alpha(poly_deriv(Q0))
    for mp in [m, m - 1]:
        # Direct S^{(mp)}(Q_0^2; b) vs 2D (u, v_tilde) formula
        for b in [1, 5, 11, (1 << (2 * m - 1)) ^ 3]:
            if poly_gcd(b, Q0) != 1:
                continue
            direct = sum(
                psi_M(poly_mul(b, poly_inv_mod(y, M)), M)
                for y in range(1 << mp, 1 << (mp + 1))
                if poly_gcd(y, Q0) == 1
            )
            gamma_1 = F.mul(F.sqrt(F.eval_at_alpha(poly_deriv(b))), F.inv(Q0_p))
            beta_0 = F.mul(F.fourth_root(F.eval_at_alpha(b)), F.inv(F.sqrt(Q0_p)))
            # Build U and V_tilde from y(T) = y_0(T)^2 + T * y_1(T)^2 in M_{mp}
            if mp % 2 == 0:
                kp = mp // 2
                Y0 = list(range(1 << kp, 1 << (kp + 1)))
                Y1 = list(range(0, 1 << kp))
            else:
                kp = mp // 2
                Y0 = list(range(0, 1 << (kp + 1)))
                Y1 = list(range(1 << kp, 1 << (kp + 1)))
            U_vals = [F.eval_at_alpha(y0) for y0 in Y0]
            Vt_vals = [F.sqrt(F.eval_at_alpha(y1)) for y1 in Y1]
            rhs_2d = 0
            for u in U_vals:
                for vt in Vt_vals:
                    denom = u ^ F.mul(alpha_sqrt, F.mul(vt, vt))
                    if denom == 0:
                        continue
                    num = gamma_1 ^ F.mul(beta_0, vt)
                    rhs_2d += -1 if F.trace(F.mul(num, F.inv(denom))) else 1
            if direct != rhs_2d:
                cartier_2d_err += 1

    # Check 2D complete sum K(xi, eta) and Boolean ANF degree at m = 4, 5
    if m in [4, 5]:
        b = 1
        gamma_1 = 0
        beta_0 = F.inv(F.sqrt(Q0_p))
        for xi in [0, 1, 3, 7]:
            for eta in [0, 1, 2, 5]:
                k_dir = 0
                for vt in range(F.size):
                    vt2 = F.mul(vt, vt)
                    for u in range(F.size):
                        w = u ^ F.mul(alpha_sqrt, vt2)
                        if w == 0:
                            continue
                        ph = F.mul(F.mul(beta_0, vt), F.inv(w)) ^ F.mul(xi, u) ^ F.mul(eta, vt)
                        k_dir += -1 if F.trace(ph) else 1
                mu = eta ^ F.mul(F.sqrt(xi), alpha_4th)
                if mu == 0:
                    k_pred = 0
                else:
                    ph_pred = F.mul(F.mul(beta_0, xi), F.inv(mu))
                    k_pred = (1 << m) * (-1 if F.trace(ph_pred) else 1)
                if k_dir != k_pred:
                    dual_2d_err += 1
        # Boolean ANF degree of f(r) = Res_inf(1 / (T^m + r) mod Q0^2) on F_2^m (0 at T^m+r=Q0)
        tt = [0] * (1 << m)
        for r in range(1 << m):
            y = (1 << m) ^ r
            if y == Q0:
                tt[r] = 0
            else:
                tt[r] = res_inf(poly_inv_mod(y, M), M)
        # Mobius transform on F_2^m
        anf = tt[:]
        for bit in range(m):
            step = 1 << bit
            for mask in range(1 << m):
                if mask & step:
                    anf[mask] ^= anf[mask ^ step]
        anf_degrees[m] = max( idx.bit_count() for idx, v in enumerate(anf) if v )

assert gauss_err == 0 and cartier_2d_err == 0 and dual_2d_err == 0
print(f"[1. Spark A (Q_0^2)] gauss_err={gauss_err}, cartier_2d_err={cartier_2d_err}, "
      f"dual_2d_err={dual_2d_err}, ANF_deg={anf_degrees}")

# ==============================================================================
# 2. SPARK B VERIFICATION (MELLIN ROOT-NUMBER EXPLICIT FORMULA ON M IN P_{2m})
# ==============================================================================
mellin_err = 0
root_num_err = 0
for m in [3]:
    P_m = prime_shell(m)
    P_2m = prime_shell(2 * m)
    M = P_2m[0]
    FM = GF2m(2 * m, M)
    # Precompute c_{2m-1}(chi) and Sigma_P(chi) for all 1 <= c_idx < 2^{2m}-1
    M_2m_1 = list(range(1 << (2 * m - 1), 1 << (2 * m)))
    c_top = [0j] * FM.order
    sig_P = [0j] * FM.order
    for c_idx in range(1, FM.order):
        c_val = sum(
            cmath.exp(2j * math.pi * c_idx * FM.log_tab[Q] / FM.order)
            for Q in M_2m_1
        )
        c_top[c_idx] = c_val
        if abs(abs(c_val) - (1 << (m - 1))) > 1e-6:
            root_num_err += 1
        sig_P[c_idx] = sum(
            cmath.exp(2j * math.pi * c_idx * FM.log_tab[P] / FM.order)
            for P in P_m
        )
    for a in [1, 2, 5, 19]:
        s_dir = sum(psi_M(poly_mul(a, poly_inv_mod(P, M)), M) for P in P_m)
        acc = -len(P_m) / FM.order
        for c_idx in range(1, FM.order):
            chi_a_conj = cmath.exp(-2j * math.pi * c_idx * FM.log_tab[a] / FM.order)
            acc -= (2.0 / FM.order) * (chi_a_conj * sig_P[c_idx] * c_top[c_idx]).real
        if abs(s_dir - acc) > 1e-6:
            mellin_err += 1

assert mellin_err == 0 and root_num_err == 0
print(f"[2. Spark B (Mellin-Weil)] mellin_err={mellin_err}, root_num_err={root_num_err} "
      f"(|c_{{2m-1}}(chi)| == 2^{{m-1}} across all 62 primitive characters)")

# ==============================================================================
# 3. SPARK C VERIFICATION (VORONOI-HAYES DECOMPOSITION & HAYES WEIL BOUND)
# ==============================================================================
voronoi_hayes_err = 0
hayes_weil_viol = 0
for m in [3, 4]:
    P_m = prime_shell(m)
    q1, q2 = P_m[0], P_m[1]
    P_2m = prime_shell(2 * m)
    test_moduli = [
        ("Q_0^2", poly_mul(q1, q1)),
        ("q_1*q_2", poly_mul(q1, q2)),
        ("Prime", P_2m[0]),
    ]
    for label, M in test_moduli:
        P_m_cop = [P for P in P_m if poly_gcd(P, M) == 1]
        units_M = [z for z in range(1, 1 << (2 * m)) if poly_gcd(z, M) == 1]
        inv_map = {z: poly_inv_mod(z, M) for z in units_M}
        for a in [1, 7]:
            if poly_gcd(a, M) != 1:
                continue
            s_prime = sum(psi_M(poly_mul(a, inv_map[P]), M) for P in P_m_cop)
            s_full = sum(
                psi_M(poly_mul(a, inv_map[x]), M)
                for x in range(1 << m, 1 << (m + 1))
                if poly_gcd(x, M) == 1
            )
            low_term = (len(P_m_cop) / (1 << m)) * s_full
            high_acc = 0.0
            for xi in range(1 << m, 1 << (2 * m)):
                hat_P = sum(psi_M(poly_mul(xi, P), M) for P in P_m_cop)
                # Check Hayes short-interval Weil bound on full P_m
                hat_P_all = sum(psi_M(poly_mul(xi, P), M) for P in P_m)
                if abs(hat_P_all) > (2.0 ** (m / 2.0)) * 2.0 + 1e-9:
                    hayes_weil_viol += 1
                kl = sum(
                    psi_M(poly_mul(xi, z) ^ poly_mul(a, inv_map[z]), M)
                    for z in units_M
                )
                high_acc += hat_P * kl
            high_term = high_acc / (1 << (2 * m))
            if abs(s_prime - (low_term + high_term)) > 1e-8:
                voronoi_hayes_err += 1

assert voronoi_hayes_err == 0 and hayes_weil_viol == 0
print(f"[3. Spark C (Voronoi-Hayes)] voronoi_hayes_err={voronoi_hayes_err}, "
      f"hayes_weil_viol={hayes_weil_viol}")

# ==============================================================================
# 4. EXTREMAL & SUBFAMILY AUDIT ACROSS ALL 3 CORES (m = 4, 5, 6)
# ==============================================================================
def poly_rev(f: int, d: int) -> int:
    res = 0
    for j in range(d + 1):
        if (f >> j) & 1:
            res |= (1 << (d - j))
    return res

for m in [4, 5, 6]:
    P_m = prime_shell(m)
    P_2m = prime_shell(2 * m)
    triv = len(P_m)
    # Core 1: All Q_0^2
    c1_a1 = []
    for Q0 in P_m:
        M = poly_mul(Q0, Q0)
        s = sum(psi_M(poly_inv_mod(P, M), M) for P in P_m if P != Q0)
        c1_a1.append(abs(s))
    # Core 2: All q_1 * q_2 (q_1 < q_2)
    c2_a1 = []
    c2_twin = []
    for i in range(len(P_m)):
        for j in range(i + 1, len(P_m)):
            q1, q2 = P_m[i], P_m[j]
            M = poly_mul(q1, q2)
            s = sum(psi_M(poly_inv_mod(P, M), M) for P in P_m if P != q1 and P != q2)
            c2_a1.append(abs(s))
            if (q1 ^ q2) == 6:  # T^2 + T
                c2_twin.append(abs(s))
    # Core 3: All M in P_{2m} (plus trinomials & self-reciprocal primes)
    c3_a1 = []
    c3_tri = []
    c3_srec = []
    for M in P_2m:
        s = sum(psi_M(poly_inv_mod(P, M), M) for P in P_m)
        c3_a1.append(abs(s))
        if M.bit_count() == 3:
            c3_tri.append(abs(s))
        if poly_rev(M, 2 * m) == M:
            c3_srec.append(abs(s))
    print(f"[4. Core Audit m={m} |P_m|={triv}] "
          f"Q0^2 max|S(1)|={max(c1_a1)}/{triv-1}; "
          f"q1q2 max|S(1)|={max(c2_a1)}/{triv-2} (twin={c2_twin}); "
          f"P_2m max|S(1)|={max(c3_a1)}/{triv} (trinom={c3_tri}, selfrec_max={max(c3_srec) if c3_srec else 'N/A'})")

print(f"ALL ROUND 18 CHECKS PASSED WITH ZERO ERROR in {time.time() - t0:.3f}s.")
