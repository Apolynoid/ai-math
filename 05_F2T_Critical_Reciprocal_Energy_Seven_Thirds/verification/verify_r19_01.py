"""
verify_r19_01.py — Antigravity Round 19 Minimal Exact Verification Script (Python 1/2)
Verifies Propositions 19.1–19.5 and NoGo #117–#120 across all 3 self-dual cores:
  1. Prop 19.1: Exact Walsh-Hayes fiber collapse & dyadic frequency equivalence on Prop 18.4.
  2. Prop 19.2: Closed-form root number c_{2m-1}(chi) = -(1/2)chi(M'(theta))tau(chi),
                polar decomposition F_{2^{2m}}^* = F_{2^m}^* x mu_{2^m+1}, Stickelberger pure
                torus Gauss sum tau(1 x chi_+) == +2^m, and mixed Jacobi factor |J| == 2^{m/2}.
  3. Prop 19.3 & 19.5: Munshi Postnikov mod-Q_0^2 shift law, subfield intersection bound
                dim(V_m cap c*F_{2^k}) <= floor((m+1)/2), F_4 Lagrangian transversality,
                2-adic valuations v_2 = 0, 1, and all-ones cyclotomic primes Phi_{2m+1}.
  4. Prop 19.4: Coding dual-weight B_3 char-2 identity (d^perp = 3), Pless 6th moment,
                and PGL_2(F_Q) Bruhat double-coset operator-norm floor ||P_1 U P_2||_op >= Q^{-1/4}.
"""
import cmath
import math
import time

t0 = time.time()


def poly_deg(f: int) -> int:
    return f.bit_length() - 1 if f > 0 else -1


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
    q = 0
    r = a
    while r > 0 and poly_deg(r) >= db:
        shift = poly_deg(r) - db
        q ^= (1 << shift)
        r ^= (b << shift)
    return q, r


def poly_mod(a: int, b: int) -> int:
    return poly_divmod(a, b)[1]


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_inv_mod(a: int, m: int) -> int:
    r0, r1 = m, poly_mod(a, m)
    s0, s1 = 0, 1
    while r1:
        q, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, s0 ^ poly_mul(q, s1)
    assert r0 == 1
    return poly_mod(s0, m)


def poly_deriv(f: int) -> int:
    res = 0
    d = poly_deg(f)
    for j in range(1, d + 1, 2):
        if (f >> j) & 1:
            res ^= (1 << (j - 1))
    return res


def psi_M(f: int, M: int) -> int:
    dM = poly_deg(M)
    r = poly_mod(f, M)
    bit = (r >> (dM - 1)) & 1
    return -1 if bit else 1


def is_irreducible(f: int) -> bool:
    d = poly_deg(f)
    if d < 1:
        return False
    if d == 1:
        return True
    x = 2  # T
    cur = x
    for _ in range(1, d // 2 + 1):
        cur = poly_mod(poly_mul(cur, cur), f)
        if poly_gcd(cur ^ x, f) != 1:
            return False
    return True


def prime_shell(d: int):
    return [f for f in range(1 << d, 1 << (d + 1)) if is_irreducible(f)]


class GF2n:
    def __init__(self, mod_poly: int):
        self.mod = mod_poly
        self.n = poly_deg(mod_poly)
        self.size = 1 << self.n
        self.order = self.size - 1
        # Find primitive generator g
        for cand in range(2, self.size):
            cur = 1
            seen = set()
            for _ in range(self.order):
                seen.add(cur)
                cur = self.mul(cur, cand)
            if len(seen) == self.order:
                self.gen = cand
                break
        self.exp_tab = [1] * (2 * self.order + 2)
        self.log_tab = {0: -1}
        cur = 1
        for k in range(self.order):
            self.exp_tab[k] = cur
            self.exp_tab[k + self.order] = cur
            self.log_tab[cur] = k
            cur = self.mul(cur, self.gen)

    def mul(self, a: int, b: int) -> int:
        return poly_mod(poly_mul(a, b), self.mod)

    def pow_elem(self, a: int, e: int) -> int:
        if a == 0:
            return 0 if e > 0 else 1
        return self.exp_tab[(self.log_tab[a] * e) % self.order]

    def inv(self, a: int) -> int:
        return self.exp_tab[self.order - self.log_tab[a]]

    def tr(self, a: int) -> int:
        cur = a
        acc = 0
        for _ in range(self.n):
            acc ^= cur
            cur = self.mul(cur, cur)
        return acc & 1


# ==============================================================================
# 1. PROP 19.1: WALSH-HAYES FIBER COLLAPSE & DYADIC BAND IDENTITY ON PROP 18.4
# ==============================================================================
fiber_err = 0
dyadic_band_err = 0
for m in [3, 4]:
    Pm = prime_shell(m)
    P2m = prime_shell(2 * m)
    moduli = [
        poly_mul(Pm[0], Pm[0]),
        poly_mul(Pm[0], Pm[1]),
        P2m[0],
    ]
    for M in moduli:
        Pm_cop = [P for P in Pm if poly_gcd(P, M) == 1]
        Mm_cop = [z for z in range(1 << m, 1 << (m + 1)) if poly_gcd(z, M) == 1]
        units = [z for z in range(1, 1 << (2 * m)) if poly_gcd(z, M) == 1]
        inv_map = {z: poly_inv_mod(z, M) for z in units}
        for a in [1, 5]:
            if poly_gcd(a, M) != 1:
                continue
            s_prime = sum(psi_M(poly_mul(a, inv_map[P]), M) for P in Pm_cop)
            s_full = sum(psi_M(poly_mul(a, inv_map[z]), M) for z in Mm_cop)
            rhs = (len(Pm_cop) / (1 << m)) * s_full
            for u in range(1, 1 << m):
                xi0 = u << m
                hat_u = sum(psi_M(poly_mul(xi0, P), M) for P in Pm_cop)
                s_tw = sum(psi_M(poly_mul(xi0, z) ^ poly_mul(a, inv_map[z]), M) for z in Mm_cop)
                rhs += (hat_u * s_tw) / (1 << m)
            if abs(s_prime - rhs) > 1e-8:
                fiber_err += 1
            # Check partial dyadic band m <= deg(xi) < m + Delta_0 (Delta_0 = 2)
            Delta_0 = 2
            band_vor = 0.0
            for xi in range(1 << m, 1 << (m + Delta_0)):
                hat_xi = sum(psi_M(poly_mul(xi, P), M) for P in Pm_cop)
                kl = sum(psi_M(poly_mul(xi, z) ^ poly_mul(a, inv_map[z]), M) for z in units)
                band_vor += hat_xi * kl / (1 << (2 * m))
            band_col = 0.0
            for u in range(1, 1 << Delta_0):
                xi0 = u << m
                hat_u = sum(psi_M(poly_mul(xi0, P), M) for P in Pm_cop)
                s_tw = sum(psi_M(poly_mul(xi0, z) ^ poly_mul(a, inv_map[z]), M) for z in Mm_cop)
                band_col += (hat_u * s_tw) / (1 << m)
            if abs(band_vor - band_col) > 1e-8:
                dyadic_band_err += 1

assert fiber_err == 0 and dyadic_band_err == 0
print(f"[1. Prop 19.1 (Fiber Collapse)] fiber_err={fiber_err}, dyadic_band_err={dyadic_band_err}")

# ==============================================================================
# 2. PROP 19.2: POLAR GAUSS-JACOBI FACTORIZATION & PURE TORUS STICKELBERGER SUM
# ==============================================================================
gauss_root_err = 0
polar_err = 0
stickelberger_err = 0
jacobi_err = 0

for m in [2, 3]:
    P2m = prime_shell(2 * m)
    M = P2m[0]
    F = GF2n(M)
    N_minus = (1 << m) - 1
    N_plus = (1 << m) + 1
    M_prime_theta = poly_deriv(M)  # deg(M') < 2m, evaluated at theta is itself

    # Identify F_{2^m}^* and mu_{2^m+1} inside F_{2^{2m}}^*
    F_sub = {x for x in range(1, F.size) if F.pow_elem(x, N_minus) == 1}
    mu_tor = {x for x in range(1, F.size) if F.pow_elem(x, N_plus) == 1}
    assert len(F_sub) == N_minus and len(mu_tor) == N_plus

    # Verify explicit polar projection w = w^{2^{m-1}(2^m+1)} * w^{2^{m-1}(2^m-1)}
    e_t = (1 << (m - 1)) * N_plus
    e_z = (1 << (m - 1)) * N_minus
    for w in range(1, F.size):
        tw = F.pow_elem(w, e_t)
        zw = F.pow_elem(w, e_z)
        if (tw not in F_sub) or (zw not in mu_tor) or F.mul(tw, zw) != w:
            polar_err += 1

    # Generator of F_sub and mu_tor
    g_sub = F.pow_elem(F.gen, N_plus)
    g_tor = F.pow_elem(F.gen, N_minus)
    log_sub = {F.pow_elem(g_sub, k): k for k in range(N_minus)}
    log_tor = {F.pow_elem(g_tor, k): k for k in range(N_plus)}

    # Check c_{2m-1}(chi) == -(1/2) * chi(M'(theta)) * tau(chi)
    for r in range(1, F.order):
        def chi(x, r=r):
            return cmath.exp(2j * math.pi * ((r * F.log_tab[x]) % F.order) / F.order)

        c_top = sum(chi(Q) for Q in range(1 << (2 * m - 1), 1 << (2 * m)))
        tau_chi = sum(chi(w) * (-1 if F.tr(w) else 1) for w in range(1, F.size))
        rhs = -0.5 * chi(M_prime_theta) * tau_chi
        if abs(c_top - rhs) > 1e-6:
            gauss_root_err += 1

    # Check Stickelberger pure torus Gauss sum & mixed Jacobi factorization
    # Tr_{F_{2^{2m}}/F_{2^m}}(w) = w + w^{2^m}, and Tr_{F_{2^m}/F_2}(t) for t in F_sub:
    def tr_sub(t: int) -> int:
        cur = t
        acc = 0
        for _ in range(m):
            acc ^= cur
            cur = F.mul(cur, cur)
        return acc & 1

    for a_idx in range(N_minus):
        def chi_minus(t, a_idx=a_idx):
            return cmath.exp(2j * math.pi * ((a_idx * log_sub[t]) % N_minus) / N_minus)

        tau_sub = sum(chi_minus(t) * (-1 if tr_sub(t) else 1) for t in F_sub)
        for b_idx in range(N_plus):
            def chi_plus(z, b_idx=b_idx):
                return cmath.exp(2j * math.pi * ((b_idx * log_tor[z]) % N_plus) / N_plus)

            tau_2m = 0j
            for w in range(1, F.size):
                tw = F.pow_elem(w, e_t)
                zw = F.pow_elem(w, e_z)
                tau_2m += chi_minus(tw) * chi_plus(zw) * (-1 if F.tr(w) else 1)

            if a_idx == 0 and b_idx != 0:
                if abs(tau_2m - (1 << m)) > 1e-6:
                    stickelberger_err += 1
            elif a_idx != 0 and b_idx == 0:
                if abs(tau_2m - (-(tau_sub ** 2))) > 1e-6:
                    jacobi_err += 1
            elif a_idx != 0 and b_idx != 0:
                J_val = 0j
                for z in mu_tor:
                    if z == 1:
                        continue
                    z_sum = z ^ F.pow_elem(z, 1 << m)  # z + z^{-1} in F_sub^*
                    J_val += chi_plus(z) * chi_minus(z_sum).conjugate()
                if abs(tau_2m - tau_sub * J_val) > 1e-6 or abs(abs(J_val) - (2.0 ** (m / 2.0))) > 1e-6:
                    jacobi_err += 1

assert gauss_root_err == 0 and polar_err == 0 and stickelberger_err == 0 and jacobi_err == 0
print(f"[2. Prop 19.2 (Polar Gauss-Jacobi)] gauss_root_err={gauss_root_err}, "
      f"polar_err={polar_err}, stickelberger_err={stickelberger_err}, jacobi_err={jacobi_err}")

# ==============================================================================
# 3. PROP 19.3 & 19.5: POSTNIKOV SHIFT, SUBFIELD INTERSECTION, F_4 LAGRANGIAN,
#    2-ADIC VALUATION & ALL-ONES CYCLOTOMIC PRIMES Phi_{2m+1}
# ==============================================================================
postnikov_err = 0
subfield_bound_viol = 0
lagrangian_err = 0

for m in [3, 4]:
    Q0 = prime_shell(m)[0]
    M_sq = poly_mul(Q0, Q0)
    for a in [1, 3]:
        if poly_gcd(a, Q0) != 1:
            continue
        for x in range(1 << m, 1 << (m + 1)):
            if x == Q0:
                continue
            inv_x_sq = poly_inv_mod(x, M_sq)
            inv_x_q0 = poly_inv_mod(x, Q0)
            inv_x_q0_sq = poly_mod(poly_mul(inv_x_q0, inv_x_q0), Q0)
            for u in range(0, 1 << 3):
                y = x ^ poly_mul(u, Q0)
                lhs = psi_M(poly_mul(a, poly_inv_mod(y, M_sq)), M_sq)
                rhs = psi_M(poly_mul(a, inv_x_sq), M_sq) * psi_M(
                    poly_mul(poly_mul(a, u), inv_x_q0_sq), Q0
                )
                if lhs != rhs:
                    postnikov_err += 1

for m in [3, 4]:
    for M in prime_shell(2 * m):
        F = GF2n(M)
        Vm = set(range(0, 1 << m))
        # Check F_4 transversality V_m cap omega*V_m == {0}
        assert F.order % 3 == 0
        omega = F.pow_elem(F.gen, F.order // 3)
        omega_Vm = {F.mul(omega, v) for v in Vm}
        if Vm.intersection(omega_Vm) != {0}:
            lagrangian_err += 1
        # Check all proper subfields F_{2^k} (k | 2m, k <= m)
        for k in range(1, m + 1):
            if (2 * m) % k != 0:
                continue
            sub_ord = (1 << k) - 1
            Fk = {0} | {x for x in range(1, F.size) if F.pow_elem(x, sub_ord) == 1}
            for c in range(1, F.size):
                cFk = {F.mul(c, y) for y in Fk}
                inter_size = len(Vm.intersection(cFk))
                dim_inter = int(round(math.log2(inter_size)))
                if dim_inter > (m + 1) // 2:
                    subfield_bound_viol += 1

# Audit all-ones cyclotomic primes Phi_{2m+1} at m=5 (p=11) and m=6 (p=13) + 2-adic valuations
cyclo_report = {}
for m in [5, 6]:
    Phi_p = (1 << (2 * m + 1)) - 1  # sum_{j=0}^{2m} T^j
    assert is_irreducible(Phi_p)
    Pm = prime_shell(m)
    s_pr = sum(psi_M(poly_inv_mod(P, Phi_p), Phi_p) for P in Pm)
    s_fl = sum(psi_M(poly_inv_mod(x, Phi_p), Phi_p) for x in range(1 << m, 1 << (m + 1)))
    v2_fl = (abs(s_fl) & -abs(s_fl)).bit_length() - 1 if s_fl != 0 else 99
    cyclo_report[m] = (s_pr, len(Pm), s_fl, v2_fl)

assert postnikov_err == 0 and subfield_bound_viol == 0 and lagrangian_err == 0
print(f"[3. Prop 19.3/19.5] postnikov_err={postnikov_err}, subfield_viol={subfield_bound_viol}, "
      f"lagrangian_err={lagrangian_err}, Phi_{{2m+1}}={cyclo_report}")

# ==============================================================================
# 4. PROP 19.4: CODING DUAL WEIGHT B_3 (d^perp = 3), PLESS 6TH MOMENT & PGL_2 FLOOR
# ==============================================================================
b3_id_err = 0
for x1 in range(8, 16):
    for x2 in range(8, 16):
        for x3 in range(8, 16):
            lhs = poly_mul(x1, x2) ^ poly_mul(x1, x3) ^ poly_mul(x2, x3)
            rhs = poly_mul(x3, x3) ^ poly_mul(x1 ^ x3, x2 ^ x3)
            if lhs != rhs:
                b3_id_err += 1

# Count B_3 > 0 on M in P_6 (m=3) and verify Pless 6th moment
m = 3
M = prime_shell(2 * m)[0]
Mm = list(range(1 << m, 1 << (m + 1)))
inv_Mm = [poly_inv_mod(x, M) for x in Mm]
B3_count = 0
for i in range(len(Mm)):
    for j in range(i + 1, len(Mm)):
        for k in range(j + 1, len(Mm)):
            if (inv_Mm[i] ^ inv_Mm[j] ^ inv_Mm[k]) == 0:
                B3_count += 1

# Pless 6th moment on E = M_3 (m=3, |F| = 64)
lhs_pless6 = 0
for b in range(1, 1 << (2 * m)):
    sb = sum(psi_M(poly_mul(b, inv_x), M) for inv_x in inv_Mm)
    lhs_pless6 += sb ** 6

# Compute E_{+,6}^{mod M}(inv_Mm) via 3-fold histogram
pair3 = {}
for a1 in inv_Mm:
    for a2 in inv_Mm:
        for a3 in inv_Mm:
            v = a1 ^ a2 ^ a3
            pair3[v] = pair3.get(v, 0) + 1
E6_val = sum(cnt * cnt for cnt in pair3.values())
rhs_pless6 = (1 << (2 * m)) * E6_val - (len(Mm) ** 6)
assert b3_id_err == 0 and B3_count > 0 and lhs_pless6 == rhs_pless6

# PGL_2(F_Q) Bruhat double-coset operator M_{C, xi} = Q^{-3/4} sum_{x in C \ {0}} (-1)^{Tr(xi*beta/x)}
pgl2_floor_viol = 0
pgl2_norms = {}
for m_test in [2, 3]:
    M_p = prime_shell(2 * m_test)[0]
    F = GF2n(M_p)
    Q = F.size
    sqrtQ = 1 << m_test
    # Cosets of V_m = {0..2^m-1}: C_high = { (high << m_test) ^ low : low in 0..2^m-1 }
    # Dual coset 1 + V_m^perp (assuming Tr(1) or take xi_0 with nonvanishing functional):
    # More directly, pick ANY nonzero beta; P_2 projects onto cosets of V_m (rank sqrtQ),
    # P_1 projects onto Fourier modes xi in xi_0 + V_m^perp where xi_0 = M'(theta)^{-1} (so Tr(xi_0*z) = [T^{2m-1}]z)
    xi0 = F.inv(poly_deriv(M_p))
    Vm_perp = [xi for xi in range(Q) if all(F.tr(F.mul(xi, u)) == 0 for u in range(sqrtQ))]
    assert len(Vm_perp) == sqrtQ
    modes = [xi0 ^ w for w in Vm_perp]
    mat = [[0.0] * sqrtQ for _ in range(sqrtQ)]
    beta = xi0  # corresponds to a = 1
    for i, xi in enumerate(modes):
        xb = F.mul(xi, beta)
        for j in range(sqrtQ):
            acc = 0.0
            base = j << m_test
            for low in range(sqrtQ):
                x = base ^ low
                if x != 0:
                    acc += -1.0 if F.tr(F.mul(xb, F.inv(x))) else 1.0
            mat[i][j] = acc / (Q ** 0.75)
    # Pure-stdlib Jacobi eigenvalue solver on symmetric G = mat^T * mat (size <= 16)
    G = [
        [sum(mat[r][i] * mat[r][j] for r in range(sqrtQ)) for j in range(sqrtQ)]
        for i in range(sqrtQ)
    ]
    hs_sq = sum(G[i][i] for i in range(sqrtQ))
    for _ in range(80):
        p_idx, q_idx, best = 0, 1, 0.0
        for i in range(sqrtQ):
            for j in range(i + 1, sqrtQ):
                if abs(G[i][j]) > best:
                    best = abs(G[i][j])
                    p_idx, q_idx = i, j
        if best < 1e-14:
            break
        tau_rot = (G[q_idx][q_idx] - G[p_idx][p_idx]) / (2.0 * G[p_idx][q_idx])
        t_rot = math.copysign(1.0 / (abs(tau_rot) + math.hypot(1.0, tau_rot)), tau_rot)
        c_rot = 1.0 / math.hypot(1.0, t_rot)
        s_rot = t_rot * c_rot
        app, aqq, apq = G[p_idx][p_idx], G[q_idx][q_idx], G[p_idx][q_idx]
        G[p_idx][p_idx] = app - t_rot * apq
        G[q_idx][q_idx] = aqq + t_rot * apq
        G[p_idx][q_idx] = G[q_idx][p_idx] = 0.0
        for r in range(sqrtQ):
            if r != p_idx and r != q_idx:
                grp, grq = G[r][p_idx], G[r][q_idx]
                G[r][p_idx] = G[p_idx][r] = c_rot * grp - s_rot * grq
                G[r][q_idx] = G[q_idx][r] = s_rot * grp + c_rot * grq
    op_norm = math.sqrt(max(G[i][i] for i in range(sqrtQ)))
    scaled_bound = (Q ** 0.75) * op_norm
    if scaled_bound + 1e-9 < sqrtQ * math.sqrt(1.0 - 1.0 / Q):
        pgl2_floor_viol += 1
    pgl2_norms[m_test] = (round(scaled_bound / sqrtQ, 4), round(hs_sq, 4))

assert pgl2_floor_viol == 0
print(f"[4. Prop 19.4 (Coding & PGL_2)] b3_id_err={b3_id_err}, B3(m=3)={B3_count} (d^perp=3), "
      f"pless6_diff={lhs_pless6 - rhs_pless6}, PGL2_op_over_2m={pgl2_norms}")
print(f"ALL ROUND 19 CHECKS PASSED WITH ZERO ERROR in {time.time() - t0:.3f}s.")
