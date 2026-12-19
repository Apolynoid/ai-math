"""
verify_r17_02.py — Round 17 Wave-2 Exact Identity & Cubic-Ramified Verification (2 / 2 Quota, < 3s)
Zero-error machine verification of Wave-2 theorems and structural identities:
1. Theorem 17.5' (Cubic & General Prime-Power Ramified Moduli M = Q_0^3):
   - Exact z-subspace collapse: sum_{z in P_{<d_Z}} psi_{Q_0^3}(b (y_0 ^ Q_0 z)^{-1}) == 2^{d_Z} * psi_{Q_0^3}(b y_0^{-1}) * 1_{deg N_u < 2 d_0 - d_Z};
   - Exact Weyl-Cartier collapse: Res_inf(w (N_{u ^ h} ^ N_u ^ N_h) / Q_0^2) == B_{C_w}(h, u) for all (w, h, u).
2. Proposition 17.8(1) (Exact DFI Arithmetic-Progression Divisor-Sign Avatar):
   - S_prime(M; a) == sum_{k in P_{<m}} (-1)^{[T^{m-1}]k} omega_{P_m'}(k M ^ a) and S(M; a) == sum_{k in P_{<m}} (-1)^{[T^{m-1}]k} tau_m'(k M ^ a).
3. Proposition 17.8(2) (Untwisted Voronoi Kloosterman Difference Formula):
   - 2^m * S(M; a) == sum_{eta in P_{<m-1}} Kl_M(eta, a) - sum_{eta in M_{m-1}} Kl_M(eta, a).
4. Proposition 17.8(3) (Half-Degree Subfield Relative-Norm Reduction & Artin-Schreier Tower M = Q(T^2 ^ T) 2D Formula):
   - S(M; a) == sum_{x in M_m} (-1)^{Tr_{F_{2^m}/F_2}(L_beta(x) / N(x))} for all M in P_{2m};
   - Exact 2D Cartesian bilinear collapse on M(T) = Q(T^2 ^ T) in P_{2m} (Q in P_m, [X^{m-1}]Q = 1).
"""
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
    d = poly_deg(a)
    for j in range(1, d + 1, 2):
        if (a >> j) & 1:
            res ^= (1 << (j - 1))
    return res

def res_inf(num: int, den: int) -> int:
    d = poly_deg(den)
    rem = poly_divmod(num, den)[1]
    return (rem >> (d - 1)) & 1

def psi(num: int, den: int) -> int:
    return -1 if res_inf(num, den) else 1

def monic_shell(deg: int):
    b = 1 << deg
    return [b ^ u for u in range(b)]

def is_irred(p: int) -> bool:
    d = poly_deg(p)
    if d < 1:
        return False
    for k in range(1, d // 2 + 1):
        for f in monic_shell(k):
            if poly_divmod(p, f)[1] == 0:
                return False
    return True

def gf_pow_mod(a: int, e: int, mod_p: int) -> int:
    res = 1
    base = poly_mod(a, mod_p)
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, base), mod_p)
        base = poly_mod(poly_mul(base, base), mod_p)
        e >>= 1
    return res

def gf_trace(a: int, mod_p: int, deg_ext: int) -> int:
    cur = poly_mod(a, mod_p)
    tr = 0
    for _ in range(deg_ext):
        tr ^= cur
        cur = poly_mod(poly_mul(cur, cur), mod_p)
    return tr

def cartier_odd_part(A: int, Q0: int) -> int:
    # A * Q0 = E(T^2) ^ T * O_tilde(T^2) -> extract O_tilde(T)
    prod = poly_mul(poly_mod(A, Q0), Q0)
    d = poly_deg(prod)
    out = 0
    for j in range(1, d + 1, 2):
        if (prod >> j) & 1:
            out ^= (1 << ((j - 1) // 2))
    return out

# ==============================================================================
# 1. Verify Theorem 17.5' (Cubic Ramified Modulus M = Q_0^3)
# ==============================================================================
q0_cube_z_err = 0
q0_cube_weyl_err = 0
for d0, dZ in ((4, 2),):  # m = 6, deg(M) = 12, d0 = 4, dZ = 2
    Q0_list = [q for q in monic_shell(d0) if is_irred(q)] + [poly_mul(0b11, 0b1011), poly_mul(0b10, poly_mul(0b11, 0b111))]  # prime & sqf composite of deg 4
    for Q0 in Q0_list:
        Q0_2 = poly_mul(Q0, Q0)
        M_3 = poly_mul(Q0_2, Q0)
        for b in (1, (1 << 11) ^ (1 << 5) ^ 3):
            if poly_gcd(b, Q0) != 1:
                continue
            # Compute N_u for all u in P_{<d0}
            N_map = {}
            for u in range(1 << d0):
                u2 = poly_mul(u, u)
                u3 = poly_mul(u2, u)
                Au = poly_mod(poly_mul(b, u3), Q0)
                Ou = cartier_odd_part(Au, Q0)
                Nu = poly_mod(poly_mul(b, u2) ^ poly_mul(Q0, Ou), Q0_2)
                N_map[u] = Nu
            # Check z-sum collapse for all r0 coprime to Q0
            for r0 in range(1, 1 << d0):
                if poly_gcd(r0, Q0) != 1:
                    continue
                u = poly_inv_mod(r0, Q0)
                y0 = poly_mul(Q0, 1 << dZ) ^ r0
                z_sum = 0
                for z in range(1 << dZ):
                    y = y0 ^ poly_mul(Q0, z)
                    z_sum += psi(poly_mul(b, poly_inv_mod(y, M_3)), M_3)
                pred = (1 << dZ) * psi(poly_mul(b, poly_inv_mod(y0, M_3)), M_3) if poly_deg(N_map[u]) < 2 * d0 - dZ else 0
                if z_sum != pred:
                    q0_cube_z_err += 1
            # Check Weyl difference == B_{C_w}(h, u) for all w, h, u
            for w in range(1, 1 << dZ):
                Cw = poly_mod(poly_mul(b, poly_mul(w, w)), Q0)
                for h in range(1 << d0):
                    h2 = poly_mul(h, h)
                    for u in range(1 << d0):
                        diff_N = N_map[u ^ h] ^ N_map[u] ^ N_map[h]
                        lhs = res_inf(poly_mul(w, diff_N), Q0_2)
                        u2 = poly_mul(u, u)
                        rhs = res_inf(poly_mul(Cw, poly_mul(h, u2) ^ poly_mul(h2, u)), Q0)
                        if lhs != rhs:
                            q0_cube_weyl_err += 1
print(f"[1. Thm 17.5'] M = Q_0^3 (m=6, d_M=12): z_collapse_err={q0_cube_z_err}, weyl_cartier_err={q0_cube_weyl_err}")
assert q0_cube_z_err == 0 and q0_cube_weyl_err == 0

# ==============================================================================
# 2 & 3. Verify Proposition 17.8(1)-(2) (DFI Divisor-Sign & Untwisted Voronoi)
# ==============================================================================
dfi_err = 0
voronoi_err = 0
for m in (4, 5):
    P_m = [p for p in monic_shell(m) if is_irred(p)]
    M_shell = monic_shell(m)
    M_prime = next(f for f in monic_shell(2 * m) if is_irred(f))
    M_comp = poly_mul(P_m[0], P_m[1])
    for M in (M_prime, M_comp):
        units_M = [y for y in range(1, 1 << (2 * m)) if poly_gcd(y, M) == 1]
        invs_M = [poly_inv_mod(y, M) for y in units_M]
        for a in (1, (1 << (2 * m - 1)) ^ (1 << m) ^ 5):
            if poly_gcd(a, M) != 1:
                continue
            s_full = sum(psi(poly_mul(a, poly_inv_mod(x, M)), M) for x in M_shell if poly_gcd(x, M) == 1)
            s_prime = sum(psi(poly_mul(a, poly_inv_mod(p, M)), M) for p in P_m if poly_gcd(p, M) == 1)
            # DFI side
            dfi_full = 0
            dfi_prime = 0
            for k in range(1 << m):
                sgn = -1 if ((k >> (m - 1)) & 1) else 1
                Fk = poly_mul(k, M) ^ a
                if Fk == 0:
                    continue
                for x in M_shell:
                    if poly_gcd(x, M) == 1 and poly_mod(Fk, x) == 0:
                        dfi_full += sgn
                for p in P_m:
                    if poly_gcd(p, M) == 1 and poly_mod(Fk, p) == 0:
                        dfi_prime += sgn
            if dfi_full != s_full or dfi_prime != s_prime:
                dfi_err += 1
            # Untwisted Voronoi side
            vor_rhs = 0
            for eta in range(1 << m):
                sgn = -1 if ((eta >> (m - 1)) & 1) else 1
                kl = sum(psi(poly_mul(eta, y) ^ poly_mul(a, inv_y), M) for y, inv_y in zip(units_M, invs_M))
                vor_rhs += sgn * kl
            if vor_rhs != (1 << m) * s_full:
                voronoi_err += 1
print(f"[2-3. Prop 17.8(1)-(2)] m=4,5 (prime & twin-prime M): dfi_err={dfi_err}, voronoi_err={voronoi_err}")
assert dfi_err == 0 and voronoi_err == 0

# ==============================================================================
# 4. Verify Proposition 17.8(3) (Half-Degree Relative-Norm & Q(T^2 ^ T) 2D Sum)
# ==============================================================================
rel_norm_err = 0
as_2d_err = 0
m = 4
P_8 = [f for f in monic_shell(2 * m) if is_irred(f)]
for M in P_8:
    Mp_inv = poly_inv_mod(poly_deriv(M), M)
    for a in (1, (1 << 7) ^ 19):
        beta = poly_mod(poly_mul(a, Mp_inv), M)
        beta_conj = gf_pow_mod(beta, 1 << m, M)
        s_lhs = sum(psi(poly_mul(a, poly_inv_mod(x, M)), M) for x in monic_shell(m))
        s_rhs = 0
        for x in monic_shell(m):
            x_conj = gf_pow_mod(x, 1 << m, M)
            L_beta = poly_mod(poly_mul(beta, x_conj) ^ poly_mul(beta_conj, x), M)
            N_x = poly_mod(poly_mul(x, x_conj), M)
            N_inv = poly_inv_mod(N_x, M)
            # q_elem lies in F_{2^m} subset F_{2^{2m}}; Tr_{F_{2^m}/F_2}(q_elem) = sum_{j=0}^{m-1} q_elem^{2^j}
            q_elem = poly_mod(poly_mul(L_beta, N_inv), M)
            assert gf_pow_mod(q_elem, 1 << m, M) == q_elem
            tr_m = gf_trace(q_elem, M, m)
            s_rhs += (-1 if tr_m else 1)
        if s_lhs != s_rhs:
            rel_norm_err += 1

# Artin-Schreier composite-tower prime M(T) = Q(T^2 ^ T) for Q in P_4 with [X^3]Q = 1
P_4_tr1 = [q for q in monic_shell(4) if is_irred(q) and ((q >> 3) & 1) == 1]
for Q in P_4_tr1:
    # Build M(T) = Q(T^2 ^ T)
    M = 0
    W = 0b110  # T^2 ^ T
    W_pow = 1
    for j in range(5):
        if (Q >> j) & 1:
            M ^= W_pow
        W_pow = poly_mul(W_pow, W)
    assert is_irred(M) and poly_deg(M) == 8
    # Note: T^4 = (T^2 ^ T)^2 ^ (T^2 ^ T) ^ T? Let's compute T^4 in base W = T^2 ^ T:
    # W^2 = T^4 ^ T^2 = T^4 ^ W ^ T -> T^4 = W^2 ^ W ^ T!
    # So x(T) = T^4 ^ A(W) ^ T * B(W) = (W^2 ^ W ^ A(W)) ^ T * (1 ^ B(W))!
    Mp_inv = poly_inv_mod(poly_deriv(M), M)
    for a in (1, (1 << 7) ^ 11):
        s_lhs = sum(psi(poly_mul(a, poly_inv_mod(x, M)), M) for x in monic_shell(4))
        beta = poly_mod(poly_mul(a, Mp_inv), M)
        # Decompose beta = beta_0(W) ^ T * beta_1(W) mod M:
        # Note beta ^ beta^{2^4} = beta_1(W) * (T ^ (T^1)) = beta_1(W)!
        beta_conj = gf_pow_mod(beta, 1 << 4, M)
        b1_W = poly_mod(beta ^ beta_conj, M)
        b0_W = poly_mod(beta ^ poly_mul(0b10, b1_W), M)
        # Helper to map poly in W (evaluated mod M) to poly in X mod Q:
        # Since Q(W) = M, any f_W in F_2[W]/(Q(W)) corresponds to unique poly in X of deg < 4
        # Find b0_X, b1_X in F_2[X]/(Q) such that b0_X(W) == b0_W mod M, b1_X(W) == b1_W mod M
        W_to_X = {}
        for fX in range(1 << 4):
            val_W = 0
            wp = 1
            for j in range(4):
                if (fX >> j) & 1:
                    val_W ^= wp
                wp = poly_mod(poly_mul(wp, W), M)
            W_to_X[val_W] = fX
        b0 = W_to_X[b0_W]
        b1 = W_to_X[b1_W]
        c1 = b1
        c2 = b0
        s_2d = 0
        for A in range(1 << 2):
            u = poly_mod(0b110 ^ A, Q)  # xi^2 ^ xi ^ A(xi)
            for B in range(1 << 2):
                v = 0b1 ^ B  # 1 ^ B(xi)
                num = poly_mod(poly_mul(c1, u) ^ poly_mul(c2, v), Q)
                den = poly_mod(poly_mul(u, u) ^ poly_mul(u, v) ^ poly_mul(0b10, poly_mul(v, v)), Q)
                arg = poly_mod(poly_mul(num, poly_inv_mod(den, Q)), Q)
                s_2d += (-1 if gf_trace(arg, Q, 4) else 1)
        if s_lhs != s_2d:
            as_2d_err += 1

print(f"[4. Prop 17.8(3)] Relative-norm err={rel_norm_err}; Artin-Schreier Q(T^2^T) 2D err={as_2d_err}")
assert rel_norm_err == 0 and as_2d_err == 0

print(f"ALL WAVE-2 CHECKS PASSED WITH ZERO ERROR in {time.time() - t0:.3f}s.")
