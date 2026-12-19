"""
verify_r17_01.py — Round 17 Surgical Algebraic Identity & Bound Verification (1 / 2 Quota, < 3s)
Zero-error machine verification of the exact finite-degree identities and deterministic bounds proved in Round 17:
1. Lemma 17.1: Sharp wraparound 6-fold prime reciprocal energy bound E_{+,6}^{mod M}(P_k') <= 15|P_k'|^3 + 6|P_k'|^3 1_{5k > d_M} 2^{5k - d_M},
   including exact zero distinct-6-tuple wraparound at the boundary 5k = d_M (k=5, d_M=25) due to monic T^{5k} cancellation,
   and strict uniqueness of V_2 = p_4 p_5 p_6 given (p_1, p_2, p_3, Q) in the balanced semiprime band 3k < d_M < 5k (k=5, d_M=22, m=11).
2. Theorem 17.3: Pascal-Bonferroni algebraic sieve remainder inequality |1_{w=0} - sum_{j=0}^K (-1)^j C(w, j)| <= C(w, K+1).
3. Theorem 17.5: Cartier-Leibniz formal-derivative kernel congruence C^2 h^4 + C Q_0' h == R_h^2 (mod Q_0) and
   |ker B_C| <= 4^{omega(Q_0)} 2^{max(0, d_0 - d_Z)} across all squarefree Q_0 in M_{d_0}^{sqf} (d_0 = 3, 4) and all C in (F_2[T]/(Q_0))^x.
4. Proposition 17.6:
   (i) Dual-number Cartier-Frobenius trace identity on M = Q_0^2 (Q_0 in P_m, m = 4, 5, 6);
   (ii) Self-reciprocal modulus reversal duality Res_inf(a P^{-1}_M / M) == Res_inf(a^v (P^*)^{-1}_M / M).
5. NoGo #109: Complete absence of 1D F_{2^d}-lines gamma * F_{2^d} inside V_m = P_{<m}(theta) for all M in P_{2m} (m = 4, d in {2, 4}).
"""
import math
import time
from itertools import combinations, product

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

def poly_rev(a: int, deg_pad: int) -> int:
    res = 0
    for j in range(deg_pad + 1):
        if (a >> j) & 1:
            res ^= (1 << (deg_pad - j))
    return res

def res_inf(num: int, den: int) -> int:
    d = poly_deg(den)
    rem = poly_divmod(num, den)[1]
    return (rem >> (d - 1)) & 1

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

def omega_sqf(f: int):
    d = poly_deg(f)
    rem = f
    cnt = 0
    for k in range(1, d + 1):
        for p in monic_shell(k):
            if not is_irred(p):
                continue
            q, r = poly_divmod(rem, p)
            if r == 0:
                cnt += 1
                rem = q
                if poly_divmod(rem, p)[1] == 0:
                    return -1  # not squarefree
    return cnt

def gf_pow_mod(a: int, e: int, mod_p: int) -> int:
    res = 1
    base = poly_mod(a, mod_p)
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, base), mod_p)
        base = poly_mod(poly_mul(base, base), mod_p)
        e >>= 1
    return res

def gf_trace(a: int, mod_p: int, m: int) -> int:
    cur = poly_mod(a, mod_p)
    tr = 0
    for _ in range(m):
        tr ^= cur
        cur = poly_mod(poly_mul(cur, cur), mod_p)
    return tr  # 0 or 1 in F_2

# ==============================================================================
# 1. Verify Lemma 17.1 (Sharp 6-fold prime reciprocal energy & V_2 uniqueness)
# ==============================================================================
P5 = [p for p in monic_shell(5) if is_irred(p)]  # |P_5| = 6

# Boundary 5k = d_M: k = 5, d_M = 25 (M = T^25 ^ T^3 ^ 1, irreducible of deg 25 or monic)
M_25 = (1 << 25) ^ (1 << 3) ^ 1
inv_25 = [poly_inv_mod(p, M_25) for p in P5]
e6_25 = 0
dist6_25 = 0
for idx in product(range(len(P5)), repeat=6):
    s = 0
    for i in idx:
        s ^= inv_25[i]
    if s == 0:
        e6_25 += 1
        if len(set(idx)) == 6:
            dist6_25 += 1
bound_25 = 15 * (len(P5) ** 3)

# Balanced semiprime regime 3k < d_M < 5k: k = 5, d_M = 22 (m = 11)
M_22 = (1 << 22) ^ (1 << 1) ^ 1
inv_22 = [poly_inv_mod(p, M_22) for p in P5]
e6_22 = 0
v2_buckets = {}
v2_uniqueness_viol = 0
for idx in product(range(len(P5)), repeat=6):
    s = 0
    for i in idx:
        s ^= inv_22[i]
    if s == 0:
        e6_22 += 1
        if len(set(idx)) == 6:
            p1, p2, p3, p4, p5, p6 = [P5[i] for i in idx]
            V1 = poly_mul(poly_mul(p1, p2), p3)
            U1 = poly_mul(p2, p3) ^ poly_mul(p1, p3) ^ poly_mul(p1, p2)
            V2 = poly_mul(poly_mul(p4, p5), p6)
            U2 = poly_mul(p5, p6) ^ poly_mul(p4, p6) ^ poly_mul(p4, p5)
            F = poly_mul(U1, V2) ^ poly_mul(V1, U2)
            Q, rem = poly_divmod(F, M_22)
            assert rem == 0 and Q != 0 and poly_deg(Q) <= 5 * 5 - 1 - 22
            key = (p1, p2, p3, Q)
            if key in v2_buckets and v2_buckets[key] != V2:
                v2_uniqueness_viol += 1
            v2_buckets[key] = V2
bound_22 = 15 * (len(P5) ** 3) + 6 * (len(P5) ** 3) * (1 << (25 - 22))
print(f"[1. Lemma 17.1] k=5(|P_5|=6): At 5k=d_M=25 -> E6={e6_25} <= {bound_25}, dist6={dist6_25}; "
      f"At d_M=22(m=11) -> E6={e6_22} <= {bound_22}, V2_viol={v2_uniqueness_viol}")
assert dist6_25 == 0 and e6_25 <= bound_25
assert e6_22 <= bound_22 and v2_uniqueness_viol == 0

# ==============================================================================
# 2. Verify Theorem 17.3 (Pascal-Bonferroni exact sieve inequality)
# ==============================================================================
bonf_viol = 0
for w in range(51):
    for K in range(51):
        lhs = abs((1 if w == 0 else 0) - sum(((-1) ** j) * math.comb(w, j) for j in range(K + 1)))
        rhs = math.comb(w, K + 1)
        if lhs > rhs:
            bonf_viol += 1
print(f"[2. Thm 17.3] Pascal-Bonferroni check across 0 <= w, K <= 50: viol={bonf_viol}")
assert bonf_viol == 0

# ==============================================================================
# 3. Verify Theorem 17.5 (Cartier-Leibniz kernel congruence on M = Q_0^4)
# ==============================================================================
cartier_cong_viol = 0
cartier_size_viol = 0
tested_pairs = 0
for d0 in (3, 4):
    for Q0 in monic_shell(d0):
        w_q0 = omega_sqf(Q0)
        if w_q0 < 0:
            continue
        Q0_p = poly_deriv(Q0)
        for C in range(1, 1 << d0):
            if poly_gcd(C, Q0) != 1:
                continue
            C2 = poly_mod(poly_mul(C, C), Q0)
            CQp = poly_mod(poly_mul(C, Q0_p), Q0)
            for dZ in (d0, d0 - 1):
                tested_pairs += 1
                ker = []
                for h in range(1 << dZ):
                    ok = True
                    h2 = poly_mul(h, h)
                    for j in range(dZ):
                        # test basis z = T^j
                        z = 1 << j
                        z2 = 1 << (2 * j)
                        term = poly_mul(C, poly_mul(h, z2) ^ poly_mul(h2, z))
                        if res_inf(term, Q0) != 0:
                            ok = False
                            break
                    if ok:
                        ker.append(h)
                max_sz = (4 ** w_q0) * (1 << max(0, d0 - dZ))
                if len(ker) > max_sz:
                    cartier_size_viol += 1
                r_space = range(1 << max(0, d0 - dZ)) if d0 > dZ else [0]
                valid_rhs = {poly_mod(poly_mul(R, R), Q0) for R in r_space}
                for h in ker:
                    h4 = gf_pow_mod(h, 4, Q0)
                    lhs = poly_mod(poly_mul(C2, h4) ^ poly_mul(CQp, h), Q0)
                    if lhs not in valid_rhs:
                        cartier_cong_viol += 1
print(f"[3. Thm 17.5] Cartier-Leibniz check on {tested_pairs} (Q_0, C, d_Z) triples: "
      f"cong_viol={cartier_cong_viol}, size_viol={cartier_size_viol}")
assert cartier_cong_viol == 0 and cartier_size_viol == 0

# ==============================================================================
# 4. Verify Proposition 17.6 (Dual-number Q_0^2 trace & self-reciprocal duality)
# ==============================================================================
dual_num_err = 0
for m in (4, 5, 6):
    P_m = [p for p in monic_shell(m) if is_irred(p)]
    Q0 = P_m[0]
    M_sq = poly_mul(Q0, Q0)
    Qp_inv2 = gf_pow_mod(poly_inv_mod(poly_deriv(Q0), Q0), 2, Q0)
    for a in (1, (1 << (2 * m - 1)) ^ (1 << m) ^ 3):
        if poly_gcd(a, Q0) != 1:
            continue
        a_mod = poly_mod(a, Q0)
        ap_mod = poly_mod(poly_deriv(a), Q0)
        for y in monic_shell(m):
            if y == Q0:
                continue
            lhs = res_inf(poly_mul(a, poly_inv_mod(y, M_sq)), M_sq)
            y_inv = poly_inv_mod(poly_mod(y, Q0), Q0)
            y_inv2 = poly_mod(poly_mul(y_inv, y_inv), Q0)
            yp_mod = poly_mod(poly_deriv(y), Q0)
            t1 = poly_mod(poly_mul(ap_mod, y_inv), Q0)
            t2 = poly_mod(poly_mul(poly_mul(a_mod, yp_mod), y_inv2), Q0)
            arg = poly_mod(poly_mul(Qp_inv2, t1 ^ t2), Q0)
            rhs = gf_trace(arg, Q0, m)
            if lhs != rhs:
                dual_num_err += 1

reversal_err = 0
for m in (4, 5):
    P_m = [p for p in monic_shell(m) if is_irred(p)]
    # Construct self-reciprocal M of degree 2m
    for u in range(1 << m):
        M = (1 << (2 * m)) ^ 1
        for j in range(1, m):
            if (u >> j) & 1:
                M ^= (1 << j) ^ (1 << (2 * m - j))
        if (u & 1):
            M ^= (1 << m)
        assert poly_rev(M, 2 * m) == M
        if not is_irred(M):
            continue
        for a in (1, (1 << (2 * m - 1)) ^ 7, (1 << (m + 1)) ^ 5):
            if poly_gcd(a, M) != 1:
                continue
            # a^v(T) = (T^{3m-2} a(1/T)) mod M
            a_dual_raw = 0
            for j in range(2 * m):
                if (a >> j) & 1:
                    a_dual_raw ^= (1 << (3 * m - 2 - j))
            a_dual = poly_mod(a_dual_raw, M)
            for P in P_m:
                P_star = poly_rev(P, m)
                lhs = res_inf(poly_mul(a, poly_inv_mod(P, M)), M)
                rhs = res_inf(poly_mul(a_dual, poly_inv_mod(P_star, M)), M)
                if lhs != rhs:
                    reversal_err += 1
        break
print(f"[4. Prop 17.6] Dual-number Q_0^2 trace err={dual_num_err}; Self-reciprocal reversal err={reversal_err}")
assert dual_num_err == 0 and reversal_err == 0

# ==============================================================================
# 5. Verify NoGo #109 (Zero 1D F_{2^d}-lines inside V_m for all M in P_{2m}, m=4)
# ==============================================================================
m = 4
subfield_lines_found = 0
P_8 = [p for p in monic_shell(2 * m) if is_irred(p)]
for M in P_8:
    # Check d = 2 (F_4: x^3 = 1, order divides 3, so mult by omega in F_4 \ F_2: omega = g^{(2^8-1)/3} = g^85)
    # Find primitive element or all roots of X^4 + X = 0 and X^16 + X = 0 in F_2[T]/(M)
    F4_star = [x for x in range(1, 1 << (2 * m)) if gf_pow_mod(x, 3, M) == 1]
    F16_star = [x for x in range(1, 1 << (2 * m)) if gf_pow_mod(x, 15, M) == 1]
    assert len(F4_star) == 3 and len(F16_star) == 15
    for sub_star in (F4_star, F16_star):
        for gamma in range(1, 1 << m):
            if all(poly_deg(poly_mod(poly_mul(gamma, c), M)) < m for c in sub_star):
                subfield_lines_found += 1
print(f"[5. NoGo #109] Checked all {len(P_8)} prime moduli M in P_8 (d in {{2, 4}}): subfield_lines_found={subfield_lines_found}")
assert subfield_lines_found == 0

print(f"ALL ROUND 17 CHECKS PASSED WITH ZERO ERROR in {time.time() - t0:.3f}s.")
