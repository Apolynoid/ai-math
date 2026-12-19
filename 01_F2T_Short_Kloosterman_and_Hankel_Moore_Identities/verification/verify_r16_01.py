"""
verify_r16_01.py — Round 16 Surgical Identity & Structure Probe (1 / 1 Quota, < 5s)
1. Thm 16.1(2) / NoGo #106: Verifies exact threshold Delta_0 = deg(w_0) - m >= k where
   top-bit quotient bucketing p |-> H_p = floor((w_0 ^ T^m) / (p * T^{m-k})) becomes 100% injective.
2. Thm 16.2: Measures Prop 13.4 pure Type-I normalized energy E_I / 2^{3m} (and Mobius E_{I,mu} / 2^{3m})
   on the unshifted mod-a side (a = a_tilde * T^{D_1} ^ 1) for D_1 = m+1 (deg a = 2m+1) and D_1 = 2m (deg a = 3m).
3. Thm 16.4: Verifies with ZERO error across m = 4..8 (prime & composite M in M_{2m}, general deg(a) = 2m-1):
   - Res_inf(a * P^{-1}_M / M) == Res_inf(a * M^{-1}_P / P) for 100% of P in P_m (P \nmid M);
   - S_prime(M; a) == (1/m) * sum_{deg(alpha)=m in F_{2^m}, M(alpha)!=0} (-1)^{Tr(a(alpha)/(M(alpha)*D_m(alpha)))},
     where D_m(alpha) = prod_{j=1}^{m-1} (alpha ^ alpha^{2^j}).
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

def mobius_map(deg: int):
    sh = monic_shell(deg)
    primes = []
    for d in range(1, deg + 1):
        primes.extend([p for p in monic_shell(d) if is_irred(p)])
    out = {}
    for f in sh:
        rem = f
        mu = 1
        for p in primes:
            if poly_deg(p) > poly_deg(rem):
                break
            q, r = poly_divmod(rem, p)
            if r == 0:
                mu = -mu
                rem = q
                if poly_divmod(rem, p)[1] == 0:
                    mu = 0
                    break
        out[f] = mu
    return out

print("=== 1. EXTENSION 1 (Thm 16.1 / NoGo #106): Quotient-Bucket Injectivity Threshold ===")
m = 8
k = 5
P_k = [p for p in monic_shell(k) if is_irred(p)]
for d0 in [9, 10, 11, 13, 14, 15]:
    w0 = (1 << d0) ^ 37
    w1 = w0 ^ (1 << m)
    buckets = {}
    for p in P_k:
        Hp = poly_divmod(w1, p << (m - k))[0]
        buckets[Hp] = buckets.get(Hp, 0) + 1
    print(f"  m={m}, k={k}, deg(w0)={d0} (Delta_0={d0-m}): |P_k|={len(P_k)} | distinct_buckets={len(buckets)} | max_bucket_sz={max(buckets.values())}")

print("\n=== 2. EXTENSION 1 (Thm 16.2): Unshifted Mod-a Prop 13.4 Pure Type-I & Direct Mobius Energy ===")
for mp in [3, 4, 5, 6]:
    mu_m = mobius_map(mp)
    tm_shell = monic_shell(mp)
    for lbl, D1 in [("D1=m+1 (deg_a=2m+1)", mp + 1), ("D1=2m (deg_a=3m)", 2 * mp)]:
        E_1 = 0
        E_mu = 0
        for at in tm_shell:
            a_mod = (at << D1) ^ 1
            s1, smu = 0, 0
            for t in tm_shell:
                if poly_gcd(t, a_mod) == 1:
                    inv_t = poly_inv_mod(t, a_mod)
                    sg = -1 if res_inf(poly_mul(at, inv_t), a_mod) else 1
                    s1 += sg
                    smu += mu_m[t] * sg
            E_1 += s1 * s1
            E_mu += smu * smu
        norm = float(1 << (3 * mp))
        print(f"  m={mp} | {lbl}: E_I(1)/2^(3m)={E_1/norm:.5f} | E_I(mu)/2^(3m)={E_mu/norm:.5f}")

print("\n=== 3. EXTENSION 2 (Thm 16.4): Exact Galois-Trace Formula for S_prime(M; a) over F_{2^m} ===")
def gf_mul(a: int, b: int, mod_p: int) -> int:
    return poly_divmod(poly_mul(a, b), mod_p)[1]

def gf_pow(a: int, e: int, mod_p: int) -> int:
    res = 1
    base = poly_divmod(a, mod_p)[1]
    while e > 0:
        if e & 1:
            res = gf_mul(res, base, mod_p)
        base = gf_mul(base, base, mod_p)
        e >>= 1
    return res

def gf_eval_poly(poly_f: int, x: int, mod_p: int) -> int:
    # Evaluate F_2[T] polynomial poly_f at x in F_2[gamma]/(mod_p)
    res = 0
    xp = 1
    tmp = poly_f
    while tmp > 0:
        if tmp & 1:
            res ^= xp
        xp = gf_mul(xp, x, mod_p)
        tmp >>= 1
    return res

def gf_trace(x: int, deg_m: int, mod_p: int) -> int:
    tr = 0
    cur = x
    for _ in range(deg_m):
        tr ^= cur
        cur = gf_mul(cur, cur, mod_p)
    return tr  # in {0, 1}

for mp in [4, 5, 6, 7, 8]:
    Pm = [p for p in monic_shell(mp) if is_irred(p)]
    P0 = Pm[0]  # defines F_{2^m} = F_2[gamma]/(P0)
    Mp = next(p for p in monic_shell(2 * mp) if is_irred(p))
    Mc = poly_mul(Pm[0], Pm[1])
    a_val = (1 << (2 * mp - 1)) ^ 13
    for lbl, Mv in [("prime_M", Mp), ("comp_M", Mc)]:
        av = a_val if poly_gcd(a_val, Mv) == 1 else 1
        S_direct = 0
        rec_err = 0
        for P in Pm:
            if poly_gcd(P, Mv) == 1:
                ph_M = res_inf(poly_mul(av, poly_inv_mod(P, Mv)), Mv)
                ph_P = res_inf(poly_mul(av, poly_inv_mod(poly_divmod(Mv, P)[1], P)), P)
                if ph_M != ph_P:
                    rec_err += 1
                S_direct += (-1 if ph_M else 1)
        # Now evaluate Galois trace sum over alpha in F_{2^m} of exact degree m with M(alpha) != 0
        gal_sum = 0
        for alpha in range(2, 1 << mp):
            # check exact degree m: alpha^{2^j} != alpha for 1 <= j <= m-1, and compute D_m(alpha)
            Dm = 1
            cur = alpha
            deg_ok = True
            for j in range(1, mp):
                cur = gf_mul(cur, cur, P0)
                diff = alpha ^ cur
                if diff == 0:
                    deg_ok = False
                    break
                Dm = gf_mul(Dm, diff, P0)
            if not deg_ok:
                continue
            M_al = gf_eval_poly(Mv, alpha, P0)
            if M_al == 0:
                continue
            a_al = gf_eval_poly(av, alpha, P0)
            den = gf_mul(M_al, Dm, P0)
            val = gf_mul(a_al, poly_inv_mod(den, P0), P0)
            tr_bit = gf_trace(val, mp, P0)
            gal_sum += (-1 if tr_bit else 1)
        assert gal_sum % mp == 0
        S_gal = gal_sum // mp
        print(f"  m={mp} ({lbl}): |P_m|={len(Pm)} | S_prime={S_direct:+4d} (|S|/|P_m|={abs(S_direct)/len(Pm):.4f}) | "
              f"rec_err={rec_err} | galois_err={abs(S_direct - S_gal)}")

print(f"Elapsed: {time.time() - t0:.3f}s")
