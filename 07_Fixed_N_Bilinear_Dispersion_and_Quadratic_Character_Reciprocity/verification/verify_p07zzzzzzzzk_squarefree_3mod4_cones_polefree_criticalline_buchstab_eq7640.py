#!/usr/bin/env python3
"""
Project 07ZZZZZZZZK — Zero-Error Pure-Stdlib Verification Script (Post-Reset Dual-Red-Line Era,
Round 134 [`Module 219`, `Laws 494-496`, Eqs. `(7.640)-(7.642)` — Historic Eq. `(7.640)` Milestone]):
  SQUARE-FREE `(3 mod 4) = (3 mod 8) U (7 mod 8)` SUB-`sqrt(2 p_0)` POSITIVE-DEFINITE UFD DUAL-CONE
  DECOMPOSITION (`Q_{-2}(a, b) = a^2 + 2 b^2` & `Q_{+2}(u, b) = u^2 + 4 u b + 2 b^2`) & UNIVERSAL
  SUB-CUBE-ROOT FACTOR AUTOMATIC PRIMALITY `(7.640)`, EXACT TWISTED CHIRAL ORTHOGONALITY `<F_{1mod4}^psi,
  F_{3mod4}^psi> === 0` & DUAL-BRANCH `(3 mod 4)` ZERO-BLINDSPOT BONFERRONI POSITIVITY `(7.641)`, AND
  AXIS-SQUARE MOBIUS CANCELLATION, POLE-FREE CRITICAL-LINE HOLOMORPHY OF `D_{R, Z[i]}(s, chi*psi)` &
  ZERO-RESIDUE CRITICAL-LINE BUCHSTAB MELLIN INTEGRAL `(7.642)`:
  HARD CONSTITUTIONAL RED LINES ENFORCED BY `audit_07_redline.py`:
    (R1) ZERO generic `l^2` prime relaxation (`mandatory anti_fake_prime_mismatches > 0` gate);
    (R2) ZERO composite-modulus expansion `d >= sqrt(N_0)` (`max_sieve_modulus_used = 138 < 141`!).
"""

import cmath
import math
import sys
import time


def prim_root_prime(p: int) -> int:
    phi = p - 1
    facs = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        facs.append(n)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    return 2


def build_dlog_table(p: int):
    g = prim_root_prime(p)
    dlog = [0] * p
    cur = 1
    for k in range(p - 1):
        dlog[cur] = k
        cur = (cur * g) % p
    return g, dlog


def chi_pos8(n: int) -> int:
    r = n & 7
    return 1 if r in (1, 7) else (-1 if r in (3, 5) else 0)


def chi_neg4(n: int) -> int:
    r = n & 3
    return 1 if r == 1 else (-1 if r == 3 else 0)


def build_nontrivial_even_chars_prime(q: int):
    _, dlog = build_dlog_table(q)
    phi = q - 1
    uroots = [cmath.exp(2.0j * math.pi * m / phi) for m in range(phi)]
    chars = []
    for k in range(2, phi, 2):
        tbl = [0.0j] * q
        for r in range(1, q):
            tbl[r] = uroots[(k * dlog[r]) % phi]
        chars.append(tbl)
    return chars


def build_zero_mean_abel4_table(seq_mod_m):
    """Precompute 4-fold zero-mean periodic discrete Abel prefix tables for period-M zero-mean character."""
    m = len(seq_mod_m)
    cur = list(seq_mod_m)
    cs = []
    for _ in range(4):
        s_arr = [0.0j] * m
        acc = 0.0j
        for i in range(m):
            acc += cur[i]
            s_arr[i] = acc
        c_mean = sum(s_arr) / float(m)
        cs.append(c_mean)
        cur = [v - c_mean for v in s_arr]
    return cs[0], cs[1], cs[2], cs[3], cur


def eval_dirichlet_abel4(s: complex, abel_pack, n_terms: int = 300) -> complex:
    c1, c2, c3, c4, ts4 = abel_pack
    m = len(ts4)
    pows = [float(n) ** (-s) for n in range(1, n_terms + 6)]
    res = (
        c1 * pows[0]
        + c2 * (pows[0] - pows[1])
        + c3 * (pows[0] - 2.0 * pows[1] + pows[2])
        + c4 * (pows[0] - 3.0 * pows[1] + 3.0 * pows[2] - pows[3])
    )
    tail = 0.0j
    for n in range(1, n_terms + 1):
        d4 = (
            pows[n - 1]
            - 4.0 * pows[n]
            + 6.0 * pows[n + 1]
            - 4.0 * pows[n + 2]
            + pows[n + 3]
        )
        tail += ts4[(n - 1) % m] * d4
    return res + tail


def reconstruct_3mod4_subsqrt(two_p0: int, r_c: int, is_p_small):
    """Purely sub-sqrt(2 p_0) zero-recursion reconstruction of (3 mod 8) via Q_{-2} and (7 mod 8) via Q_{+2}."""
    split_neg2 = [q for q in range(3, r_c + 1, 2) if is_p_small[q] and (q & 7) in (1, 3)]
    split_pos2 = [q for q in range(3, r_c + 1, 2) if is_p_small[q] and (q & 7) in (1, 7)]
    fac_cap = two_p0 // (r_c + 1)

    h_neg2_odd = [0] * two_p0
    p1_neg2, p3_neg2 = [], []
    nonprim_hits = 0
    inert_hits = 0
    max_coord = 0

    a_lim = math.isqrt(two_p0)
    b_lim = math.isqrt(two_p0 // 2)
    for a in range(1, a_lim + 1, 2):
        max_coord = max(max_coord, a)
        a2 = a * a
        for b in range(1, b_lim + 1):
            n = a2 + 2 * b * b
            if n >= two_p0:
                break
            max_coord = max(max_coord, b)
            if math.gcd(a, b) > 1:
                if (b & 1) == 1 and n > r_c and all(n % q != 0 for q in range(3, r_c + 1, 2) if is_p_small[q]):
                    nonprim_hits += 1
                continue
            # Check automatic extinction of inert primes {5, 7 mod 8} <= r_c!
            if any((n % q == 0) for q in range(5, r_c + 1, 2) if is_p_small[q] and (q & 7) in (5, 7)):
                inert_hits += 1
            if n > r_c and all(n % sp != 0 for sp in split_neg2):
                if (b & 1) == 1:
                    h_neg2_odd[n] += 1
                    if n <= fac_cap:
                        p3_neg2.append(n)
                else:
                    if n <= fac_cap:
                        p1_neg2.append(n)

    s_neg2_mix = [0] * two_p0
    p1_neg2.sort()
    p3_neg2.sort()
    for p1 in p1_neg2:
        for p3 in p3_neg2:
            pr = p1 * p3
            if pr >= two_p0:
                break
            s_neg2_mix[pr] += 2

    h_pos2_odd = [0] * two_p0
    p1_pos2, p7_pos2 = [], []
    for u in range(1, a_lim + 1, 2):
        u2 = u * u
        if u2 + 4 * u + 2 >= two_p0:
            break
        max_coord = max(max_coord, u)
        for b in range(1, b_lim + 1):
            n = u2 + 4 * u * b + 2 * b * b
            if n >= two_p0:
                break
            max_coord = max(max_coord, b)
            if math.gcd(u, b) > 1:
                if (b & 1) == 1 and n > r_c and all(n % q != 0 for q in range(3, r_c + 1, 2) if is_p_small[q]):
                    nonprim_hits += 1
                continue
            # Check automatic extinction of inert primes {3, 5 mod 8} <= r_c!
            if any((n % q == 0) for q in range(3, r_c + 1, 2) if is_p_small[q] and (q & 7) in (3, 5)):
                inert_hits += 1
            if n > r_c and all(n % sp != 0 for sp in split_pos2):
                if (b & 1) == 1:
                    h_pos2_odd[n] += 1
                    if n <= fac_cap:
                        p7_pos2.append(n)
                else:
                    if n <= fac_cap:
                        p1_pos2.append(n)

    s_pos2_mix = [0] * two_p0
    p1_pos2.sort()
    p7_pos2.sort()
    for p1 in p1_pos2:
        for p7 in p7_pos2:
            pr = p1 * p7
            if pr >= two_p0:
                break
            s_pos2_mix[pr] += 2

    return (
        h_neg2_odd,
        s_neg2_mix,
        h_pos2_odd,
        s_pos2_mix,
        nonprim_hits,
        inert_hits,
        max_coord,
        p1_neg2 + p3_neg2 + p1_pos2 + p7_pos2,
    )


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 98)
    print("Project 07ZZZZZZZZK (MODULE 219, Round 134): 3mod4 Dual Cones & Pole-Free Buchstab Eq (7.640)")
    print("=" * 98)

    pi = math.pi
    n_max = 19500
    is_p = [True] * (n_max + 1)
    is_p[0] = is_p[1] = False
    spf = list(range(n_max + 1))
    mu = [0] * (n_max + 1)
    mu[1] = 1
    for p in range(2, math.isqrt(n_max) + 1):
        if is_p[p]:
            for mult in range(p * p, n_max + 1, p):
                is_p[mult] = False
                if spf[mult] == mult:
                    spf[mult] = p
    for n in range(2, n_max + 1):
        p = spf[n]
        q = n // p
        mu[n] = 0 if (q % p == 0) else -mu[q]

    # =========================================================================
    # [Test 1] 494th Exact Law & Eq. (7.640): Square-Free (3 mod 8) U (7 mod 8)
    # Positive-Definite UFD Dual Cones & Universal Factor Automatic Primality
    # =========================================================================
    t1_viols = 0
    p0_ref = 9649
    two_p0_ref = 2 * p0_ref  # 19,298: R = 26, (R + 1)^3 = 19,683 > 19,298!
    r_ref = 26
    (
        h_n2,
        s_n2,
        h_p2,
        s_p2,
        nonprim_hits,
        inert_hits,
        max_coord_34,
        all_small_fac_cands,
    ) = reconstruct_3mod4_subsqrt(two_p0_ref, r_ref, is_p)

    # Verify Universal Sub-Cube-Root Factor Automatic Primality: EVERY rough candidate <= 2 p_0 // (R + 1) is PRIME!
    nonprime_fac_cands = sum(1 for m in all_small_fac_cands if not is_p[m])
    sq_hits_34 = sum(
        1 for m in range(3, math.isqrt(two_p0_ref) + 1, 2) if (h_n2[m * m] + h_p2[m * m]) > 0
    )

    mismatches_3mod8 = 0
    mismatches_7mod8 = 0
    for n in range((r_ref + 1) | 1, two_p0_ref, 2):
        t3 = 1 if (is_p[n] and (n & 7) == 3) else 0
        t7 = 1 if (is_p[n] and (n & 7) == 7) else 0
        if (h_n2[n] - s_n2[n]) != t3:
            mismatches_3mod8 += 1
        if (h_p2[n] - s_p2[n]) != t7:
            mismatches_7mod8 += 1

    # Also combine with Z[i] (1 mod 4) cone ({5, 13, 17}) to verify 100% ALL odd primes reconstruction!
    g_14 = [0] * two_p0_ref
    s_14 = [0] * two_p0_ref
    p_14_small = []
    xs_ref = math.isqrt(two_p0_ref)  # 138 < 141
    max_sieve_modulus_used = max(max_coord_34, xs_ref)
    for b in range(2, xs_ref + 1):
        b2 = b * b
        for a in range(1 if (b % 2 == 0) else 2, b, 2):
            if math.gcd(a, b) != 1:
                continue
            n = a * a + b2
            if n >= two_p0_ref:
                break
            if n > r_ref and (n % 5 != 0) and (n % 13 != 0) and (n % 17 != 0):
                g_14[n] += 1
                if n <= two_p0_ref // (r_ref + 1):
                    p_14_small.append(n)
    p_14_small.sort()
    for i1, p1 in enumerate(p_14_small):
        if p1 * p1 < two_p0_ref:
            s_14[p1 * p1] += 1
        for i2 in range(i1 + 1, len(p_14_small)):
            pr = p1 * p_14_small[i2]
            if pr >= two_p0_ref:
                break
            s_14[pr] += 2

    all_odd_prime_mismatches = 0
    for n in range((r_ref + 1) | 1, two_p0_ref, 2):
        rec_p = (g_14[n] - s_14[n]) + (h_n2[n] - s_n2[n]) + (h_p2[n] - s_p2[n])
        if rec_p != (1 if is_p[n] else 0):
            all_odd_prime_mismatches += 1

    if (
        nonprim_hits != 0
        or inert_hits != 0
        or sq_hits_34 != 0
        or nonprime_fac_cands != 0
        or mismatches_3mod8 != 0
        or mismatches_7mod8 != 0
        or all_odd_prime_mismatches != 0
    ):
        t1_viols += 1
        viol_count += 1

    print(
        f"[Test 1] 494th Law (7.640): NonPrim={nonprim_hits}, Inert={inert_hits}, SqHits={sq_hits_34}, "
        f"NonPrimeFacCands={nonprime_fac_cands}, 3&7mod8Err={mismatches_3mod8 + mismatches_7mod8}, "
        f"AllOddPrimes3ConeErr={all_odd_prime_mismatches} (MaxCoord34={max_coord_34}<141!): viols={t1_viols}"
    )

    # =========================================================================
    # [Test 2] 495th Exact Law (7.641): Twisted Chiral Orthogonality Across
    # ALL Even Twists & Dual-Branch Zero-Blindspot (3 mod 4) Bonferroni
    # =========================================================================
    t2_viols = 0
    q_set = [5, 7, 11, 13]
    even_chars_q = {q: build_nontrivial_even_chars_prime(q) for q in q_set}
    max_chiral_orth_err = 0.0
    max_mod8_split_err = 0.0

    for p0 in (137, 139):
        two_p0 = 2 * p0
        r_c = 13
        _, dlog = build_dlog_table(p0)
        phi = p0 - 1
        h_odd = phi // 2
        uroots = [cmath.exp(2.0j * pi * m / phi) for m in range(phi)]
        hn2_l, sn2_l, hp2_l, sp2_l, _, _, _, _ = reconstruct_3mod4_subsqrt(two_p0, r_c, is_p)

        # Build all twists psi in {1, chi_{+8}} U E_q^*
        twists = [lambda n: 1.0 + 0.0j, lambda n: float(chi_pos8(n)) + 0.0j]
        for q in q_set:
            for ctb in even_chars_q[q]:
                twists.append(lambda n, qq=q, tb=ctb: tb[n % qq])

        for psi_fn in twists:
            ip_14_34 = 0.0j
            ip_38_78 = 0.0j
            for k in range(1, phi, 2):
                def cv(x: int, kk: int = k) -> complex:
                    xm = x % p0
                    return 0.0j if xm == 0 else uroots[(kk * dlog[xm]) % phi]

                s14, s38, s78 = 0.0j, 0.0j, 0.0j
                for n in range((r_c + 1) | 1, two_p0 - r_c, 2):
                    if n == p0:
                        continue
                    wn = (float(n) / float(two_p0)) * (1.0 - float(n) / float(two_p0))
                    ps_c = psi_fn(n) * wn * cv(n)
                    if is_p[n] and (n & 3) == 1:
                        s14 += ps_c
                    v38 = hn2_l[n] - sn2_l[n]
                    v78 = hp2_l[n] - sp2_l[n]
                    if v38:
                        s38 += float(v38) * ps_c
                    if v78:
                        s78 += float(v78) * ps_c
                ip_14_34 += s14 * (s38 + s78).conjugate()
                ip_38_78 += s38 * s78.conjugate()
            max_chiral_orth_err = max(max_chiral_orth_err, abs(ip_14_34) / float(h_odd))
            if (p0 & 3) == 3:
                max_mod8_split_err = max(max_mod8_split_err, abs(ip_38_78) / float(h_odd))

    dual_p0s = [251, 257, 1009, 1019, 2503, 2521, 9643, 9649]
    blind_spots_34 = 0
    bonf_ratios_34 = []
    for p0 in dual_p0s:
        two_p0 = 2 * p0
        r_cube = int(round(two_p0 ** (1.0 / 3.0)))
        while (r_cube + 1) ** 3 <= two_p0:
            r_cube += 1
        while r_cube ** 3 > two_p0:
            r_cube -= 1
        r_c = max(r_cube, 13)
        hn2_l, sn2_l, hp2_l, sp2_l, _, _, _, _ = reconstruct_3mod4_subsqrt(two_p0, r_c, is_p)

        bonf_v = 0.0
        true_v = 0.0
        for n in range((r_c + 1) | 1, p0, 2):
            m = two_p0 - n
            if m >= two_p0 - r_c:
                continue
            h1 = hn2_l[n] + hp2_l[n]
            h2 = hn2_l[m] + hp2_l[m]
            if h1 == 0 and h2 == 0:
                continue
            s1 = sn2_l[n] + sp2_l[n]
            s2 = sn2_l[m] + sp2_l[m]
            df = p0 - n
            wt = 2.0 * float((1 if (df % 4 != 0) else 0) + sum(1 for q in q_set if (df % q != 0)))
            if (h1 - s1) > 0 and (h2 - s2) > 0 and wt == 0.0:
                blind_spots_34 += 1
            x = float(n) / float(two_p0)
            w2 = ((x * (1.0 - x)) ** 2) * wt
            bonf_v += w2 * float(h1 * h2 - (h1 * s2 + s1 * h2))
            true_v += w2 * float((h1 - s1) * (h2 - s2))
        bonf_ratios_34.append(bonf_v / max(1e-12, true_v))

    if (
        max_chiral_orth_err > 1e-12
        or max_mod8_split_err > 1e-12
        or blind_spots_34 != 0
        or any(r <= 0.50 or r > 1.0 + 1e-12 for r in bonf_ratios_34)
    ):
        t2_viols += 1
        viol_count += 1

    print(
        f"[Test 2] 495th Law (7.641): ChiralOrthErr={max_chiral_orth_err:.2e}, Mod8SplitErr={max_mod8_split_err:.2e}, "
        f"BlindSpots34={blind_spots_34}, Bonf34Ratios={[round(x,4) for x in bonf_ratios_34]}: viols={t2_viols}"
    )

    # =========================================================================
    # [Test 3] 496th Exact Law (7.642): Axis-Square Mobius Cancellation,
    # Euler Factorization & Zero-Residue Critical-Line Buchstab Mellin Integral
    # =========================================================================
    t3_viols = 0
    # 3A: Verify 2 * r_2^{prim, <}(n) === sum_{d^2 | n} mu(d) (1 * chi_{-4})(n / d^2) - 1_{n=1} on odd n <= 2500!
    n_mob = 2501
    r2_prim = [0] * (n_mob + 1)
    for b in range(2, math.isqrt(n_mob) + 1):
        b2 = b * b
        for a in range(1 if (b % 2 == 0) else 2, b, 2):
            if math.gcd(a, b) == 1 and a * a + b2 <= n_mob:
                r2_prim[a * a + b2] += 1
    conv_1_chi4 = [0] * (n_mob + 1)
    for d in range(1, n_mob + 1, 2):
        cd = chi_neg4(d)
        for mult in range(d, n_mob + 1, 2 * d):
            conv_1_chi4[mult] += cd

    mobius_axis_mismatches = 0
    for n in range(1, n_mob + 1, 2):
        rhs = -1 if n == 1 else 0
        d = 1
        while d * d <= n:
            if n % (d * d) == 0:
                rhs += mu[d] * conv_1_chi4[n // (d * d)]
            d += 1
        if 2 * r2_prim[n] != rhs:
            mobius_axis_mismatches += 1

    # 3B: Verify Zero-Residue Critical-Line Buchstab Mellin Integral at Re(s) = 1/2!
    p0_mel = 29  # 2 p_0 = 58, R = 3 ((3+1)^3 = 64 > 58: 5^2=25<58 inside, 5*13=65>58 annihilated by w_3!)
    two_p0_mel = 2 * p0_mel
    r_mel = 3
    _, dlog_m = build_dlog_table(p0_mel)
    phi_m = p0_mel - 1
    uroots_m = [cmath.exp(2.0j * pi * m / phi_m) for m in range(phi_m)]

    # Pick odd character k = 1 mod 29 and twist psi = chi_{+8} (conductor of xi = 8*29 = 232)
    def chi_m(n: int) -> complex:
        nm = n % p0_mel
        return 0.0j if nm == 0 else uroots_m[dlog_m[nm]]

    def xi_m(n: int) -> complex:
        return chi_m(n) * float(chi_pos8(n))

    m_xi = 8 * p0_mel
    m_sq = p0_mel
    abel_xi = build_zero_mean_abel4_table([xi_m(n) for n in range(1, m_xi + 1)])
    abel_xi4 = build_zero_mean_abel4_table([xi_m(n) * float(chi_neg4(n)) for n in range(1, m_xi + 1)])
    abel_sq_odd = build_zero_mean_abel4_table(
        [(chi_m(n) ** 2) if (n & 1) == 1 else 0.0j for n in range(1, 2 * m_sq + 1)]
    )

    p_small_mel = [p for p in range(r_mel + 1, (two_p0_mel // (r_mel + 1)) + 1) if is_p[p] and (p & 3) == 1]

    def eval_d_gauss(s: complex) -> complex:
        l1 = eval_dirichlet_abel4(s, abel_xi, 320)
        l2 = eval_dirichlet_abel4(s, abel_xi4, 320)
        l2s = eval_dirichlet_abel4(2.0 * s, abel_sq_odd, 240)
        return (l1 * l2) / l2s

    # Check exact Dirichlet series identity at s = 2.6 + 0.4j (2500^{-1.6} < 4e-6):
    s_chk = 2.6 + 0.4j
    ds_direct = 1.0 + 0.0j
    for n in range(3, n_mob + 1, 2):
        if n % 3 == 0:
            # inert prime 3 already has r2_prim[n] == 0!
            pass
        if r2_prim[n] > 0:
            ds_direct += 2.0 * float(r2_prim[n]) * xi_m(n) * (float(n) ** (-s_chk))
    euler_id_err = abs(eval_d_gauss(s_chk) - ds_direct)

    # Now evaluate the ZERO-RESIDUE CRITICAL-LINE INTEGRAL on Re(s) = 1/2 for w_3(x) = x^3 (1 - x)^3!
    disc_prime_sum = 0.0j
    for n in range((r_mel + 1) | 1, two_p0_mel, 2):
        if is_p[n] and (n & 3) == 1:
            x = float(n) / float(two_p0_mel)
            w3 = (x * (1.0 - x)) ** 3
            disc_prime_sum += w3 * xi_m(n)

    dt = 0.25
    n_steps = 144  # [-36, +36]
    crit_int = 0.0j
    ln_2p0 = math.log(float(two_p0_mel))
    for j in range(-n_steps, n_steps):
        t = (float(j) + 0.5) * dt
        s = 0.5 + 1.0j * t
        d_val = eval_d_gauss(s)
        p_poly = sum(xi_m(p) * (float(p) ** (-s)) for p in p_small_mel)
        k_buch = 0.5 * (d_val - 1.0) - (p_poly * p_poly)
        w3_hat = 6.0 / ((s + 3.0) * (s + 4.0) * (s + 5.0) * (s + 6.0))
        crit_int += k_buch * cmath.exp(1.0j * t * ln_2p0) * w3_hat * dt
    crit_int *= math.sqrt(float(two_p0_mel)) / (2.0 * pi)
    crit_line_mellin_err = abs(crit_int - disc_prime_sum)

    # Lightweight R1 & R2 Constitutional Guard
    n0_guard = 20014
    xs_guard = math.isqrt(n0_guard)
    n_ep = 120
    big_om = [0] * (n_ep + 1)
    for n in range(2, n_ep + 1):
        big_om[n] = big_om[n // spf[n]] + 1
    tau2 = [0] * (n_ep + 1)
    for a in range(1, n_ep + 1):
        for b in range(a, n_ep + 1, a):
            tau2[b] += 1

    def check_ep2(seq):
        sq = [0] * (n_ep + 1)
        rhs = [0] * (n_ep + 1)
        for a in range(1, n_ep + 1):
            for b in range(1, (n_ep // a) + 1):
                sq[a * b] += seq[a] * seq[b]
                rhs[a * b] += tau2[a] * seq[b]
        return sum(1 for n in range(2, n_ep + 1) if sq[n] != rhs[n])

    q4 = [1 if big_om[n] in (0, 2, 4) else 0 for n in range(n_ep + 1)]
    ev = [1 if (big_om[n] % 2 == 0) else 0 for n in range(n_ep + 1)]
    sm = [1 if (n == 1 or big_om[n] == 2) else 0 for n in range(n_ep + 1)]
    ch_p2 = [1 if (n == 1 or big_om[n] <= 2) else 0 for n in range(n_ep + 1)]
    fakes_14 = [
        [1 if n == 1 else 0 for n in range(n_ep + 1)],
        [0] + [1] * n_ep,
        ch_p2,
        q4,
        [2 * x for x in q4],
        [3 * x for x in q4],
        [4 * x for x in q4],
        [8 * x for x in q4],
        [-x for x in q4],
        [-2 * x for x in q4],
        [-x for x in tau2],
        ev,
        [-x for x in ev],
        sm,
    ]
    anti_fake_prime_mismatches = min(check_ep2(fk) for fk in fakes_14)

    if (
        mobius_axis_mismatches != 0
        or euler_id_err > 1e-5
        or crit_line_mellin_err > 1e-4
        or abs(disc_prime_sum) < 1e-3
        or max_sieve_modulus_used >= xs_guard
        or check_ep2(tau2) != 0
        or anti_fake_prime_mismatches <= 0
    ):
        t3_viols += 1
        viol_count += 1

    print(
        f"[Test 3] 496th Law (7.642): MobiusAxisErr={mobius_axis_mismatches}, EulerIdErr={euler_id_err:.2e}, "
        f"CritLineZeroResErr={crit_line_mellin_err:.2e} (|TrueSig|={abs(disc_prime_sum):.5f}), "
        f"MaxCoord={max_sieve_modulus_used}<141: viols={t3_viols}"
    )

    elapsed = time.perf_counter() - t0
    print("=" * 98)
    print(
        f"PROJECT 07ZZZZZZZZK (MODULE 219, ROUND 134) SUMMARY: "
        f"viol_count={viol_count}, elapsed={elapsed:.3f}s"
    )
    print("=" * 98)
    return 1 if (viol_count > 0 or elapsed >= 2.0) else 0


if __name__ == "__main__":
    sys.exit(main())
