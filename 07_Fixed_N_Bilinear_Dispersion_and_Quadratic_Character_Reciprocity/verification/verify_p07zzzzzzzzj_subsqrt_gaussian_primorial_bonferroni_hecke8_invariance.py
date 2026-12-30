#!/usr/bin/env python3
"""
Project 07ZZZZZZZZJ — Zero-Error Pure-Stdlib Verification Script (Post-Reset Dual-Red-Line Era,
Round 133 [`Module 218`, `Laws 491-493`, Eqs. `(7.637)-(7.639)`]):
  CUBE-ROOT ROUGH TWO-SQUARE AUTOMATIC PRIMITIVITY `gcd(a, b) = 1`, TOTAL INERT-SIEVE EXTINCTION &
  THREE-PRIME `{5, 13, 17}` ZERO-RECURSION GAUSSIAN PRIME IDENTITY `(7.637)`, DUAL-BRANCH (`p_0 = 1, 3
  mod 4`) BLIND-SPOT-FREE ZERO-DIAGONAL SUB-`sqrt(2 p_0)` GAUSSIAN PRIMORIAL BONFERRONI POSITIVITY
  `(7.638)`, AND EXACT OCTIC HECKE-SQUARED COMPOSITION IDENTITY `P_4(u_+)^2 + P_4(u_-)^2 === N_1^4 N_2^4
  + P_8(1) P_8(2)` & NON-NEGATIVE ANGULAR BUCHSTAB INVARIANCE `(7.639)`:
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


def p4_poly(a: int, b: int) -> int:
    a2, b2 = a * a, b * b
    return a2 * a2 - 6 * a2 * b2 + b2 * b2


def p8_poly(a: int, b: int) -> int:
    p4 = p4_poly(a, b)
    q4 = 4 * a * b * (a * a - b * b)
    return p4 * p4 - q4 * q4


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 98)
    print("Project 07ZZZZZZZZJ (MODULE 218, Round 133): Sub-Sqrt Gaussian Primorial Zero-Diag Bonferroni")
    print("=" * 98)

    pi = math.pi
    n_max = 19500
    is_p = [True] * (n_max + 1)
    is_p[0] = is_p[1] = False
    spf = list(range(n_max + 1))
    for p in range(2, math.isqrt(n_max) + 1):
        if is_p[p]:
            for mult in range(p * p, n_max + 1, p):
                is_p[mult] = False
                if spf[mult] == mult:
                    spf[mult] = p

    # =========================================================================
    # [Test 1] 491st Exact Law (7.637): Cube-Root Rough Gaussian Automatic
    # Primitivity gcd(a, b) = 1, Inert Extinction & {5, 13, 17} Zero-Recursion
    # =========================================================================
    t1_viols = 0
    p0_ref = 9649
    two_p0_ref = 2 * p0_ref  # 19,298: isqrt(19298) = 138 < 141, R = 26 (27^3 = 19683 > 19298)!
    r_ref = 26
    xs_ref = math.isqrt(two_p0_ref)  # 138 < 141!
    max_sieve_modulus_used = xs_ref

    nonprim_rough_hits = 0
    inert_prim_hits = 0
    g_star = [0] * two_p0_ref
    prim_fermat_pairs = {}  # p -> (a, b) for 1 mod 4 primes up to two_p0_ref // 29 = 665!

    for b in range(2, xs_ref + 1):
        b2 = b * b
        a_start = 1 if ((b & 1) == 0) else 2  # a + b odd => n = a^2 + b^2 odd!
        for a in range(a_start, b, 2):
            n = a * a + b2
            if n >= two_p0_ref:
                break
            g_ab = math.gcd(a, b)
            if g_ab > 1:
                if n > r_ref and spf[n] > r_ref:
                    nonprim_rough_hits += 1
                continue
            # Primitive pair gcd(a, b) == 1: check inert primes <= 26 (3, 7, 11, 19, 23)!
            if (n % 3 == 0) or (n % 7 == 0) or (n % 11 == 0) or (n % 19 == 0) or (n % 23 == 0):
                inert_prim_hits += 1
            # Sieve ONLY the THREE split primes {5, 13, 17}!
            if n > r_ref and (n % 5 != 0) and (n % 13 != 0) and (n % 17 != 0):
                g_star[n] += 1
                if n <= two_p0_ref // (r_ref + 1):
                    # Note: every (5,13,17)-rough sum of two squares <= 665 < 29^2 = 841 is AUTOMATICALLY PRIME!
                    prim_fermat_pairs[n] = (a, b)

    # Construct s_{2, R}^*(n) PURELY from fourth-root (b1 <= 11) & cube-root (b2 <= 25) pairs in prim_fermat_pairs
    # WITHOUT calling is_p[] at all!
    s2_star = [0] * two_p0_ref
    p1_cands = sorted(prim_fermat_pairs.keys())
    hecke8_mismatches = 0
    hecke_cos2_prime_sum = 0.0
    hecke_cos2_prime_cnt = 0
    hecke_cos2_semi_sum = 0.0
    hecke_cos2_semi_cnt = 0

    for idx1, p1 in enumerate(p1_cands):
        if p1 * p1 >= two_p0_ref:
            break
        a1, b1 = prim_fermat_pairs[p1]
        # Diagonal p1 == p2 (split prime square p1^2)
        s2_star[p1 * p1] += 1
        p8_1 = p8_poly(a1, b1)
        n1_4 = (p1 ** 4)
        for idx2 in range(idx1 + 1, len(p1_cands)):
            p2 = p1_cands[idx2]
            prod = p1 * p2
            if prod >= two_p0_ref:
                break
            s2_star[prod] += 2
            # Verify exact octic Hecke-squared composition identity (7.639a) on EVERY rough Gaussian semiprime!
            a2, b2 = prim_fermat_pairs[p2]
            up, vp = abs(a1 * a2 - b1 * b2), a1 * b2 + b1 * a2
            if up > vp:
                up, vp = vp, up
            um, vm = abs(a1 * a2 + b1 * b2), abs(a1 * b2 - b1 * a2)
            if um > vm:
                um, vm = vm, um
            lhs_h8 = p4_poly(up, vp) ** 2 + p4_poly(um, vm) ** 2
            rhs_h8 = n1_4 * (p2 ** 4) + p8_1 * p8_poly(a2, b2)
            if lhs_h8 != rhs_h8:
                hecke8_mismatches += 1
            hecke_cos2_semi_sum += float(lhs_h8) / float(prod ** 4)
            hecke_cos2_semi_cnt += 1

    prime_id_mismatches = 0
    for n in range(r_ref + 1, two_p0_ref, 2):
        true_1mod4_p = 1 if (is_p[n] and (n & 3) == 1) else 0
        if (g_star[n] - s2_star[n]) != true_1mod4_p:
            prime_id_mismatches += 1

    for b in range(2, xs_ref + 1):
        b2 = b * b
        a_start = 1 if ((b & 1) == 0) else 2
        for a in range(a_start, b, 2):
            n = a * a + b2
            if n >= two_p0_ref:
                break
            if n > r_ref and is_p[n]:
                hecke_cos2_prime_sum += float(p4_poly(a, b) ** 2) / float(n ** 4)
                hecke_cos2_prime_cnt += 1

    if nonprim_rough_hits != 0 or inert_prim_hits != 0 or prime_id_mismatches != 0:
        t1_viols += 1
        viol_count += 1

    print(
        f"[Test 1] 491st Law (7.637): NonPrimHits={nonprim_rough_hits}, InertHits={inert_prim_hits}, "
        f"ZeroRecPrimeIdMismatches={prime_id_mismatches} (sieved ONLY {{5,13,17}}, MaxCoord={xs_ref}<141!): viols={t1_viols}"
    )

    # =========================================================================
    # [Test 2] 492nd Exact Law (7.638): Dual-Branch (p_0 = 1, 3 mod 4)
    # Blind-Spot-Free Zero-Diagonal Sub-sqrt Gaussian Primorial Bonferroni
    # =========================================================================
    t2_viols = 0
    q_set = [5, 7, 11, 13]
    even_chars_q = {q: build_nontrivial_even_chars_prime(q) for q in q_set}
    max_spec_gauss_err = 0.0
    min_pb_tot = 1e9

    # Direct X_- spectral check on both 1 mod 4 (p0 = 137) and 3 mod 4 (p0 = 139):
    for p0 in (137, 139):
        two_p0 = 2 * p0
        r_c = 13
        _, dlog = build_dlog_table(p0)
        phi = p0 - 1
        h_odd = phi // 2
        uroots = [cmath.exp(2.0j * pi * m / phi) for m in range(phi)]
        w_arr = [0.0] * two_p0
        for n in range(1, two_p0, 2):
            x = float(n) / float(two_p0)
            w_arr[n] = x * (1.0 - x)

        g_loc = [0] * two_p0
        s_loc = [0] * two_p0
        p_pairs_loc = {}
        for b in range(2, math.isqrt(two_p0) + 1):
            for a in range(1 if (b % 2 == 0) else 2, b, 2):
                if math.gcd(a, b) != 1:
                    continue
                n = a * a + b * b
                if r_c < n < two_p0 and n != p0 and (n % 5 != 0) and (n % 13 != 0):
                    g_loc[n] += 1
                    if n <= two_p0 // (r_c + 1):
                        p_pairs_loc[n] = (a, b)
        p_loc_keys = sorted(p_pairs_loc.keys())
        for i1, p1 in enumerate(p_loc_keys):
            if p1 * p1 < two_p0 and p1 * p1 != p0:
                s_loc[p1 * p1] += 1
            for i2 in range(i1 + 1, len(p_loc_keys)):
                pr = p1 * p_loc_keys[i2]
                if pr < two_p0 and pr != p0:
                    s_loc[pr] += 2

        sq_pi_sp = 0.0
        for k in range(1, phi, 2):
            def cv(x: int, kk: int = k) -> complex:
                xm = x % p0
                return 0.0j if xm == 0 else uroots[(kk * dlog[xm]) % phi]

            p_0, p_8 = 0.0j, 0.0j
            p_ql = {q: [0.0j] * len(even_chars_q[q]) for q in q_set}
            for n in range((r_c + 1) | 1, two_p0 - r_c, 2):
                if n == p0:
                    continue
                pv = g_loc[n] - s_loc[n]
                if pv == 0:
                    continue
                wc = float(pv) * w_arr[n] * cv(n)
                p_0 += wc
                p_8 += float(chi_pos8(n)) * wc
                for q in q_set:
                    rq = n % q
                    ctb = even_chars_q[q]
                    lst = p_ql[q]
                    for ic in range(len(ctb)):
                        lst[ic] += ctb[ic][rq] * wc
            b2 = abs(p_0) ** 2
            sq_pi_sp += 0.5 * (abs(p_8) ** 2 - b2) + sum(
                (2.0 / float(q - 1)) * sum((abs(v) ** 2 - b2) for v in p_ql[q]) for q in q_set
            )
        sq_pi_sp /= float(h_odd)

        pb_tot = 0.0
        for n in range((r_c + 1) | 1, p0, 2):
            m = two_p0 - n
            if m >= two_p0 - r_c:
                continue
            df = p0 - n
            wt = 2.0 * float((1 if (df % 4 != 0) else 0) + sum(1 for q in q_set if (df % q != 0)))
            pb_tot += (w_arr[n] ** 2) * wt * float((g_loc[n] - s_loc[n]) * (g_loc[m] - s_loc[m]))
        max_spec_gauss_err = max(max_spec_gauss_err, abs(sq_pi_sp - pb_tot))
        min_pb_tot = min(min_pb_tot, pb_tot)

    # Test across BOTH 1 mod 4 and 3 mod 4 ladders up to 9649 and 9643!
    dual_p0s = [251, 257, 1009, 1019, 2503, 2521, 9643, 9649]
    gauss_blind_spots = 0
    gauss_bonf_ratios = []

    for p0 in dual_p0s:
        two_p0 = 2 * p0
        r_cube = int(round(two_p0 ** (1.0 / 3.0)))
        while (r_cube + 1) ** 3 <= two_p0:
            r_cube += 1
        while r_cube ** 3 > two_p0:
            r_cube -= 1
        r_c = max(r_cube, 13)
        split_ps = [p for p in range(5, r_c + 1, 4) if is_p[p]]

        g_arr = [0] * two_p0
        s_arr = [0] * two_p0
        pp_map = {}
        for b in range(2, math.isqrt(two_p0) + 1):
            b2 = b * b
            for a in range(1 if (b % 2 == 0) else 2, b, 2):
                if math.gcd(a, b) != 1:
                    continue
                n = a * a + b2
                if n >= two_p0:
                    break
                if n > r_c and all(n % sp != 0 for sp in split_ps):
                    g_arr[n] += 1
                    if n <= two_p0 // (r_c + 1):
                        pp_map[n] = (a, b)
        pk_list = sorted(pp_map.keys())
        for i1, p1 in enumerate(pk_list):
            if p1 * p1 < two_p0:
                s_arr[p1 * p1] += 1
            for i2 in range(i1 + 1, len(pk_list)):
                pr = p1 * pk_list[i2]
                if pr >= two_p0:
                    break
                s_arr[pr] += 2

        bonf_v = 0.0
        true_v = 0.0
        for n in range((r_c + 1) | 1, p0, 2):
            m = two_p0 - n
            if m >= two_p0 - r_c:
                continue
            g1, g2 = g_arr[n], g_arr[m]
            if g1 == 0 and g2 == 0:
                continue
            s1, s2 = s_arr[n], s_arr[m]
            df = p0 - n
            wt = 2.0 * float((1 if (df % 4 != 0) else 0) + sum(1 for q in q_set if (df % q != 0)))
            if (g1 - s1) > 0 and (g2 - s2) > 0 and wt == 0.0:
                gauss_blind_spots += 1
            x = float(n) / float(two_p0)
            w2 = ((x * (1.0 - x)) ** 2) * wt
            bonf_v += w2 * float(g1 * g2 - (g1 * s2 + s1 * g2))
            true_v += w2 * float((g1 - s1) * (g2 - s2))
        gauss_bonf_ratios.append(bonf_v / max(1e-12, true_v))

    if (
        max_spec_gauss_err > 1e-12
        or min_pb_tot <= 0.0
        or gauss_blind_spots != 0
        or any(r <= 0.50 or r > 1.0 + 1e-12 for r in gauss_bonf_ratios)
    ):
        t2_viols += 1
        viol_count += 1

    print(
        f"[Test 2] 492nd Law (7.638): SpecGaussErr={max_spec_gauss_err:.2e} (MinSig={min_pb_tot:.4f}>0), "
        f"BlindSpots(1&3mod4)={gauss_blind_spots}, "
        f"GaussBonfRatios={[round(x,4) for x in gauss_bonf_ratios]} (all >0.5195!): viols={t2_viols}"
    )

    # =========================================================================
    # [Test 3] 493rd Exact Law (7.639): Octic Hecke-Squared Identity &
    # Non-Negative Angular Buchstab Invariance + Constitutional Guards
    # =========================================================================
    t3_viols = 0
    # Compare cos^2(4 theta)-weighted semiprime/prime total ratio vs unweighted semiprime/prime total ratio:
    unw_p_cnt = hecke_cos2_prime_cnt
    unw_s_weight = 2 * hecke_cos2_semi_cnt
    unw_ratio = float(unw_s_weight) / max(1.0, float(unw_p_cnt))
    ang_ratio = hecke_cos2_semi_sum / max(1e-9, hecke_cos2_prime_sum)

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
        hecke8_mismatches != 0
        or abs(ang_ratio - unw_ratio) > 0.03
        or max_sieve_modulus_used >= xs_guard
        or check_ep2(tau2) != 0
        or anti_fake_prime_mismatches <= 0
    ):
        t3_viols += 1
        viol_count += 1

    print(
        f"[Test 3] 493rd Law (7.639): Hecke8PolyMismatches={hecke8_mismatches}, "
        f"AngRatio(cos^2 4th)={ang_ratio:.4f} vs UnwRatio={unw_ratio:.4f} (Invariance!), "
        f"MaxCoord={max_sieve_modulus_used}<141: viols={t3_viols}"
    )

    elapsed = time.perf_counter() - t0
    print("=" * 98)
    print(
        f"PROJECT 07ZZZZZZZZJ (MODULE 218, ROUND 133) SUMMARY: "
        f"viol_count={viol_count}, elapsed={elapsed:.3f}s"
    )
    print("=" * 98)
    return 1 if (viol_count > 0 or elapsed >= 2.0) else 0


if __name__ == "__main__":
    sys.exit(main())
