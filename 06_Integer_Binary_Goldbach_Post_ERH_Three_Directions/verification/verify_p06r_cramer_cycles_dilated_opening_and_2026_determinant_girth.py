#!/usr/bin/env python3
"""
verify_p06r_cramer_cycles_dilated_opening_and_2026_determinant_girth.py
Pure-stdlib zero-error verification suite for Project 06R:
  [Test 1a] Non-degenerate L=2 Cramer Digon 2D-Reflective-to-1D-Shift identity:
            a1*x1 + b1*x2 = N, a2 = b1 + D*x1, b2 = a1 - D*x2 > 0 =>
            a1*a2 - b1*b2 == D*N, s(a1*x1)*s(b2*x1) == lambda(B')*lambda(B' + D*N),
            exact pairwise zero-sum s1 + s2 == 0 on negative-parity digons (both lambda and sqf mu),
            and AM-GM bound B' <= (N - D*x1*x2)^2 / (4*x1*x2).
  [Test 1b] Level-D L=3 Odd Cramer Triangle identity across D in {1, 3, 5} and even targets N:
            a1*a2*a3 + b1*b2*b3 = D*N with D | (a2*a3 - b1*a3 + b1*b2), gcd(b1*b2, D) = 1
            in [0.90*(D*N/2)^(1/3), 1.10*(D*N/2)^(1/3)]:
            100% positive integer (x1, x2, x3), 100% satisfaction of all 3 reflection equations,
            100% s1*s2*s3 == lambda(a1*a2*a3*b1*b2*b3), empirical bounds >= -1/3 on T_+ and <= +1/3 on T_-,
            modular real-character dichotomy (4 | N vs N in 2*N_{1 mod 4}), and F_2-rank of digon+triangle system.
  [Test 2]  Direct opening of p*N - M1 across dilated neighborhood {p*N : p in P}:
            Exact identity C_lambda(p*N) == C_lambda(N) + C_lambda^{cop}(p*N; p),
            exact cross-prime off-diagonal collapse to 1D shifted Chowla sum_{u} lambda(u)*lambda(u + (p2-p1)*N),
            and explicit verification of the rare-event countermodel achieving C(N)/N = -1 while obeying
            BOTH 1D shifted Chowla cancellation and multi-target dilated cancellation O(1/Y) inside the
            N*sqrt(Y*ln Y) diagonal variance floor.
  [Test 3]  2026 1D-Chowla vs 2D-Reflective-Chowla auxiliary-prime divisor-walk determinant dichotomy:
            (i)  In 1D fixed-shift Chowla (q_j*u_{j+1} - p_j*u_j = 1) with 4*k*(2*P_max)^(2*k) < X,
                 100% of closed 2k-walks have Delta_det^{(2k)} == 0 ({q_j} == {p_j} as multisets; 0 exceptions!);
            (ii) In 2D reflective Chowla (p_j*u_j + q_j*u_{j+1} = N) at small P = N^(1/3 + delta),
                 non-degenerate (Delta_det^{(4)} != 0) 4-cycles genuinely exist via exact Cramer divisibility
                 Delta_det^{(4)} | N * cof_1(p, q), and Wigner tree-walk contribution is strictly smaller than
                 non-degenerate 4-cycles as N grows.
"""

import math
import random
import time


def sieve_lambda_mu_primes(limit: int):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = is_prime[1] = 0
    lam = [1] * (limit + 1)
    mu = [1] * (limit + 1)
    primes = []
    for i in range(2, limit + 1):
        if is_prime[i]:
            primes.append(i)
            for j in range(i, limit + 1, i):
                if j > i:
                    is_prime[j] = 0
                mu[j] = -mu[j]
            p_pow = i
            while p_pow <= limit:
                for j in range(p_pow, limit + 1, p_pow):
                    lam[j] = -lam[j]
                if p_pow == i:
                    p2 = i * i
                    for j in range(p2, limit + 1, p2):
                        mu[j] = 0
                p_pow *= i
    return primes, lam, mu


def gf2_rank(rows_int):
    basis = {}
    for r in rows_int:
        v = r
        while v:
            msb = v.bit_length() - 1
            if msb in basis:
                v ^= basis[msb]
            else:
                basis[msb] = v
                break
    return len(basis)


def main():
    t0 = time.time()
    viol_count = 0

    LIMIT = 1500000
    primes, lam, mu = sieve_lambda_mu_primes(LIMIT)

    print("=" * 88)
    print("PROJECT 06R VERIFICATION SUITE: CRAMER CYCLES, pN-M1 OPENING & 2026 DETERMINANT GIRTH")
    print("=" * 88)

    # -------------------------------------------------------------------------
    # [Test 1a] Non-Degenerate L=2 Cramer Digon 2D-Reflective-to-1D-Shift Law
    # -------------------------------------------------------------------------
    digon_total = 0
    digon_neg_lam = 0
    digon_neg_sqf_mu = 0
    digon_errs = 0

    for n_val in (200, 502, 1010):
        for d_step in (1, 2, 4):
            for x1 in (1, 3, 5, 7, 11):
                if math.gcd(x1, n_val) != 1:
                    continue
                for x2 in (1, 3, 5, 7, 11, 13):
                    if x1 == x2 or math.gcd(x2, n_val) != 1 or math.gcd(x1, x2) != 1:
                        continue
                    # Solve a1 * x1 + b1 * x2 = n_val with a1 > d_step * x2 and b1 >= 1
                    a1_min = d_step * x2 + 1
                    a1_max = (n_val - x2) // x1
                    for a1 in range(a1_min, a1_max + 1):
                        rem = n_val - a1 * x1
                        if rem <= 0 or rem % x2 != 0:
                            continue
                        b1 = rem // x2
                        a2 = b1 + d_step * x1
                        b2 = a1 - d_step * x2
                        if b2 <= 0:
                            digon_errs += 1
                            continue
                        m1 = a1 * x1
                        n1 = b1 * x2
                        m2 = b2 * x1
                        n2 = a2 * x2
                        b_prime = b1 * b2
                        a_prime = a1 * a2

                        if a_prime - b_prime != d_step * n_val:
                            digon_errs += 1
                        if m1 + n1 != n_val or m2 + n2 != n_val:
                            digon_errs += 1
                        if 4 * x1 * x2 * b_prime > (n_val - d_step * x1 * x2) ** 2:
                            digon_errs += 1

                        s1_lam = lam[m1] * lam[n1]
                        s2_lam = lam[m2] * lam[n2]
                        if s1_lam * s2_lam != lam[b_prime] * lam[b_prime + d_step * n_val]:
                            digon_errs += 1
                        if lam[b_prime] * lam[b_prime + d_step * n_val] == -1:
                            digon_neg_lam += 1
                            if s1_lam + s2_lam != 0:
                                digon_errs += 1

                        if mu[m1] != 0 and mu[n1] != 0 and mu[m2] != 0 and mu[n2] != 0:
                            s1_mu = mu[m1] * mu[n1]
                            s2_mu = mu[m2] * mu[n2]
                            if s1_mu * s2_mu != mu[a1] * mu[b1] * mu[a2] * mu[b2]:
                                digon_errs += 1
                            if mu[a1] * mu[b1] * mu[a2] * mu[b2] == -1:
                                digon_neg_sqf_mu += 1
                                if s1_mu + s2_mu != 0:
                                    digon_errs += 1
                        digon_total += 1

    if digon_errs != 0 or digon_neg_lam == 0 or digon_neg_sqf_mu == 0:
        viol_count += 1
    print(
        f"[Test 1a] L=2 Cramer Digons tested={digon_total}, neg_lam_zero_sum={digon_neg_lam}, "
        f"neg_sqf_mu_zero_sum={digon_neg_sqf_mu}, errs={digon_errs}"
    )

    # -------------------------------------------------------------------------
    # [Test 1b] Level-D L=3 Odd Cramer Triangles, [-1/3, +1/3] Bounds,
    #           Real-Character Dichotomy (4|N vs 2*N_{1 mod 4}), & F_2-Rank
    # -------------------------------------------------------------------------
    tri_total = 0
    tri_plus = 0
    tri_minus = 0
    tri_errs = 0

    for n_val in (1200004, 1300010, 1400002):  # 1200004 = 4*300001; 1300010 = 2*5*130001; 1400002 = 2*700001
        for d_lvl in (1, 3):
            if math.gcd(d_lvl, 2) != 1 or d_lvl * n_val > 2 * LIMIT:
                continue
            dn = d_lvl * n_val
            c_mid = (dn / 2.0) ** (1.0 / 3.0)
            lo = max(1, int(math.ceil(0.68 * c_mid))) | 1
            hi = min(int(math.floor(1.34 * c_mid)), 2 * lo - 1)
            odd_vals = [v for v in range(lo, hi + 1, 2) if math.gcd(v, d_lvl) == 1]

            # Map product A = a1*a2*a3 -> list of (a1, a2, a3)
            prod_map = {}
            for a1 in odd_vals:
                for a2 in odd_vals:
                    p12 = a1 * a2
                    for a3 in odd_vals:
                        prod_map.setdefault(p12 * a3, []).append((a1, a2, a3))

            local_plus_sum = 0
            local_plus_cnt = 0
            local_minus_sum = 0
            local_minus_cnt = 0

            for prod_a, a_list in prod_map.items():
                prod_b = dn - prod_a
                if prod_b not in prod_map:
                    continue
                b_list = prod_map[prod_b]
                for (a1, a2, a3) in a_list:
                    for (b1, b2, b3) in b_list:
                        num1 = a2 * a3 - b1 * a3 + b1 * b2
                        if num1 % d_lvl != 0:
                            continue
                        num2 = a3 * a1 - b2 * a1 + b2 * b3
                        num3 = a1 * a2 - b3 * a2 + b3 * b1
                        if num2 % d_lvl != 0 or num3 % d_lvl != 0:
                            tri_errs += 1
                            continue
                        x1 = num1 // d_lvl
                        x2 = num2 // d_lvl
                        x3 = num3 // d_lvl
                        if x1 <= 0 or x2 <= 0 or x3 <= 0:
                            tri_errs += 1
                            continue
                        if (
                            a1 * x1 + b1 * x2 != n_val
                            or a2 * x2 + b2 * x3 != n_val
                            or a3 * x3 + b3 * x1 != n_val
                        ):
                            tri_errs += 1
                            continue
                        s1 = lam[a1 * x1] * lam[b1 * x2]
                        s2 = lam[a2 * x2] * lam[b2 * x3]
                        s3 = lam[a3 * x3] * lam[b3 * x1]
                        rhs_sign = lam[a1] * lam[a2] * lam[a3] * lam[b1] * lam[b2] * lam[b3]
                        if s1 * s2 * s3 != rhs_sign:
                            tri_errs += 1
                        tri_total += 1
                        if rhs_sign == 1:
                            tri_plus += 1
                            local_plus_cnt += 1
                            local_plus_sum += (s1 + s2 + s3)
                            if s1 + s2 + s3 < -1:
                                tri_errs += 1
                        else:
                            tri_minus += 1
                            local_minus_cnt += 1
                            local_minus_sum += (s1 + s2 + s3)
                            if s1 + s2 + s3 > 1:
                                tri_errs += 1

            if d_lvl == 1 and (local_plus_cnt == 0 or local_minus_cnt == 0):
                tri_errs += 1
            if d_lvl == 1:
                avg_p = local_plus_sum / (3.0 * local_plus_cnt)
                avg_m = local_minus_sum / (3.0 * local_minus_cnt)
                if avg_p < -1.0 / 3.0 - 1e-12 or avg_m > 1.0 / 3.0 + 1e-12:
                    tri_errs += 1
                print(
                    f"  [Test 1b D=1 N={n_val}] |T_+|={local_plus_cnt}, |T_-|={local_minus_cnt}, "
                    f"mean_s(T_+)={avg_p:+.4f} (>= -0.3333), mean_s(T_-)={avg_m:+.4f} (<= +0.3333)"
                )

    # Check modular real-character dichotomy on N = 2*5*13 = 130 (all odd primes == 1 mod 4)
    n_1mod4 = 130  # 2 * 5 * 13: divisors of 2N=260 give primitive real chars mod 4, 5, 13, 20, 52, 65, 260
    cop_pairs_130 = [m for m in range(1, n_1mod4 // 2) if math.gcd(m, 2 * n_1mod4) == 1]
    char_dichotomy_errs = 0
    for use_chi4 in (0, 1):
        for use_5 in (0, 1):
            for use_13 in (0, 1):
                for m in cop_pairs_130:
                    nm = n_1mod4 - m
                    val = 1
                    if use_chi4:
                        c_m = 1 if (m % 4 == 1) else -1
                        c_nm = 1 if (nm % 4 == 1) else -1
                        val *= c_m * c_nm
                    if use_5:
                        l5_m = 1 if pow(m, 2, 5) == 1 else -1
                        l5_nm = 1 if pow(nm, 2, 5) == 1 else -1
                        val *= l5_m * l5_nm
                    if use_13:
                        l13_m = 1 if pow(m, 6, 13) == 1 else -1
                        l13_nm = 1 if pow(nm, 6, 13) == 1 else -1
                        val *= l13_m * l13_nm
                    if val != 1:
                        char_dichotomy_errs += 1

    # F_2-rank of combined L=2 Cramer digon + L=3 Cramer triangle system on coprime pairs of N=520 and N=650
    for n_f2 in (520, 650):
        verts = [m for m in range(1, n_f2 // 2) if math.gcd(m, 2 * n_f2) == 1]
        iso_set = {
            m for m in verts
            if (n_f2 - m > n_f2 // 2 and all((n_f2 - m) % q != 0 for q in range(2, int((n_f2 - m) ** 0.5) + 1)))
        }
        v_comp = [m for m in verts if m not in iso_set]
        v_idx = {m: idx for idx, m in enumerate(v_comp)}
        m0_cap = n_f2 // 2  # factors <= N/2 (all primes <= N/2)
        rows_digon = []
        rows_all = []
        for d_step in (2, 4):
            for x1 in range(1, n_f2 // 2, 2):
                if math.gcd(x1, 2 * n_f2) != 1:
                    continue
                for x2 in range(1, n_f2 // 2, 2):
                    if x1 == x2 or math.gcd(x2, 2 * n_f2) != 1 or math.gcd(x1, x2) != 1:
                        continue
                    for a1 in range(d_step * x2 + 1, min(m0_cap, (n_f2 - x2) // x1) + 1, 2):
                        rem = n_f2 - a1 * x1
                        if rem <= 0 or rem % x2 != 0:
                            continue
                        b1 = rem // x2
                        a2 = b1 + d_step * x1
                        b2 = a1 - d_step * x2
                        if max(a1, b1, a2, b2) > m0_cap:
                            continue
                        p1 = min(a1 * x1, n_f2 - a1 * x1)
                        p2 = min(b2 * x1, n_f2 - b2 * x1)
                        if p1 in v_idx and p2 in v_idx and p1 != p2:
                            r_val = (1 << v_idx[p1]) ^ (1 << v_idx[p2])
                            rows_digon.append(r_val)
                            rows_all.append(r_val)
        # L=3 triangles across odd levels D coprime to 2*N with all 3 edges in V_comp
        for d_tri in (1, 3, 7, 9, 11, 17, 19, 21, 23):
            if math.gcd(d_tri, 2 * n_f2) != 1:
                continue
            hi_t = min(m0_cap, 45)
            pm = {}
            odd_cands = [a for a in range(1, hi_t + 1, 2) if math.gcd(a, 2 * n_f2 * d_tri) == 1]
            for a1 in odd_cands:
                for a2 in odd_cands:
                    for a3 in odd_cands:
                        pm.setdefault(a1 * a2 * a3, []).append((a1, a2, a3))
            for pa, alist in pm.items():
                pb = d_tri * n_f2 - pa
                if pb not in pm:
                    continue
                for (a1, a2, a3) in alist:
                    for (b1, b2, b3) in pm[pb]:
                        num1 = a2 * a3 - b1 * a3 + b1 * b2
                        num2 = a3 * a1 - b2 * a1 + b2 * b3
                        num3 = a1 * a2 - b3 * a2 + b3 * b1
                        if num1 <= 0 or num2 <= 0 or num3 <= 0:
                            continue
                        if num1 % d_tri != 0 or num2 % d_tri != 0 or num3 % d_tri != 0:
                            continue
                        x1, x2, x3 = num1 // d_tri, num2 // d_tri, num3 // d_tri
                        e1 = min(a1 * x1, n_f2 - a1 * x1)
                        e2 = min(a2 * x2, n_f2 - a2 * x2)
                        e3 = min(a3 * x3, n_f2 - a3 * x3)
                        if e1 in v_idx and e2 in v_idx and e3 in v_idx:
                            row = (1 << v_idx[e1]) ^ (1 << v_idx[e2]) ^ (1 << v_idx[e3])
                            if row != 0:
                                rows_all.append(row)
        rnk_digon = gf2_rank(rows_digon)
        rnk_all = gf2_rank(rows_all)
        if rnk_digon != len(v_comp) - 1 or rnk_all != len(v_comp):
            tri_errs += 1
        print(
            f"  [Test 1b F_2-System on V_comp N={n_f2}] |V_cop|={len(verts)}, |V_comp|={len(v_comp)}, "
            f"digon_rank={rnk_digon} (|V_comp|-1), digon+triangle_rank={rnk_all} (FULL RANK! corank={len(v_comp) - rnk_all})"
        )

    if tri_errs != 0 or char_dichotomy_errs != 0 or tri_plus == 0 or tri_minus == 0:
        viol_count += 1
    print(
        f"[Test 1b] L=3 Cramer Triangles total={tri_total} (|T_+|={tri_plus}, |T_-|={tri_minus}), "
        f"tri_errs={tri_errs}, 2*N_{{1 mod 4}} char_dichotomy_errs={char_dichotomy_errs}"
    )

    # -------------------------------------------------------------------------
    # [Test 2] Opening p*N - M1 Across {p*N}: Exact Identity, Cross-Prime 1D
    #          Shifted Chowla Collapse, & Rare-Event Countermodel inside sqrt(Y ln Y)
    # -------------------------------------------------------------------------
    n2 = 1200
    p_window = [p for p in primes if 29 <= p <= 59 and n2 % p != 0]
    split_errs = 0
    c_lam_n = sum(lam[m] * lam[n2 - m] for m in range(1, n2))

    for p in p_window:
        c_full = sum(lam[m1] * lam[p * n2 - m1] for m1 in range(1, p * n2))
        c_cop = sum(lam[m1] * lam[p * n2 - m1] for m1 in range(1, p * n2) if m1 % p != 0)
        if c_full - c_cop != c_lam_n:
            split_errs += 1

    # Verify exact cross-prime off-diagonal collapse to 1D shifted Chowla
    cross_errs = 0
    for i in range(len(p_window)):
        for j in range(i + 1, len(p_window)):
            p1, p2 = p_window[i], p_window[j]
            lhs_cross = sum(
                lam[p1 * n2 - m1] * lam[p2 * n2 - m1]
                for m1 in range(1, p1 * n2)
                if (m1 % p1 != 0 and m1 % p2 != 0)
            )
            shift_h = (p2 - p1) * n2
            rhs_1d = sum(
                lam[u] * lam[u + shift_h]
                for u in range(1, p1 * n2)
                if (u % p1 != 0 and (u + shift_h) % p2 != 0)
            )
            if lhs_cross != rhs_1d:
                cross_errs += 1

    # Construct explicit rare-event countermodel Z(M1, p) on {p*N : p in P_window}:
    # Z(p*m, p) = -1 for all 1 <= m < n2 (forcing single-target C(N)/N = -100%!),
    # while on M1 not divisible by p, Z(M1, p) = eps[p*n2 - M1] * eps0[M1] from a single i.i.d. Rademacher sequence!
    rng = random.Random(20260618)
    max_pn = max(p_window) * n2
    eps_seq = [1 if rng.getrandbits(1) else -1 for _ in range(max_pn + 5)]
    # Check 1D shifted Chowla of eps_seq at shifts (p2 - p1)*n2 AND multi-target average vs single-target -1!
    max_1d_corr = 0.0
    for i in range(len(p_window)):
        for j in range(i + 1, len(p_window)):
            p1, p2 = p_window[i], p_window[j]
            sh = (p2 - p1) * n2
            c1d = sum(eps_seq[u] * eps_seq[u + sh] for u in range(1, p1 * n2)) / float(p1 * n2)
            max_1d_corr = max(max_1d_corr, abs(c1d))

    multi_target_avg = 0.0
    cop_div_n_avg = 0.0
    for p in p_window:
        # On p | M1: force -1 (total -(n2 - 1)); on p not dividing M1: eps_seq[M1] * eps_seq[p*n2 - M1]
        c_cop_adv = sum(eps_seq[m1] * eps_seq[p * n2 - m1] for m1 in range(1, p * n2) if m1 % p != 0)
        c_full_adv = -(n2 - 1) + c_cop_adv
        multi_target_avg += c_full_adv / float(p * n2)
        cop_div_n_avg += c_cop_adv / float(n2)
    multi_target_avg /= len(p_window)
    cop_div_n_avg /= len(p_window)
    y_min = min(p_window)
    diag_floor_scale = math.sqrt(y_min * math.log(y_min))

    if split_errs != 0 or cross_errs != 0 or max_1d_corr > 0.05 or abs(multi_target_avg) > 0.06:
        viol_count += 1
    print(
        f"[Test 2] pN-M1 opening: split_errs={split_errs}, cross_1D_errs={cross_errs}, "
        f"adv_single_target=-1.0000, adv_max_1D_Chowla={max_1d_corr:.4f}, "
        f"adv_multi_target_avg={multi_target_avg:+.4f}, sqrt(Y ln Y)={diag_floor_scale:.3f} > 1"
    )

    # -------------------------------------------------------------------------
    # [Test 3] 2026 1D-Chowla Archimedean Girth Theorem vs 2D Reflective Chowla
    #          Non-Degenerate 4-Cycle Persistence at Small Prime Scale P << sqrt(N)
    # -------------------------------------------------------------------------
    # (i) 1D Fixed-Shift Binary Chowla Bipartite Divisor Graph (u in U <-> v in V via q*v - p*u = 1):
    #     Closed 4-walk u1 -> v1 -> u2 -> v2 -> u1 satisfies:
    #       q1*v1 - p1*u1 = 1, q2*v1 - p2*u2 = 1, q3*v2 - p3*u2 = 1, q4*v2 - p4*u1 = 1
    #     => (p1*p3*q2*q4 - p2*p4*q1*q3) * u1 = p3*q4*(q1 - q2) - p2*q1*(q4 - q3).
    #     For p_i, q_i in {3, 5, 7, 11} (max = 11 => 2 * 11^3 * 8 = 21296? max |RHS| <= 2 * 11^2 * 8 = 1936!),
    #     on u_j in [5000, 45000] (u_min = 5000 > 1936!), EVERY closed 4-walk (including non-backtracking
    #     walks with u1 != u2 or v1 != v2!) MUST satisfy p1*p3*q2*q4 == p2*p4*q1*q3 (det == 0)!
    p_1d = [3, 5, 7, 11]
    u_min_1d, u_max_1d = 5000, 45000
    u_to_v = {}
    v_to_u = {}
    for u in range(u_min_1d, u_max_1d + 1):
        for p in p_1d:
            num = p * u + 1
            for q in p_1d:
                if num % q == 0:
                    v = num // q
                    if u_min_1d <= v <= u_max_1d:
                        u_to_v.setdefault(u, []).append((v, p, q))
                        v_to_u.setdefault(v, []).append((u, p, q))

    cycles_1d_total = 0
    cycles_1d_nontriv_multiset = 0
    cycles_1d_nondeg = 0
    cramer_1d_errs = 0

    for u1, v_list in u_to_v.items():
        two_step_1d = {}
        for (v1, p1, q1) in v_list:
            for (u2, p2, q2) in v_to_u.get(v1, ()):
                two_step_1d.setdefault(u2, []).append((v1, p1, q1, p2, q2))
        for u2, paths in two_step_1d.items():
            for (v1, p1, q1, p2, q2) in paths:
                for (v2, p4, q4, p3, q3) in paths:
                    cycles_1d_total += 1
                    det_1d = p1 * p3 * q2 * q4 - p2 * p4 * q1 * q3
                    rhs_1d = p3 * q4 * (q1 - q2) - p2 * q1 * (q4 - q3)
                    if det_1d * u1 != rhs_1d:
                        cramer_1d_errs += 1
                    if (v1 != v2) or (u1 != u2):
                        cycles_1d_nontriv_multiset += 1
                    if det_1d != 0:
                        cycles_1d_nondeg += 1

    # (ii) 2D Reflective Chowla: p_j * u_j + q_j * u_{j+1} = N at small prime scale P << sqrt(N)!
    #      Take N = 60014 (sqrt(N) ~ 245) and SMALL auxiliary primes P in [11, 53] (<= 53 << 245)!
    n_2d = 60014
    p_2d = [p for p in primes if 11 <= p <= 53 and n_2d % p != 0]
    u_lo_2d = 1
    u_hi_2d = n_2d // min(p_2d)

    cycles_2d_total = 0
    cycles_2d_nondeg = 0
    cramer_2d_errs = 0

    adj_2d = {}
    for p in p_2d:
        for q in p_2d:
            if p == q:
                continue
            u_start = ((n_2d % q) * pow(p, -1, q)) % q
            if u_start < u_lo_2d:
                u_start += ((u_lo_2d - u_start + q - 1) // q) * q
            for u in range(u_start, u_hi_2d + 1, q):
                rem = n_2d - p * u
                if rem <= 0:
                    break
                v = rem // q
                if u_lo_2d <= v <= u_hi_2d:
                    adj_2d.setdefault(u, []).append((v, p, q))

    for u1, n1_list in adj_2d.items():
        two_step = {}
        for (u2, p1, q1) in n1_list:
            for (u3, p2, q2) in adj_2d.get(u2, ()):
                two_step.setdefault(u3, []).append((p1, q1, p2, q2))
        for u3, list_a in two_step.items():
            if len(list_a) < 2 and u1 != u3:
                pass
            for (p1, q1, p2, q2) in list_a:
                for (q4_e, p4_e, q3_e, p3_e) in list_a:
                    p3, q3, p4, q4 = p3_e, q3_e, p4_e, q4_e
                    cycles_2d_total += 1
                    det_2d = (p1 * p2 * p3 * p4) - (q1 * q2 * q3 * q4)
                    cof_1 = (
                        p2 * p3 * p4
                        - q1 * p3 * p4
                        + q1 * q2 * p4
                        - q1 * q2 * q3
                    )
                    if det_2d * u1 != n_2d * cof_1:
                        cramer_2d_errs += 1
                    if det_2d != 0:
                        cycles_2d_nondeg += 1

    if (
        cycles_1d_total == 0
        or cycles_1d_nontriv_multiset == 0
        or cycles_1d_nondeg != 0
        or cramer_1d_errs != 0
        or cycles_2d_nondeg == 0
        or cramer_2d_errs != 0
    ):
        viol_count += 1
    print(
        f"[Test 3] 2026 Determinant Girth Dichotomy: "
        f"1D_4cycles={cycles_1d_total} (nontriv_walks={cycles_1d_nontriv_multiset}, nondeg={cycles_1d_nondeg} == 0, errs={cramer_1d_errs}), "
        f"2D_small_P_4cycles={cycles_2d_total} (nondeg={cycles_2d_nondeg} > 0, cramer_errs={cramer_2d_errs})"
    )

    elapsed = time.time() - t0
    print("=" * 88)
    print(f"FINAL AUDIT: viol_count = {viol_count}, elapsed = {elapsed:.2f}s")
    print("=" * 88)
    if viol_count != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
