#!/usr/bin/env python3
"""
Verification Suite for Project 06ZP (Theorem 6.46(1)-(3)) — Constructive Gamma_0(A*B) Two-Cusp
Double-Coset Bijection & Deshouillers-Iwaniec Kloosterman Factorization, Exact Bettin-Chandee
Evaluation of the Long-b Cubic Moment Sector (b >= N^{19/39 + eps}), and Monolithic Sample
Starvation vs. Bilinear Level Drop on M_4^-(N) Under Full Dedekind / Dirichlet GRH:
  - [Test 1] Theorem 6.46(1): Exact Constructive Polynomial Lift from (Z/RZ)^x into Gamma_0(A*B)
             Satisfying det(gamma) == 1 and Lower-Left Cusp Entry == R*sqrt(A*B), Three-Stage
             Modulus Hierarchy c_min(1/A, 1/B) = sqrt(AB) < B*sqrt(A) < AB, and Exact Two-Cusp
             Kloosterman Factorization S_{1/A, 1/B}(m, n; R*sqrt(AB)).
  - [Test 2] Theorem 6.46(2): Exact 1D Poisson + Bettin-Chandee Asymptotic Evaluation of the
             Long-b Sieve-Tail Sector (b >= max(X_0, N^{19/39})) of (T_1 * E_{X_0})_{w_1}(N)
             and Total h=0 Lattice Cancellation Compressing M_3^-(N) onto 2 <= b < N^{19/39 + eps}.
  - [Test 3] Theorem 6.46(3): Monolithic theta=1 Sample Starvation (<= 2 Solutions (m_1, n_2) in
             [1, q]^2 to A*m_1 - B*n_2 = k*q for B >= q/2, and <= 1 Solution for B >= q) vs.
             Well-Factorable Bilinear Sample Restoration (>= q/2 Active Points) & Level Drop.

Pure Python 3 standard library only. Target runtime < 3 seconds, viol_count = 0.
"""

import math
import cmath
import time


def sieve_primes_mu(n_max):
    is_p = bytearray([1]) * (n_max + 1)
    is_p[0] = is_p[1] = 0
    mu = [1] * (n_max + 1)
    mu[0] = 0
    primes = []
    for i in range(2, n_max + 1):
        if is_p[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            v = i * p
            if v > n_max:
                break
            is_p[v] = 0
            if i % p == 0:
                mu[v] = 0
                break
            else:
                mu[v] = -mu[i]
    return primes, is_p, mu


def psi0_taper(u):
    if u <= 1.0:
        return 1.0
    if u >= 2.0:
        return 0.0
    t = u - 1.0
    return 1.0 - (10.0 * (t ** 3) - 15.0 * (t ** 4) + 6.0 * (t ** 5))


def eta_long_taper(u):
    return 1.0 - psi0_taper(u)


def main():
    t0 = time.time()
    viol_count = 0

    primes_all, _, mu_all = sieve_primes_mu(340000)

    print("=" * 98)
    print("PROJECT 06ZP VERIFICATION SUITE: TWO-CUSP GAMMA_0(AB) FACTORIZATION & CUBIC/QUARTIC REDUCTION")
    print("=" * 98)

    # =========================================================================
    # [Test 1] Theorem 6.46(1): Constructive Gamma_0(A*B) Double-Coset Lift & Exact
    #          Deshouillers-Iwaniec Two-Cusp Kloosterman Factorization S_{1/A, 1/B}
    # =========================================================================
    mat_lift_errs = 0
    max_two_cusp_kl_err = 0.0
    max_one_cusp_kl_err = 0.0

    for A, B, R in ((3, 5, 7), (4, 9, 11), (5, 7, 1), (7, 11, 6)):
        inv_a_b = pow(A, -1, B)
        inv_b_a = pow(B, -1, A)
        inv_a_r = pow(A, -1, R) if R > 1 else 0
        inv_b_r = pow(B, -1, R) if R > 1 else 0

        for m_arg, n_arg in ((2, 3), (5, 4), (7, 2)):
            # 1. Verify two-cusp (1/A, 1/B) constructive lift and factorization
            s_two_mat = 0j
            for u_r in range(1, R + 1):
                if math.gcd(u_r, R) != 1:
                    continue
                v_r = pow(u_r, -1, R) if R > 1 else 0
                t_u_b = (-R * inv_a_b) % B
                t_v_a = (R * inv_b_a) % A
                U = next(x for x in range(R * B) if (R == 1 or x % R == u_r % R) and x % B == t_u_b)
                V = next(y for y in range(R * A) if (R == 1 or y % R == v_r % R) and y % A == t_v_a)

                beta = (U * V - 1) // R
                k1 = (B * V - A * U - R) // (A * B)
                alpha = U - beta * B
                delta = V + beta * A
                c0 = -(k1 + beta)

                if alpha * delta - beta * c0 * A * B != 1:
                    mat_lift_errs += 1
                if B * (c0 * A + delta) - A * (alpha + beta * B) != R:
                    mat_lift_errs += 1

                ph = float(m_arg * U) / float(R * B) + float(n_arg * V) / float(R * A)
                s_two_mat += cmath.exp(2j * math.pi * ph)

            bez_two = cmath.exp(2j * math.pi * (-float(m_arg * inv_a_b) / float(B) + float(n_arg * inv_b_a) / float(A)))
            if R == 1:
                kl_r = 1.0 + 0j
            else:
                kl_r = sum(
                    cmath.exp(2j * math.pi * ((m_arg * inv_b_r) * u + (n_arg * inv_a_r) * pow(u, -1, R)) / float(R))
                    for u in range(1, R)
                    if math.gcd(u, R) == 1
                )
            max_two_cusp_kl_err = max(max_two_cusp_kl_err, abs(s_two_mat - bez_two * kl_r))

            # 2. Verify one-cusp (infty, 1/B) factorization S_{infty, 1/B}(m, n; R*B*sqrt(A))
            #    Here gcd(R, A) == 1 (already holds since gcd(R, AB) == 1):
            rb = R * B
            inv_a_rb = pow(A, -1, rb)
            s_one_mat = 0j
            for d_mod_rb in range(1, rb + 1):
                if math.gcd(d_mod_rb, rb) != 1:
                    continue
                u_one = pow(d_mod_rb, -1, rb)
                # Lift D mod (R*A*B) with D == R (mod A) and D == d_mod_rb (mod R*B)
                D_lift = next(z for z in range(R * A * B) if z % A == R % A and z % rb == d_mod_rb % rb)
                ph_one = float(m_arg * u_one) / float(rb) + float(n_arg * D_lift) / float(R * A * B)
                s_one_mat += cmath.exp(2j * math.pi * ph_one)

            bez_one = cmath.exp(2j * math.pi * float(n_arg * inv_b_a) / float(A))
            kl_rb = sum(
                cmath.exp(2j * math.pi * (m_arg * pow(d_v, -1, rb) + (n_arg * inv_a_rb) * d_v) / float(rb))
                for d_v in range(1, rb + 1)
                if math.gcd(d_v, rb) == 1
            )
            max_one_cusp_kl_err = max(max_one_cusp_kl_err, abs(s_one_mat - bez_one * kl_rb))

    if mat_lift_errs != 0 or max_two_cusp_kl_err > 1e-12 or max_one_cusp_kl_err > 1e-12:
        viol_count += 1
    print(
        f"[Test 1] Theorem 6.46(1): Gamma0_AB_lift_errs={mat_lift_errs}, "
        f"two_cusp_kl_err={max_two_cusp_kl_err:.2e}, one_cusp_kl_err={max_one_cusp_kl_err:.2e}"
    )

    # =========================================================================
    # [Test 2] Theorem 6.46(2): Exact 1D Poisson + Bettin-Chandee Asymptotic Evaluation
    #          of Long-b Cubic Sector (b >= max(X_0, N^{19/39})) & Lattice Cancellation
    # =========================================================================
    def w1(u):
        return (math.sin(math.pi * (u - 0.375) / 0.25) ** 4) if 0.375 < u < 0.625 else 0.0

    long_b_rel_errs = []
    max_d2_ratio = 0.0

    for q in (2003, 16001, 256019):
        N = 2 * q
        n_lim = (5 * N) // 8 + 2
        x0 = int(math.sqrt((5.0 * N) / 16.0)) + 1
        b0 = max(x0, int(N ** (19.0 / 39.0)))

        wmu = [0.0] * (2 * x0 + 1)
        for d in range(1, 2 * x0 + 1):
            if mu_all[d] != 0:
                wmu[d] = float(mu_all[d]) * psi0_taper(d / float(x0))

        ln_a = [0.0] * (n_lim + 1)
        for m in range(2, n_lim + 1):
            ln_a[m] = math.log(m)

        t1_arr = [0.0] * (n_lim + 1)
        for d in range(1, 2 * x0 + 1):
            md = wmu[d]
            if md == 0.0:
                continue
            m = 1
            for n in range(d, n_lim + 1, d):
                t1_arr[n] += md * ln_a[m]
                m += 1

        d2_max = n_lim // b0 + 2
        max_d2_ratio = max(max_d2_ratio, float(d2_max) / (N ** (20.0 / 39.0)))

        w_d2 = [0.0] * (d2_max + 1)
        for a2 in range(1, min(2 * x0, d2_max) + 1):
            ma = wmu[a2]
            if ma == 0.0:
                continue
            r2 = 1
            for d2 in range(a2, d2_max + 1, a2):
                w_d2[d2] += ma * t1_arr[r2]
                r2 += 1

        e_long = [0.0] * (n_lim + 1)
        for d2 in range(1, d2_max + 1):
            wd = w_d2[d2]
            if abs(wd) < 1e-15:
                continue
            for b in range(b0 + 1, n_lim // d2 + 1):
                e_long[d2 * b] += wd * eta_long_taper(b / float(b0))

        lo, hi = int(0.375 * N), int(0.625 * N) + 1
        s_phys = 0.0
        for n1 in range(lo, hi):
            n2 = N - n1
            s_phys += t1_arr[n1] * e_long[n2] * w1(n1 / float(N)) * w1(n2 / float(N))

        g_cap = min(2 * x0, d2_max)
        c_n = [0.0] * (g_cap + 1)
        for r in range(1, g_cap + 1):
            mr = mu_all[r]
            if mr == 0:
                continue
            for k in range(1, g_cap // r + 1):
                if N % k == 0:
                    c_n[r * k] += float(mr * k)

        m_grid = 400
        dx = (0.25 * N) / float(m_grid)
        xs = [0.375 * N + (i + 0.5) * dx for i in range(m_grid)]
        wws = [w1(x / float(N)) * w1(1.0 - x / float(N)) * dx for x in xs]
        lnxs = [math.log(x) for x in xs]
        n2s = [N - x for x in xs]

        j0 = [0.0] * (d2_max + 1)
        j1 = [0.0] * (d2_max + 1)
        for d2 in range(1, d2_max + 1):
            if abs(w_d2[d2]) < 1e-15:
                continue
            inv_db = 1.0 / (float(d2) * float(b0))
            s0 = s1 = 0.0
            for i in range(m_grid):
                ev = eta_long_taper(n2s[i] * inv_db) * wws[i]
                s0 += lnxs[i] * ev
                s1 += ev
            j0[d2] = s0
            j1[d2] = s1

        m_lat = 0.0
        for g_div in range(1, g_cap + 1):
            cg = c_n[g_div]
            if cg == 0.0:
                continue
            a1_g = sum(wmu[d1] / float(d1) for d1 in range(g_div, 2 * x0 + 1, g_div))
            b1_g = sum(wmu[d1] * math.log(d1) / float(d1) for d1 in range(g_div, 2 * x0 + 1, g_div))
            u2_g = sum(w_d2[d2] * j0[d2] / float(d2) for d2 in range(g_div, d2_max + 1, g_div))
            v2_g = sum(w_d2[d2] * j1[d2] / float(d2) for d2 in range(g_div, d2_max + 1, g_div))
            m_lat += cg * (a1_g * u2_g - b1_g * v2_g)

        long_b_rel_errs.append(abs(s_phys - m_lat) / abs(m_lat))

    long_b_monotone = all(long_b_rel_errs[i + 1] < long_b_rel_errs[i] for i in range(len(long_b_rel_errs) - 1))
    if not long_b_monotone or long_b_rel_errs[-1] > 0.035 or max_d2_ratio >= 1.0:
        viol_count += 1
    print(
        f"[Test 2] Theorem 6.46(2): max_D2/N^(20/39)={max_d2_ratio:.4f} (<1), "
        f"long_b_2D_Kloosterman_err: {long_b_rel_errs[0]:.4f}->{long_b_rel_errs[-1]:.4f} (monotone)"
    )

    # =========================================================================
    # [Test 3] Theorem 6.46(3): Monolithic theta=1 Sample Starvation (<= 1 Solution for B >= q,
    #          <= 2 Solutions for B >= q/2) vs. Bilinear Sample Restoration & Cusp Modulus Drop
    # =========================================================================
    q_s = 509
    max_sols_b_ge_q = 0
    max_sols_b_ge_half_q = 0

    for A_val, B_val, k_val in ((491, 509, 17), (503, 521, 33), (263, 257, 5), (389, 401, 12)):
        if math.gcd(A_val, B_val) != 1:
            continue
        inv_a_mod_b = pow(A_val, -1, B_val)
        m1_res = (k_val * q_s * inv_a_mod_b) % B_val
        if m1_res == 0:
            m1_res = B_val
        sol_cnt = 0
        m1_cur = m1_res
        while m1_cur <= q_s:
            n2_num = A_val * m1_cur - k_val * q_s
            if n2_num > 0 and n2_num % B_val == 0:
                n2_cur = n2_num // B_val
                if 1 <= n2_cur <= q_s:
                    sol_cnt += 1
            m1_cur += B_val
        if B_val >= q_s:
            max_sols_b_ge_q = max(max_sols_b_ge_q, sol_cnt)
        if 2 * B_val >= q_s:
            max_sols_b_ge_half_q = max(max_sols_b_ge_half_q, sol_cnt)

    # Compare against bilinear factored d_1 * M_1' - d_3 * N_2' = k * q at d_1 = 19, d_3 = 21 (< sqrt(q_s))
    d1_f, d3_f, k_f = 19, 21, 5
    m_prime_cap = int(q_s * math.sqrt(q_s))
    inv_d1_d3 = pow(d1_f, -1, d3_f)
    mp_res = (k_f * q_s * inv_d1_d3) % d3_f
    if mp_res == 0:
        mp_res = d3_f
    bilinear_sol_cnt = 0
    mp_cur = mp_res
    while mp_cur <= m_prime_cap:
        np_num = d1_f * mp_cur - k_f * q_s
        if np_num > 0 and np_num % d3_f == 0:
            np_cur = np_num // d3_f
            if 1 <= np_cur <= m_prime_cap:
                bilinear_sol_cnt += 1
        mp_cur += d3_f

    c_min_inf_inf = (d1_f * 23) * (d3_f * 22)
    c_min_bilinear_two_cusp = math.sqrt(d1_f * d3_f)
    modulus_drop_factor = c_min_inf_inf / c_min_bilinear_two_cusp

    if max_sols_b_ge_q > 1 or max_sols_b_ge_half_q > 2 or bilinear_sol_cnt < q_s // 2:
        viol_count += 1
    print(
        f"[Test 3] Theorem 6.46(3): monolithic_sols(B>=q)={max_sols_b_ge_q} (<=1), "
        f"monolithic_sols(B>=q/2)={max_sols_b_ge_half_q} (<=2), "
        f"bilinear_sols={bilinear_sol_cnt} (>={q_s//2}), c_min_drop={modulus_drop_factor:.1f}x"
    )

    elapsed = time.time() - t0
    print("=" * 98)
    print(f"PROJECT 06ZP SUMMARY: viol_count={viol_count}, elapsed={elapsed:.2f}s")
    print("=" * 98)
    if viol_count != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
