#!/usr/bin/env python3
"""
Verification Suite for Project 06ZO (Theorem 6.45(1)-(3)) — Centered Zero-Remainder Pole-Zero
Cancellation at s = 1, Two-Sided Parity-Swapped Functional-Equation Dual-Diagonal Annihilation,
and GL_2 Kloosterman-Voronoi Mollifier Re-Unification & Gamma_0(a) Modulus Self-Duality Under
Full Dedekind / Dirichlet GRH:
  - [Test 1] Theorem 6.45(1): Centered Zero-Remainder Decomposition Lambda(n) == T_1(n) - E_{X_0}(n)
             on 1 <= n <= 5N/8, Exact Short-Prime Collapse T_1^{sharp}(m) == Lambda(m) on 1 <= m <= 2*X_0
             (with b >= 2 in k = a*b > X_0), Direct 1x Hardy-Littlewood Convergence (T_1*T_1)/HL -> 1.000,
             and Monotonic Principal-Character Double Pole-Zero Cancellation |chi_0|/HL -> 0 (< 0.006).
  - [Test 2] Theorem 6.45(2): Two-Sided Parity-Swapped Functional-Equation Dual-Diagonal Annihilation
             (W_0 - W_1 == 0 on s_1 + s_2 = 1 and Gamma(1-s_1)Gamma(1-s_2)(W_0+W_1)/2 == 2*pi) and
             Exact Cross-AFE chi(-1) * eps(chi_bar)^2 == tau(chi_bar)^2 / q Collapse to Classical
             GL_2 Kloosterman Sums S(1, B * inv(A); q).
  - [Test 3] Theorem 6.45(3): Exact Finite-Field GL_2 Voronoi-Linearization Reciprocity Collapse
             S(1, a_1*m_1*m_2_tilde*inv(b_2); q) <-> 1_{a_1*m_1 == -/+ b_2*n_2 (mod q)} - 1/q
             (Re-Uniting Torn Mollifier b_2 with Dual Divisor n_2) and > 83% Non-Principal chi(-1)
             Cancellation in M_4^-(N) Relative to Unsigned M_4^+(N).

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


def build_hb2_t1_t2(n_lim, x0, mu, smooth=True):
    ln_arr = [0.0] * (n_lim + 1)
    for m in range(2, n_lim + 1):
        ln_arr[m] = math.log(m)

    d_max = (2 * x0) if smooth else x0
    wmu = [0.0] * (d_max + 1)
    for d in range(1, d_max + 1):
        if mu[d] != 0:
            wmu[d] = float(mu[d]) * (psi0_taper(d / float(x0)) if smooth else 1.0)

    t1 = [0.0] * (n_lim + 1)
    g_x0 = [0.0] * (n_lim + 1)
    x_cap = min(n_lim, d_max)
    for d in range(1, x_cap + 1):
        md = wmu[d]
        if md == 0.0:
            continue
        m = 1
        for n in range(d, n_lim + 1, d):
            t1[n] += md * ln_arr[m]
            g_x0[n] += md
            m += 1

    t2 = [0.0] * (n_lim + 1)
    for k in range(1, n_lim + 1):
        gk = g_x0[k]
        if abs(gk) < 1e-15:
            continue
        m = 1
        for n in range(k, n_lim + 1, k):
            t2[n] += gk * t1[m]
            m += 1

    return t1, t2, g_x0


def main():
    t0 = time.time()
    viol_count = 0

    primes_all, _, mu_all = sieve_primes_mu(340000)

    print("=" * 98)
    print("PROJECT 06ZO VERIFICATION SUITE: CENTERED s=1 CANCELLATION & GL_2 KLOOSTERMAN-VORONOI RECIPROCITY")
    print("=" * 98)

    # =========================================================================
    # [Test 1] Theorem 6.45(1): Centered Decomposition Lambda == T_1 - E_{X_0}, Short-Prime
    #          Collapse T_1^{sharp}(m) == Lambda(m) on [1, 2*X_0], Direct 1x HL Convergence
    #          (T_1*T_1)/HL -> 1.000, and Monotonic s=1 Double Cancellation |chi_0|/HL -> 0
    # =========================================================================
    N_sh = 2 * 1009
    n_lim_sh = (5 * N_sh) // 8 + 2
    x0_sh = int(math.sqrt((5.0 * N_sh) / 16.0)) + 1
    t1_sh, t2_sh, gx_sh = build_hb2_t1_t2(n_lim_sh, x0_sh, mu_all, smooth=False)

    lam_sh = [0.0] * (n_lim_sh + 1)
    for p in primes_all:
        if p > n_lim_sh:
            break
        lp = math.log(p)
        pk = p
        while pk <= n_lim_sh:
            lam_sh[pk] = lp
            pk *= p

    sharp_collapse_errs = 0
    for m in range(1, 2 * x0_sh + 1):
        if abs(t1_sh[m] - lam_sh[m]) > 1e-12:
            sharp_collapse_errs += 1

    e_short_p = [0.0] * (n_lim_sh + 1)
    for k in range(x0_sh + 1, n_lim_sh + 1):
        gk = gx_sh[k]
        if abs(gk) < 1e-15:
            continue
        m = 1
        for n in range(k, n_lim_sh + 1, k):
            e_short_p[n] += gk * lam_sh[m]
            m += 1

    for n in range(1, (5 * N_sh) // 8 + 1):
        e_n = t2_sh[n] - t1_sh[n]
        if abs(lam_sh[n] - (t1_sh[n] - e_n)) > 1e-10 or abs(e_n - e_short_p[n]) > 1e-10:
            sharp_collapse_errs += 1

    def w1(u):
        return (math.sin(math.pi * (u - 0.375) / 0.25) ** 4) if 0.375 < u < 0.625 else 0.0

    c2 = 0.6601618158468696
    chi0_ratios = []
    t1_hl_ratios = []
    m3_hl_ratios = []
    m4_hl_ratios = []

    for q in (1009, 4001, 16001, 64007, 256019):
        N = 2 * q
        n_lim = (5 * N) // 8 + 2
        x0 = int(math.sqrt((5.0 * N) / 16.0)) + 1
        t1_s, t2_s, _ = build_hb2_t1_t2(n_lim, x0, mu_all, smooth=True)

        lo, hi = int(0.375 * N), int(0.625 * N) + 1
        s_11 = s_1e = s_ee = f1_0 = fe_0 = i0 = 0.0
        for n1 in range(lo, hi):
            n2 = N - n1
            wa = w1(n1 / float(N))
            wb = w1(n2 / float(N))
            ww = wa * wb
            i0 += ww
            if (n1 & 1) and (n1 != q):
                e1 = t2_s[n1] - t1_s[n1]
                e2 = t2_s[n2] - t1_s[n2]
                f1_0 += t1_s[n1] * wa
                fe_0 += e1 * wa
                s_11 += t1_s[n1] * t1_s[n2] * ww
                s_1e += 2.0 * t1_s[n1] * e2 * ww
                s_ee += e1 * e2 * ww

        hl = 2.0 * c2 * ((q - 1.0) / (q - 2.0)) * i0
        chi0_val = (2.0 * f1_0 * fe_0 - fe_0 * fe_0) / float(q - 1)
        m3_np = s_1e - (2.0 * f1_0 * fe_0) / float(q - 1)
        m4_np = s_ee - (fe_0 * fe_0) / float(q - 1)

        chi0_ratios.append(abs(chi0_val) / hl)
        t1_hl_ratios.append(s_11 / hl)
        m3_hl_ratios.append(abs(m3_np) / hl)
        m4_hl_ratios.append(abs(m4_np) / hl)

    chi0_monotone = all(chi0_ratios[i + 1] < chi0_ratios[i] for i in range(len(chi0_ratios) - 1))
    if (
        sharp_collapse_errs != 0
        or not chi0_monotone
        or chi0_ratios[-1] > 0.006
        or abs(t1_hl_ratios[-1] - 1.0) > 0.01
        or m3_hl_ratios[-1] > 0.10
        or m4_hl_ratios[-1] > 0.15
    ):
        viol_count += 1
    print(
        f"[Test 1] Theorem 6.45(1): sharp_collapse_errs={sharp_collapse_errs}, "
        f"(T1*T1)/HL={t1_hl_ratios[-1]:.4f}, |chi0|/HL: {chi0_ratios[0]:.5f}->{chi0_ratios[-1]:.5f} (monotone), "
        f"|2M3-|/HL={m3_hl_ratios[-1]:.4f}, |M4-|/HL={m4_hl_ratios[-1]:.4f}"
    )

    # =========================================================================
    # [Test 2] Theorem 6.45(2): Two-Sided Parity-Swapped Dual-Diagonal Annihilation on s_1+s_2=1
    #          & Exact Cross-AFE chi(-1)*eps(chi_bar)^2 Collapse to GL_2 Kloosterman Sums
    # =========================================================================
    max_rel_diag_err = 0.0
    max_opp_2pi_err = 0.0
    for t_val in (0.0, 0.7, 2.3, 5.1):
        s1 = complex(0.5, t_val)
        s2 = complex(0.5, -t_val)
        w0 = 4.0 * cmath.cos(math.pi * s1 / 2.0) * cmath.cos(math.pi * s2 / 2.0)
        w1_g = 4.0 * cmath.sin(math.pi * s1 / 2.0) * cmath.sin(math.pi * s2 / 2.0)
        rel_diag = abs(w0 - w1_g) / (abs(w0) + abs(w1_g))
        gam_prod = math.pi / math.cosh(math.pi * t_val)
        opp_val = gam_prod * 0.5 * (w0 + w1_g)
        max_rel_diag_err = max(max_rel_diag_err, rel_diag)
        max_opp_2pi_err = max(max_opp_2pi_err, abs(opp_val - 2.0 * math.pi))

    max_kloos_signed_err = 0.0
    min_kloos_unsigned_gap = 1e9
    for q_p in (17, 29, 53):
        gp = 2
        q_fs = [r for r in primes_all if r < q_p and (q_p - 1) % r == 0]
        while any(pow(gp, (q_p - 1) // r, q_p) == 1 for r in q_fs):
            gp += 1
        dl_q = {pow(gp, k, q_p): k for k in range(q_p - 1)}

        taus_bar = [0j] * (q_p - 1)
        for j in range(1, q_p - 1):
            st = 0j
            for x in range(1, q_p):
                st += cmath.exp(2j * math.pi * (-j * dl_q[x] / float(q_p - 1) + x / float(q_p)))
            taus_bar[j] = st

        for A, B in ((3, 5), (7, 11), (2, 13)):
            signed_s = 0j
            unsigned_s = 0j
            for j in range(1, q_p - 1):
                a_par = j % 2
                chi_m1 = -1.0 if a_par == 1 else 1.0
                eps_bar_sq = (taus_bar[j] ** 2) / (((-1.0) ** a_par) * float(q_p))
                ch = cmath.exp(2j * math.pi * j * (dl_q[B % q_p] - dl_q[A % q_p]) / float(q_p - 1))
                signed_s += chi_m1 * eps_bar_sq * ch
                unsigned_s += eps_bar_sq * ch
            signed_s /= float(q_p - 1)
            unsigned_s /= float(q_p - 1)

            inv_a = pow(A, q_p - 2, q_p)
            c_kl = (B * inv_a) % q_p
            kl = sum(cmath.exp(2j * math.pi * (x + c_kl * pow(x, q_p - 2, q_p)) / float(q_p)) for x in range(1, q_p))
            theo = (kl - 1.0 / float(q_p - 1)) / float(q_p)
            max_kloos_signed_err = max(max_kloos_signed_err, abs(signed_s - theo))
            min_kloos_unsigned_gap = min(min_kloos_unsigned_gap, abs(unsigned_s - theo))

    if max_rel_diag_err > 1e-14 or max_opp_2pi_err > 1e-13 or max_kloos_signed_err > 1e-13 or min_kloos_unsigned_gap < 0.05:
        viol_count += 1
    print(
        f"[Test 2] Theorem 6.45(2): dual_diag_rel_err={max_rel_diag_err:.2e}, opp_2pi_err={max_opp_2pi_err:.2e}, "
        f"cross_Kloos_signed_err={max_kloos_signed_err:.2e} (vs unsigned_gap>={min_kloos_unsigned_gap:.4f})"
    )

    # =========================================================================
    # [Test 3] Theorem 6.45(3): Exact Finite-Field GL_2 Voronoi-Linearization Reciprocity
    #          Collapse (Re-Uniting b_2 with n_2 via a_1*m_1 == -/+ b_2*n_2 mod q) &
    #          Non-Principal M_4^- vs Unsigned M_4^+ Parity Cancellation at q = 1009
    # =========================================================================
    max_vor_collapse_err = 0.0
    for q_v in (19, 37, 61):
        for a1_m1, b2, n2 in ((6, 5, 7), (14, 9, 11), (10, 4, 9)):
            inv_b2 = pow(b2 % q_v, q_v - 2, q_v)
            inv_am1 = pow(a1_m1 % q_v, q_v - 2, q_v)
            # 1. Kloosterman opening S(1, a1_m1 * m2_tilde * inv(b2); q) == sum_u exp(2pi i (u + (a1_m1*inv(b2*u))*m2_tilde)/q)
            for m2_t in (1, 5, 8):
                c_arg = (a1_m1 * m2_t * inv_b2) % q_v
                kl_std = sum(cmath.exp(2j * math.pi * (x + c_arg * pow(x, q_v - 2, q_v)) / float(q_v)) for x in range(1, q_v))
                kl_lin = sum(
                    cmath.exp(2j * math.pi * (u + ((a1_m1 * inv_b2 * pow(u, q_v - 2, q_v)) % q_v) * m2_t) / float(q_v))
                    for u in range(1, q_v)
                )
                max_vor_collapse_err = max(max_vor_collapse_err, abs(kl_std - kl_lin))
            # 2. Dual Voronoi phase inv(a1_m1 * inv(b2 * u)) == b2 * inv(a1_m1) * u -> u-orthogonality collapse
            for sgn in (1, -1):
                u_sum = sum(
                    cmath.exp(2j * math.pi * (1 + sgn * b2 * inv_am1 * n2) * u / float(q_v))
                    for u in range(1, q_v)
                ) / float(q_v)
                ind_reunited = (1.0 if ((a1_m1 + sgn * b2 * n2) % q_v == 0) else 0.0) - 1.0 / float(q_v)
                max_vor_collapse_err = max(max_vor_collapse_err, abs(u_sum - ind_reunited))

    # Measure M_4^- vs unsigned M_4^+ cancellation at q = 1009
    q_m = 1009
    N_m = 2 * q_m
    n_lim_m = (5 * N_m) // 8 + 2
    x0_m = int(math.sqrt((5.0 * N_m) / 16.0)) + 1
    t1_m, t2_m, _ = build_hb2_t1_t2(n_lim_m, x0_m, mu_all, smooth=True)

    gp_m = 2
    q_fs_m = [r for r in primes_all if r < q_m and (q_m - 1) % r == 0]
    while any(pow(gp_m, (q_m - 1) // r, q_m) == 1 for r in q_fs_m):
        gp_m += 1
    dl_m = {pow(gp_m, k, q_m): k for k in range(q_m - 1)}

    lo_m, hi_m = int(0.375 * N_m), int(0.625 * N_m) + 1
    b_e = [0.0] * (q_m - 1)
    for n in range(lo_m, hi_m):
        if (n & 1) and (n != q_m):
            b_e[dl_m[n % q_m]] += (t2_m[n] - t1_m[n]) * w1(n / float(N_m))

    tw_m = 2.0 * math.pi / float(q_m - 1)
    fe_chi = [0j] * (q_m - 1)
    for j in range(1, q_m - 1):
        sr = si = 0.0
        for k in range(q_m - 1):
            ang = tw_m * ((j * k) % (q_m - 1))
            sr += b_e[k] * math.cos(ang)
            si += b_e[k] * math.sin(ang)
        fe_chi[j] = complex(sr, si)

    m4_signed_np = sum((1.0 if (j % 2 == 0) else -1.0) * (abs(fe_chi[j]) ** 2) for j in range(1, q_m - 1))
    m4_unsigned_np = sum(abs(fe_chi[j]) ** 2 for j in range(1, q_m - 1))
    m4_cancel_pct = 100.0 * (1.0 - abs(m4_signed_np) / max(1e-9, m4_unsigned_np))

    if max_vor_collapse_err > 1e-11 or m4_cancel_pct < 83.0:
        viol_count += 1
    print(
        f"[Test 3] Theorem 6.45(3): Voronoi_reunification_max_err={max_vor_collapse_err:.2e}, "
        f"M4_nonprin_chi(-1)_cancel={m4_cancel_pct:.2f}% (>83%)"
    )

    elapsed = time.time() - t0
    print("=" * 98)
    print(f"PROJECT 06ZO SUMMARY: viol_count={viol_count}, elapsed={elapsed:.2f}s")
    print("=" * 98)
    if viol_count != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
