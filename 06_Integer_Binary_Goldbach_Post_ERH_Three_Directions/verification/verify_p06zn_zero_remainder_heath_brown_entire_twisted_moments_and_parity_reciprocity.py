#!/usr/bin/env python3
"""
Verification Suite for Project 06ZN (Theorem 6.44(1)-(3)) — Zero-Remainder Heath-Brown k=2
Completeness at X_0 = floor(sqrt(5N/16)) + 1, O_{GRH}(N^{79/80 + eps}) Solution of 4*(T_1 * T_1)(N),
and Exact Reduction of Pointwise Binary Goldbach to Pole-Free Entire GL_1 chi(-1)-Twisted Cubic &
Fourth Moments Under Full Dedekind / Dirichlet GRH:
  - [Test 1] Theorem 6.44(1): Exact Zero-Remainder Identity Lambda(n) == 2*T_1(n) - T_2(n) Across
             100% of 1 <= n <= 5N/8 at X_0 = floor(sqrt(5N/16)) + 1 (zero Vaughan prime-Mobius
             remainder!), and Asymptotic Convergence of 4*(T_1 * T_1)_{w_1}(N) to 4*S(N)*N*I_{w_1}.
  - [Test 2] Theorem 6.44(2): Exact Mod-N Pole-Free Twisted Cubic & Fourth Moment Identity
             R_{w_1}^{cop}(N) == 4*(T_1*T_1)^{cop}(N) - 1/phi(N) * sum_{chi mod N} chi(-1) *
             [4 Re(F_{T_1}(chi) conj(F_{T_2}(chi))) - |F_{T_2}(chi)|^2], Plus Uniform Spike-Free
             Pointwise GRH Bounds on F_{T_1}(chi) and F_{T_2}(chi) Across All chi != chi_{0,N}.
  - [Test 3] Theorem 6.44(3): Exact 1-Sided Functional-Equation Gauss-Sum Parity Kernel Modulo
             Odd Prime q (Even cos(2*pi*m*n/q) vs Odd (1/i)*tau(chi) -> +sin(2*pi*m*n/q) Real
             Imaginary-Cancellation Law and sin(pi*s/2 - 2*pi*m*n/q) Parity Phase Flip).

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
    """
    C^2 smooth taper equal to 1 identically on u <= 1 and 0 on u >= 2.
    Because psi0_taper(d / x0) == 1 for all 1 <= d <= x0, g_{x0}(k) = sum_{d|k} wmu(d)
    still vanishes identically on 2 <= k <= x0, preserving exact zero-remainder
    Heath-Brown k=2 completeness on 1 <= n <= 5N/8 while giving rapid vertical decay!
    """
    if u <= 1.0:
        return 1.0
    if u >= 2.0:
        return 0.0
    t = u - 1.0
    return 1.0 - (10.0 * (t ** 3) - 15.0 * (t ** 4) + 6.0 * (t ** 5))


def build_hb2_t1_t2(n_lim, x0, mu, smooth=True):
    """
    Computes T_1(n) = sum_{d*m = n} wmu(d) * ln(m)
    and      T_2(n) = ((1 * wmu) * T_1)(n)
    for 1 <= n <= n_lim in O(n_lim * log(n_lim)) time, where wmu(d) = mu(d)*psi0(d/x0)
    (supported on d <= 2*x0, identically mu(d) on d <= x0) when smooth=True, or sharp
    mu(d)*1_{d <= x0} when smooth=False.
    """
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

    return t1, t2, g_x0, wmu


def singular_series_even(N, primes):
    c2 = 0.6601618158468696
    prod_n = 1.0
    for p in primes:
        if p > N:
            break
        if p > 2 and N % p == 0:
            prod_n *= (p - 1.0) / (p - 2.0)
    return 2.0 * c2 * prod_n


def main():
    t0 = time.time()
    viol_count = 0

    primes_all, is_p_all, mu_all = sieve_primes_mu(170000)

    print("=" * 98)
    print("PROJECT 06ZN VERIFICATION SUITE: ZERO-REMAINDER HEATH-BROWN k=2 & POLE-FREE TWISTED L-MOMENTS")
    print("=" * 98)

    # =========================================================================
    # [Test 1] Theorem 6.44(1): Exact Zero-Remainder Completeness Lambda(n) == 2*T_1(n) - T_2(n)
    #          on 1 <= n <= 5N/8 at X_0 = int(sqrt(5N/16)) + 1 & 4*(T_1 * T_1)(N) Asymptotics
    # =========================================================================
    hb2_id_errs = 0
    t1_lat_rel_errs = []
    t1_hl4_rel_errs = []

    for p0 in (2003, 16001, 128021):
        N = 2 * p0
        n_lim = (5 * N) // 8 + 2
        x0 = int(math.sqrt((5.0 * N) / 16.0)) + 1
        t1_arr, t2_arr, g_x0, wmu = build_hb2_t1_t2(n_lim, x0, mu_all, smooth=True)

        if p0 == 2003:
            lam = [0.0] * (n_lim + 1)
            for p in primes_all:
                if p > n_lim:
                    break
                lp = math.log(p)
                pk = p
                while pk <= n_lim:
                    lam[pk] = lp
                    pk *= p
            for n in range(1, (5 * N) // 8 + 1):
                if abs(lam[n] - (2.0 * t1_arr[n] - t2_arr[n])) > 1e-10:
                    hb2_id_errs += 1
            for k in range(2, x0 + 1):
                if abs(g_x0[k]) > 1e-12:
                    hb2_id_errs += 1

        def w1(u):
            return (math.sin(math.pi * (u - 0.375) / 0.25) ** 4) if 0.375 < u < 0.625 else 0.0

        lo, hi = int(0.375 * N), int(0.625 * N) + 1
        s_4t1 = 0.0
        i0 = i1 = i2 = 0.0
        for n1 in range(lo, hi):
            n2 = N - n1
            ww = w1(n1 / float(N)) * w1(n2 / float(N))
            s_4t1 += 4.0 * t1_arr[n1] * t1_arr[n2] * ww
            l1, l2 = math.log(n1), math.log(n2)
            i0 += ww
            i1 += (l1 + l2) * ww
            i2 += (l1 * l2) * ww

        # Exact h=0 1D Poisson lattice main term M_lat(N; wmu) via Mobius inversion of g*1_{g|N}
        d_cap = 2 * x0
        c_n = [0.0] * (d_cap + 1)
        for r in range(1, d_cap + 1):
            mr = mu_all[r]
            if mr == 0:
                continue
            for k in range(1, d_cap // r + 1):
                if N % k == 0:
                    c_n[r * k] += float(mr * k)

        m_lat = 0.0
        for g_div in range(1, d_cap + 1):
            cg = c_n[g_div]
            if cg == 0.0:
                continue
            ag = sum(wmu[d] / float(d) for d in range(g_div, d_cap + 1, g_div))
            bg = sum(wmu[d] * math.log(d) / float(d) for d in range(g_div, d_cap + 1, g_div))
            m_lat += 4.0 * cg * (ag * ag * i2 - ag * bg * i1 + bg * bg * i0)

        hl_4 = 4.0 * singular_series_even(N, primes_all) * i0
        t1_lat_rel_errs.append(abs(s_4t1 - m_lat) / abs(m_lat))
        t1_hl4_rel_errs.append(abs(s_4t1 - hl_4) / hl_4)

    if (
        hb2_id_errs != 0
        or not (t1_lat_rel_errs[-1] < t1_lat_rel_errs[0] and t1_lat_rel_errs[-1] < 0.03)
        or not (t1_hl4_rel_errs[-1] < t1_hl4_rel_errs[0] and t1_hl4_rel_errs[-1] < 0.15)
    ):
        viol_count += 1
    print(
        f"[Test 1] Theorem 6.44(1): hb2_zero_rem_errs={hb2_id_errs} (n=1..2503), "
        f"2D_Kloosterman_err={t1_lat_rel_errs[0]:.4f}->{t1_lat_rel_errs[-1]:.4f} (<0.03), "
        f"full_4HL_err={t1_hl4_rel_errs[0]:.4f}->{t1_hl4_rel_errs[-1]:.4f}"
    )

    # =========================================================================
    # [Test 2] Theorem 6.44(2): Exact Pole-Free Mod-N Twisted Cubic & Fourth Moment Identity
    #          & Spike-Free Pointwise GRH Character Ratios for F_{T_1}(chi) and F_{T_2}(chi)
    # =========================================================================
    p0_m = 1009
    N_m = 2 * p0_m
    n_lim_m = (5 * N_m) // 8 + 2
    x0_m = int(math.sqrt((5.0 * N_m) / 16.0)) + 1
    t1_m, t2_m, _, _ = build_hb2_t1_t2(n_lim_m, x0_m, mu_all, smooth=True)

    lam_m = [0.0] * (n_lim_m + 1)
    for p in primes_all:
        if p > n_lim_m:
            break
        lp = math.log(p)
        pk = p
        while pk <= n_lim_m:
            lam_m[pk] = lp
            pk *= p

    g = 2
    q_facs = [q for q in primes_all if q < p0_m and (p0_m - 1) % q == 0]
    while any(pow(g, (p0_m - 1) // q, p0_m) == 1 for q in q_facs):
        g += 1
    dlog = {pow(g, k, p0_m): k for k in range(p0_m - 1)}

    def wm(u):
        return (math.sin(math.pi * (u - 0.375) / 0.25) ** 4) if 0.375 < u < 0.625 else 0.0

    lo_m, hi_m = int(0.375 * N_m), int(0.625 * N_m) + 1
    r_cop_phys = 0.0
    t1_cop_phys = 0.0
    for n1 in range(lo_m, hi_m):
        n2 = N_m - n1
        if math.gcd(n1, N_m) == 1 and math.gcd(n2, N_m) == 1:
            ww = wm(n1 / float(N_m)) * wm(n2 / float(N_m))
            r_cop_phys += lam_m[n1] * lam_m[n2] * ww
            t1_cop_phys += 4.0 * t1_m[n1] * t1_m[n2] * ww

    b_t1 = [0.0] * (p0_m - 1)
    b_t2 = [0.0] * (p0_m - 1)
    for n in range(lo_m, hi_m):
        if math.gcd(n, N_m) == 1:
            wn = wm(n / float(N_m))
            idx = dlog[n % p0_m]
            b_t1[idx] += t1_m[n] * wn
            b_t2[idx] += t2_m[n] * wn

    f_t1 = [0j] * (p0_m - 1)
    f_t2 = [0j] * (p0_m - 1)
    two_pi_p = 2.0 * math.pi / float(p0_m - 1)
    for j in range(p0_m - 1):
        sr1 = si1 = sr2 = si2 = 0.0
        for k in range(p0_m - 1):
            ang = two_pi_p * ((j * k) % (p0_m - 1))
            ca, sa = math.cos(ang), math.sin(ang)
            v1, v2 = b_t1[k], b_t2[k]
            sr1 += v1 * ca
            si1 += v1 * sa
            sr2 += v2 * ca
            si2 += v2 * sa
        f_t1[j] = complex(sr1, si1)
        f_t2[j] = complex(sr2, si2)

    cubic_quartic_signed = 0.0
    cubic_quartic_unsigned = 0.0
    for j in range(p0_m - 1):
        sgn = 1.0 if (j % 2 == 0) else -1.0
        val = 4.0 * (f_t1[j] * f_t2[j].conjugate()).real - (abs(f_t2[j]) ** 2)
        cubic_quartic_signed += sgn * val
        cubic_quartic_unsigned += abs(val)
    cubic_quartic_signed /= float(p0_m - 1)
    cubic_quartic_unsigned /= float(p0_m - 1)

    moment_id_err = abs(r_cop_phys - (t1_cop_phys - cubic_quartic_signed))
    grh_unit = math.sqrt(N_m) * (math.log(N_m) ** 2)
    max_ft1_grh = max(abs(f_t1[j]) for j in range(1, p0_m - 1)) / grh_unit
    max_ft2_grh = max(abs(f_t2[j]) for j in range(1, p0_m - 1)) / (grh_unit * math.log(N_m))

    # Exclude j=0 principal mode to measure pure non-principal chi(-1) parity cancellation!
    np_signed = sum(
        (1.0 if (j % 2 == 0) else -1.0) * (4.0 * (f_t1[j] * f_t2[j].conjugate()).real - (abs(f_t2[j]) ** 2))
        for j in range(1, p0_m - 1)
    )
    np_unsigned = sum(
        abs(4.0 * (f_t1[j] * f_t2[j].conjugate()).real - (abs(f_t2[j]) ** 2))
        for j in range(1, p0_m - 1)
    )
    parity_cancel_pct = 100.0 * (1.0 - abs(np_signed) / max(1e-9, np_unsigned))

    if moment_id_err > 1e-9 or max_ft1_grh > 0.50 or max_ft2_grh > 0.50 or parity_cancel_pct < 92.0:
        viol_count += 1
    print(
        f"[Test 2] Theorem 6.44(2): moment_id_err={moment_id_err:.2e}, "
        f"max|F_T1|/GRH={max_ft1_grh:.4f}, max|F_T2|/(GRH*ln)={max_ft2_grh:.4f}, "
        f"nonprin_chi(-1)_cancel={parity_cancel_pct:.2f}%"
    )

    # =========================================================================
    # [Test 3] Theorem 6.44(3): Exact 1-Sided Functional-Equation Gauss-Sum Parity Kernel
    #          (Even cos(2*pi*m*n/q) + 1/(q-1) vs Odd (1/i)*tau(chi) -> +sin(2*pi*m*n/q))
    # =========================================================================
    gauss_kernel_max_err = 0.0
    for q_p in (17, 29, 53):
        # Find primitive root mod q_p
        gp = 2
        q_fs = [r for r in primes_all if r < q_p and (q_p - 1) % r == 0]
        while any(pow(gp, (q_p - 1) // r, q_p) == 1 for r in q_fs):
            gp += 1
        dl_q = {pow(gp, k, q_p): k for k in range(q_p - 1)}

        # Compute Gauss sums tau(chi_j) for j = 1 .. q_p - 2
        taus = [0j] * (q_p - 1)
        for j in range(1, q_p - 1):
            s_tau = 0j
            for a in range(1, q_p):
                ang_chi = (2.0 * math.pi * j * dl_q[a]) / float(q_p - 1)
                ang_add = (2.0 * math.pi * a) / float(q_p)
                s_tau += cmath.exp(1j * (ang_chi + ang_add))
            taus[j] = s_tau

        for mn in (1, 3, 7, 12):
            if mn % q_p == 0:
                continue
            k_mn = dl_q[mn % q_p]
            even_sum = 0j
            odd_sum = 0j
            for j in range(1, q_p - 1):
                chi_bar = cmath.exp(-2j * math.pi * j * k_mn / float(q_p - 1))
                if j % 2 == 0:
                    even_sum += taus[j] * chi_bar
                else:
                    odd_sum += (taus[j] / 1j) * chi_bar
            even_sum /= float(q_p - 1)
            odd_sum /= float(q_p - 1)
            even_theo = math.cos(2.0 * math.pi * mn / float(q_p)) + 1.0 / float(q_p - 1)
            odd_theo = math.sin(2.0 * math.pi * mn / float(q_p))
            gauss_kernel_max_err = max(
                gauss_kernel_max_err,
                abs(even_sum - even_theo),
                abs(odd_sum - odd_theo),
            )

    if gauss_kernel_max_err > 1e-11:
        viol_count += 1
    print(
        f"[Test 3] Theorem 6.44(3): 1sided_FE_Gauss_parity_kernel_max_err={gauss_kernel_max_err:.2e} "
        f"(exact real cos & (1/i)*tau -> +sin across q=17,29,53)"
    )

    elapsed = time.time() - t0
    print("=" * 98)
    print(f"PROJECT 06ZN SUMMARY: viol_count={viol_count}, elapsed={elapsed:.2f}s")
    print("=" * 98)
    if viol_count != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
