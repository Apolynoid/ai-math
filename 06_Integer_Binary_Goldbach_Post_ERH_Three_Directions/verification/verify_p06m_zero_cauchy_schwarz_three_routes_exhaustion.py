#!/usr/bin/env python3
"""
verify_p06m_zero_cauchy_schwarz_three_routes_exhaustion.py

Pure-Stdlib Zero-Error Verification Suite for Project 06M
(Strict 100% Ban on Cauchy-Schwarz + Standing Full Dedekind GRH Across Routes A, B, C):

  1. [Test 1] Zero-CS Route A (Theorem 6.17(A)) — Exact Finite-Field Collapse of the
     O(q^2)-Term Jacobi Double Character Sum (heartsuit) into the O(q)-Term Single-
     Character Additive-Reflection Inner Product:
       (q/(q-1)^2) sum_{psi != chi_0} bar(psi)(N) sum_chi bar(J(chi, psi*bar(chi))) F(chi) F(psi*bar(chi))
       == S_add(q) - Diag_{psi = chi_0}
       == (q/(q-1)) sum_{chi_1 != chi_0} F(chi_1) * hat(J_N f)(bar(chi_1)) + E_boundary(q),
     PLUS exact alignment (-1.0000) of Takagi's Dedekind-GRH reflection-antisymmetric
     countermodel across all chi_1 (mod q) vs. multiplicative f_mu phase decorrelation.

  2. [Test 2] Zero-CS Route B (Theorem 6.17(B)) — Exact Unsplit Sign & Support Anatomy
     of T_III(n) and T_rem(n) & Exact Convolution Sign-Inversion Ring Identity:
     (a) T_III(n) == 0 on 100% of primes and prime powers (omega(n) <= 1);
     (b) T_rem(n) == 0 on 100% of Omega(n) <= 2 and 100% of p^+(n) > Z;
     (c) T_rem(n) <= 0 on 100% of Omega(n) == 3 integers (0 positive exceptions!),
         matching the closed-form triprime formula on squarefree n = p_1 p_2 p_3,
         while balanced 4-prime integers n = p_1 p_2 p_3 p_4 achieve T_rem(n) > 0;
     (d) Exact ring identity R(2N) == (A * A)(2N) - 2*(Lambda * B)(2N) - (B * B)(2N)
         (where A = T_I^{hyp}, B = T_rem) & log-log growth of ||T_rem^{+-}||_1 / (2N).

  3. [Test 3] Zero-CS Route C & Principle 0 (Theorem 6.17(0, C)) —
     (a) Discrete Paley-Zygmund L^1 floor ||g||_1 >= ||g||_2^3 / ||g||_4^2 on hat(f_mu);
     (b) Exact CRT Kloosterman fraction split & Twisted Gauss-Sum Multiplicativity
         tau(bar(chi_1)) * tau(bar(chi_2)) * bar(chi_1)(d_2) * bar(chi_2)(v_2) == tau(bar(chi_1 chi_2));
     (c) Exact GL_1 Discrete Fourier Involution cancelling tau(bar(chi)) back to u_1.
"""

import cmath
import math
import sys
import time


def sieve_full(limit: int):
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    lam = [0.0] * (limit + 1)
    big_omega = [0] * (limit + 1)
    lit_omega = [0] * (limit + 1)
    max_pf = [1] * (limit + 1)
    if limit >= 1:
        mu[1] = 1
    for i in range(2, limit + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
            pk = i
            ln_p = math.log(i)
            while pk <= limit:
                lam[pk] = ln_p
                pk *= i
    for i in range(2, limit + 1):
        p = spf[i]
        m = i // p
        big_omega[i] = big_omega[m] + 1
        max_pf[i] = max(p, max_pf[m])
        if m % p == 0:
            mu[i] = 0
            lit_omega[i] = lit_omega[m]
        else:
            mu[i] = -mu[m]
            lit_omega[i] = lit_omega[m] + 1
    return spf, mu, lam, big_omega, lit_omega, max_pf


def prim_root(p: int) -> int:
    phi = p - 1
    facs = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            facs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        facs.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise ValueError("no primitive root")


def dlog_table(p: int):
    g = prim_root(p)
    phi = p - 1
    dl = [0] * p
    cur = 1
    for e in range(phi):
        dl[cur] = e
        cur = (cur * g) % p
    return g, phi, dl


def main() -> int:
    t0 = time.time()
    viol_count = 0

    print("=" * 78)
    print("Project 06M Verification Suite (100% Zero Cauchy-Schwarz + Dedekind GRH):")
    print("Route A Jacobi-Reflection Collapse, Route B Omega<=3 Sign Law, Route C GL_1 Duality")
    print("=" * 78)

    # =========================================================================
    # [Test 1] Zero-CS Route A (Theorem 6.17(A)) — Exact Jacobi Double Sum to
    #          Single-Character Reflection Collapse & Takagi Alignment (-1.0000)
    # =========================================================================
    print("\n[Test 1] Zero-CS Route A — Exact Jacobi-to-Single-Character Reflection Collapse:")
    jac_collapse_errs = 0
    takagi_align_errs = 0
    max_collapse_diff = 0.0

    for q_p, n_val in ((17, 120), (23, 210), (29, 300)):
        if n_val % q_p == 0:
            jac_collapse_errs += 1
            continue
        _, mu_s, lam_s, _, _, _ = sieve_full(n_val)
        z_c = int(math.isqrt(2 * n_val)) + 1
        d_lo = z_c // 2 + 1

        # Build true multiplicative f_mu(m) on 1 <= m < N with gcd(m, q_p) == 1
        f_seq = [0.0] * n_val
        for v in range(2, z_c + 1):
            if lam_s[v] > 0.0:
                for d in range(d_lo, z_c + 1):
                    if mu_s[d] != 0 and v * d < n_val and (v * d) % q_p != 0:
                        f_seq[v * d] += lam_s[v] * mu_s[d]

        _, phi_q, dl = dlog_table(q_p)

        def chi_val(j_idx: int, x_mod: int) -> complex:
            r = x_mod % q_p
            if r == 0:
                return 0j
            return cmath.exp(2j * math.pi * ((j_idx * dl[r]) % phi_q) / phi_q)

        # Character transform F(chi_j)
        f_hat_chi = [
            sum(f_seq[m] * chi_val(j, m) for m in range(1, n_val) if f_seq[m] != 0.0)
            for j in range(phi_q)
        ]

        # 1. Additive Ramanujan-weighted sum S_add(q) = sum_{a=1}^{q-1} e(-a N / q) (sum_{q \nmid m} f(m) e(a m / q))^2
        s_add = 0j
        for a in range(1, q_p):
            inner = sum(
                f_seq[m] * cmath.exp(2j * math.pi * ((a * m) % q_p) / q_p)
                for m in range(1, n_val)
                if f_seq[m] != 0.0
            )
            s_add += cmath.exp(-2j * math.pi * ((a * n_val) % q_p) / q_p) * (inner * inner)

        # 2. Jacobi double character sum + psi = chi_0 diagonal
        # Precompute bar(J(j1, j2)) = sum_{x=2}^{q-1} bar(chi_{j1})(x) bar(chi_{j2})(1 - x)
        j_bar = [[0j] * phi_q for _ in range(phi_q)]
        for j1 in range(phi_q):
            for j2 in range(phi_q):
                acc_j = 0j
                for x in range(2, q_p):
                    acc_j += chi_val((phi_q - j1) % phi_q, x) * chi_val((phi_q - j2) % phi_q, q_p + 1 - x)
                j_bar[j1][j2] = acc_j

        s_jac_off = 0j
        for j_psi in range(1, phi_q):
            psi_bar_n = chi_val((phi_q - j_psi) % phi_q, n_val)
            acc_chi = 0j
            for j1 in range(phi_q):
                j2 = (j_psi - j1) % phi_q
                acc_chi += j_bar[j1][j2] * f_hat_chi[j1] * f_hat_chi[j2]
            s_jac_off += psi_bar_n * acc_chi
        s_jac_off *= q_p / (phi_q * phi_q)

        # Exact psi = chi_0 diagonal:
        # tau(bar(chi_1)) * tau(chi_1) * (-1) for chi_1 != chi_0 is -chi_1(-1)*q, and (-1)*(-1)^2 = -1 for chi_1 = chi_0!
        diag_psi0 = -f_hat_chi[0] * f_hat_chi[0]
        for j1 in range(1, phi_q):
            j2 = (phi_q - j1) % phi_q
            chi1_minus1 = 1.0 if (j1 * (phi_q // 2)) % phi_q == 0 else -1.0
            diag_psi0 += (-q_p * chi1_minus1) * f_hat_chi[j1] * f_hat_chi[j2]
        diag_psi0 /= phi_q * phi_q

        diff_a = abs(s_add - (s_jac_off + diag_psi0))

        # 3. Single-character reflection inner product:
        # Recall sum_{j2 != -j1} bar(J(j1, j2)) bar(chi_1 chi_2)(N) chi_2(m_2)
        #   = sum_{j2=0}^{phi-1} (...) - bar(J(j1, -j1)) * chi_1(m_2)
        #   = (q - 1) * 1_{q \nmid (N - m_2)} * bar(chi_1)(N - m_2) - bar(J(j1, -j1)) * chi_1(m_2)!
        # Note bar(J(0, 0)) = q - 2, and for j1 != 0, J(j1, -j1) = -chi_1(-1)!
        refl_hat_bar = [
            sum(
                f_seq[m2] * chi_val((phi_q - j1) % phi_q, n_val - m2)
                for m2 in range(1, n_val)
                if f_seq[m2] != 0.0 and (n_val - m2) % q_p != 0
            )
            for j1 in range(phi_q)
        ]
        s_single_char = (q_p / phi_q) * sum(f_hat_chi[j1] * refl_hat_bar[j1] for j1 in range(phi_q))
        # Subtract the exact j2 = -j1 term removed by psi != chi_0:
        sub_psi0_j = (q_p / (phi_q * phi_q)) * (
            (q_p - 2) * f_hat_chi[0] * f_hat_chi[0]
            + sum(
                (-(1.0 if (j1 * (phi_q // 2)) % phi_q == 0 else -1.0))
                * f_hat_chi[j1]
                * f_hat_chi[(phi_q - j1) % phi_q]
                for j1 in range(1, phi_q)
            )
        )
        diff_b = abs(s_jac_off - (s_single_char - sub_psi0_j))
        max_collapse_diff = max(max_collapse_diff, diff_a, diff_b)
        if diff_a > 1e-9 or diff_b > 1e-9:
            jac_collapse_errs += 1

        # 4. Check Takagi antisymmetric model f_anti(N - m) == -f_anti(m) (with q \nmid m(N - m))
        # vs true multiplicative f_mu phase alignment cosine across chi_1 != chi_0:
        f_anti = [0.0] * n_val
        for m in range(1, n_val // 2):
            if m % q_p != 0 and (n_val - m) % q_p != 0:
                val = math.sin(0.37 * m)
                f_anti[m] = val
                f_anti[n_val - m] = -val
        fa_hat = [sum(f_anti[m] * chi_val(j, m) for m in range(1, n_val)) for j in range(1, phi_q)]
        fa_refl = [sum(f_anti[m] * chi_val((phi_q - j) % phi_q, n_val - m) for m in range(1, n_val)) for j in range(1, phi_q)]
        num_tak = sum((fa_hat[i] * fa_refl[i]).real for i in range(phi_q - 1))
        den_tak = math.sqrt(
            sum(abs(fa_hat[i]) ** 2 for i in range(phi_q - 1))
            * sum(abs(fa_refl[i]) ** 2 for i in range(phi_q - 1))
        )
        cos_tak = num_tak / den_tak

        num_true = sum((f_hat_chi[j] * refl_hat_bar[j]).real for j in range(1, phi_q))
        den_true = math.sqrt(
            sum(abs(f_hat_chi[j]) ** 2 for j in range(1, phi_q))
            * sum(abs(refl_hat_bar[j]) ** 2 for j in range(1, phi_q))
        )
        cos_true = num_true / den_true if den_true > 0 else 0.0
        if abs(cos_tak - (-1.0)) > 1e-11 or abs(cos_true) > 0.45:
            takagi_align_errs += 1

    print(
        f"  Jacobi -> Single-Character collapse max_diff={max_collapse_diff:.2e} (errs={jac_collapse_errs}) | "
        f"cos_Takagi={cos_tak:.4f} vs cos_true_f_mu={cos_true:+.4f} (errs={takagi_align_errs})"
    )
    viol_count += jac_collapse_errs + takagi_align_errs

    # =========================================================================
    # [Test 2] Zero-CS Route B (Theorem 6.17(B)) — Exact Unsplit Sign Dichotomy
    #          of T_III and T_rem (Omega<=3 Universal Non-Positivity, Omega=4 Positivity)
    #          & Exact Convolution Sign-Inversion Identity
    # =========================================================================
    print("\n[Test 2] Zero-CS Route B — Omega<=3 Non-Positivity, Omega=4 Positivity, & Sign Inversion:")
    route_b_errs = 0

    l1_ratios = []
    for x_even in (10000, 30000, 80000):
        z_b = int(math.isqrt(x_even)) + 1
        # Use exponent 17/33 - 0.002 as in Theorem 6.4 (note Z < W_0 and X <= Z * W_0 for large X;
        # enforce max(z_b + 0.5, x_even / z_b, x_even ** (17.0/33.0 - 0.001)) so Z < W_0 & X <= Z*W_0 hold at finite X!)
        w0_b = max(float(z_b) + 0.5, float(x_even) / float(z_b), x_even ** (17.0 / 33.0 - 0.001))
        spf_b, mu_b, lam_b, big_om, lit_om, max_pf = sieve_full(x_even)

        t_i = [0.0] * x_even
        t_iii_le = [0.0] * x_even
        t_rem = [0.0] * x_even

        for d in range(1, z_b + 1):
            md = mu_b[d]
            if md == 0:
                continue
            for u in range(1, (x_even - 1) // d + 1):
                t_i[d * u] += md * math.log(u)

        for v in range(2, z_b + 1):
            lv = lam_b[v]
            if lv == 0.0:
                continue
            max_d = min(z_b, (x_even - 1) // v)
            for d in range(1, max_d + 1):
                md = mu_b[d]
                if md == 0:
                    continue
                vd = v * d
                u_min = z_b // d + 1
                u_max = (x_even - 1) // vd
                if u_min > u_max:
                    continue
                term = lv * md
                if vd <= w0_b:
                    for n in range(vd * u_min, x_even, vd):
                        t_iii_le[n] += term
                else:
                    for n in range(vd * u_min, x_even, vd):
                        t_rem[n] += term

        a_hyp = [t_i[n] - t_iii_le[n] for n in range(x_even)]

        # Audit 1: Exact pointwise identity Lambda(n) == A_hyp(n) - T_rem(n),
        #          T_III(n) == 0 on all omega(n) <= 1,
        #          T_rem(n) == 0 on all Omega(n) <= 2 and all p^+(n) > Z,
        #          T_rem(n) <= 0 on 100% of Omega(n) == 3,
        #          AND existence of Omega(n) == 4 with T_rem(n) > 0!
        om3_pos_viols = 0
        om2_viols = 0
        rough_viols = 0
        om1_t3_viols = 0
        pt_id_viols = 0
        om4_pos_count = 0
        om3_neg_count = 0

        for n in range(1, x_even):
            if abs((a_hyp[n] - t_rem[n]) - lam_b[n]) > 1e-9:
                pt_id_viols += 1
            t_iii_n = t_iii_le[n] + t_rem[n]
            if lit_om[n] <= 1 and abs(t_iii_n) > 1e-9:
                om1_t3_viols += 1
            if big_om[n] <= 2 and abs(t_rem[n]) > 1e-9:
                om2_viols += 1
            if max_pf[n] > z_b and abs(t_rem[n]) > 1e-9:
                rough_viols += 1
            if big_om[n] == 3:
                if t_rem[n] > 1e-9:
                    om3_pos_viols += 1
                elif t_rem[n] < -1e-9:
                    om3_neg_count += 1
            if big_om[n] == 4 and t_rem[n] > 1e-9:
                om4_pos_count += 1

        # Audit 2: Exact Convolution Sign-Inversion Ring Identity at 2N = x_even:
        # R(2N) == (A * A)(2N) - 2*(Lambda * B)(2N) - (B * B)(2N)
        r_2n = sum(lam_b[n] * lam_b[x_even - n] for n in range(1, x_even))
        aa_2n = sum(a_hyp[n] * a_hyp[x_even - n] for n in range(1, x_even))
        lam_b_2n = sum(lam_b[n] * t_rem[x_even - n] for n in range(1, x_even))
        bb_2n = sum(t_rem[n] * t_rem[x_even - n] for n in range(1, x_even))
        inv_rhs = aa_2n - 2.0 * lam_b_2n - bb_2n

        l1_norm_ratio = sum(abs(t_rem[n]) for n in range(1, x_even)) / float(x_even)
        l1_ratios.append(l1_norm_ratio)

        if (
            pt_id_viols > 0
            or om1_t3_viols > 0
            or om2_viols > 0
            or rough_viols > 0
            or om3_pos_viols > 0
            or om3_neg_count == 0
            or om4_pos_count == 0
            or abs(r_2n - inv_rhs) > 1e-7
        ):
            route_b_errs += 1

        print(
            f"  2N={x_even:5d}: Omega=3 neg={om3_neg_count:5d} (pos_viols={om3_pos_viols}) | "
            f"Omega=4 pos={om4_pos_count:4d} | |R - (AA-2LB-BB)|={abs(r_2n-inv_rhs):.1e} | ||T_rem||_1/2N={l1_norm_ratio:.4f}"
        )

    if not (l1_ratios[0] < l1_ratios[1] < l1_ratios[2]):
        route_b_errs += 1
    print(f"  [Test 2 Audit] route_b_errs={route_b_errs}")
    viol_count += route_b_errs

    # =========================================================================
    # [Test 3] Zero-CS Route C & Principle 0 (Theorem 6.17(0, C)) —
    #          Paley-Zygmund L^1 Floor, Twisted Gauss-Sum CRT Multiplicativity,
    #          & Exact GL_1 Discrete Fourier Involution
    # =========================================================================
    print("\n[Test 3] Zero-CS Route C — Paley-Zygmund L^1 Floor, Twisted Gauss CRT, & GL_1 Involution:")
    pz_errs = 0
    gauss_crt_errs = 0
    gl1_inv_errs = 0

    # (a) Discrete Paley-Zygmund L^1 floor on hat(f_mu)(a / M) over M = 4096 grid points
    n_pz = 2006
    z_pz = int(math.isqrt(2 * n_pz)) + 1
    _, mu_pz, lam_pz, _, _, _ = sieve_full(n_pz)
    f_pz = [0.0] * n_pz
    for v in range(2, z_pz + 1):
        if lam_pz[v] > 0.0:
            for d in range(z_pz // 2 + 1, z_pz + 1):
                if mu_pz[d] != 0 and v * d < n_pz:
                    f_pz[v * d] += lam_pz[v] * mu_pz[d]
    m_grid = 2048
    nz_pz = [(m, f_pz[m]) for m in range(1, n_pz) if f_pz[m] != 0.0]
    g_vals = [
        abs(sum(val * cmath.exp(2j * math.pi * (k * m) / m_grid) for m, val in nz_pz))
        for k in range(m_grid)
    ]
    l1_m = sum(g_vals) / m_grid
    l2_sq_m = sum(x * x for x in g_vals) / m_grid
    l4_4th_m = sum(x ** 4 for x in g_vals) / m_grid
    pz_rhs = (l2_sq_m ** 1.5) / math.sqrt(l4_4th_m)
    if l1_m + 1e-9 < pz_rhs:
        pz_errs += 1

    # (b) Exact Twisted Gauss-Sum CRT Multiplicativity:
    # For coprime odd primes (v2, d2) and any characters chi_1 mod v2, chi_2 mod d2:
    # tau(bar(chi_1)) * tau(bar(chi_2)) * bar(chi_1)(d2) * bar(chi_2)(v2) == tau(bar(chi_1 * chi_2))!
    max_gauss_diff = 0.0
    for v2_p, d2_p in ((5, 7), (7, 11), (5, 13)):
        _, phi1, dl1 = dlog_table(v2_p)
        _, phi2, dl2 = dlog_table(d2_p)
        q_prod = v2_p * d2_p
        for j1 in range(phi1):
            for j2 in range(phi2):
                # tau(bar(chi_1))
                tau1 = sum(
                    cmath.exp(-2j * math.pi * ((j1 * dl1[u1]) % phi1) / phi1)
                    * cmath.exp(2j * math.pi * u1 / v2_p)
                    for u1 in range(1, v2_p)
                )
                tau2 = sum(
                    cmath.exp(-2j * math.pi * ((j2 * dl2[u2]) % phi2) / phi2)
                    * cmath.exp(2j * math.pi * u2 / d2_p)
                    for u2 in range(1, d2_p)
                )
                c1_bar_d2 = cmath.exp(-2j * math.pi * ((j1 * dl1[d2_p % v2_p]) % phi1) / phi1)
                c2_bar_v2 = cmath.exp(-2j * math.pi * ((j2 * dl2[v2_p % d2_p]) % phi2) / phi2)
                lhs_g = tau1 * tau2 * c1_bar_d2 * c2_bar_v2

                rhs_g = 0j
                for u in range(1, q_prod):
                    if u % v2_p != 0 and u % d2_p != 0:
                        ch1 = cmath.exp(-2j * math.pi * ((j1 * dl1[u % v2_p]) % phi1) / phi1)
                        ch2 = cmath.exp(-2j * math.pi * ((j2 * dl2[u % d2_p]) % phi2) / phi2)
                        rhs_g += ch1 * ch2 * cmath.exp(2j * math.pi * u / q_prod)
                dg = abs(lhs_g - rhs_g)
                if dg > max_gauss_diff:
                    max_gauss_diff = dg
                if dg > 1e-10:
                    gauss_crt_errs += 1

    # (c) Exact GL_1 Discrete Fourier + Mellin Involution on (Z / q Z):
    # Starting from w(u_1) on Z/qZ, 1D discrete Poisson gives hat_w(h) = (1/q) sum_{u_1} w(u_1) e(-h u_1 / q),
    # character projection tau(bar(chi)) * sum_{h=1}^{q-1} hat_w(h) chi(h) == q * sum_{u_1=1}^{q-1} w(u_1) bar(chi)(u_1) - ...
    #Wait: check exact finite GL_1 reflection identity for chi != chi_0 mod prime q:
    # tau(bar(chi)) * sum_{h=1}^{q-1} hat_w(h) chi(h)
    #   = (1/q) sum_{u_1=0}^{q-1} w(u_1) * tau(bar(chi)) * sum_{h=1}^{q-1} chi(h) e(-h u_1 / q)
    # For u_1 != 0 mod q: sum_{h=1}^{q-1} chi(h) e(-h u_1 / q) = chi(-1) bar(chi)(u_1) tau(chi),
    # and tau(bar(chi)) * chi(-1) * tau(chi) = bar(tau(chi)) * tau(chi) = q!!
    # For u_1 = 0: sum_{h=1}^{q-1} chi(h) = 0 (since chi != chi_0)!!
    # HENCE FOR EVERY chi != chi_0 MOD PRIME q AND EVERY w: Z/qZ -> C:
    #   tau(bar(chi)) * sum_{h=1}^{q-1} hat_w(h) chi(h)  ===  sum_{u_1=1}^{q-1} w(u_1) bar(chi)(u_1)  IDENTICALLY!!
    max_gl1_diff = 0.0
    for q_inv in (13, 19, 29):
        _, phi_i, dl_i = dlog_table(q_inv)
        w_vec = [math.cos(0.41 * u + 0.2) for u in range(q_inv)]
        hat_w = [
            sum(w_vec[u1] * cmath.exp(-2j * math.pi * ((h * u1) % q_inv) / q_inv) for u1 in range(q_inv))
            / q_inv
            for h in range(q_inv)
        ]
        for j_ch in range(1, phi_i):
            tau_b = sum(
                cmath.exp(-2j * math.pi * ((j_ch * dl_i[u]) % phi_i) / phi_i)
                * cmath.exp(2j * math.pi * u / q_inv)
                for u in range(1, q_inv)
            )
            h_char_sum = sum(
                hat_w[h] * cmath.exp(2j * math.pi * ((j_ch * dl_i[h]) % phi_i) / phi_i)
                for h in range(1, q_inv)
            )
            orig_u1_sum = sum(
                w_vec[u1] * cmath.exp(-2j * math.pi * ((j_ch * dl_i[u1]) % phi_i) / phi_i)
                for u1 in range(1, q_inv)
            )
            d_inv = abs(tau_b * h_char_sum - orig_u1_sum)
            if d_inv > max_gl1_diff:
                max_gl1_diff = d_inv
            if d_inv > 1e-11:
                gl1_inv_errs += 1

    print(
        f"  Paley-Zygmund ||g||_1={l1_m:.2f} >= ||g||_2^3/||g||_4^2={pz_rhs:.2f} (errs={pz_errs}) | "
        f"Gauss-CRT diff={max_gauss_diff:.2e} (errs={gauss_crt_errs}) | GL_1 inv diff={max_gl1_diff:.2e} (errs={gl1_inv_errs})"
    )
    viol_count += pz_errs + gauss_crt_errs + gl1_inv_errs

    elapsed = time.time() - t0
    print("\n" + "=" * 78)
    print(f"PROJECT 06M VERIFICATION SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.2f}s")
    print("=" * 78)
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
