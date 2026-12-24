#!/usr/bin/env python3
"""
Project 06B Pure-Stdlib Verification Suite:
Non-Cauchy-Schwarz Exploration of Binary Goldbach (*) — Exact Two-Piece Vaughan Anatomy,
Complete Non-CS Elimination of Semiprimes (Omega <= 2) and Rough Composites (p^+(n) > sqrt(2N)),
Empirical Square-Root Cancellation of K_mu(N), and Exact Ramanujan-Jacobi Spectral Reduction.
"""

import cmath
import math
import sys
import time


def sieve_basic(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, int(math.isqrt(limit)) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    mu[1] = 1
    rad = [1] * (limit + 1)
    omega_big = [0] * (limit + 1)
    pmax = [1] * (limit + 1)
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        omega_big[n] = 1 + omega_big[m]
        pmax[n] = max(p, pmax[m])
        if m % p == 0:
            mu[n] = 0
            rad[n] = rad[m]
        else:
            mu[n] = -mu[m]
            rad[n] = rad[m] * p
    lam_vm = [0.0] * (limit + 1)
    for p in range(2, limit + 1):
        if spf[p] == p:
            lp = math.log(p)
            pk = p
            while pk <= limit:
                lam_vm[pk] = lp
                pk *= p
    return spf, mu, rad, omega_big, pmax, lam_vm


def primitive_root(q: int) -> int:
    phi = q - 1
    factors = []
    n = phi
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.append(n)
    for g in range(2, q):
        if all(pow(g, phi // f, q) != 1 for f in factors):
            return g
    raise ValueError(f"No primitive root for {q}")


def main() -> int:
    t0 = time.time()
    viol_count = 0

    print("=" * 74)
    print("Project 06B Verification Suite: Non-Cauchy-Schwarz Exploration on (*)")
    print("Semiprime/Rough Elimination & Twisted Jacobi-Dirichlet Spectral Bedrock")
    print("=" * 74)

    max_two_n = 160000
    spf, mu, rad, omega_big, pmax, lam_vm = sieve_basic(max_two_n)

    # =========================================================================
    # [Test 1] Exact Zero-Remainder 2-Piece Vaughan Identity, 4-Case c_Z(m)
    #          Dichotomy, Balanced Semiprime Zero Law, & Dual (V-mu) Identity
    # =========================================================================
    print("\n[Test 1] Exact 2-Piece Pointwise Vaughan Identity & c_Z(m) Anatomy:")
    vaughan_errs = 0
    cz_dichotomy_errs = 0
    bal_semi_errs = 0
    v_mu_errs = 0

    for two_n in (20000, 80000, 160000):
        z_cut = int(math.isqrt(two_n)) + 1
        t_i = [0.0] * two_n
        c_z = [0] * two_n
        for d in range(1, z_cut + 1):
            md = mu[d]
            if md != 0:
                for u in range(1, (two_n - 1) // d + 1):
                    t_i[d * u] += md * math.log(u)
                for u in range(z_cut // d + 1, (two_n - 1) // d + 1):
                    c_z[d * u] += md

        t_iii = [0.0] * two_n
        for v in range(2, z_cut + 1):
            lv = lam_vm[v]
            if lv != 0.0:
                for m in range(z_cut + 1, (two_n - 1) // v + 1):
                    cm = c_z[m]
                    if cm != 0:
                        t_iii[v * m] += lv * cm

        max_id_err = max(abs(lam_vm[n] - (t_i[n] - t_iii[n])) for n in range(1, two_n))
        if max_id_err > 1e-11:
            vaughan_errs += 1

        # Verify 4-case combinatorial dichotomy of c_Z(m) on Z < m <= (2N - 1) // 2
        for m in range(z_cut + 1, (two_n - 1) // 2 + 1):
            if spf[m] == m:
                if c_z[m] != 1:
                    cz_dichotomy_errs += 1
            elif pmax[m] > z_cut:
                if c_z[m] != 0:
                    cz_dichotomy_errs += 1
            elif rad[m] <= z_cut:
                if c_z[m] != 0:
                    cz_dichotomy_errs += 1
            else:
                # Z-smooth with rad(m) > Z: verify Mobius duality c_Z(m) == -sum_{e|rad(m), e>Z} mu(e)
                r_m = rad[m]
                # Check prime-pair radical case omega=2 (r_m = q1*q2 > Z => c_Z(m) == -1)
                p1 = spf[r_m]
                rem = r_m // p1
                if rem > 1 and spf[rem] == rem and c_z[m] != -1:
                    cz_dichotomy_errs += 1

        # Verify ALL balanced squarefree semiprimes n = p1 * p2 (p1 < p2 <= Z) have T_I(n) = T_III(n) = 0
        for n in range(z_cut + 1, two_n):
            if omega_big[n] == 2 and mu[n] == 1 and pmax[n] <= z_cut:
                if abs(t_i[n]) > 1e-11 or abs(t_iii[n]) > 1e-11:
                    bal_semi_errs += 1

        # Verify exact dual Mobius Vaughan identity (V-mu) on Y < d <= Z
        y_cut = int(math.isqrt(z_cut)) + 1
        mu_recon = [0] * (z_cut + 1)
        for r1 in range(1, y_cut + 1):
            mr1 = mu[r1]
            if mr1 != 0:
                for r2 in range(1, min(y_cut, z_cut // r1) + 1):
                    mr2 = mu[r2]
                    if mr2 != 0:
                        prod_m = -(mr1 * mr2)
                        r12 = r1 * r2
                        w_lo = y_cut // r12 + 1
                        w_hi = z_cut // r12
                        for w in range(w_lo, w_hi + 1):
                            mu_recon[r12 * w] += prod_m
        for d in range(y_cut + 1, z_cut + 1):
            if mu_recon[d] != mu[d]:
                v_mu_errs += 1

        r_val = sum(lam_vm[n] * lam_vm[two_n - n] for n in range(1, two_n))
        c_ii = sum(t_i[n] * t_i[two_n - n] for n in range(1, two_n))
        c_i_iii = sum(t_i[n] * t_iii[two_n - n] for n in range(1, two_n))
        c_iii_iii = sum(t_iii[n] * t_iii[two_n - n] for n in range(1, two_n))
        print(
            f"  2N={two_n:6d} (Z={z_cut:3d}): max_id_err={max_id_err:.1e} | "
            f"TI*TI/R={c_ii / r_val:+.4f}, -2TI*TIII/R={-2 * c_i_iii / r_val:+.4f}, "
            f"TIII*TIII/R={c_iii_iii / r_val:+.4f}"
        )

    print(
        f"  [Test 1 Audit] vaughan_errs={vaughan_errs}, cz_dichotomy_errs={cz_dichotomy_errs}, "
        f"bal_semi_errs={bal_semi_errs}, v_mu_errs={v_mu_errs}"
    )
    viol_count += vaughan_errs + cz_dichotomy_errs + bal_semi_errs + v_mu_errs

    # =========================================================================
    # [Test 2] Theorem 6.4 — Non-CS Hyperbolic Supercritical Deletion (v*d <= W0):
    #          100% Elimination of Semiprimes (Omega <= 2) & Rough Composites (p^+(n) > Z)
    # =========================================================================
    print("\n[Test 2] Theorem 6.4 — Non-CS Hyperbolic Deletion of ALL Semiprimes & p^+(n) > Z:")
    hyp_id_errs = 0
    omega_le2_errs = 0
    pmax_gt_z_errs = 0

    for two_n in (40000, 160000):
        z_cut = int(math.isqrt(two_n)) + 1
        w0_bc = int(two_n ** (17.0 / 33.0))  # exact supercritical 17/33 cutoff (> Z, and 2N/W0 < Z)
        w0_mob = 6 * z_cut                   # finite-N illustration where min_v(W0/v) = 6 (sum_{d<=6} mu(d)/d = -1/30)

        t_i = [0.0] * two_n
        for d in range(1, z_cut + 1):
            md = mu[d]
            if md != 0:
                for u in range(1, (two_n - 1) // d + 1):
                    t_i[d * u] += md * math.log(u)

        vs = [(v, lam_vm[v]) for v in range(2, z_cut + 1) if lam_vm[v] > 0.0]
        r_val = sum(lam_vm[n] * lam_vm[two_n - n] for n in range(1, two_n))

        for label, w0 in ((f"W0=(2N)^(17/33)={w0_bc}", w0_bc), (f"W0=6Z={w0_mob}", w0_mob)):
            t_le = [0.0] * two_n
            t_rem = [0.0] * two_n
            for v, lv in vs:
                max_d = min(z_cut, (two_n - 1) // v)
                d_split = min(max_d, w0 // v)
                for d in range(1, d_split + 1):
                    md = mu[d]
                    if md != 0:
                        val = lv * md
                        for u in range(z_cut // d + 1, (two_n - 1) // (v * d) + 1):
                            t_le[v * d * u] += val
                for d in range(d_split + 1, max_d + 1):
                    md = mu[d]
                    if md != 0:
                        val = lv * md
                        for u in range(z_cut // d + 1, (two_n - 1) // (v * d) + 1):
                            t_rem[v * d * u] += val

            t_i_hyp = [t_i[n] - t_le[n] for n in range(two_n)]
            err = max(abs(lam_vm[n] - (t_i_hyp[n] - t_rem[n])) for n in range(1, two_n))
            if err > 1e-11:
                hyp_id_errs += 1

            om2_viol = sum(1 for n in range(1, two_n) if omega_big[n] <= 2 and abs(t_rem[n]) > 1e-11)
            rough_viol = sum(1 for n in range(1, two_n) if pmax[n] > z_cut and abs(t_rem[n]) > 1e-11)
            omega_le2_errs += om2_viol
            pmax_gt_z_errs += rough_viol

            c11 = sum(t_i_hyp[n] * t_i_hyp[two_n - n] for n in range(1, two_n))
            mean_rem = sum(t_rem) / two_n
            print(
                f"  2N={two_n:6d} [{label:20s}]: err={err:.1e}, om<=2_in_Trem={om2_viol}, "
                f"p^+>Z_in_Trem={rough_viol} | TI_hyp^2/R={c11 / r_val:+.4f}, mean(Trem)={mean_rem:+.4f}"
            )

    print(
        f"  [Test 2 Audit] hyp_id_errs={hyp_id_errs}, omega_le2_errs={omega_le2_errs}, "
        f"pmax_gt_z_errs={pmax_gt_z_errs}"
    )
    viol_count += hyp_id_errs + omega_le2_errs + pmax_gt_z_errs

    # =========================================================================
    # [Test 3] Theorem 6.5 — Empirical Square-Root Cancellation of K_mu(N) vs K_abs(N)
    #          & Exact Ramanujan-Jacobi Character Identity Eq. (heartsuit)
    # =========================================================================
    print("\n[Test 3] Theorem 6.5 — K_mu(N) Square-Root Cancellation & Exact Jacobi Identity:")
    sqrt_cancel_errs = 0
    jacobi_id_errs = 0

    for n_half in (10000, 40000, 80000, 160000):
        two_n = 2 * n_half
        z_cut = int(math.isqrt(two_n)) + 1
        d_lo = z_cut // 2 + 1
        f_mu = [0.0] * n_half
        f_abs = [0.0] * n_half
        vs = [(v, lam_vm[v]) for v in range(2, z_cut + 1) if lam_vm[v] > 0.0]
        for v, lv in vs:
            max_d = min(z_cut, (n_half - 1) // v)
            if max_d >= d_lo:
                for d in range(d_lo, max_d + 1):
                    md = mu[d]
                    if md != 0:
                        f_mu[v * d] += lv * md
                        f_abs[v * d] += lv * abs(md)
        k_mu = sum(f_mu[m] * f_mu[n_half - m] for m in range(1, n_half))
        k_abs = sum(f_abs[m] * f_abs[n_half - m] for m in range(1, n_half))
        ratio_sqrt = abs(k_mu) / math.sqrt(n_half)
        if not (k_abs / n_half > 0.15 and ratio_sqrt < 10.0 and (n_half < 100000 or abs(k_mu) < 0.08 * k_abs)):
            sqrt_cancel_errs += 1
        print(
            f"  N={n_half:6d}: K_abs/N={k_abs / n_half:.4f} (CS wall) vs "
            f"K_mu/N={k_mu / n_half:+.5f}, |K_mu|/sqrt(N)={ratio_sqrt:.3f}"
        )

    # Exact verification of S_q(N) == D_q(N) + O_q(N) (Jacobi character identity) for prime q
    n_test = 1200
    z_test = int(math.isqrt(2 * n_test)) + 1
    f_test = [0.0] * n_test
    for v in range(2, z_test + 1):
        if lam_vm[v] > 0.0:
            for d in range(z_test // 2 + 1, min(z_test, (n_test - 1) // v) + 1):
                if mu[d] != 0:
                    f_test[v * d] += lam_vm[v] * mu[d]

    for q in (17, 29, 37):
        g = primitive_root(q)
        phi = q - 1
        ind = [0] * q
        cur = 1
        for k in range(phi):
            ind[cur] = k
            cur = (cur * g) % q

        # Build multiplicative characters chi_j(x) = exp(2*pi*i * j * ind[x] / (q-1))
        def chi_val(j: int, x: int) -> complex:
            x_mod = x % q
            if x_mod == 0:
                return 0j
            return cmath.exp(2j * math.pi * ((j * ind[x_mod]) % phi) / phi)

        # Direct physical sum S_q(N) = sum_{a=1}^{q-1} e(-a*N/q) * F_cop(a/q)^2
        f_cop = [f_test[m] if m % q != 0 else 0.0 for m in range(n_test)]
        s_phys = 0j
        for a in range(1, q):
            fa = sum(
                f_cop[m] * cmath.exp(2j * math.pi * ((a * m) % q) / q)
                for m in range(1, n_test)
                if f_cop[m] != 0.0
            )
            s_phys += cmath.exp(-2j * math.pi * ((a * n_test) % q) / q) * (fa * fa)

        # Spectral quantities: tau(chi_j), F(chi_j), and Jacobi sums J(chi_j, chi_k)
        tau_c = [
            sum(chi_val(j, x) * cmath.exp(2j * math.pi * x / q) for x in range(1, q))
            for j in range(phi)
        ]
        cap_f = [
            sum(f_cop[m] * chi_val(j, m) for m in range(1, n_test) if f_cop[m] != 0.0)
            for j in range(phi)
        ]

        # Diagonal D_q(N): psi = 0 => k = (-j) mod phi
        d_spec = 0j
        for j in range(phi):
            j_bar = (-j) % phi
            d_spec -= tau_c[j_bar] * tau_c[j] * cap_f[j] * cap_f[j_bar]
        d_spec /= phi * phi

        # Off-diagonal O_q(N): Eq. (heartsuit) via Jacobi sums J(chi, psi * conj(chi))
        o_spec = 0j
        for psi in range(1, phi):
            psi_bar_n = chi_val((-psi) % phi, n_test)
            inner = 0j
            for j in range(phi):
                k = (psi - j) % phi
                # conj(J(chi_j, chi_k)) = sum_{x=2}^{q-1} conj(chi_j(x)) * conj(chi_k(1 - x))
                j_conj = sum(
                    chi_val((-j) % phi, x) * chi_val((-k) % phi, (1 - x) % q)
                    for x in range(2, q)
                )
                inner += j_conj * cap_f[j] * cap_f[k]
            o_spec += psi_bar_n * inner
        o_spec *= q / (phi * phi)

        diff = abs(s_phys - (d_spec + o_spec))
        if diff > 1e-8:
            jacobi_id_errs += 1
        print(
            f"  Prime modulus q={q:2d}: S_phys={s_phys.real:+10.3f}, "
            f"D_diag+O_Jacobi={(d_spec + o_spec).real:+10.3f} (D={d_spec.real:+8.3f}, "
            f"O={o_spec.real:+10.3f}) | err={diff:.2e}"
        )

    print(
        f"  [Test 3 Audit] sqrt_cancel_errs={sqrt_cancel_errs}, jacobi_id_errs={jacobi_id_errs}"
    )
    viol_count += sqrt_cancel_errs + jacobi_id_errs

    elapsed = time.time() - t0
    print("\n" + "=" * 74)
    print(f"PROJECT 06B VERIFICATION SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.2f}s")
    print("=" * 74)
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
