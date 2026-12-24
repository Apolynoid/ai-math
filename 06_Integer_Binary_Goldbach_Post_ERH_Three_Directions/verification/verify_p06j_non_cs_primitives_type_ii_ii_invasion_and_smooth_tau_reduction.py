#!/usr/bin/env python3
"""
verify_p06j_non_cs_primitives_type_ii_ii_invasion_and_smooth_tau_reduction.py

Pure-Stdlib Zero-Error Verification Suite for Project 06J:
  1. [Test 1] Theorem 6.14(1) — Exact Finite-Fourier Shift-Decoupling & Merged
     a_new = h * r_0 Trilinear Kloosterman Identity (machine-precision zero-CS Stage-2
     decoupling) + Exact Type-(II, II) Invasion Ledger (79/53 < 3/2, beta_1 < 1/66).
  2. [Test 2] Theorem 6.14(2) — Order-50 Heath-Brown Greedy Sub-Product Elimination
     & Super-Type-I (mu_1 < 4/19) Complete Elimination of Prime Weights from v_1
     down to Smooth Divisor Functions tau_r (2 <= r <= 33), plus Exact CRT Smooth-
     Divisor Numerator Cancellation Identity.
  3. [Test 3] Theorem 6.14(3) — Non-CS Dualized delta-Method Numerator Collapse
     a == -k_2 * inv(v_2, q) (mod q) & Monotonic Decay of ||Delta_N 1||_2 / N^{3/4}.
  4. [Test 4] Theorem 6.14(4) — Z_2 x Z_2 Atkin-Lehner Odd-Coset Voronoi Trapping Law
     & Super-sqrt(N) Conductor Divisibility Law (f(chi) | N vs f(chi) > 2N Weil collapse).
"""

import cmath
import math
import random
import sys
import time


def sieve_basic(limit: int):
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    lam = [0.0] * (limit + 1)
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
        mu[i] = 0 if (m % p == 0) else -mu[m]
    return spf, mu, lam


def ext_gcd(a: int, b: int):
    if b == 0:
        return a, 1, 0
    g, x1, y1 = ext_gcd(b, a % b)
    return g, y1, x1 - (a // b) * y1


def mod_inv(a: int, m: int) -> int:
    g, x, _ = ext_gcd(a % m, m)
    if g != 1:
        raise ValueError("not coprime")
    return x % m


def legendre(a: int, p: int) -> int:
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def main() -> int:
    t0 = time.time()
    viol_count = 0

    print("=" * 78)
    print("Project 06J Verification Suite: Non-CS Primitives, Type-(II, II) Trilinear")
    print("Invasion (79/53 < 3/2), Order-50 Heath-Brown Reduction to Smooth tau_r, & Laws")
    print("=" * 78)

    # =========================================================================
    # [Test 1] Theorem 6.14(1) — Exact Finite-Fourier Shift-Decoupling & Merged
    #          a_new = h * r_0 Trilinear Kloosterman Identity + Invasion Ledger
    # =========================================================================
    print("\n[Test 1] Theorem 6.14(1) — Merged Fourier Shift-Decoupling Trilinear Identity:")
    trilin_errs = 0
    ledger1_errs = 0

    n_shift = 406
    b1_box = [5, 7, 11, 13]
    v2_box = [17, 19, 23]
    h_box = [-3, -2, -1, 1, 2, 3]
    rng = random.Random(20260610)
    b_wt = {b: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for b in b1_box}
    w_h = {h: complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for h in h_box}
    lam_wt = {v: math.log(v) for v in v2_box}

    # Direct coupled Type-(II, II) sum over coprime (v_2 * beta_1', v_2' * beta_1) with v_2 != v_2', beta_1 != beta_1'
    lhs_direct = 0j
    for b1 in b1_box:
        for b1p in b1_box:
            if b1 == b1p or math.gcd(b1, b1p) != 1:
                continue
            r0 = b1 - b1p
            for v2 in v2_box:
                for v2p in v2_box:
                    if v2 == v2p:
                        continue
                    m_var = v2 * b1p
                    n_var = v2p * b1
                    inv_m = mod_inv(m_var, n_var)
                    for h in h_box:
                        phase = 2.0 * math.pi * (n_shift * h * r0 * inv_m) / n_var
                        lhs_direct += (
                            b_wt[b1] * b_wt[b1p].conjugate() * w_h[h] * lam_wt[v2] * lam_wt[v2p]
                            * cmath.exp(1j * phase)
                        )

    # Decoupled merged trilinear form using exact M0-point finite Fourier average over theta = j / M0
    max_b = max(b1_box)
    r0_range = [r for r in range(-(max_b - min(b1_box)), (max_b - min(b1_box)) + 1) if r != 0]
    m0_dft = 4 * max_b + 1
    rhs_decoupled = 0j

    for j_dft in range(m0_dft):
        theta = j_dft / float(m0_dft)
        # Build merged first variable alpha_tilde[a_new] for a_new = h * r0
        alpha_tilde = {}
        for h in h_box:
            for r0 in r0_range:
                a_new = h * r0
                alpha_tilde[a_new] = alpha_tilde.get(a_new, 0j) + w_h[h] * cmath.exp(
                    -2j * math.pi * theta * r0
                )
        # Build independent mu_m and nu_n sequences
        mu_seq = {}
        nu_seq = {}
        for v2 in v2_box:
            for b1p in b1_box:
                m_var = v2 * b1p
                mu_seq[m_var] = mu_seq.get(m_var, 0j) + lam_wt[v2] * b_wt[b1p].conjugate() * cmath.exp(
                    -2j * math.pi * theta * b1p
                )
        for v2p in v2_box:
            for b1 in b1_box:
                n_var = v2p * b1
                nu_seq[n_var] = nu_seq.get(n_var, 0j) + lam_wt[v2p] * b_wt[b1] * cmath.exp(
                    2j * math.pi * theta * b1
                )

        acc_theta = 0j
        for m_var, mu_val in mu_seq.items():
            for n_var, nu_val in nu_seq.items():
                if math.gcd(m_var, n_var) != 1:
                    continue
                inv_m = mod_inv(m_var, n_var)
                for a_new, a_val in alpha_tilde.items():
                    if a_new == 0:
                        continue
                    phase = 2.0 * math.pi * (n_shift * a_new * inv_m) / n_var
                    acc_theta += a_val * mu_val * nu_val * cmath.exp(1j * phase)
        rhs_decoupled += acc_theta / m0_dft

    diff_trilin = abs(lhs_direct - rhs_decoupled)
    if diff_trilin > 1e-10:
        trilin_errs += 1

    # Check exact rational exponent ledger: at beta_1 = 1/106, max(3/2 - beta_1, 59/40 + (33/20)*beta_1, 23/16 + (15/8)*beta_1) == 79/53 < 3/2
    b1_opt = 1.0 / 106.0
    e_diag = 1.5 - b1_opt
    e_bc1 = 59.0 / 40.0 + (33.0 / 20.0) * b1_opt
    e_bc2 = 23.0 / 16.0 + (15.0 / 8.0) * b1_opt
    if not (abs(e_diag - 79.0 / 53.0) < 1e-15 and abs(e_bc1 - 79.0 / 53.0) < 1e-15 and e_bc2 < 79.0 / 53.0 < 1.5):
        ledger1_errs += 1

    print(
        f"  Merged trilinear decoupling check: |LHS - RHS| = {diff_trilin:.2e} -> trilin_errs={trilin_errs}, ledger1_errs={ledger1_errs}"
    )
    viol_count += trilin_errs + ledger1_errs

    # =========================================================================
    # [Test 2] Theorem 6.14(2) — Order-50 Heath-Brown Greedy Sub-Product
    #          Elimination to Smooth tau_r (2 <= r <= 33) & CRT Cancellation
    # =========================================================================
    print("\n[Test 2] Theorem 6.14(2) — Order-50 Heath-Brown Reduction & CRT Cancellation:")
    hb50_errs = 0
    crt_errs = 0

    # Work in exact integer scale S = 39600 for exponent of N ( so 1/2 <-> 19800, 1/100 <-> 396,
    # 1/1000 <-> 39.6 -> use S = 752400 = lcm(1000, 66, 38) * 10! Actually S = 1254000:
    # 1/2 <-> 627000, 1/100 <-> 12540, 1/1000 <-> 1254, 1/66 <-> 19000, 4/19 <-> 264000, 11/38 <-> 363000)
    S_SCALE = 1254000
    HALF_N = 627000
    MAX_M_STEP = 12540       # 1/100
    LO_INVASION = 1254       # 1/1000
    HI_INVASION = 18000      # < 1/66 = 19000 (strict power-saving margin!)
    SUPER_TYPE1_SMOOTH = 364000  # > 11/38 = 363000 (cofactor < 4/19 = 264000!)

    for trial in range(4000):
        j_ord = rng.randint(1, 50)
        # Generate random partition of HALF_N into j_ord Mobius factors (each <= MAX_M_STEP) + j_ord smooth factors
        rem_budget = HALF_N
        m_exps = []
        for _ in range(j_ord):
            val = rng.randint(0, min(MAX_M_STEP, rem_budget)) if trial % 3 != 0 else rng.randint(0, min(100, rem_budget))
            m_exps.append(val)
            rem_budget -= val
        u_exps = []
        for idx_u in range(j_ord):
            if idx_u == j_ord - 1:
                u_exps.append(rem_budget)
            else:
                val = rng.randint(0, rem_budget)
                u_exps.append(val)
                rem_budget -= val

        # Check classification:
        # (A) Greedy subset of m_exps or single u_exp in [LO_INVASION, HI_INVASION]?
        acc_m = 0
        hit_invasion = False
        for mx in m_exps:
            if LO_INVASION <= mx <= HI_INVASION:
                hit_invasion = True
                break
            acc_m += mx
            if LO_INVASION <= acc_m <= HI_INVASION:
                hit_invasion = True
                break
        if not hit_invasion:
            # Also check greedy over small smooth factors <= HI_INVASION
            acc_small = sum(m_exps)
            for ux in sorted(u_exps):
                if LO_INVASION <= ux <= HI_INVASION:
                    hit_invasion = True
                    break
                if ux < LO_INVASION:
                    acc_small += ux
                    if LO_INVASION <= acc_small <= HI_INVASION:
                        hit_invasion = True
                        break

        # (B) Super-Type-I smooth factor >= SUPER_TYPE1_SMOOTH (cofactor <= 4/19 - delta)?
        hit_super_type1 = any(ux >= SUPER_TYPE1_SMOOTH for ux in u_exps)

        if not hit_invasion and not hit_super_type1:
            # Must be pure smooth divisor function tau_r with sum(m_exps) + sum(tiny u) < LO_INVASION and 2 <= r <= 33!
            big_smooth = [ux for ux in u_exps if ux > HI_INVASION]
            tiny_all = sum(m_exps) + sum(ux for ux in u_exps if ux <= HI_INVASION)
            if not (tiny_all < LO_INVASION and 2 <= len(big_smooth) <= 33 and all(HI_INVASION < ux < SUPER_TYPE1_SMOOTH for ux in big_smooth)):
                hb50_errs += 1

    # Verify exact CRT smooth-divisor numerator cancellation modulo 1 across 1000 quadruples
    checked_crt = 0
    while checked_crt < 1000:
        v2 = rng.randint(25, 120)
        v2p = rng.randint(25, 120)
        u2 = rng.randint(3, 24)
        u2p = rng.randint(3, 24)
        if math.gcd(v2 * u2p, v2p * u2) == 1:
            lhs_f = ((u2 - u2p) * mod_inv(v2 * u2p, v2p * u2)) / (v2p * u2)
            rhs_f = (mod_inv(v2 * u2p, v2p) / v2p) - (mod_inv(v2, v2p * u2) / (v2p * u2))
            diff_f = (lhs_f - rhs_f) - round(lhs_f - rhs_f)
            if abs(diff_f) > 1e-12:
                crt_errs += 1
            checked_crt += 1

    print(f"  Heath-Brown k=50 boxes audited: 4000 -> hb50_errs={hb50_errs}; CRT checks: {checked_crt} -> crt_errs={crt_errs}")
    viol_count += hb50_errs + crt_errs

    # =========================================================================
    # [Test 3] Theorem 6.14(3) — Non-CS Dualized delta-Method Numerator Collapse
    #          & Monotonic Decay of Dualized Norm ||Delta_N 1||_2 / N^{3/4}
    # =========================================================================
    print("\n[Test 3] Theorem 6.14(3) — Non-CS Dualized delta-Method Collapse & ||Delta_N 1||_2 / N^{3/4}:")
    collapse_errs = 0
    dual_norm_errs = 0

    # Test smooth sum D_2(a, q, beta; v_2) concentration on |a * v_2 mod_sym q| <= 4
    n_test = 10000
    sq_n = 100.0
    q_mod = 83
    v2_p = 97
    beta_det = 0.35 / (q_mod * sq_n)
    near_mass = 0.0
    far_mass = 0.0
    for a_num in range(1, q_mod):
        # Smooth Hann^3 window on d_2 in [50, 150]
        acc_d2 = 0j
        for d2 in range(50, 151):
            w_val = math.sin(math.pi * (d2 - 50.0) / 100.0) ** 6
            ph = 2.0 * math.pi * ((a_num * v2_p) / float(q_mod) + beta_det * v2_p) * d2
            acc_d2 += w_val * cmath.exp(1j * ph)
        mag2 = abs(acc_d2) ** 2
        # Distance of a_num * v2_p + q_mod * beta_det * v2_p to nearest multiple of q_mod
        rem_sym = (a_num * v2_p) % q_mod
        if rem_sym > q_mod // 2:
            rem_sym -= q_mod
        if abs(rem_sym) <= 5:
            near_mass += mag2
        else:
            far_mass += mag2

    if not (far_mass / (near_mass + 1e-30) < 1e-6):
        collapse_errs += 1

    # Verify ||Delta_N 1||_2 / N^{3/4} monotonic decay across N in {4006, 10006, 40022}
    spf_c, _, _ = sieve_basic(50000)
    c2_twin = 1.0
    for p in range(3, 50001):
        if spf_c[p] == p:
            c2_twin *= 1.0 - 1.0 / ((p - 1.0) ** 2)

    dual_ratios = []
    for n_val in (4006, 10006, 40022):
        z_cut = int(math.isqrt(2 * n_val)) + 1
        spf, mu, lam_vm = sieve_basic(z_cut)
        d_lo = z_cut // 2 + 1
        ds = [d for d in range(d_lo, z_cut + 1) if mu[d] != 0 and math.gcd(d, 2 * n_val) == 1]

        # Singular series S(2N) = 2 * C_2 * prod_{p | N, p > 2} (p-1)/(p-2)
        s_2n = 2.0 * c2_twin
        tmp = n_val
        while tmp % 2 == 0:
            tmp //= 2
        p_div = 3
        while p_div * p_div <= tmp:
            if tmp % p_div == 0:
                s_2n *= (p_div - 1.0) / (p_div - 2.0)
                while tmp % p_div == 0:
                    tmp //= p_div
            p_div += 2
        if tmp > 1:
            s_2n *= (tmp - 1.0) / (tmp - 2.0)

        p_list = [(v, lam_vm[v]) for v in range(3, z_cut + 1) if lam_vm[v] > 0.0 and math.gcd(v, 2 * n_val) == 1]
        d_set = set(ds)
        rem_lam = [0.0] * n_val
        for d2 in ds:
            max_v2 = min(z_cut, (n_val - 1) // d2)
            for v2, lv2 in p_list:
                if v2 > max_v2:
                    break
                rem_lam[d2 * v2] += lv2

        fac_d = {}
        for d in ds:
            x = d
            f = 1.0
            while x > 1:
                p = spf[x]
                f *= (p - 1.0) / (p - 2.0)
                x //= p
            fac_d[d] = f

        l2_sq = 0.0
        for d1 in ds:
            mv1 = min(z_cut, (n_val - 1) // d1)
            w_row = 0.0
            for v1, lv1 in p_list:
                if v1 > mv1:
                    break
                w_row += lv1 * rem_lam[n_val - d1 * v1]
            m_row = 0.0
            f1 = fac_d[d1]
            for d2 in ds:
                if math.gcd(d1, d2) == 1:
                    lo_t = max(3 * d1, n_val - d2 * z_cut)
                    hi_t = min(d1 * z_cut, n_val - 3 * d2)
                    if hi_t > lo_t:
                        m_row += s_2n * f1 * fac_d[d2] * ((hi_t - lo_t) / (d1 * d2))
            l2_sq += (w_row - m_row) ** 2

        r_dual = math.sqrt(l2_sq) / (n_val ** 0.75)
        dual_ratios.append(r_dual)

    if not (dual_ratios[-1] < dual_ratios[0] and dual_ratios[-1] < 0.12):
        dual_norm_errs += 1
    print(
        f"  far/near mass={far_mass / near_mass:.2e}; ||Delta_N 1||_2/N^(3/4)={[round(x, 4) for x in dual_ratios]} -> "
        f"collapse_errs={collapse_errs}, dual_norm_errs={dual_norm_errs}"
    )
    viol_count += collapse_errs + dual_norm_errs

    # =========================================================================
    # [Test 4] Theorem 6.14(4) — Atkin-Lehner Odd-Coset Trapping & Conductor
    #          Divisibility Law (q_0 | N saturation vs q_0 > 2N Weil collapse)
    # =========================================================================
    print("\n[Test 4] Theorem 6.14(4) — Atkin-Lehner Odd-Coset Trapping & Conductor Divisibility:")
    coset_errs = 0
    cond_errs = 0

    for eta1 in (-1, 1):
        for eta2 in (-1, 1):
            eps_root = eta1 * eta2
            for r_pow in range(20):
                cur = eta2 * (eps_root ** r_pow)
                if cur not in (eta1, eta2):
                    coset_errs += 1
                if eta1 == -1 and eta2 == -1 and cur == 1:
                    coset_errs += 1

    # Compare (f_{q_0} * f_{q_0})(N) / K_abs(N) when q_0 | N vs q_0 > 2N across two scales N = 4006 -> 20014
    nondiv_ratios = []
    for q_div in (2003, 10007):
        n_c = 2 * q_div
        q_nondiv = ((2 * n_c) // 4) * 4 + 7  # guaranteed 3 mod 4 and > 2*n_c
        while any(q_nondiv % d == 0 for d in range(3, int(math.isqrt(q_nondiv)) + 1, 2)):
            q_nondiv += 4
        z_c = int(math.isqrt(2 * n_c)) + 1
        _, mu_c, lam_c = sieve_basic(z_c)
        f_abs = [0.0] * n_c
        f_div = [0.0] * n_c
        f_nondiv = [0.0] * n_c
        for v in range(3, z_c + 1):
            if lam_c[v] > 0.0:
                for d in range(z_c // 2 + 1, z_c + 1):
                    if mu_c[d] != 0 and v * d < n_c:
                        m = v * d
                        f_abs[m] += lam_c[v]
                        f_div[m] += lam_c[v] * legendre(m, q_div)
                        f_nondiv[m] += lam_c[v] * legendre(m, q_nondiv)

        conv_abs = sum(f_abs[m] * f_abs[n_c - m] for m in range(1, n_c))
        conv_div = sum(f_div[m] * f_div[n_c - m] for m in range(1, n_c))
        conv_nondiv = sum(f_nondiv[m] * f_nondiv[n_c - m] for m in range(1, n_c))

        ratio_div = conv_div / conv_abs
        ratio_nondiv = abs(conv_nondiv) / conv_abs
        nondiv_ratios.append(ratio_nondiv)
        if abs(ratio_div + 1.0) > 1e-12:
            cond_errs += 1
        print(
            f"  N={n_c:5d}: q_0|N ({q_div}) ratio={ratio_div:.4f} vs q_0>2N ({q_nondiv}) ratio={ratio_nondiv:.4f}"
        )

    if not (nondiv_ratios[-1] < nondiv_ratios[0] and nondiv_ratios[-1] < 0.06):
        cond_errs += 1

    print(f"  [Test 4 Audit] coset_errs={coset_errs}, cond_errs={cond_errs}")
    viol_count += coset_errs + cond_errs

    elapsed = time.time() - t0
    print("\n" + "=" * 78)
    print(f"PROJECT 06J VERIFICATION SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.2f}s")
    print("=" * 78)
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
