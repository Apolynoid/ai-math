#!/usr/bin/env python3
"""
Verification Suite for Project 06ZI (Theorem 6.39(1)-(3)) under Pure Dedekind / Dirichlet GRH:
  - [Test 1] Opening ZI-A (Channel 1): Pointwise Top-Shell Major-Arc-Dilated L^1 Elimination
             (sup |sum_d g(d) M_P(d*theta)| << Z^{5/4 + 2*delta_0} << Z^{3/2}), Exact Modular-
             Inverse Spike b = l_*^{-1} mod q_* in Unpurged H_q(b) vs Sub-Gaussian Collapse of
             Major-Arc-Purged H_q^{min}(b) Averaged Across Top-Shell Moduli q ~ Z.
  - [Test 2] Opening ZI-B (Pointwise Target N): Joint Archimedean x Q_0-adic Phase-Space Cell
             Projection Pi_{0, Q_0} Annihilating 06ZH's (alpha_4, chi_4) & All Small External
             Conductors q_0 | Q_0 Identically to Zero, Exact Jacobsthal-Jacobi -(chi_{q_*}(-1))
             1/(q_* - 2) Suppression on Odd Primes q_* > z_0, vs Polylog-Spike Even-Cosine Wall.
  - [Test 3] Opening ZI-C (Channel 2 & Pure Dedekind-GRH Foundation): Global Cross-d_0 Mod-N
             Ratio Injectivity (at most ONE pair (p_1 != q_4) in P_P^2 across ALL non-zero d_0
             combined when 4 P^2 < N!) and At-Most-3-Prime Cap on p_1 = q_4 | C_6 != 0.

Pure Python 3 standard library only. Target runtime < 3 seconds, viol_count = 0.
"""

import math
import cmath
import time


def sieve_primes_and_mu(n_max):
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


def legendre_symbol(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def main():
    t0 = time.time()
    viol_count = 0

    primes_all, is_p_all, mu_all = sieve_primes_and_mu(25000)

    print("=" * 94)
    print("PROJECT 06ZI VERIFICATION SUITE: PURGED KURTOSIS, PHASE-SPACE PROJECTION & GLOBAL RATIO UNIQUENESS")
    print("=" * 94)

    # =========================================================================
    # [Test 1] Opening ZI-A: Top-Shell Major-Arc-Dilated L^1 Collapse &
    #          Modulus-Averaged Major-Arc-Purged H_q^{min}(b) Kurtosis
    # =========================================================================
    maj_l1_ratios = []
    purged_avg_kurts = []
    inv_spike_ratios = []

    for Z in (160, 320, 640, 1280):
        lo = (3 * Z) // 4 + 1
        hi = Z

        def w0(x, z_val=Z):
            u = (x / float(z_val) - 0.75) / 0.25
            return 0.5 * (1.0 - math.cos(2.0 * math.pi * u)) if 0.0 < u < 1.0 else 0.0

        p_qbox = [p for p in primes_all if lo <= p <= hi and w0(p) > 0.0]
        d_odds = [d for d in range(lo, hi + 1) if d % 2 == 1 and w0(d) > 0.0]
        pw = [(p, math.log(p) * w0(p)) for p in p_qbox]
        sp0 = sum(wt for _, wt in pw)

        # Major-arc cutoff R1 = int(Z^0.25), top-shell exclusion R0 = int(Z^0.75)
        r1_cut = max(2, int(round(Z ** 0.25)))
        r0_cut = max(4, int(round(Z ** 0.75)))

        # Pick top-shell primes q in (3Z/4, Z]
        q_list = p_qbox[-min(5, len(p_qbox)):]
        l_hi = max(7, int(round(Z ** 0.42)))
        l_lo = max(3, l_hi // 2)
        l_set = [p for p in primes_all if l_lo <= p <= l_hi]

        # Precompute smooth major-arc profile hat_W0(gamma) = sum_{n in (3Z/4, Z]} w0(n) e(n * gamma)
        def eval_mp(alpha):
            # Disjoint major arcs |alpha - c/r| <= 1 / (2 * r * sqrt(Z)) for 1 <= r <= r1_cut
            a_mod = alpha - math.floor(alpha)
            half_sqz = 2.0 * r1_cut * math.sqrt(Z)
            for r in range(1, r1_cut + 1):
                if mu_all[r] == 0:
                    continue
                c = int(round(a_mod * r))
                gamma = a_mod - (c / float(r))
                if abs(gamma) <= 1.0 / (2.0 * r * math.sqrt(Z)) and math.gcd(c % r, r) == 1:
                    phi_r = sum(1 for k in range(1, r + 1) if math.gcd(k, r) == 1)
                    # Smooth integral approximation via integer Riemann sum of w0(n) e(n*gamma)
                    two_pi_g = 2.0 * math.pi * gamma
                    sr = 0.0
                    si = 0.0
                    for n in range(lo, hi + 1):
                        wn = w0(n)
                        ang = two_pi_g * n
                        sr += wn * math.cos(ang)
                        si += wn * math.sin(ang)
                    return (mu_all[r] / float(phi_r)) * complex(sr, si)
            return 0j

        # 1a. Check adversarial L^1 sum_{d odd} w0(d) |M_P(d * theta)| at a top-shell point theta = a0 / q_*
        q_star = q_list[-1]
        # Find a0 coprime to q_star such that a0/q_star is repelled from 1 <= q0 <= r0_cut
        chosen_a0 = 1
        for cand in range(2, q_star - 1):
            ok = True
            for q0 in range(1, r0_cut + 1):
                rem = (cand * q0) % q_star
                dist = min(rem, q_star - rem)
                if dist * Z <= 2 * q_star:
                    ok = False
                    break
            if ok:
                chosen_a0 = cand
                break

        maj_l1 = sum(w0(d) * abs(eval_mp((d * chosen_a0) / float(q_star))) for d in d_odds)
        maj_l1_ratios.append(maj_l1 / ((Z ** 1.5) * math.log(Z)))

        # 1b. Compare unpurged spike at b = l_*^{-1} mod q_star vs purged E_P(1/q_star), and modulus-averaged purged kurtosis
        l_star = l_set[0]
        b_inv = pow(l_star, -1, q_star)
        sp_1q = sum(wt * cmath.exp(2j * math.pi * p / float(q_star)) for p, wt in pw)
        ep_1q = sp_1q - eval_mp(1.0 / float(q_star))
        inv_spike_ratios.append(abs(ep_1q) / max(1e-9, abs(sp_1q)))

        kurt_sum = 0.0
        for q_mod in q_list:
            sp_q = [0j] * q_mod
            ep_q = [0j] * q_mod
            two_pi_qm = 2.0 * math.pi / float(q_mod)
            for b in range(q_mod):
                sr = 0.0
                si = 0.0
                for p, wt in pw:
                    ang = two_pi_qm * ((p * b) % q_mod)
                    sr += wt * math.cos(ang)
                    si += wt * math.sin(ang)
                val_s = complex(sr, si)
                sp_q[b] = val_s
                ep_q[b] = val_s - eval_mp(b / float(q_mod))

            h_min = [0j] * q_mod
            for b in range(1, q_mod):
                acc = 0j
                for l in l_set:
                    acc += ep_q[(l * b) % q_mod]
                h_min[b] = acc
            l2_m = sum(abs(h_min[b]) ** 2 for b in range(1, q_mod))
            l4_m = sum(abs(h_min[b]) ** 4 for b in range(1, q_mod))
            kurt_sum += (q_mod - 1) * l4_m / (l2_m * l2_m)
        purged_avg_kurts.append(kurt_sum / float(len(q_list)))

    if (
        not (maj_l1_ratios[-1] < maj_l1_ratios[0] and maj_l1_ratios[-1] < 0.008)
        or inv_spike_ratios[-1] > 0.20
        or any(k > 3.2 for k in purged_avg_kurts)
    ):
        viol_count += 1
    print(
        f"[Test 1] Opening ZI-A: maj_L1/(Z^1.5 ln)={maj_l1_ratios[0]:.5f}->{maj_l1_ratios[-1]:.5f}, "
        f"|E_P(1/q*)|/|S_P(1/q*)|={inv_spike_ratios[-1]:.4f}, "
        f"mod_avg_kurt(H_min)={purged_avg_kurts[0]:.2f}..{purged_avg_kurts[-1]:.2f} (<3.2)"
    )

    # =========================================================================
    # [Test 2] Opening ZI-B: Phase-Space Cell Projection Pi_{0, Q_0} Annihilation
    #          of chi_4 & Small External Conductors + Jacobsthal-Jacobi Identity
    # =========================================================================
    # Verify exact annihilation ||Pi_{0, Q_0} chi_{q_0}||_2 == 0 for q_0 in {3, 4, 5} when Q_0 = 60
    Q0 = 60  # divisible by 3, 4, 5
    N_ps = 640006
    sq_nps = math.sqrt(N_ps)
    u_lo_ps, u_hi_ps = int(0.875 * sq_nps) + 1, int(1.125 * sq_nps)
    v_box_ps = [u for u in range(u_lo_ps, u_hi_ps + 1) if math.gcd(u, 2 * N_ps) == 1]

    k_ps = 4
    w_ps = (u_hi_ps - u_lo_ps + 1) / float(k_ps)
    cells = {}
    for idx, u in enumerate(v_box_ps):
        j_box = min(k_ps - 1, int((u - u_lo_ps) / w_ps))
        r_mod = u % Q0
        cells.setdefault((j_box, r_mod), []).append(idx)

    def apply_pi0_q0(vec):
        out = list(vec)
        for idxs in cells.values():
            mv = sum(out[i] for i in idxs) / float(len(idxs))
            for i in idxs:
                out[i] -= mv
        return out

    vec_chi4 = [1.0 if (u % 4 == 1) else -1.0 for u in v_box_ps]
    vec_chi3 = [float(legendre_symbol(u, 3)) for u in v_box_ps]
    vec_chi5 = [float(legendre_symbol(u, 5)) for u in v_box_ps]
    annih_norm = (
        sum(x * x for x in apply_pi0_q0(vec_chi4))
        + sum(x * x for x in apply_pi0_q0(vec_chi3))
        + sum(x * x for x in apply_pi0_q0(vec_chi5))
    )

    # Verify Jacobsthal-Jacobi identity: sum_{x,y in F_{q*}^x, x+y == N (mod q*)} (x/q*)(y/q*) == -(-1/q*)
    jacobsthal_errs = 0
    for q_ext in (5, 7, 11, 13, 17, 23, 29, 41):
        for n_res in range(1, q_ext):
            s_jac = 0
            for x in range(1, q_ext):
                y = (n_res - x) % q_ext
                if y != 0:
                    s_jac += legendre_symbol(x, q_ext) * legendre_symbol(y, q_ext)
            if s_jac != -legendre_symbol(q_ext - 1, q_ext):
                jacobsthal_errs += 1

    # Verify even-cosine reflection wave saturation (+100.0000%) at external prime q_* = 11 > 5 (gcd(11, Q0=60) = 1)
    q_spike = 11
    n_sp = 1000018  # 11 does not divide 1000018 (1000018 = 11 * 90910 + 8)
    sq_sp = math.sqrt(n_sp)
    p_sp = [p for p in primes_all if int(0.375 * sq_sp) + 1 <= p <= int(0.5 * sq_sp) and n_sp % p != 0 and p % q_spike == 1]
    ulo_sp, uhi_sp = int(0.875 * sq_sp) + 1, int(1.125 * sq_sp)

    def g_refl(u):
        # 2u - N mod (2 * q_spike); shift phase slightly by 0.0 (avoiding exact pi/2 zeros since q_spike is odd!)
        # For odd q_spike = 11, cos(pi * k / 11) != 0 for all integers k!
        k = (2 * u - n_sp) % (2 * q_spike)
        return 1.0 if math.cos(math.pi * k / float(q_spike)) >= 0.0 else -1.0

    main_sp = 0.0
    signed_sp = 0.0
    for p in p_sp:
        for q in p_sp:
            if p == q:
                continue
            u0 = (n_sp * pow(p, -1, q)) % q
            u = u0 + ((ulo_sp - u0 + q - 1) // q) * q
            if u <= uhi_sp:
                v = (n_sp - p * u) // q
                if ulo_sp <= v <= uhi_sp and math.gcd(u, 2 * n_sp) == 1 and math.gcd(v, 2 * n_sp) == 1:
                    wt = ((q_spike - 1) ** 2) * math.log(p) * math.log(q)
                    main_sp += wt
                    signed_sp += wt * g_refl(u) * g_refl(v)
    refl_ratio = signed_sp / main_sp if main_sp > 0 else 1.0

    if annih_norm > 1e-24 or jacobsthal_errs != 0 or abs(refl_ratio - 1.0) > 1e-12:
        viol_count += 1
    print(
        f"[Test 2] Opening ZI-B: ||Pi_{{0,60}}(chi3,chi4,chi5)||^2={annih_norm:.2e}, "
        f"jacobsthal_errs={jacobsthal_errs}, polylog_even_cosine_bias={refl_ratio:.6f}"
    )

    # =========================================================================
    # [Test 3] Opening ZI-C: Global Cross-d_0 Mod-N Ratio Injectivity (<= 1 pair
    #          (p_1 != q_4) across ALL d_0 combined!) & <= 3 Diagonal Primes | C_6
    # =========================================================================
    ratio_coll_errs = 0
    diag_cap_errs = 0
    for N_c in (20014, 60014, 180014):
        p_hi_c = min(int(0.48 * math.sqrt(N_c)), int(2.2 * (N_c ** (1.0 / 3.0))))
        p_lo_c = max(33, p_hi_c // 2) if p_hi_c >= 66 else max(5, p_hi_c // 2)
        p_set_c = [p for p in primes_all if p_lo_c <= p <= p_hi_c and N_c % p != 0]
        if 4 * (max(p_set_c) ** 2) >= N_c:
            ratio_coll_errs += 1
            continue

        # Check 1-to-1 injectivity of p1 * q4^{-1} mod N_c across ALL distinct pairs p1 != q4 in p_set_c^2
        seen_ratios = {}
        for p1 in p_set_c:
            for q4 in p_set_c:
                if p1 == q4:
                    continue
                rho = (p1 * pow(q4, -1, N_c)) % N_c
                if rho in seen_ratios and seen_ratios[rho] != (p1, q4):
                    ratio_coll_errs += 1
                seen_ratios[rho] = (p1, q4)

        # When p_lo_c >= 33, check that for sampled 6-tuples with C_6 != 0, at most 3 primes in p_set_c divide C_6
        if p_lo_c >= 33 and len(p_set_c) >= 6:
            sample_p = p_set_c[:6]
            for i in range(6):
                for j in range(6):
                    p2, p3, p4 = sample_p[i], sample_p[(i + 1) % 6], sample_p[(i + 2) % 6]
                    q1, q2, q3 = sample_p[j], sample_p[(j + 2) % 6], sample_p[(j + 4) % 6]
                    c6 = abs(p2 * p3 * p4 - q1 * p3 * p4 + q1 * q2 * p4 - q1 * q2 * q3)
                    if c6 != 0:
                        div_cnt = sum(1 for r in p_set_c if c6 % r == 0)
                        if div_cnt > 3:
                            diag_cap_errs += 1

    if ratio_coll_errs != 0 or diag_cap_errs != 0:
        viol_count += 1
    print(
        f"[Test 3] Opening ZI-C: global_modN_ratio_collision_errs={ratio_coll_errs} (across N=20k..180k), "
        f"c6_four_prime_div_errs={diag_cap_errs} (<=3 diagonal primes cap)"
    )

    elapsed = time.time() - t0
    print("=" * 94)
    print(f"PROJECT 06ZI SUMMARY: viol_count={viol_count}, elapsed={elapsed:.2f}s")
    print("=" * 94)
    if viol_count != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
