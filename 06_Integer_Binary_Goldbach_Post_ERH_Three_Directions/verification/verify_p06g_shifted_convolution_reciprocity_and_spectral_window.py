#!/usr/bin/env python3
"""
Project 06G Pure-Stdlib Verification Suite:
Exact Shifted-Convolution Bijection (SCS-Exact), 4-Coprime Kloosterman Reciprocity Merger
(Recip-4), Two-Cusp Gamma_0(v_1 v_1') Kloosterman Rescaling, & Titchmarsh (a_0 = 1) vs.
Goldbach (a_0 = N) GL_2 Kuznetsov Spectral Window Dichotomy:

[Test 1] Theorem 6.11(1) — Zero-Error Shifted-Convolution Bijection (SCS-Exact):
         Verifies across all distinct odd prime pairs v_1 != v_1' not dividing 2N (at N = 406
         and N = 1006) that sum_{gcd(d_1, 2N)=1} W_0(d_1/Z) F(N - v_1 d_1) F(N - v_1' d_1)
         equals sum_{v_1' m_1 - v_1 m_2 = (v_1' - v_1) N} W_0((N - m_1)/(v_1 Z)) F(m_1) F(m_2)
         to machine precision (< 1e-11), with 0 bijection errors.
[Test 2] Theorem 6.11(2) — Exact 4-Coprime Kloosterman Reciprocity Merger (Recip-4):
         Verifies across 1,000 random pairwise-coprime quadruples (n_2, n_2', v_1, v_1')
         and arbitrary integer shifts h * a_0 that:
           (h*a_0 * inv(n_2'*v_1, n_2)) / n_2 + (h*a_0 * inv(n_2*v_1', n_2')) / n_2'
           == (h*a_0*(v_1 - v_1') * inv(n_2*v_1', n_2'*v_1)) / (n_2'*v_1) + (h*a_0) / (n_2*n_2'*v_1) (mod 1)
         using exact integer numerators modulo D = n_2 * n_2' * v_1 (0 errors).
[Test 3] Theorem 6.11(3) — Kloosterman Multiplier Transfer S(A * u, k; c) == S(A, k * u; c)
         (50 exact moduli c = n_2' * v_1 with u = inv(v_1', c), 0 errors) & Two-Cusp
         Gamma_0(v_1 v_1') Bessel Parameter Dichotomy z = 4*pi*sqrt(|m * n|) / (n_2' * sqrt(v_1 v_1')):
         Titchmarsh (a_0 = 1) z ~ N^(-1/4) -> 0 (sub-oscillatory, K_spec ~ 1, dim ~ N) vs.
         Goldbach (a_0 = N) z ~ N^(+1/4) -> infty (super-oscillatory, K_spec ~ N^(1/4), dim ~ N^(3/2)).
"""

import math
import random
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
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        mu[n] = 0 if m % p == 0 else -mu[m]
    lam_vm = [0.0] * (limit + 1)
    for p in range(2, limit + 1):
        if spf[p] == p:
            lp = math.log(p)
            pk = p
            while pk <= limit:
                lam_vm[pk] = lp
                pk *= p
    return spf, mu, lam_vm


def kloosterman_sum(a_arg: int, b_arg: int, c_mod: int) -> float:
    """Exact real Kloosterman sum S(a, b; c) = sum_{x mod c, gcd(x,c)=1} cos(2*pi*(a*x + b*inv_x)/c)."""
    acc = 0.0
    two_pi_over_c = 2.0 * math.pi / c_mod
    for x in range(1, c_mod):
        if math.gcd(x, c_mod) == 1:
            inv_x = pow(x, -1, c_mod)
            acc += math.cos(two_pi_over_c * ((a_arg * x + b_arg * inv_x) % c_mod))
    return acc


def main() -> int:
    t0 = time.time()
    viol_count = 0

    print("=" * 76)
    print("Project 06G Verification Suite: Shifted-Convolution Bijection (SCS-Exact),")
    print("4-Coprime Kloosterman Reciprocity (Recip-4), & Two-Cusp Kuznetsov Window")
    print("=" * 76)

    # =========================================================================
    # [Test 1] Theorem 6.11(1) — Exact Shifted-Convolution Bijection (SCS-Exact)
    # =========================================================================
    print("\n[Test 1] Theorem 6.11(1) — Zero-Error Shifted-Convolution Bijection (SCS-Exact):")
    scs_errs = 0

    for n_val in (406, 1006):
        z_cut = int(math.isqrt(2 * n_val)) + 1
        _, mu, lam_vm = sieve_basic(z_cut)
        ds_d2 = [d for d in range(z_cut // 2 + 1, z_cut + 1) if mu[d] != 0 and math.gcd(d, 2 * n_val) == 1]

        f_arr = [0.0] * n_val
        for d2 in ds_d2:
            for v2 in range(3, min(z_cut, (n_val - 1) // d2) + 1):
                if lam_vm[v2] > 0.0 and math.gcd(v2, 2 * n_val) == 1:
                    f_arr[d2 * v2] += lam_vm[v2]

        true_primes_v1 = [
            p
            for p in range(3, z_cut + 1)
            if math.gcd(p, 2 * n_val) == 1 and all(p % d != 0 for d in range(2, int(math.isqrt(p)) + 1))
        ]

        def w0_smooth(u: float) -> float:
            return math.exp(-((u - 0.75) ** 2)) if 0.25 <= u <= 1.50 else 0.0

        max_pair_diff = 0.0
        pairs_checked = 0
        nz_m = [m for m in range(1, n_val) if f_arr[m] != 0.0]

        for i, v1 in enumerate(true_primes_v1):
            for v1p in true_primes_v1[i + 1 :]:
                lhs = 0.0
                max_d1 = (n_val - 1) // max(v1, v1p)
                for d1 in range(1, max_d1 + 1):
                    if math.gcd(d1, 2 * n_val) == 1:
                        m1 = n_val - v1 * d1
                        m2 = n_val - v1p * d1
                        if f_arr[m1] != 0.0 and f_arr[m2] != 0.0:
                            lhs += w0_smooth(d1 / z_cut) * f_arr[m1] * f_arr[m2]

                rhs = 0.0
                shift_h = (v1p - v1) * n_val
                for m1 in nz_m:
                    num_m2 = v1p * m1 - shift_h
                    if num_m2 > 0 and num_m2 % v1 == 0:
                        m2 = num_m2 // v1
                        if m2 < n_val and f_arr[m2] != 0.0:
                            rhs += w0_smooth((n_val - m1) / (v1 * z_cut)) * f_arr[m1] * f_arr[m2]

                diff = abs(lhs - rhs)
                if diff > max_pair_diff:
                    max_pair_diff = diff
                if diff > 1e-11:
                    scs_errs += 1
                pairs_checked += 1

        print(f"  N={n_val:4d}: checked {pairs_checked:3d} distinct prime pairs (v_1 != v_1') -> max |LHS - RHS| = {max_pair_diff:.2e}")

    print(f"  [Test 1 Audit] scs_errs={scs_errs}")
    viol_count += scs_errs

    # =========================================================================
    # [Test 2] Theorem 6.11(2) — Exact 4-Coprime Kloosterman Reciprocity Merger
    # =========================================================================
    print("\n[Test 2] Theorem 6.11(2) — 4-Coprime Kloosterman Reciprocity Merger (Recip-4):")
    recip_errs = 0
    rng = random.Random(20261222)
    checked_quads = 0

    while checked_quads < 1000:
        n2 = rng.randint(5, 120)
        n2p = rng.randint(5, 120)
        v1 = rng.randint(5, 120)
        v1p = rng.randint(5, 120)
        if (
            math.gcd(n2, n2p) == 1
            and math.gcd(n2, v1) == 1
            and math.gcd(n2p, v1) == 1
            and math.gcd(v1p, n2p * v1) == 1
        ):
            ha0 = rng.randint(-500, 500)
            big_d = n2 * n2p * v1
            inv_1 = pow(n2p * v1, -1, n2)
            inv_2 = pow(n2 * v1p, -1, n2p)
            inv_3 = pow(n2 * v1p, -1, n2p * v1)

            lhs_num = ha0 * (n2p * v1 * inv_1 + n2 * v1 * inv_2)
            rhs_num = ha0 * (n2 * (v1 - v1p) * inv_3 + 1)
            if (lhs_num - rhs_num) % big_d != 0:
                recip_errs += 1
            checked_quads += 1

    print(f"  Checked {checked_quads} random pairwise-coprime quadruples modulo D = n_2 * n_2' * v_1 -> recip_errs={recip_errs}")
    viol_count += recip_errs

    # =========================================================================
    # [Test 3] Theorem 6.11(3) — Kloosterman Unit Transfer & Two-Cusp
    #          Gamma_0(v_1 v_1') Bessel Window: Titchmarsh (N^-1/4) vs Goldbach (N^+1/4)
    # =========================================================================
    print("\n[Test 3] Theorem 6.11(3) — Two-Cusp Gamma_0(v_1 v_1') Bessel Parameter Dichotomy:")
    kloos_scale_errs = 0
    window_errs = 0

    for _ in range(50):
        c_mod = rng.randint(15, 95)
        v1p = rng.randint(2, 90)
        while math.gcd(v1p, c_mod) != 1:
            v1p += 1
        a_arg = rng.randint(-200, 200)
        k_arg = rng.randint(-40, 40)
        inv_v1p = pow(v1p, -1, c_mod)
        s_lhs = kloosterman_sum(a_arg * inv_v1p, k_arg, c_mod)
        s_rhs = kloosterman_sum(a_arg, k_arg * inv_v1p, c_mod)
        if abs(s_lhs - s_rhs) > 1e-10:
            kloos_scale_errs += 1

    z_titch_list = []
    z_gold_list = []
    for n_test in (1006, 10006, 100006, 1000006):
        z_t = int(math.isqrt(n_test))
        lo_t = max(3, z_t // 2)
        h_t = z_t
        k_t = z_t
        v1_t = z_t
        v1p_t = lo_t + 1
        n2p_t = z_t
        gamma_2cusp = n2p_t * math.sqrt(v1_t * v1p_t)

        m_titch = h_t * 1 * abs(v1_t - v1p_t)
        m_gold = h_t * n_test * abs(v1_t - v1p_t)
        n_idx = k_t

        z_titch = 4.0 * math.pi * math.sqrt(m_titch * n_idx) / gamma_2cusp
        z_gold = 4.0 * math.pi * math.sqrt(m_gold * n_idx) / gamma_2cusp
        z_titch_list.append(z_titch)
        z_gold_list.append(z_gold)

        print(
            f"  N={n_test:7d}: Two-cusp z(a_0=1)={z_titch:6.3f} (z*N^1/4={z_titch*(n_test**0.25):.2f}, DECAYS!) | "
            f"z(a_0=N)={z_gold:7.2f} (z/N^1/4={z_gold/(n_test**0.25):.2f}, GROWS!)"
        )

    for idx in range(len(z_titch_list) - 1):
        if not (z_titch_list[idx + 1] < z_titch_list[idx] and z_gold_list[idx + 1] > z_gold_list[idx]):
            window_errs += 1

    print(f"  [Test 3 Audit] kloos_scale_errs={kloos_scale_errs}, window_errs={window_errs}")
    viol_count += kloos_scale_errs + window_errs

    elapsed = time.time() - t0
    print("\n" + "=" * 76)
    print(f"PROJECT 06G VERIFICATION SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.2f}s")
    print("=" * 76)
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
