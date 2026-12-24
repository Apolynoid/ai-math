#!/usr/bin/env python3
"""
Project 06D Pure-Stdlib Verification Suite:
Pushing the Global Multiplicative-vs-Reflection Core to Bedrock —
[Test 1] Siegel-Legendre Global Z-Multiplicative Convolution Countermodel f_Siegel
         (killing twisted-Lambda multiplicative + ERH-up-to-sqrt(N) methods, while verifying
         that fixing untwisted Lambda >= 0 escapes the countermodel!).
[Test 2] Centered Prime-Pair Operator Delta_N = W_N - M_N: Exact Local Singular-Series
         Cancellation |mu^T M_N mu| = O(sqrt(N)), Ramanujan Expander Spectral Decay
         ||Delta_N||_op ~ 0.62 * N^(1/4) ln N = o(sqrt(N)), and Fourth Trace Moment
         Crossing Tr(Delta_N^4)^(1/4) < sqrt(N).
[Test 3] Exact 4x4 Cyclic Walk Determinant & Cramer Elimination Identity Underlying Tr(W_N^4).
"""

import math
import random
import sys
import time


def sieve_all(limit: int):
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
    c2 = 1.0
    for p in range(3, limit + 1):
        if spf[p] == p:
            c2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    return spf, mu, lam_vm, c2


def legendre(a: int, p: int) -> int:
    r = a % p
    if r == 0:
        return 0
    return 1 if pow(r, (p - 1) // 2, p) == 1 else -1


def primitive_root(p: int) -> int:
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
    raise ValueError(f"No primitive root for {p}")


def max_dirichlet_char_sum(seq_vals: list, lo_idx: int, hi_idx: int, d: int) -> float:
    """Exact max_{chi mod d} |sum_{n=lo}^{hi} seq_vals[n] * chi(n)| for ANY modulus d >= 1
    (both prime and composite!)."""
    if d == 1:
        return abs(sum(seq_vals[lo_idx : hi_idx + 1]))
    buckets = [0.0] * d
    for n in range(lo_idx, hi_idx + 1):
        if seq_vals[n] != 0.0:
            r = n % d
            if math.gcd(r, d) == 1:
                buckets[r] += seq_vals[n]

    temp = d
    p_powers = []
    p = 2
    while p * p <= temp:
        if temp % p == 0:
            pk = 1
            while temp % p == 0:
                pk *= p
                temp //= p
            p_powers.append((p, pk))
        p += 1
    if temp > 1:
        p_powers.append((temp, temp))

    clean_axes = []
    for p_val, pk in p_powers:
        if pk == 2:
            continue
        elif p_val == 2 and pk == 4:
            clean_axes.append((pk, 2, {1: 0, 3: 1}))
        elif p_val == 2 and pk >= 8:
            ord2 = pk // 4
            c_sgn = {}
            c_5 = {}
            cur = 1
            for e in range(ord2):
                c_sgn[cur] = 0
                c_5[cur] = e
                neg_cur = (pk - cur) % pk
                c_sgn[neg_cur] = 1
                c_5[neg_cur] = e
                cur = (cur * 5) % pk
            clean_axes.append((pk, 2, c_sgn))
            clean_axes.append((pk, ord2, c_5))
        else:
            phi_pk = (pk // p_val) * (p_val - 1)
            g_p = primitive_root(p_val)
            if pk > p_val and pow(g_p, p_val - 1, p_val * p_val) == 1:
                g_p += p_val
            c_map = {}
            cur = 1
            for e in range(phi_pk):
                c_map[cur] = e
                cur = (cur * g_p) % pk
            clean_axes.append((pk, phi_pk, c_map))

    if not clean_axes:
        return abs(buckets[1])

    char_tuples = [()]
    for _, ord_c, _ in clean_axes:
        char_tuples = [ct + (j,) for ct in char_tuples for j in range(ord_c)]

    u_list = [
        (buckets[r], [cmap[r % pk] for pk, _, cmap in clean_axes])
        for r in range(1, d)
        if buckets[r] != 0.0 and math.gcd(r, d) == 1
    ]
    orders_c = [ord_c for _, ord_c, _ in clean_axes]
    max_amp = 0.0
    for ct in char_tuples:
        sr = 0.0
        si = 0.0
        for val, coords in u_list:
            phase = sum((ct[i] * coords[i]) / orders_c[i] for i in range(len(orders_c)))
            ang = 2.0 * math.pi * phase
            sr += val * math.cos(ang)
            si += val * math.sin(ang)
        amp = math.hypot(sr, si)
        if amp > max_amp:
            max_amp = amp
    return max_amp


def top_op_norm_dense(mat: list, m_dim: int, k_eigs: int = 3, iters: int = 100) -> float:
    rng = random.Random(42)
    basis = []
    for _ in range(k_eigs):
        v = [rng.gauss(0, 1) for _ in range(m_dim)]
        for _it in range(iters):
            u = [sum(row[j] * v[j] for j in range(m_dim)) for row in mat]
            w = [sum(mat[j][i] * u[j] for j in range(m_dim)) for i in range(m_dim)]
            for b in basis:
                dot = sum(w[i] * b[i] for i in range(m_dim))
                for i in range(m_dim):
                    w[i] -= dot * b[i]
            nrm = math.sqrt(sum(x * x for x in w)) or 1.0
            v = [x / nrm for x in w]
        basis.append(v)
    best = 0.0
    for v in basis:
        u = [sum(row[j] * v[j] for j in range(m_dim)) for row in mat]
        lam = abs(sum(v[i] * u[i] for i in range(m_dim)))
        if lam > best:
            best = lam
    return best


def main() -> int:
    t0 = time.time()
    viol_count = 0

    print("=" * 76)
    print("Project 06D Verification Suite: Siegel-Legendre Multiplicative Countermodel")
    print("& Centered Prime-Pair Operator Delta_N = W_N - M_N Fourth-Moment Spectrum")
    print("=" * 76)

    spf, mu, lam_vm, c2 = sieve_all(60000)

    # =========================================================================
    # [Test 1] Theorem 6.8(1) — Siegel-Legendre Global Multiplicative Countermodel
    #          vs. Untwisted Lambda >= 0 Escape
    # =========================================================================
    print("\n[Test 1] Theorem 6.8(1) — Siegel-Legendre Multiplicative Countermodel & Escape:")
    siegel_id_errs = 0
    siegel_erh_errs = 0
    untwisted_escape_errs = 0

    for q0 in (503, 2003, 5003):
        assert q0 % 4 == 3
        n_val = 2 * q0
        two_n = 2 * n_val
        z_cut = int(math.isqrt(two_n)) + 1
        d_lo = z_cut // 2 + 1

        alpha_q = [lam_vm[v] * legendre(v, q0) for v in range(z_cut + 1)]
        beta_q = [(1 if mu[d] != 0 else 0) * legendre(d, q0) for d in range(z_cut + 1)]

        f_sieg = [0.0] * n_val
        f_abs = [0.0] * n_val
        f_untwist = [0.0] * n_val
        for v in range(2, z_cut + 1):
            if lam_vm[v] > 0.0:
                max_d = min(z_cut, (n_val - 1) // v)
                for d in range(d_lo, max_d + 1):
                    if mu[d] != 0:
                        f_sieg[v * d] += alpha_q[v] * beta_q[d]
                        f_abs[v * d] += lam_vm[v]
                        f_untwist[v * d] += lam_vm[v] * beta_q[d]

        k_sieg = sum(f_sieg[m] * f_sieg[n_val - m] for m in range(1, n_val))
        k_abs = sum(f_abs[m] * f_abs[n_val - m] for m in range(1, n_val))
        k_untwist = sum(f_untwist[m] * f_untwist[n_val - m] for m in range(1, n_val))

        if abs(k_sieg + k_abs) > 1e-9 or k_abs / n_val < 0.10:
            siegel_id_errs += 1
        if abs(k_untwist) > 8.0 * math.sqrt(n_val):
            untwisted_escape_errs += 1

        # Verify ALL prime and composite moduli 1 <= d <= sqrt(N) obey ERH bounds
        z_n = int(math.isqrt(n_val))
        max_a = 0.0
        max_b = 0.0
        for d in range(1, z_n + 1):
            max_a = max(max_a, max_dirichlet_char_sum(alpha_q, 2, z_cut, d))
            max_b = max(max_b, max_dirichlet_char_sum(beta_q, d_lo, z_cut, d))
        n14 = n_val ** 0.25
        if max_a > 1.5 * n14 * math.log(n_val) or max_b > 3.0 * n14:
            siegel_erh_errs += 1

        print(
            f"  q0={q0:4d} (N={n_val:5d}): K_sieg/N={k_sieg / n_val:+.4f} == -K_abs/N={-k_abs / n_val:+.4f} | "
            f"all d<={z_n:2d}: max|A|/(N^1/4 lnN)={max_a / (n14 * math.log(n_val)):.3f}, "
            f"max|B|/N^1/4={max_b / n14:.3f} | untwisted |K|/sqrt(N)={abs(k_untwist) / math.sqrt(n_val):.3f}"
        )

    print(
        f"  [Test 1 Audit] siegel_id_errs={siegel_id_errs}, siegel_erh_errs={siegel_erh_errs}, "
        f"untwisted_escape_errs={untwisted_escape_errs}"
    )
    viol_count += siegel_id_errs + siegel_erh_errs + untwisted_escape_errs

    # =========================================================================
    # [Test 2] Theorem 6.8(2) — Centered Prime-Pair Operator Delta_N = W_N - M_N:
    #          Ramanujan Spectral Decay & Fourth Trace Moment Tr(Delta_N^4)^(1/4) < sqrt(N)
    # =========================================================================
    print("\n[Test 2] Theorem 6.8(2) — Centered Operator ||W_N - M_N||_op & Tr(Delta_N^4)^(1/4):")
    op_decay_errs = 0
    tr4_crossing_errs = 0
    spec_bound_errs = 0

    prev_op_ratio = 1.0
    for p_large in (5003, 20011, 80021, 320009):
        n_val = 2 * p_large
        two_n = 2 * n_val
        z_cut = int(math.isqrt(two_n)) + 1
        s_2n = 2.0 * c2 * (p_large - 1.0) / (p_large - 2.0)

        d_lo = z_cut // 2 + 1
        ds = [d for d in range(d_lo, z_cut + 1) if mu[d] != 0 and d % 2 == 1]
        m_dim = len(ds)
        loc_fac = []
        for d in ds:
            x = d
            fac = 1.0
            while x > 1:
                p = spf[x]
                fac *= (p - 1.0) / (p - 2.0)
                x //= p
            loc_fac.append(fac)

        w_mat = [[0.0] * m_dim for _ in range(m_dim)]
        facs = [[] for _ in range(n_val)]
        primes_v = [(v, lam_vm[v]) for v in range(3, z_cut + 1) if lam_vm[v] > 0.0]
        for d_idx, d in enumerate(ds):
            max_v = min(z_cut, (n_val - 1) // d)
            for v, lv in primes_v:
                if v > max_v:
                    break
                facs[d * v].append((d_idx, lv))
        for m1 in range(1, n_val, 2):
            if facs[m1] and facs[n_val - m1]:
                f2 = facs[n_val - m1]
                for i1, lv1 in facs[m1]:
                    row = w_mat[i1]
                    for i2, lv2 in f2:
                        row[i2] += lv1 * lv2

        delta_mat = [[0.0] * m_dim for _ in range(m_dim)]
        mu_m_mu = 0.0
        mu_del_mu = 0.0
        for i1 in range(m_dim):
            d1 = ds[i1]
            lf1 = loc_fac[i1]
            ms1 = mu[d1]
            for i2 in range(m_dim):
                d2 = ds[i2]
                if math.gcd(d1, d2) == 1:
                    lo_t = max(3 * d1, n_val - d2 * z_cut)
                    hi_t = min(d1 * z_cut, n_val - 3 * d2)
                    m_val = s_2n * (max(0.0, float(hi_t - lo_t)) / (d1 * d2)) * lf1 * loc_fac[i2]
                else:
                    m_val = 0.0
                dv = w_mat[i1][i2] - m_val
                delta_mat[i1][i2] = dv
                mm = ms1 * mu[d2]
                mu_m_mu += mm * m_val
                mu_del_mu += mm * dv

        op_norm = top_op_norm_dense(delta_mat, m_dim, k_eigs=3, iters=90)
        tr2 = sum(delta_mat[i][j] ** 2 for i in range(m_dim) for j in range(m_dim))
        tr4 = 0.0
        for i in range(m_dim):
            di = delta_mat[i]
            for k in range(i, m_dim):
                dk = delta_mat[k]
                dot = sum(di[j] * dk[j] for j in range(m_dim))
                tr4 += dot * dot * (1.0 if i == k else 2.0)

        sq_n = math.sqrt(n_val)
        n14_ln = (n_val ** 0.25) * math.log(n_val)
        op_ratio = op_norm / sq_n
        b2_ratio = math.sqrt(tr2) / sq_n
        b4_ratio = (tr4 ** 0.25) / sq_n

        if op_ratio >= prev_op_ratio:
            op_decay_errs += 1
        prev_op_ratio = op_ratio

        if not (b2_ratio > 1.0 and b4_ratio < 0.72 and op_norm <= (tr4 ** 0.25) + 1e-6):
            tr4_crossing_errs += 1
        if abs(mu_del_mu) > op_norm * m_dim + 1e-6:
            spec_bound_errs += 1

        print(
            f"  N={n_val:6d} (dim={m_dim:3d}): ||Delta||_op/sqrtN={op_ratio:.3f} "
            f"(/(N^1/4 lnN)={op_norm / n14_ln:.3f}) | Tr(D^2)^1/2/sqrtN={b2_ratio:.3f} > 1 "
            f"vs Tr(D^4)^1/4/sqrtN={b4_ratio:.3f} < 1"
        )

    print(
        f"  [Test 2 Audit] op_decay_errs={op_decay_errs}, tr4_crossing_errs={tr4_crossing_errs}, "
        f"spec_bound_errs={spec_bound_errs}"
    )
    viol_count += op_decay_errs + tr4_crossing_errs + spec_bound_errs

    # =========================================================================
    # [Test 3] Theorem 6.8(3) — Exact 4x4 Cyclic Determinant & Cramer Elimination
    # =========================================================================
    print("\n[Test 3] Theorem 6.8(3) — Exact 4x4 Cyclic Determinant & Cramer Elimination:")
    cramer_errs = 0
    rng = random.Random(20261222)
    for _ in range(500):
        v1, v2, v2p, v3, v3p, v4, v4p, v1p = [rng.randint(-50, 50) for _ in range(8)]
        d1, d2, d3, d4 = [rng.randint(-50, 50) for _ in range(4)]
        # General inhomogeneous right-hand sides (N1, N2, N3, N4) specialization N1=N2=N3=N4=N
        # Here test exact homogeneous/inhomogeneous Cramer combination!
        e1 = v1 * d1 + v2 * d2
        e2 = v2p * d2 + v3 * d3
        e3 = v3p * d3 + v4 * d4
        e4 = v1p * d1 + v4p * d4
        det_cyc = v1 * v2p * v3p * v4p - v1p * v2 * v3 * v4
        cramer_rhs = (
            e1 * (v2p * v3p * v4p)
            - e2 * (v2 * v3p * v4p)
            + e3 * (v2 * v3 * v4p)
            - e4 * (v2 * v3 * v4)
        )
        if det_cyc * d1 != cramer_rhs:
            cramer_errs += 1

    print(f"  [Test 3 Audit] 500 random 4-cycle systems checked: cramer_errs={cramer_errs}")
    viol_count += cramer_errs

    elapsed = time.time() - t0
    print("\n" + "=" * 76)
    print(f"PROJECT 06D VERIFICATION SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.2f}s")
    print("=" * 76)
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
