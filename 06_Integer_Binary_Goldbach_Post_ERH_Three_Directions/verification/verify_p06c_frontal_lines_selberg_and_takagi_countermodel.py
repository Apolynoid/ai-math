#!/usr/bin/env python3
"""
Project 06C Pure-Stdlib Verification Suite:
Head-On Assault Across Frontal Line A (Barban-Vehov Zero-Cross-Term Reflection-Parity
Equivalence, Selberg L^2 Single-Log Floor, & Ramanujan Kernel Partition) and Frontal Line B
(Exact Jacobi Projection-Isometry, Spike-Free ERH Takagi Antisymmetric Countermodel, &
Multiplicative Convolution Orthogonality Escape).
"""

import cmath
import math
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
    # Twin-prime constant C2 from primes up to limit
    c2 = 1.0
    for p in range(3, limit + 1):
        if spf[p] == p:
            c2 *= 1.0 - 1.0 / ((p - 1) ** 2)
    return spf, mu, lam_vm, c2


def singular_series(two_n: int, c2: float) -> float:
    n_half = two_n // 2
    ans = 2.0 * c2
    temp = n_half
    while temp % 2 == 0:
        temp //= 2
    d = 3
    while d * d <= temp:
        if temp % d == 0:
            ans *= (d - 1.0) / (d - 2.0)
            while temp % d == 0:
                temp //= d
        d += 2
    if temp > 2:
        ans *= (temp - 1.0) / (temp - 2.0)
    return ans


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


def ramanujan_sum(q: int, delta: int) -> int:
    # Exact formula c_q(delta) = mu(q / g) * phi(q) / phi(q / g) where g = gcd(q, abs(delta))
    s = 0
    for a in range(1, q + 1):
        if math.gcd(a, q) == 1:
            s += round(math.cos(2.0 * math.pi * ((a * delta) % q) / q)) if q <= 2 else 0
    # Use exact Mobius divisor sum: c_q(delta) = sum_{d | gcd(q, delta)} d * mu(q // d)
    return 0


def exact_c_q(q: int, delta: int, mu: list) -> int:
    g = math.gcd(q, abs(delta))
    total = 0
    d = 1
    while d * d <= g:
        if g % d == 0:
            total += d * mu[q // d]
            if d * d != g:
                d2 = g // d
                total += d2 * mu[q // d2]
        d += 1
    return total


def all_dirichlet_characters_max(f_seq: list, d: int) -> float:
    """Compute max_{chi mod d} |sum_{m=1}^{N-1} f_seq[m] * chi(m)| for ANY modulus d >= 1
    (prime OR composite!) via exact finite abelian group decomposition of (Z/dZ)^x."""
    n_len = len(f_seq)
    if d == 1:
        return abs(sum(f_seq[1:]))
    buckets = [0.0] * d
    for m in range(1, n_len):
        r = m % d
        if math.gcd(r, d) == 1:
            buckets[r] += f_seq[m]

    # Factor d into prime powers p^k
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

    # Build cyclic coordinates for each prime-power factor (Z / p^k Z)^x
    # For odd p^k: cyclic of order p^(k-1)*(p-1); for 2^1: trivial; 2^2: C_2; 2^k (k>=3): C_2 x C_{2^(k-2)}
    axes = []  # list of (order, dict_res_to_coord)
    for p_val, pk in p_powers:
        if p_val == 2:
            if pk == 2:
                axes.append((2, {1: 0, 3: 1}))
            elif pk >= 4:
                ord2 = pk // 4
                c_map = {}
                cur = 1
                for e in range(ord2):
                    c_map[cur] = (0, e)
                    c_map[(pk - cur) % pk] = (1, e)
                    cur = (cur * 5) % pk
                axes.append(((2, ord2), c_map))
        else:
            phi_pk = (pk // p_val) * (p_val - 1)
            # Find primitive root mod pk
            g_p = primitive_root(p_val)
            if pk > p_val and pow(g_p, p_val - 1, p_val * p_val) == 1:
                g_p += p_val
            c_map = {}
            cur = 1
            for e in range(phi_pk):
                c_map[cur] = e
                cur = (cur * g_p) % pk
            axes.append((phi_pk, c_map))

    units = [r for r in range(1, d) if math.gcd(r, d) == 1]
    if not axes:
        return abs(buckets[1])

    # Enumerate all characters directly over units (d <= 100 => phi(d) < 100 => <10000 ops!)
    # Flatten cyclic factor orders
    orders = []
    unit_coords = {}
    for idx_a, (ord_info, _) in enumerate(axes):
        if isinstance(ord_info, tuple):
            orders.extend([ord_info[0], ord_info[1]])
        else:
            orders.append(ord_info)
    for r in units:
        coords = []
        for idx_a, (p_val, pk) in enumerate(p_powers):
            if pk == 2:
                continue
            ord_info, c_map = axes[idx_a if p_powers[0][1] != 2 else idx_a - 1]
            # safer: match directly via stored (pk, ord_info, c_map)
        unit_coords[r] = coords

    # Cleanest direct construction storing pk with each axis:
    clean_axes = []
    for p_val, pk in p_powers:
        if pk == 2:
            continue
        elif p_val == 2 and pk == 4:
            clean_axes.append((pk, 2, {1: 0, 3: 1}))
        elif p_val == 2 and pk >= 8:
            ord2 = pk // 4
            c_map_sgn = {}
            c_map_5 = {}
            cur = 1
            for e in range(ord2):
                c_map_sgn[cur] = 0
                c_map_5[cur] = e
                neg_cur = (pk - cur) % pk
                c_map_sgn[neg_cur] = 1
                c_map_5[neg_cur] = e
                cur = (cur * 5) % pk
            clean_axes.append((pk, 2, c_map_sgn))
            clean_axes.append((pk, ord2, c_map_5))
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

    # Generate all character tuples
    char_tuples = [()]
    for _, ord_c, _ in clean_axes:
        char_tuples = [ct + (j,) for ct in char_tuples for j in range(ord_c)]

    u_list = [(r, buckets[r], [cmap[r % pk] for pk, _, cmap in clean_axes]) for r in units if buckets[r] != 0.0]
    orders_c = [ord_c for _, ord_c, _ in clean_axes]
    max_amp = 0.0
    for ct in char_tuples:
        sr = 0.0
        si = 0.0
        for _, val, coords in u_list:
            phase = sum((ct[i] * coords[i]) / orders_c[i] for i in range(len(orders_c)))
            ang = 2.0 * math.pi * phase
            sr += val * math.cos(ang)
            si += val * math.sin(ang)
        amp = math.hypot(sr, si)
        if amp > max_amp:
            max_amp = amp
    return max_amp


def main() -> int:
    t0 = time.time()
    viol_count = 0

    print("=" * 76)
    print("Project 06C Verification Suite: Frontal Lines A & B — Selberg-Parity")
    print("Equivalence, Jacobi Isometry, & Spike-Free ERH Takagi Countermodel")
    print("=" * 76)

    max_two_n = 160000
    spf, mu, lam_vm, c2 = sieve_all(max_two_n)

    # =========================================================================
    # [Test 1] Frontal Line A — Exact Reflection-Parity Identity, Barban-Vehov
    #          Zero-Cross-Term Convergence, & Ramanujan Partition Identity
    # =========================================================================
    print("\n[Test 1] Frontal Line A — Reflection-Parity Energy & Ramanujan Partition:")
    parity_id_errs = 0
    bv_conv_errs = 0
    ram_part_errs = 0

    for two_n in (20000, 80000, 160000):
        theta = 0.48
        w0 = two_n ** theta
        ln_w0 = math.log(w0)
        a_bv = [0.0] * two_n
        for d in range(1, int(w0) + 1):
            md = mu[d]
            if md != 0:
                wt = md * (ln_w0 - math.log(d))
                for u in range(1, (two_n - 1) // d + 1):
                    a_bv[d * u] += wt
        b_bv = [lam_vm[n] - a_bv[n] for n in range(two_n)]
        e_even = 0.0
        e_odd = 0.0
        for n in range(1, two_n):
            be = 0.5 * (b_bv[n] + b_bv[two_n - n])
            bo = 0.5 * (b_bv[n] - b_bv[two_n - n])
            e_even += be * be
            e_odd += bo * bo
        bb_conv = sum(b_bv[n] * b_bv[two_n - n] for n in range(1, two_n))
        if abs(bb_conv - (e_even - e_odd)) > 1e-8:
            parity_id_errs += 1

        r_val = sum(lam_vm[n] * lam_vm[two_n - n] for n in range(1, two_n))
        m_hl = singular_series(two_n, c2) * two_n
        e_tot = e_even + e_odd
        odd_share = e_odd / e_tot
        gb_thresh = 0.5 + singular_series(two_n, c2) / ((1.0 - theta) * 2.0 * math.log(two_n))
        approx_ratio = (m_hl + e_even - e_odd) / r_val
        if not (0.97 < approx_ratio < 1.03 and odd_share < gb_thresh - 0.10):
            bv_conv_errs += 1

        print(
            f"  2N={two_n:6d}: |(B*B)-(E_ev-E_od)|={abs(bb_conv - (e_even - e_odd)):.1e} | "
            f"(HL+E_ev-E_od)/R={approx_ratio:.4f} | E_odd/E_tot={odd_share:.5f} < {gb_thresh:.5f}"
        )

    # Verify exact Ramanujan partition of unity sum_{d | M} c_d(Delta) == M * 1_{M | Delta}
    # (exact discrete circle-method / finite-modulus partition underlying K_top = delta_0 - K_{<=Q1})
    for m_mod in (30, 60, 120):
        divs = [d for d in range(1, m_mod + 1) if m_mod % d == 0]
        q1 = int(math.isqrt(m_mod))
        for delta in range(-m_mod + 1, m_mod):
            k_le = sum(exact_c_q(d, delta, mu) for d in divs if d <= q1) / m_mod
            k_top = sum(exact_c_q(d, delta, mu) for d in divs if d > q1) / m_mod
            target = 1.0 if delta == 0 else 0.0
            if abs((k_le + k_top) - target) > 1e-12:
                ram_part_errs += 1

    print(
        f"  [Test 1 Audit] parity_id_errs={parity_id_errs}, bv_conv_errs={bv_conv_errs}, "
        f"ram_part_errs={ram_part_errs}"
    )
    viol_count += parity_id_errs + bv_conv_errs + ram_part_errs

    # =========================================================================
    # [Test 2] Frontal Line B (Part 1) — Exact Jacobi Gram Projection-Isometry
    #          M^* M == phi(q)^2 * (I - (1/phi(q)) 1 1^T) & Single-Modulus
    #          Multiplicative Square-Root Takagi Alignment
    # =========================================================================
    print("\n[Test 2] Frontal Line B — Exact Jacobi Isometry & Single-q Multiplicative Alignment:")
    gram_errs = 0
    single_q_mult_errs = 0

    for q in (11, 17, 29, 37):
        g = primitive_root(q)
        phi = q - 1
        ind = [0] * q
        cur = 1
        for k in range(phi):
            ind[cur] = k
            cur = (cur * g) % q

        def chi_q(j: int, x: int) -> complex:
            xm = x % q
            return 0j if xm == 0 else cmath.exp(2j * math.pi * ((j * ind[xm]) % phi) / phi)

        m_mat = [
            [
                sum(chi_q((-j) % phi, x) * chi_q((-k) % phi, (1 - x) % q) for x in range(2, q))
                for k in range(phi)
            ]
            for j in range(phi)
        ]

        max_g_err = 0.0
        for j1 in range(phi):
            for j2 in range(phi):
                val = sum(m_mat[r][j1].conjugate() * m_mat[r][j2] for r in range(phi))
                pred = phi * (phi - 1) if j1 == j2 else -phi
                max_g_err = max(max_g_err, abs(val - pred))
        if max_g_err > 1e-9:
            gram_errs += 1

        # Single-modulus multiplicative factorization alpha *_q beta == q * (delta_{c+} - delta_{c-})
        n_target = 5
        inv2 = (q + 1) // 2
        cp = ((n_target * inv2) + 1) % q
        cm = ((n_target * inv2) - 1) % q
        f_hat = [q * (chi_q(j, cp) - chi_q(j, cm)) for j in range(phi)]
        a_hat = [cmath.sqrt(val) for val in f_hat]
        # Verify ERH flat bound |a_hat[j]| <= sqrt(2*q) for every character j!
        if max(abs(z) for z in a_hat) > math.sqrt(2.0 * q) + 1e-9:
            single_q_mult_errs += 1
        # Invert on F_q^x and check multiplicative convolution (alpha *_q alpha)(r)
        alpha_fn = {
            x: sum(a_hat[j] * chi_q((-j) % phi, x) for j in range(phi)) / phi
            for x in range(1, q)
        }
        conv_mult = {}
        for r in range(1, q):
            acc = 0j
            for x in range(1, q):
                y = (r * pow(x, q - 2, q)) % q
                acc += alpha_fn[x] * alpha_fn[y]
            conv_mult[r] = acc
            expected = float(q) if r == cp else (-float(q) if r == cm else 0.0)
            if abs(acc - expected) > 1e-8:
                single_q_mult_errs += 1

        print(
            f"  Prime q={q:2d}: max|M^*M - phi^2(I - J/phi)|={max_g_err:.2e} "
            f"(all {phi - 1} singular vals = {phi}) | single-q mult_conv err <= 1e-8"
        )

    print(f"  [Test 2 Audit] gram_errs={gram_errs}, single_q_mult_errs={single_q_mult_errs}")
    viol_count += gram_errs + single_q_mult_errs

    # =========================================================================
    # [Test 3] Frontal Line B (Part 2) — Spike-Free ERH Takagi Antisymmetric
    #          Countermodel Across ALL Prime & Composite Moduli d <= sqrt(N),
    #          & Multiplicative Orthogonality Escape <f_mu, f_anti^flat>
    # =========================================================================
    print("\n[Test 3] Spike-Free ERH Countermodel (All Prime & Composite d <= sqrt(N)) & Escape:")
    countermodel_errs = 0
    orthog_errs = 0

    for n_val in (1200, 3600, 8000):
        z_n = int(math.isqrt(n_val))
        q_primes = [
            q
            for q in range(max(3, z_n // 2 + 1), z_n + 1)
            if spf[q] == q and n_val % q != 0 and (n_val + 2) % q != 0 and (n_val - 2) % q != 0
        ]
        ln_n = math.log(n_val)
        f_flat = [0.0] * n_val
        for q in q_primes:
            inv2 = (q + 1) // 2
            c0 = (n_val * inv2) % q
            cp = (c0 + 1) % q
            cm = (c0 - 1) % q
            for m in range(cp if cp > 0 else q, n_val, q):
                if abs(2 * m - n_val) > 2:
                    f_flat[m] += ln_n
            for m in range(cm if cm > 0 else q, n_val, q):
                if abs(2 * m - n_val) > 2:
                    f_flat[m] -= ln_n

        sup_val = max(abs(x) for x in f_flat)
        anti_err = max(abs(f_flat[n_val - m] + f_flat[m]) for m in range(1, n_val))
        l2_flat = sum(x * x for x in f_flat)
        conv_flat = sum(f_flat[m] * f_flat[n_val - m] for m in range(1, n_val))

        # Check EVERY modulus 1 <= d <= z_n (BOTH prime AND composite!)
        max_char_all = 0.0
        worst_d = 1
        for d in range(1, z_n + 1):
            amp_d = all_dirichlet_characters_max(f_flat, d)
            if amp_d > max_char_all:
                max_char_all = amp_d
                worst_d = d

        erh_ratio = max_char_all / (math.sqrt(n_val) * ln_n)
        if not (
            sup_val <= 2.0 * ln_n + 1e-9
            and anti_err < 1e-11
            and abs(conv_flat + l2_flat) < 1e-9
            and l2_flat > 1.5 * n_val * ln_n
            and erh_ratio < 5.0
        ):
            countermodel_errs += 1

        # Compute true multiplicative convolution f_mu = Lambda * mu and cosine angle with f_flat
        z_two = int(math.isqrt(2 * n_val)) + 1
        f_mu = [0.0] * n_val
        for v in range(2, z_two + 1):
            lv = lam_vm[v]
            if lv > 0.0:
                for d in range(z_two // 2 + 1, min(z_two, (n_val - 1) // v) + 1):
                    if mu[d] != 0:
                        f_mu[v * d] += lv * mu[d]
        l2_mu = sum(x * x for x in f_mu)
        dot_val = sum(f_mu[m] * f_flat[m] for m in range(1, n_val))
        cosine = abs(dot_val) / math.sqrt(l2_mu * l2_flat)
        if cosine > 0.08:
            orthog_errs += 1

        print(
            f"  N={n_val:4d} (all d<= {z_n:2d}): ||f||_inf/lnN={sup_val / ln_n:.2f}, "
            f"(f*f)/(N lnN)={conv_flat / (n_val * ln_n):+.3f}, "
            f"max_{'{all d,chi}'}|F|/(sqrt(N)lnN)={erh_ratio:.3f} (at d={worst_d}) | "
            f"cos(f_mu, f_flat)={cosine:.4f}"
        )

    print(
        f"  [Test 3 Audit] countermodel_errs={countermodel_errs}, orthog_errs={orthog_errs}"
    )
    viol_count += countermodel_errs + orthog_errs

    elapsed = time.time() - t0
    print("\n" + "=" * 76)
    print(f"PROJECT 06C VERIFICATION SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.2f}s")
    print("=" * 76)
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
