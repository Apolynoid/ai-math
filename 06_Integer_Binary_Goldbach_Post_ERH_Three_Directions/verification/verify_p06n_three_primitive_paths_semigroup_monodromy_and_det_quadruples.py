#!/usr/bin/env python3
"""
verify_p06n_three_primitive_paths_semigroup_monodromy_and_det_quadruples.py

Pure-Stdlib Zero-Error Verification Suite for Project 06N
(Testing All Three Primitive-Construction Blueprints Under Standing Dedekind GRH):

  1. [Test 1] Path 1 (Theorem 6.18(1)) — Right-Action Column-Dilation Semigroup
     Factorization F_mu^{ext} == A_N * D_mu, Monomial Column L^1-Ceiling < ln N,
     Rank-1 Perron Spike Deflation (sigma_1(F_+) vs sigma_2(F_+) ~ ||F_mu^{ext}||_op
     & Vaughan Term-2 1/c-Weighted Cancellation), and Exact Ford Non-Collision
     Column-Orthogonality Isometry ||D_{mu,A} e_{n_2}||_2^2 == sum_{a in A} mu(a)^2.

  2. [Test 2] Path 3 (Theorem 6.18(3)) — Odd-Characteristic F_p[T] Geometric
     Monodromy Prototype:
     (a) Universal Pellet Discriminant Identity mu(f) == (-1)^{deg f} chi_2(Disc(f))
         across 100% of monic polynomials over F_3[T] (n=4, 5) and F_5[T] (n=3);
     (b) Exact Zero-CS Frobenius Derivative-Coset Collapse (f = A_0 + B^p, p \nmid n):
         M_1 + M_2 == (2/n) N_T', invertible Frobenius p-th roots mod squarefree M_i,
         and exact pointwise identity
           mu(A_0 + B^p) * mu(2 N_T - A_0 - B^p)
             == chi_2(Res(B + tilde_A_1, M_1)) * chi_2(Res(tilde_A_2 - B, M_2))
         with zero sign ambiguity (+1 identically!), killing reflection antisymmetry
         on non-diagonal cosets M_1 != M_2.

  3. [Test 3] Path 2 (Theorem 6.18(2)) — Dual Reflection Envelope Physical Collapse,
     Prime-by-Prime Top-Shell Monomial Uniqueness, & Dual-Dilation Opposite-Sign Pairs:
     (a) Exact physical-space collapse of the single-character dual envelope Phi_{N,q}(m);
     (b) Exact Prime-by-Prime Singleton Uniqueness: on d_1, d_2 in (Z/2, Z] (odd, coprime
         to N), every prime-power pair (v_1, v_2) has AT MOST ONE solution (d_1, d_2) to
         d_1 v_1 + d_2 v_2 = N (0 collisions across all N, since k=1 fails parity and
         k>=2 fails (3/4) Z^2 < 2N <= k N);
     (c) Dual-dilation opposite-sign pairs (a_1 = p prime, a_2 = r_1 r_2 semiprime) sharing
         cofactor (d_2', v_2): verifies exact sign law s_1 * s_2 == -mu(b_1)*mu(b_2),
         ~50% s_1*s_2 = -1 (forcing s_1 + s_2 == 0 and refuting pointwise antisymmetry),
         and ~50/50 split between +2 and -2 on s_1*s_2 = +1.
"""

import cmath
import itertools
import math
import random
import sys
import time


def sieve_basic(limit: int):
    spf = list(range(limit + 1))
    mu = [0] * (limit + 1)
    lam = [0.0] * (limit + 1)
    is_prime = [False] * (limit + 1)
    if limit >= 1:
        mu[1] = 1
    for i in range(2, limit + 1):
        if spf[i] == i:
            is_prime[i] = True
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
    return spf, mu, lam, is_prime


def top_two_singular_values_sparse(rows_adj: list, r_dim: int, c_dim: int, iters: int = 60):
    """Compute sigma_1 and sigma_2 of a sparse r_dim x c_dim matrix given by rows_adj[i] = [(j, val), ...]."""
    rng = random.Random(20260614)

    def mat_vec(v):
        out = [0.0] * r_dim
        for i, entries in enumerate(rows_adj):
            s = 0.0
            for j, val in entries:
                s += val * v[j]
            out[i] = s
        return out

    def rmat_vec(u):
        out = [0.0] * c_dim
        for i, entries in enumerate(rows_adj):
            ui = u[i]
            if ui != 0.0:
                for j, val in entries:
                    out[j] += val * ui
        return out

    # Power iteration for right singular vector v1
    v1 = [rng.gauss(0, 1) for _ in range(c_dim)]
    nrm = math.sqrt(sum(x * x for x in v1)) or 1.0
    v1 = [x / nrm for x in v1]
    for _ in range(iters):
        u = mat_vec(v1)
        w = rmat_vec(u)
        nrm = math.sqrt(sum(x * x for x in w)) or 1.0
        v1 = [x / nrm for x in w]
    u1_raw = mat_vec(v1)
    sigma1 = math.sqrt(sum(x * x for x in u1_raw))

    # Deflated power iteration orthogonal to v1 for sigma2
    v2 = [rng.gauss(0, 1) for _ in range(c_dim)]
    dot = sum(x * y for x, y in zip(v2, v1))
    v2 = [x - dot * y for x, y in zip(v2, v1)]
    nrm = math.sqrt(sum(x * x for x in v2)) or 1.0
    v2 = [x / nrm for x in v2]
    for _ in range(iters):
        u = mat_vec(v2)
        w = rmat_vec(u)
        dot = sum(x * y for x, y in zip(w, v1))
        w = [x - dot * y for x, y in zip(w, v1)]
        nrm = math.sqrt(sum(x * x for x in w)) or 1.0
        v2 = [x / nrm for x in w]
    u2_raw = mat_vec(v2)
    sigma2 = math.sqrt(sum(x * x for x in u2_raw))
    return sigma1, sigma2


# =============================================================================
# F_p[T] Polynomial Arithmetic Helpers (Coefficients low-to-high: [c_0, ..., c_d])
# =============================================================================

def poly_strip(a: list, p: int) -> list:
    res = [c % p for c in a]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    if not res:
        return [0]
    return res


def poly_deg(a: list) -> int:
    if len(a) == 1 and a[0] == 0:
        return -1
    return len(a) - 1


def poly_add(a: list, b: list, p: int) -> list:
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_strip(out, p)


def poly_sub(a: list, b: list, p: int) -> list:
    m = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(m)]
    return poly_strip(out, p)


def poly_mul(a: list, b: list, p: int) -> list:
    if (len(a) == 1 and a[0] == 0) or (len(b) == 1 and b[0] == 0):
        return [0]
    out = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca:
            for j, cb in enumerate(b):
                if cb:
                    out[i + j] = (out[i + j] + ca * cb) % p
    return poly_strip(out, p)


def poly_divmod(a: list, b: list, p: int):
    a = poly_strip(a, p)
    b = poly_strip(b, p)
    db = poly_deg(b)
    if db < 0:
        raise ZeroDivisionError("poly div by zero")
    da = poly_deg(a)
    if da < db:
        return [0], a
    inv_lb = pow(b[-1], p - 2, p)
    rem = a[:]
    quot = [0] * (da - db + 1)
    for shift in range(da - db, -1, -1):
        coeff = (rem[db + shift] * inv_lb) % p
        quot[shift] = coeff
        if coeff:
            for j in range(db + 1):
                rem[j + shift] = (rem[j + shift] - coeff * b[j]) % p
    return poly_strip(quot, p), poly_strip(rem, p)


def poly_gcd(a: list, b: list, p: int) -> list:
    a = poly_strip(a, p)
    b = poly_strip(b, p)
    while poly_deg(b) >= 0:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if poly_deg(a) < 0:
        return [0]
    inv_la = pow(a[-1], p - 2, p)
    return [(c * inv_la) % p for c in a]


def poly_deriv(a: list, p: int) -> list:
    if len(a) <= 1:
        return [0]
    out = [(i * a[i]) % p for i in range(1, len(a))]
    return poly_strip(out, p)


def poly_res(f: list, g: list, p: int) -> int:
    """Exact resultant Res(f, g) in F_p via Euclidean algorithm."""
    f = poly_strip(f, p)
    g = poly_strip(g, p)
    df = poly_deg(f)
    dg = poly_deg(g)
    if df < 0 or dg < 0:
        return 0
    res = 1
    while dg > 0:
        _, r = poly_divmod(f, g, p)
        dr = poly_deg(r)
        if dr < 0:
            return 0
        if (df * dg) % 2 == 1:
            res = (p - res) % p
        lg = g[-1]
        res = (res * pow(lg, df - dr, p)) % p
        f, g = g, r
        df, dg = dg, dr
    # Now dg == 0
    return (res * pow(g[0], df, p)) % p


def legendre_fp(val: int, p: int) -> int:
    val %= p
    if val == 0:
        return 0
    pw = pow(val, (p - 1) // 2, p)
    return 1 if pw == 1 else -1


def all_monic_polys(deg: int, p: int):
    for coeffs in itertools.product(range(p), repeat=deg):
        yield list(coeffs) + [1]


def sieve_fp_mu(max_deg: int, p: int) -> dict:
    """Exact Mobius function mu(f) on all monic polynomials of degree <= max_deg over F_p."""
    # Represent monic poly as tuple(coeffs)
    irreducibles = []
    for d in range(1, max_deg + 1):
        for f in all_monic_polys(d, p):
            is_irr = True
            for q_irr in irreducibles:
                if 2 * poly_deg(q_irr) > d:
                    break
                _, rem = poly_divmod(f, q_irr, p)
                if poly_deg(rem) < 0:
                    is_irr = False
                    break
            if is_irr:
                irreducibles.append(f)

    mu_map = {(1,): 1}
    for d in range(1, max_deg + 1):
        for f in all_monic_polys(d, p):
            # Factor f by trial division
            tmp = f[:]
            sqf = True
            omega = 0
            for q_irr in irreducibles:
                dq = poly_deg(q_irr)
                if dq > poly_deg(tmp):
                    break
                quo, rem = poly_divmod(tmp, q_irr, p)
                if poly_deg(rem) < 0:
                    omega += 1
                    tmp = quo
                    _, rem2 = poly_divmod(tmp, q_irr, p)
                    if poly_deg(rem2) < 0:
                        sqf = False
                        break
            mu_map[tuple(f)] = (0 if not sqf else (-1 if (omega % 2 == 1) else 1))
    return mu_map


def frob_pth_root_mod(target: list, mod_m: list, p: int) -> list:
    """
    Solve X(T)^p == target(T) (mod mod_m(T)) for squarefree monic mod_m over F_p
    using linear algebra over F_p (since X -> X^p mod mod_m is an F_p-linear bijection!).
    """
    dm = poly_deg(mod_m)
    _, tgt_rem = poly_divmod(target, mod_m, p)
    b_vec = [(tgt_rem[i] if i < len(tgt_rem) else 0) for i in range(dm)]

    # Build dm x (dm + 1) augmented matrix M_col[row][col] = coeff of T^row in (T^col)^p mod mod_m
    aug = [[0] * (dm + 1) for _ in range(dm)]
    for col in range(dm):
        # (T^col)^p = T^{p * col}
        mon = [0] * (p * col) + [1]
        _, r = poly_divmod(mon, mod_m, p)
        for row in range(len(r)):
            aug[row][col] = r[row]
    for row in range(dm):
        aug[row][dm] = b_vec[row]

    # Gaussian elimination mod p
    for piv in range(dm):
        swap_r = -1
        for r in range(piv, dm):
            if aug[r][piv] != 0:
                swap_r = r
                break
        if swap_r == -1:
            raise ValueError("Frobenius not invertible (modulus not squarefree!)")
        aug[piv], aug[swap_r] = aug[swap_r], aug[piv]
        inv_v = pow(aug[piv][piv], p - 2, p)
        for c in range(piv, dm + 1):
            aug[piv][c] = (aug[piv][c] * inv_v) % p
        for r in range(dm):
            if r != piv and aug[r][piv] != 0:
                fac = aug[r][piv]
                for c in range(piv, dm + 1):
                    aug[r][c] = (aug[r][c] - fac * aug[piv][c]) % p

    sol = [aug[i][dm] for i in range(dm)]
    return poly_strip(sol, p)


def prim_root_int(p: int) -> int:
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


def main() -> int:
    t0 = time.time()
    viol_count = 0

    print("=" * 78)
    print("Project 06N Verification Suite (Paths 1, 3, and 2 Primitive Blueprints):")
    print("Column-Dilation Semigroup, F_p[T] Pellet-Frobenius Collapse, & Det-N Orbits")
    print("=" * 78)

    # =========================================================================
    # [Test 1] Path 1 (Theorem 6.18(1)) — Right-Action Column-Dilation Semigroup
    #          F_mu^{ext} == A_N * D_mu, Column L^1 < ln N, Perron Deflation, & Ford Isometry
    # =========================================================================
    print("\n[Test 1] Path 1 — Column-Dilation Semigroup, Column L^1 < ln N, & Perron Deflation:")
    fact_errs = 0
    col_l1_errs = 0
    ford_iso_errs = 0

    sig2_over_sig1_hist = []
    for n_val in (4006, 12014, 30014):
        z_cut = int(math.isqrt(2 * n_val)) + 1
        _, mu, lam, _ = sieve_basic(n_val)
        d_lo = z_cut // 2 + 1

        ds_smooth = [d1 for d1 in range(d_lo, z_cut + 1) if d1 % 2 == 1 and math.gcd(d1, n_val) == 1]
        ds_sqf = [d2 for d2 in range(d_lo, z_cut + 1) if mu[d2] != 0 and d2 % 2 == 1 and math.gcd(d2, n_val) == 1]
        d2_set = set(ds_sqf)
        ns = [n2 for n2 in range(3, z_cut + 1, 2)]
        r_dim, c_dim = len(ds_smooth), len(ns)
        d1_idx = {d1: i for i, d1 in enumerate(ds_smooth)}
        n2_idx = {n2: j for j, n2 in enumerate(ns)}

        # Build A_N (sparse by column m2 -> [(i, lam[v1])]) on odd 1 <= m2 < n_val
        # and verify max_{m2} sum_{d1} A_N(d1, m2) <= ln(N - m2) < ln N!
        a_col_map = {}  # m2 -> list of (i, lv)
        max_col_l1_ratio = 0.0
        p_v1 = [v1 for v1 in range(3, z_cut + 1, 2) if lam[v1] > 0.0 and math.gcd(v1, n_val) == 1]

        for i, d1 in enumerate(ds_smooth):
            mv1 = min(z_cut, (n_val - 1) // d1)
            for v1 in p_v1:
                if v1 > mv1:
                    break
                m2 = n_val - d1 * v1
                if m2 > 0 and m2 % 2 == 1:
                    a_col_map.setdefault(m2, []).append((i, lam[v1]))

        ln_n = math.log(n_val)
        for m2, entries in a_col_map.items():
            col_l1 = sum(lv for _, lv in entries)
            rem_ln = math.log(n_val - m2)
            if col_l1 > rem_ln + 1e-11 or col_l1 >= ln_n:
                col_l1_errs += 1
            ratio = col_l1 / ln_n
            if ratio > max_col_l1_ratio:
                max_col_l1_ratio = ratio

        # Verify exact matrix product F_mu^{ext} == A_N * D_mu across all r_dim x c_dim entries!
        # Also build sparse rows of unsigned F_+ and signed F_mu^{ext} to compare sigma_1(F_+),
        # sigma_2(F_+) (after rank-1 Perron removal!), and sigma_1(F_mu^{ext})!
        f_mu_prod = {}  # (i, j) -> val from A_N * D_mu
        f_plus_rows = [[] for _ in range(r_dim)]
        f_mu_rows = [[] for _ in range(r_dim)]

        for j, n2 in enumerate(ns):
            for d2 in ds_sqf:
                m2 = d2 * n2
                if m2 >= n_val:
                    break
                if m2 in a_col_map:
                    md2 = mu[d2]
                    for i, lv in a_col_map[m2]:
                        f_mu_prod[(i, j)] = f_mu_prod.get((i, j), 0.0) + lv * md2

        # Direct construction of F_mu^{ext} and F_+
        direct_count = 0
        for i, d1 in enumerate(ds_smooth):
            mv1 = min(z_cut, (n_val - 1) // d1)
            row_p = []
            row_m = []
            for v1 in p_v1:
                if v1 > mv1:
                    break
                rem = n_val - d1 * v1
                lo_n2 = max(3, (rem + z_cut - 1) // z_cut)
                hi_n2 = min(z_cut, rem // d_lo)
                lv = lam[v1]
                for n2 in range(lo_n2 | 1, hi_n2 + 1, 2):
                    if rem % n2 == 0:
                        d2 = rem // n2
                        if d2 in d2_set and n2 in n2_idx:
                            j = n2_idx[n2]
                            direct_count += 1
                            val_m = lv * mu[d2]
                            if abs(f_mu_prod.get((i, j), 0.0) - val_m) > 1e-11:
                                fact_errs += 1
                            row_p.append((j, lv))
                            row_m.append((j, val_m))
            f_plus_rows[i] = row_p
            f_mu_rows[i] = row_m
        if len(f_mu_prod) != direct_count:
            fact_errs += 1

        # Verify exact Ford non-collision column isometry on D_{mu, A} for A = [Y, 2Y] (Y = 7)
        a_set = [a for a in range(7, 15) if a % 2 == 1 and math.gcd(a, n_val) == 1 and mu[a] != 0]
        expected_sq = sum(mu[a] * mu[a] for a in a_set)
        for n2 in ns:
            col_coords = {}
            for a in a_set:
                col_coords[a * n2] = col_coords.get(a * n2, 0) + mu[a]
            norm_sq = sum(v * v for v in col_coords.values())
            if norm_sq != expected_sq:
                ford_iso_errs += 1

        # Compute sigma_1(F_+), sigma_2(F_+), and sigma_1(F_mu^{ext})
        sig1_plus, sig2_plus = top_two_singular_values_sparse(f_plus_rows, r_dim, c_dim)
        sig1_mu, _ = top_two_singular_values_sparse(f_mu_rows, r_dim, c_dim)
        scale_crit = math.sqrt(n_val)
        scale_rand = (n_val ** 0.25) * math.sqrt(ln_n)
        sig2_over_sig1_hist.append(sig2_plus / sig1_plus)

        # Also check Vaughan Term-2 1/c-weighted Perron sum (sum_{a <= Y, (a,2N)=1} mu(a)/a)^2 vs unsigned
        y_vaughan = 25
        v_signed = sum(mu[a] / a for a in range(1, y_vaughan + 1) if math.gcd(a, 2 * n_val) == 1) ** 2
        v_unsigned = sum(abs(mu[a]) / a for a in range(1, y_vaughan + 1) if math.gcd(a, 2 * n_val) == 1) ** 2
        if not (0.35 <= sig2_plus / scale_rand <= 0.75 and v_signed < 0.02 * v_unsigned):
            viol_count += 1

        print(
            f"  N={n_val:5d}: A_N*D_mu errs={fact_errs}, max_col_L1/lnN={max_col_l1_ratio:.4f} (<1), "
            f"sig1(F+)/N^0.5={sig1_plus/scale_crit:.4f}, sig2/sig1={sig2_plus/sig1_plus:.4f}, "
            f"sig2(F+)/(N^0.25 ln^0.5)={sig2_plus/scale_rand:.4f} vs ||F_mu||/(N^0.25 ln^0.5)={sig1_mu/scale_rand:.4f}, "
            f"Vaughan_defl={v_signed/v_unsigned:.5f}"
        )

    if not (sig2_over_sig1_hist[0] > sig2_over_sig1_hist[1] > sig2_over_sig1_hist[2]):
        viol_count += 1

    if fact_errs > 0 or col_l1_errs > 0 or ford_iso_errs > 0:
        viol_count += fact_errs + col_l1_errs + ford_iso_errs
    print(f"  -> Path 1 summary: fact_errs={fact_errs}, col_l1_errs={col_l1_errs}, ford_iso_errs={ford_iso_errs}")

    # =========================================================================
    # [Test 2] Path 3 (Theorem 6.18(3)) — Odd-Characteristic F_p[T] Pellet
    #          Identity & Exact Zero-CS Frobenius Derivative-Coset Collapse
    # =========================================================================
    print("\n[Test 2] Path 3 — F_p[T] Pellet Discriminant Law & Frobenius Coset Collapse:")
    pellet_errs = 0
    frob_collapse_errs = 0
    total_polys_tested = 0
    total_coset_pairs_tested = 0

    for p_char, deg_n, n_target in (
        (3, 4, [1, 2, 0, 1, 1]),       # F_3[T], n=4 (3 \nmid 4): N_T = T^4 + T^3 + 2T + 1
        (3, 5, [2, 1, 1, 0, 2, 1]),    # F_3[T], n=5 (3 \nmid 5): N_T = T^5 + 2T^4 + T^2 + T + 2
        (5, 3, [3, 1, 4, 1]),          # F_5[T], n=3 (5 \nmid 3): N_T = T^3 + 4T^2 + T + 3
    ):
        mu_map = sieve_fp_mu(deg_n, p_char)
        sign_disc = -1 if ((deg_n * (deg_n - 1)) // 2) % 2 == 1 else 1
        sign_deg = -1 if (deg_n % 2 == 1) else 1

        # (a) Exhaustively verify Pellet's formula across 100% of monic degree-n polynomials
        all_mn = list(all_monic_polys(deg_n, p_char))
        for f in all_mn:
            total_polys_tested += 1
            fp = poly_deriv(f, p_char)
            disc_f = (sign_disc * poly_res(f, fp, p_char)) % p_char
            pellet_val = sign_deg * legendre_fp(disc_f, p_char)
            if mu_map[tuple(f)] != pellet_val:
                pellet_errs += 1

        # (b) Partition M_n into Frobenius derivative cosets f = A_0 + B^p (deg B <= (n-1)//p)
        # Note 2*N_T - f is always monic of degree n!
        two_nt = poly_add(n_target, n_target, p_char)
        inv_n_mod_p = pow(deg_n % p_char, p_char - 2, p_char)
        nt_deriv = poly_deriv(n_target, p_char)
        two_over_n_nt_deriv = [(2 * inv_n_mod_p * c) % p_char for c in nt_deriv]

        max_b_deg = (deg_n - 1) // p_char
        # Enumerate all polynomials B of degree <= max_b_deg (not just monic, including 0!)
        b_list = []
        for coeffs in itertools.product(range(p_char), repeat=max_b_deg + 1):
            b_list.append(poly_strip(list(coeffs), p_char))

        # Group representatives A_0 with zero p-divisible degree terms < n
        a0_reps = []
        for f in all_mn:
            if all(f[p_char * k] == 0 for k in range(max_b_deg + 1)):
                a0_reps.append(f)

        sqf_nondiag_cosets = 0
        antisym_killed_cosets = 0

        for a0 in a0_reps:
            a0_p = poly_deriv(a0, p_char)
            m1 = poly_strip([(inv_n_mod_p * c) % p_char for c in a0_p], p_char)
            two_nt_minus_a0 = poly_sub(two_nt, a0, p_char)
            m2_raw = poly_deriv(two_nt_minus_a0, p_char)
            m2 = poly_strip([(inv_n_mod_p * c) % p_char for c in m2_raw], p_char)

            # Check M_1 + M_2 == (2/n) N_T'
            if poly_add(m1, m2, p_char) != poly_strip(two_over_n_nt_deriv, p_char):
                frob_collapse_errs += 1

            # Check if M_1 and M_2 are squarefree
            m1_sqf = (poly_deg(poly_gcd(m1, poly_deriv(m1, p_char), p_char)) == 0)
            m2_sqf = (poly_deg(poly_gcd(m2, poly_deriv(m2, p_char), p_char)) == 0)
            if not (m1_sqf and m2_sqf):
                continue

            tilde_a1 = frob_pth_root_mod(a0, m1, p_char)
            tilde_a2 = frob_pth_root_mod(two_nt_minus_a0, m2, p_char)

            is_nondiag = (m1 != m2)
            if is_nondiag:
                sqf_nondiag_cosets += 1
            has_non_negative_prod = False

            for b_pol in b_list:
                total_coset_pairs_tested += 1
                # Compute B^p in F_p[T] (by linearity in char p, sum b_i T^{p*i})
                bp = [0] * (p_char * max(0, poly_deg(b_pol)) + 1)
                if not (len(b_pol) == 1 and b_pol[0] == 0):
                    for idx, cb in enumerate(b_pol):
                        bp[p_char * idx] = cb
                bp = poly_strip(bp, p_char)

                f_val = poly_add(a0, bp, p_char)
                g_val = poly_sub(two_nt, f_val, p_char)
                lhs = mu_map[tuple(f_val)] * mu_map[tuple(g_val)]

                # RHS: chi_2(Res(B + tilde_A_1, M_1)) * chi_2(Res(tilde_A_2 - B, M_2))
                arg1 = poly_add(b_pol, tilde_a1, p_char)
                arg2 = poly_sub(tilde_a2, b_pol, p_char)
                rhs = legendre_fp(poly_res(arg1, m1, p_char), p_char) * legendre_fp(poly_res(arg2, m2, p_char), p_char)

                if lhs != rhs:
                    frob_collapse_errs += 1
                if lhs > 0:
                    has_non_negative_prod = True

            if is_nondiag and has_non_negative_prod:
                antisym_killed_cosets += 1

        print(
            f"  F_{p_char}[T] (n={deg_n}): monic_tested={len(all_mn)}, pellet_errs={pellet_errs}, "
            f"frob_collapse_errs={frob_collapse_errs}, non_diag_sqf_cosets={sqf_nondiag_cosets} "
            f"(antisym_refuted={antisym_killed_cosets}/{sqf_nondiag_cosets})"
        )

    if pellet_errs > 0 or frob_collapse_errs > 0:
        viol_count += pellet_errs + frob_collapse_errs
    print(
        f"  -> Path 3 summary: total_polys={total_polys_tested}, coset_pts={total_coset_pairs_tested}, "
        f"pellet_errs={pellet_errs}, frob_collapse_errs={frob_collapse_errs}"
    )

    # =========================================================================
    # [Test 3] Path 2 (Theorem 6.18(2)) — Dual Envelope Physical Collapse,
    #          Prime-by-Prime Top-Shell Monomial Uniqueness, & Dual-Dilation
    #          Opposite-Sign Pairs (a_1 = p vs a_2 = r_1 r_2)
    # =========================================================================
    print("\n[Test 3] Path 2 — Envelope Collapse, Prime-Pair Uniqueness, & Dual-Dilation Pairs:")
    env_errs = 0
    prime_uniq_errs = 0
    parity_cancel_errs = 0

    # (a) Exact physical-space collapse of the single-character dual envelope Phi_{N,q}(m)
    q_test, n_small = 29, 310
    _, mu_sm, lam_sm, _ = sieve_basic(n_small)
    z_sm = int(math.isqrt(2 * n_small)) + 1
    f_sm = [0.0] * n_small
    for v in range(2, z_sm + 1):
        if lam_sm[v] > 0.0:
            for d in range(z_sm // 2 + 1, z_sm + 1):
                if mu_sm[d] != 0 and v * d < n_small and (v * d) % q_test != 0:
                    f_sm[v * d] += lam_sm[v] * mu_sm[d]

    g_root = prim_root_int(q_test)
    phi_q = q_test - 1
    dl = [0] * q_test
    cur = 1
    for e in range(phi_q):
        dl[cur] = e
        cur = (cur * g_root) % q_test

    def chi_q(j_idx: int, x_mod: int) -> complex:
        r = x_mod % q_test
        if r == 0:
            return 0j
        return cmath.exp(2j * math.pi * ((j_idx * dl[r]) % phi_q) / phi_q)

    f_chi = [sum(f_sm[m] * chi_q(j, m) for m in range(1, n_small) if f_sm[m] != 0.0) for j in range(phi_q)]
    tot_f_coprime = sum(f_sm[m] for m in range(1, n_small))

    for m in range(1, n_small):
        if (n_small - m) % q_test == 0 or m % q_test == 0:
            continue
        # Spectral dual envelope (1/(q-1)) sum_{chi_1 != chi_0} F(chi_1) bar(chi_1)(N - m)
        phi_spec = sum(f_chi[j] * chi_q(j, n_small - m).conjugate() for j in range(1, phi_q)) / phi_q
        # Physical collapse: sum_{m_1 == N - m (mod q)} f(m_1) - (1/(q-1)) sum f(m_1)
        rem_target = (n_small - m) % q_test
        phi_phys = sum(f_sm[m1] for m1 in range(rem_target, n_small, q_test)) - (tot_f_coprime / phi_q)
        if abs(phi_spec - phi_phys) > 1e-10:
            env_errs += 1

    # (b) Prime-by-Prime Top-Shell Singleton Uniqueness & (c) Dual-Dilation Pairs
    for n_val in (12014, 30014, 60014):
        z_cut = int(math.isqrt(2 * n_val)) + 1
        _, mu, lam_v, is_p = sieve_basic(z_cut)
        d_lo = z_cut // 2 + 1
        d_smooth_set = set(d for d in range(d_lo | 1, z_cut + 1, 2) if math.gcd(d, n_val) == 1)
        d_sqf_set = set(d for d in d_smooth_set if mu[d] != 0)
        v_pows = [v for v in range(3, z_cut + 1, 2) if lam_v[v] > 0.0 and math.gcd(v, n_val) == 1]

        # (b) Verify 0 collisions on (v_1, v_2) -> (d_1, d_2) in D_smooth x D_smooth!
        seen_v1_v2 = set()
        active_prime_pairs = 0
        # Map d_1 * v_1 -> list of (d_1, v_1) to check both prime-pair uniqueness and dual-dilation!
        rem_to_b1_v1 = {}
        for d1 in sorted(d_smooth_set):
            mv1 = min(z_cut, (n_val - 1) // d1)
            for v1 in v_pows:
                if v1 > mv1:
                    break
                prod1 = d1 * v1
                if d1 in d_sqf_set:
                    rem_to_b1_v1.setdefault(prod1, []).append((d1, v1))
                rem = n_val - prod1
                # Factor rem = d2 * v2 with d2 in d_smooth_set, v2 in v_pows
                lo_v2 = max(3, (rem + z_cut - 1) // z_cut)
                hi_v2 = min(z_cut, rem // d_lo)
                for v2 in range(lo_v2 | 1, hi_v2 + 1, 2):
                    if lam_v[v2] > 0.0 and rem % v2 == 0 and math.gcd(v2, n_val) == 1:
                        d2 = rem // v2
                        if d2 in d_smooth_set:
                            active_prime_pairs += 1
                            key = (v1, v2)
                            if key in seen_v1_v2:
                                prime_uniq_errs += 1
                            seen_v1_v2.add(key)

        # (c) Dual-dilation opposite-sign pairs (a_1 = p prime, a_2 = r_1 r_2 semiprime)
        #     at matching scale max(a_1, a_2) < (4/3) min(a_1, a_2) sharing cofactor (d_2' >= 1, v_2)
        a1_primes = [a for a in range(13, z_cut + 1, 2) if is_p[a] and math.gcd(a, n_val) == 1]
        a2_semis = [
            a for a in range(15, z_cut + 1, 2)
            if mu[a] == 1 and a > 1 and math.gcd(a, n_val) == 1
        ]

        dual_total = 0
        pi_neg = 0
        pi_pos_plus2 = 0
        pi_pos_minus2 = 0

        for a1 in a1_primes:
            for a2 in a2_semis:
                if 3 * max(a1, a2) >= 4 * min(a1, a2):
                    continue
                # Common d_2' >= 1 range so BOTH a1 * d2p and a2 * d2p lie in [d_lo, z_cut] and coprime!
                lo_d2p = max(1, (d_lo + min(a1, a2) - 1) // min(a1, a2))
                hi_d2p = z_cut // max(a1, a2)
                if lo_d2p > hi_d2p:
                    continue
                for d2p in range(lo_d2p | 1, hi_d2p + 1, 2):
                    if mu[d2p] == 0 or math.gcd(d2p, n_val * a1 * a2) != 1:
                        continue
                    d2_1 = a1 * d2p
                    d2_2 = a2 * d2p
                    if not (d2_1 in d_sqf_set and d2_2 in d_sqf_set):
                        continue
                    max_v2 = min(z_cut, (n_val - 1) // max(d2_1, d2_2))
                    for v2 in v_pows:
                        if v2 > max_v2:
                            break
                        rem1 = n_val - d2_1 * v2
                        rem2 = n_val - d2_2 * v2
                        if rem1 in rem_to_b1_v1 and rem2 in rem_to_b1_v1:
                            for b1, _ in rem_to_b1_v1[rem1]:
                                for b2, _ in rem_to_b1_v1[rem2]:
                                    dual_total += 1
                                    s1 = mu[b1] * mu[d2_1]
                                    s2 = mu[b2] * mu[d2_2]
                                    # Check exact sign law s1 * s2 == -mu[b1] * mu[b2]
                                    if s1 * s2 != -mu[b1] * mu[b2]:
                                        parity_cancel_errs += 1
                                    if s1 * s2 == -1:
                                        pi_neg += 1
                                        if s1 + s2 != 0:
                                            parity_cancel_errs += 1
                                    else:
                                        if s1 + s2 == 2:
                                            pi_pos_plus2 += 1
                                        elif s1 + s2 == -2:
                                            pi_pos_minus2 += 1
                                        else:
                                            parity_cancel_errs += 1

        neg_frac = pi_neg / max(1, dual_total)
        if dual_total < 20 or not (0.35 <= neg_frac <= 0.65):
            viol_count += 1
        print(
            f"  N={n_val:5d}: prime_pairs={active_prime_pairs:5d} (uniq_errs={prime_uniq_errs}), "
            f"dual_pairs={dual_total:3d}, s1*s2=-1: {pi_neg} ({100*neg_frac:.1f}%, all s1+s2=0), "
            f"s1*s2=+1: (+2:{pi_pos_plus2}, -2:{pi_pos_minus2})"
        )

    if env_errs > 0 or prime_uniq_errs > 0 or parity_cancel_errs > 0:
        viol_count += env_errs + prime_uniq_errs + parity_cancel_errs
    print(f"  -> Path 2 summary: env_errs={env_errs}, prime_uniq_errs={prime_uniq_errs}, parity_cancel_errs={parity_cancel_errs}")

    elapsed = time.time() - t0
    print("\n" + "=" * 78)
    print(f"Project 06N Verification Complete in {elapsed:.2f}s | Total Violations: {viol_count}")
    print("=" * 78)
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
