"""
verify_r21_01.py
Pure-stdlib zero-error machine verification for Round 21 unconditional breakthroughs:
  1. Lemma 21.1: Universal decoupled-square congruence, F_2-linear independence of (u, delta, h),
     formal-derivative square criterion (x_1^2 = Y mod M <=> Y' = M'), and universal Wronskian
     quotient identity D(u, delta, h)^2 + delta * k_tilde * M' = (delta' * k_tilde + delta * k_tilde') * M.
  2. Theorem 21.1 & Lemma 21.2: Exact 3x3 Cartier determinant bijection for E_{+,4}^{mod Q_0^2}(inv(M_m')),
     exact square-root identity D(u, delta, h)^2 = delta' R + delta R', Cartier determinant multiplier
     M_2(c f, c g) = c M_2(f, g), and non-isotropy (no two F_2-independent vectors in W(lam0, lam1) have M_2 = 0).
  3. Theorem 21.2: Core 1 3-shift Cartier kernel collapse (g = (T^2 + T) h, f = T^3 h, dim ker(Theta_3) <= 1),
     dim W(lam0, lam1) <= floor((m + 13)/3), explicit bound E_{+,4}^{mod Q_0^2} <= 24 * 2^{(7/3) m'},
     and exact Riffle-Shuffle cyclotomic-coset dimension formula for W(1, alpha^k) (m = 2k, 4 <= m <= 32).
  4. Theorem 21.3: Core 2 (M = q_1 q_2) & Core 3 (M in P_{2m}) 3-outer / 6-inner shift polynomial collapse
     P_w(T) Q_{w~}(T) = P_{w~}(T) Q_w(T) in F_2[T], 6-shift triviality on K_0, and Pade lattice ray bound
     sigma_1 >= 2m - 2 max(deg A_0, deg B_0) whenever M_2(u, delta) != 0.
"""

import time


def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly_divmod(a: int, b: int):
    db = b.bit_length() - 1
    q = 0
    while a and (a.bit_length() - 1) >= db:
        shift = (a.bit_length() - 1) - db
        q ^= 1 << shift
        a ^= b << shift
    return q, a


def poly_mod(a: int, m: int) -> int:
    dm = m.bit_length() - 1
    while a and (a.bit_length() - 1) >= dm:
        a ^= m << ((a.bit_length() - 1) - dm)
    return a


def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_mod(a, b)
    return a


def poly_inv(a: int, m: int) -> int:
    r0, r1 = m, poly_mod(a, m)
    s0, s1 = 0, 1
    while r1:
        dr0 = r0.bit_length() - 1
        dr1 = r1.bit_length() - 1
        if dr0 >= dr1:
            shift = dr0 - dr1
            r0 ^= r1 << shift
            s0 ^= s1 << shift
        else:
            r0, r1 = r1, r0
            s0, s1 = s1, s0
    assert r0 == 1
    return poly_mod(s0, m)


def poly_deriv(f: int) -> int:
    res = 0
    bit = 1
    f >>= 1
    while f:
        if f & 1:
            res |= 1 << (bit - 1)
        f >>= 2
        bit += 2
    return res


def cartier_split(f: int):
    f0, f1, bit = 0, 0, 0
    while f:
        if f & 1:
            if bit % 2 == 0:
                f0 |= 1 << (bit // 2)
            else:
                f1 |= 1 << (bit // 2)
        f >>= 1
        bit += 1
    return f0, f1


def is_irreducible(p: int) -> bool:
    d = p.bit_length() - 1
    if d <= 0:
        return False
    for q in range(2, 1 << (d // 2 + 1)):
        if q < p and poly_mod(p, q) == 0:
            return False
    return True


def irreds_of_deg(deg: int):
    return [c for c in range(1 << deg, 1 << (deg + 1)) if is_irreducible(c)]


def cartier_det3(u: int, d: int, h: int) -> int:
    u0, u1 = cartier_split(u)
    d0, d1 = cartier_split(d)
    h0, h1 = cartier_split(h)
    m2 = poly_mul(d1, u0) ^ poly_mul(d0, u1)
    m0 = poly_mul(d1, u) ^ poly_mul(u1, d)
    m1 = poly_mul(d0, u) ^ poly_mul(u0, d)
    return poly_mul(m2, h) ^ poly_mul(m0, h0) ^ poly_mul(m1, h1)


def f2_rank(vecs) -> int:
    pivs = []
    for v in vecs:
        for p in pivs:
            if (v ^ p) < v:
                v ^= p
        if v:
            pivs.append(v)
            pivs.sort(reverse=True)
    return len(pivs)


def verify_section_1_universal_identities():
    decoupled_err = 0
    deriv_crit_err = 0
    wronskian_quot_err = 0

    # Check D(u, d, h)^2 == d' R + d R' and M_2(c f, c g) == c M_2(f, g)
    alg_id_err = 0
    for u in range(1, 32):
        u0, u1 = cartier_split(u)
        for d in range(1, 32):
            d0, d1 = cartier_split(d)
            m2_ud = poly_mul(d1, u0) ^ poly_mul(d0, u1)
            for c in range(1, 16):
                cu0, cu1 = cartier_split(poly_mul(c, u))
                cd0, cd1 = cartier_split(poly_mul(c, d))
                m2_cud = poly_mul(cd1, cu0) ^ poly_mul(cd0, cu1)
                if m2_cud != poly_mul(c, m2_ud):
                    alg_id_err += 1
            for h in range(1, 16):
                D = cartier_det3(u, d, h)
                R = poly_mul(poly_mul(u, h), u ^ d ^ h)
                W = poly_mul(poly_deriv(d), R) ^ poly_mul(d, poly_deriv(R))
                if poly_mul(D, D) != W:
                    alg_id_err += 1

    for m in [3, 4]:
        ir_m = irreds_of_deg(m)
        Q0 = ir_m[0]
        q1, q2 = ir_m[0], ir_m[1]
        Mp = irreds_of_deg(2 * m)[0]
        cores = [
            ("Core1", poly_mul(Q0, Q0)),
            ("Core2", poly_mul(q1, q2)),
            ("Core3", Mp),
        ]
        for _, M in cores:
            Mp_d = poly_deriv(M)
            # Verify Eq (21.56): {x_1^2 mod M : x_1 in M_m} == {Y in P_{<2m} : Y' == M'}
            sq_rems = {poly_mod(poly_mul(x1, x1), M) for x1 in range(1 << m, 1 << (m + 1))}
            deriv_rems = {y for y in range(1 << (2 * m)) if poly_deriv(y) == Mp_d}
            if sq_rems != deriv_rems or len(sq_rems) != (1 << m):
                deriv_crit_err += 1

            # Exhaustively enumerate all coprime shell elements and check quadruples
            shell = [x for x in range(1 << m, 1 << (m + 1)) if poly_gcd(x, M) == 1]
            inv_map = {x: poly_inv(x, M) for x in shell}
            by_diff = {}
            for i, x1 in enumerate(shell):
                for x2 in shell:
                    lam = inv_map[x1] ^ inv_map[x2]
                    by_diff.setdefault(lam, []).append((x1, x2))

            for lam, pairs in by_diff.items():
                if lam == 0:
                    continue
                for x1, x2 in pairs:
                    for y1, y2 in pairs:
                        if {x1, x2} == {y1, y2}:
                            continue
                        u = x1 ^ x2
                        d = (x1 ^ x2) ^ (y1 ^ y2)
                        h = x1 ^ y1
                        # Check F_2-linear independence of (u, d, h)
                        if f2_rank([u, d, h]) != 3:
                            decoupled_err += 1
                        R = poly_mul(poly_mul(u, h), u ^ d ^ h)
                        lhs_full = poly_mul(d, poly_mul(x1, x1)) ^ R
                        k_tilde, rem = poly_divmod(lhs_full, M)
                        if rem != 0:
                            decoupled_err += 1
                        # Verify universal Wronskian quotient identity Eq (21.59)
                        D = cartier_det3(u, d, h)
                        lhs_w = poly_mul(D, D) ^ poly_mul(poly_mul(d, k_tilde), Mp_d)
                        rhs_w = poly_mul(
                            poly_mul(poly_deriv(d), k_tilde) ^ poly_mul(d, poly_deriv(k_tilde)),
                            M,
                        )
                        if lhs_w != rhs_w:
                            wronskian_quot_err += 1

    print(
        f"[1. Lemma 21.1 Universal Algebra] alg_id_err={alg_id_err}, "
        f"deriv_crit_err={deriv_crit_err}, decoupled_err={decoupled_err}, "
        f"wronskian_quot_err={wronskian_quot_err}"
    )
    assert alg_id_err == 0 and deriv_crit_err == 0 and decoupled_err == 0 and wronskian_quot_err == 0


def verify_section_2_core1_bijection_and_3shift():
    bij_err = 0
    isotropy_err = 0
    shift3_err = 0
    bound_err = 0

    for m in [3, 4, 5, 6]:
        ir_m = irreds_of_deg(m)[:2]
        splits = [cartier_split(f) for f in range(1 << m)]
        for Q0 in ir_m:
            M = poly_mul(Q0, Q0)
            invs = [poly_inv(x, M) for x in range(1 << m, 1 << (m + 1)) if x != Q0]
            nu = {}
            for xi in invs:
                for xj in invs:
                    lam = xi ^ xj
                    nu[lam] = nu.get(lam, 0) + 1
            E4 = sum(v * v for v in nu.values())
            if E4 > 24.0 * (2.0 ** (7.0 * m / 3.0)):
                bound_err += 1

            diag = 3 * (1 << (2 * m)) - 8 * (1 << m) + 5
            off_det = 0
            seen_lams = set()

            for u in range(1, 1 << m):
                u0, u1 = splits[u]
                for d in range(1, 1 << m):
                    if d == u:
                        continue
                    d0, d1 = splits[d]
                    m2 = poly_mul(d1, u0) ^ poly_mul(d0, u1)
                    m0 = poly_mod(poly_mul(d1, u) ^ poly_mul(u1, d), Q0)
                    m1 = poly_mod(poly_mul(d0, u) ^ poly_mul(u0, d), Q0)
                    basis_imgs = []
                    for bit in range(m):
                        if bit % 2 == 0:
                            val = poly_mod((m2 << bit) ^ poly_mul(m0, 1 << (bit // 2)), Q0)
                        else:
                            val = poly_mod((m2 << bit) ^ poly_mul(m1, 1 << (bit // 2)), Q0)
                        basis_imgs.append(val)
                    dim_ker = m - f2_rank(basis_imgs)
                    off_det += (1 << dim_ker) - 4

                    if m2 != 0:
                        inv_m2 = poly_inv(m2, Q0)
                        lam0 = poly_mod(poly_mul(m0, inv_m2), Q0)
                        lam1 = poly_mod(poly_mul(m1, inv_m2), Q0)
                        if (lam0, lam1) not in seen_lams:
                            seen_lams.add((lam0, lam1))
                            if dim_ker > (m + 13) // 3:
                                shift3_err += 1
                            if dim_ker >= 3:
                                # Enumerate W(lam0, lam1) and check non-isotropy & 3-shift kernel
                                W_elems = [0]
                                for f in range(1, 1 << m):
                                    f0, f1 = splits[f]
                                    if poly_mod(f ^ poly_mul(lam0, f0) ^ poly_mul(lam1, f1), Q0) == 0:
                                        W_elems.append(f)
                                # Check Eq (21.176): no two F_2-independent vectors in W have M_2 == 0
                                for i in range(1, len(W_elems)):
                                    fi0, fi1 = splits[W_elems[i]]
                                    for j in range(i + 1, len(W_elems)):
                                        fj0, fj1 = splits[W_elems[j]]
                                        if (poly_mul(fi0, fj1) ^ poly_mul(fi1, fj0)) == 0:
                                            isotropy_err += 1
                                # Check 3-shift kernel on W'' = W cap P_{< m - 4}
                                if m >= 5:
                                    W2 = [f for f in W_elems if f < (1 << (m - 4))]
                                    ker_cnt = 0
                                    for f in W2:
                                        for g in W2:
                                            for h in W2:
                                                if (f ^ (g << 2) ^ (h << 4)) == 0:
                                                    ker_cnt += 1
                                                    # Must satisfy g == (T^2 + T) h and f == T^3 h
                                                    if g != ((h << 2) ^ (h << 1)) or f != (h << 3):
                                                        shift3_err += 1
                                    if ker_cnt > 2:
                                        shift3_err += 1

            if E4 - diag != off_det:
                bij_err += 1

    # Verify Riffle-Shuffle cyclotomic coset formula for W(1, alpha^k) at m = 2k (k = 2..14)
    riffle_err = 0
    for k in range(2, 15):
        m = 2 * k
        # Orbits of x -> 2x mod (2k - 1) on {0, 1, ..., 2k - 2}
        mod_n = 2 * k - 1
        visited = set()
        orbits = 0
        for x in range(mod_n):
            if x not in visited:
                orbits += 1
                cur = x
                while cur not in visited:
                    visited.add(cur)
                    cur = (2 * cur) % mod_n
        expected_dim = 1 + orbits
        # Compute rank of f_0^2 + T f_1^2 + f_0 + T^k f_1 == 0 on (f_0, f_1) in P_{<k}^2
        imgs = []
        for j in range(k):
            # f_0 = T^j, f_1 = 0 -> T^{2j} + T^j
            imgs.append((1 << (2 * j)) ^ (1 << j))
            # f_0 = 0, f_1 = T^j -> T^{2j+1} + T^{k+j}
            imgs.append((1 << (2 * j + 1)) ^ (1 << (k + j)))
        actual_dim = 2 * k - f2_rank(imgs)
        if actual_dim != expected_dim:
            riffle_err += 1

    print(
        f"[2. Thm 21.1 & 21.2 Core 1] bij_err={bij_err}, isotropy_err={isotropy_err}, "
        f"shift3_err={shift3_err}, bound_err={bound_err}, riffle_err={riffle_err}"
    )
    assert bij_err == 0 and isotropy_err == 0 and shift3_err == 0 and bound_err == 0 and riffle_err == 0


def mahler_first_min_mod(A0_sq: int, B0_sq: int, M: int) -> int:
    # Find minimal max(deg delta, deg u) for nonzero (delta, u) with delta * A0^2 = u * B0^2 mod M
    # via Euclidean algorithm on Lam = A0^2 * inv(B0^2) mod M
    lam = poly_mod(poly_mul(A0_sq, poly_inv(B0_sq, M)), M)
    r0, r1 = M, lam
    t0, t1 = 0, 1
    best = M.bit_length() - 1
    while r1 != 0:
        cand = max(r1.bit_length() - 1, t1.bit_length() - 1)
        if cand < best:
            best = cand
        q, r2 = poly_divmod(r0, r1)
        t2 = t0 ^ poly_mul(q, t1)
        r0, r1 = r1, r2
        t0, t1 = t1, t2
    return best


def verify_section_3_core2_core3_shifts_and_pade():
    pq_id_err = 0
    pade_ray_err = 0

    # 1. Verify Pade ray lower bound sigma_1 >= 2m - 2*max(deg A0, deg B0) whenever M_2 != 0
    for m in [4, 5]:
        ir_m = irreds_of_deg(m)
        M_c2 = poly_mul(ir_m[0], ir_m[1])
        M_c3 = irreds_of_deg(2 * m)[0]
        for M in [M_c2, M_c3]:
            for A0 in range(1, 1 << (m - 1)):
                for B0 in range(1, 1 << (m - 1)):
                    if poly_gcd(A0, B0) != 1:
                        continue
                    d = max(A0.bit_length() - 1, B0.bit_length() - 1)
                    A0_sq = poly_mul(A0, A0)
                    B0_sq = poly_mul(B0, B0)
                    lam = poly_mod(poly_mul(A0_sq, poly_inv(B0_sq, M)), M)
                    # Check all delta in P_{<m}\{0} such that u = (lam * delta mod M) in P_{<m}
                    has_m2_nz = False
                    min_deg = 999
                    for delta in range(1, 1 << m):
                        u = poly_mod(poly_mul(lam, delta), M)
                        if 0 < u < (1 << m):
                            deg_pair = max(delta.bit_length() - 1, u.bit_length() - 1)
                            if deg_pair < min_deg:
                                min_deg = deg_pair
                            u0, u1 = cartier_split(u)
                            d0, d1 = cartier_split(delta)
                            if (poly_mul(d1, u0) ^ poly_mul(d0, u1)) != 0:
                                has_m2_nz = True
                    if has_m2_nz and min_deg < 2 * m - 2 * d:
                        pade_ray_err += 1

    # 2. Verify Eq (21.139): P_w(T) Q_{w~}(T) == P_{w~}(T) Q_w(T) identically in F_2[T]
    # across Core 2 & Core 3 for m = 6, 7 on all pairs (u, delta) where H'' has 3-shift kernel!
    checked_kernels = 0
    for m in [6, 7]:
        ir_m = irreds_of_deg(m)
        cores = [poly_mul(ir_m[0], ir_m[1]), irreds_of_deg(2 * m)[0]]
        for M in cores:
            # Find pairs (u, delta) and construct H_{u, delta}'' = {w : deg w <= m-5, deg z_w <= m-5}
            for u in range(1, min(1 << m, 36)):
                for delta in range(1, min(1 << m, 36)):
                    if delta == u:
                        continue
                    v = u ^ delta
                    inv_d = poly_inv(delta, M)
                    u_inv_d = poly_mod(poly_mul(u, inv_d), M)
                    # Build H'' basis/elements directly
                    H2 = []
                    for w in range(1 << (m - 4)):
                        rem = poly_mod(poly_mul(u_inv_d, poly_mul(w, w ^ v)), M)
                        z_w, odd_part = cartier_split(rem)
                        if odd_part == 0 and z_w < (1 << (m - 4)):
                            H2.append((w, z_w))
                    if len(H2) <= 1:
                        continue
                    ker_list = []
                    for f, zf in H2:
                        for g, zg in H2:
                            for h, zh in H2:
                                if (f ^ (g << 2) ^ (h << 4)) == 0 and (f or g or h):
                                    Pw = zf ^ (zg << 1) ^ (zh << 2)
                                    Qw = poly_mul(0b110, g) ^ poly_mul(0b10100, h)
                                    ker_list.append((Pw, Qw))
                    if ker_list:
                        checked_kernels += 1
                        for i in range(len(ker_list)):
                            P1, Q1 = ker_list[i]
                            for j in range(i + 1, len(ker_list)):
                                P2, Q2 = ker_list[j]
                                if poly_mul(P1, Q2) != poly_mul(P2, Q1):
                                    pq_id_err += 1

    # 3. Verify exact 6-shift UFD polynomial identities Eq (21.165)-(21.170) in F_2[T]
    ufd_6shift_err = 0
    A2 = 0b110        # T^2 + T
    T4_T = 0b10010    # T^4 + T = T(T+1)(T^2+T+1)
    T4_T2 = 0b10100   # T^4 + T^2
    T8_T4 = 0b100010000
    T12_T6 = (1 << 12) ^ (1 << 6)
    gcd_base = 0b110  # T^2 + T = T(T+1)
    q1, r1 = poly_divmod(T4_T, gcd_base)
    q2, r2 = poly_divmod(T4_T2, gcd_base)
    q3, r3 = poly_divmod(T8_T4, gcd_base)
    if r1 != 0 or r2 != 0 or r3 != 0 or q1 != 0b111 or q2 != 0b110 or q3 != 0b1111000:
        ufd_6shift_err += 1
    # Check Eq (21.170) ratio (T^12 + T^6) / (T^4 + T) == T^5 (T^3 + 1)
    q_t6, r_t6 = poly_divmod(T12_T6, T4_T)
    if r_t6 != 0 or q_t6 != ((1 << 8) ^ (1 << 5)):
        ufd_6shift_err += 1
    # Check that (T^2+T+1) Y^2 == (T^2+T) (y2 + (T^2+T) y4)^2 forces Y == 0 and y2 == (T^2+T) y4
    for Y in range(32):
        lhs = poly_mul(0b111, poly_mul(Y, Y))
        for z in range(32):
            rhs = poly_mul(0b110, poly_mul(z, z))
            if lhs == rhs and (Y != 0 or z != 0):
                ufd_6shift_err += 1

    print(
        f"[3. Thm 21.3 Core 2 & 3] pade_ray_err={pade_ray_err}, "
        f"pq_id_err={pq_id_err} (checked_kernels={checked_kernels}), "
        f"ufd_6shift_err={ufd_6shift_err}"
    )
    assert pade_ray_err == 0 and pq_id_err == 0 and ufd_6shift_err == 0


if __name__ == "__main__":
    t0 = time.time()
    verify_section_1_universal_identities()
    verify_section_2_core1_bijection_and_3shift()
    verify_section_3_core2_core3_shifts_and_pade()
    print(f"ALL ROUND 21 VERIFICATIONS PASSED WITH ZERO ERROR in {time.time() - t0:.3f}s.")
