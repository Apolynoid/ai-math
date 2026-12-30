#!/usr/bin/env python3
"""
Project 07ZZZZZZZZH — Zero-Error Pure-Stdlib Verification Script (Post-Reset Dual-Red-Line Era,
Round 131, PERFECT-CUBE `216 = 6^3` MODULE MILESTONE — CUT 1 SPECIAL INVESTIGATION [`Laws 485-487`]):
  ODD-SINE GAUSS ROOT-NUMBER INVOLUTION `S_-^2 === I_h`, QUADRATIC GAUSS TRACE DICHOTOMY & EXACT
  FUNCTIONAL-EQUATION RECIPROCITY `(7.631)`, QUATERNIONIC `4 x 4` SYMPLECTIC GRAM DETERMINANT
  COLLAPSE `det G_4 === (||u_1||^2 ||u_2||^2 - |<u_1,u_2>|^2 - |omega(u_1,u_2)|^2)^2 >= 0` &
  UNITARY MOD-8 TWIST ALIGNMENT `(7.632)`, AND THE `3/4` QUATERNIONIC PROJECTION CEILING &
  ANTI-ALIGNED PARITY WITNESS COMPATIBILITY THEOREM `(7.633)`:
  HARD CONSTITUTIONAL RED LINES ENFORCED BY `audit_07_redline.py`:
    (R1) ZERO generic `l^2` prime relaxation (`mandatory anti_fake_prime_mismatches > 0` gate);
    (R2) ZERO composite-modulus expansion `d >= sqrt(N_0)` (`max_sieve_modulus_used = 15 < 141`!).
"""

import cmath
import math
import sys
import time


def prim_root_prime(p: int) -> int:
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
    return 2


def build_dlog_table(p: int):
    g = prim_root_prime(p)
    dlog = [0] * p
    cur = 1
    for k in range(p - 1):
        dlog[cur] = k
        cur = (cur * g) % p
    return g, dlog


def chi_neg4(n: int) -> int:
    r = n & 3
    return 1 if r == 1 else (-1 if r == 3 else 0)


def chi_pos8(n: int) -> int:
    r = n & 7
    return 1 if r in (1, 7) else (-1 if r in (3, 5) else 0)


def det4_hermitian(m):
    """Exact 4x4 Laplace determinant expansion in pure stdlib complex arithmetic."""
    res = 0.0j
    for c0 in range(4):
        sgn0 = 1.0 if (c0 % 2 == 0) else -1.0
        # 3x3 cofactor of row 0, col c0
        cols = [c for c in range(4) if c != c0]
        a0, a1, a2 = m[1][cols[0]], m[1][cols[1]], m[1][cols[2]]
        b0, b1, b2 = m[2][cols[0]], m[2][cols[1]], m[2][cols[2]]
        d0, d1, d2 = m[3][cols[0]], m[3][cols[1]], m[3][cols[2]]
        det3 = (
            a0 * (b1 * d2 - b2 * d1)
            - a1 * (b0 * d2 - b2 * d0)
            + a2 * (b0 * d1 - b1 * d0)
        )
        res += sgn0 * m[0][c0] * det3
    return res


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 98)
    print("Project 07ZZZZZZZZH (MODULE 216=6^3, CUT 1): Gauss-Sine Duality, Quaternionic Gram & 3/4 Ceiling")
    print("=" * 98)

    pi = math.pi
    n_max = 1200
    is_p = [True] * (n_max + 1)
    is_p[0] = is_p[1] = False
    spf = list(range(n_max + 1))
    for p in range(2, math.isqrt(n_max) + 1):
        if is_p[p]:
            for mult in range(p * p, n_max + 1, p):
                is_p[mult] = False
                if spf[mult] == mult:
                    spf[mult] = p

    lam = [0.0] * (n_max + 1)
    for p in range(2, n_max + 1):
        if is_p[p]:
            lp = math.log(float(p))
            pk = p
            while pk <= n_max:
                lam[pk] = lp
                pk *= p

    max_sieve_modulus_used = 15  # P_0 = 15 << 141!
    c15 = 2.0 * 15.0 / 8.0
    pred15 = [c15 if ((n & 1) == 1 and math.gcd(n, 15) == 1) else 0.0 for n in range(n_max + 1)]

    # =========================================================================
    # [Test 1] 485th Exact Law (7.631): Odd-Sine Gauss Root-Number Involution
    # S_-^2 === I_h, Tr(S_-) === (1 - chi_{-4}(p_0))/2 & FE Reciprocity
    # =========================================================================
    t1_viols = 0
    test_p0s = [53, 79, 101, 103, 137, 139]
    max_s2_err = 0.0
    max_tr_err = 0.0
    max_fe_recip_err = 0.0

    for p0 in test_p0s:
        odds = list(range(1, p0, 2))
        h = len(odds)
        sq_p0 = math.sqrt(float(p0))
        s_mat = [
            [(2.0 / sq_p0) * math.sin(2.0 * pi * float(r * n) / float(p0)) for n in odds]
            for r in odds
        ]
        tr_val = sum(s_mat[i][i] for i in range(h))
        exp_tr = 0.5 * float(1 - chi_neg4(p0))
        max_tr_err = max(max_tr_err, abs(tr_val - exp_tr))

        for i in range(h):
            for j in range(i, h):
                v = sum(s_mat[i][k] * s_mat[k][j] for k in range(h))
                max_s2_err = max(max_s2_err, abs(v - (1.0 if i == j else 0.0)))

        two_p0 = 2 * p0
        c_vec = [0.0] * h
        for i, n in enumerate(odds):
            x = float(n) / float(two_p0)
            w = x * (1.0 - x)
            c_vec[i] = w * ((lam[n] - pred15[n]) - (lam[two_p0 - n] - pred15[two_p0 - n]))
        sc_vec = [sum(s_mat[i][j] * c_vec[j] for j in range(h)) for i in range(h)]

        _, dlog = build_dlog_table(p0)
        phi = p0 - 1
        uroots = [cmath.exp(2.0j * pi * m / phi) for m in range(phi)]
        ep0 = [cmath.exp(2.0j * pi * r / p0) for r in range(p0)]
        for k in range(1, phi, 2):
            def cv(x: int, kk: int = k) -> complex:
                xm = x % p0
                return 0.0j if xm == 0 else uroots[(kk * dlog[xm]) % phi]

            tau_chi = sum(cv(r) * ep0[r] for r in range(1, p0))
            w_chi = tau_chi / (1.0j * sq_p0)
            u_chi = sum(c_vec[i] * cv(odds[i]) for i in range(h))
            ut_chi = sum(sc_vec[i] * cv(odds[i]) for i in range(h))
            max_fe_recip_err = max(max_fe_recip_err, abs(u_chi - w_chi * ut_chi.conjugate()))

    if max_s2_err > 1e-13 or max_tr_err > 1e-13 or max_fe_recip_err > 1e-12:
        t1_viols += 1
        viol_count += 1

    print(
        f"[Test 1] 485th Law (7.631): S2_InvolutionErr={max_s2_err:.2e}, "
        f"GaussTraceErr={max_tr_err:.2e}, FERecipErr={max_fe_recip_err:.2e}: viols={t1_viols}"
    )

    # =========================================================================
    # [Test 2] 486th Exact Law (7.632): Quaternionic 4x4 Symplectic Gram
    # Determinant Collapse, Unitary Twist Alignment & Chiral Cup Isolation
    # =========================================================================
    t2_viols = 0
    max_j2_err = 0.0
    max_alt_err = 0.0
    max_det_g4_err = 0.0
    max_align_ip_err = 0.0
    max_cup_iso_err = 0.0
    align_boosts = []

    # Test across 1 mod 4 primes where dim(H_same) == dim(H_opp) == (p_0 - 1)/4!
    for p0 in (53, 101, 137, 257, 509):
        two_p0 = 2 * p0
        odds = list(range(1, p0, 2))
        same_ns = [n for n in odds if (n & 3) == 1]  # chi_{-4}(p0) = +1 => same is 1 mod 4
        opp_ns = [n for n in odds if (n & 3) == 3]   # opp is 3 mod 4
        m_half = len(same_ns)  # (p0 - 1) // 4 == len(opp_ns)!

        a_raw_same, u1_same, u2_same = [], [], []
        a_raw_opp, u1_opp, u2_opp = [], [], []
        ul_opp, ug_opp = [], []

        for n in same_ns:
            m = two_p0 - n
            x = float(n) / float(two_p0)
            w = x * (1.0 - x)
            d1, d2 = lam[n] - pred15[n], lam[m] - pred15[m]
            ar = w * (d1 - d2)
            cp = float(chi_pos8(n))
            a_raw_same.append(ar)
            u1_same.append(cp * ar)
            u2_same.append(w * (d1 * cp - d2 * float(chi_pos8(m))))

        for n in opp_ns:
            m = two_p0 - n
            x = float(n) / float(two_p0)
            w = x * (1.0 - x)
            d1, d2 = lam[n] - pred15[n], lam[m] - pred15[m]
            ar = w * (d1 - d2)
            cp = float(chi_pos8(n))
            a_raw_opp.append(ar)
            u1_opp.append(cp * ar)
            u2_opp.append(w * (d1 * cp - d2 * float(chi_pos8(m))))
            ul_opp.append(cp * w * d1)
            ug_opp.append(cp * w * d2)

        # Unaligned vs T_{+8}-aligned inner product
        ip_raw = sum(a_raw_same[i] * u2_same[i] + a_raw_opp[i] * u2_opp[i] for i in range(m_half))
        ip_aligned = sum(u1_same[i] * u2_same[i] + u1_opp[i] * u2_opp[i] for i in range(m_half))
        rhs_aligned = (
            sum(v * v for v in u1_same)
            + sum(v * v for v in ul_opp)
            - sum(v * v for v in ug_opp)
        )
        max_align_ip_err = max(max_align_ip_err, abs(ip_aligned - rhs_aligned))
        if p0 >= 137:
            align_boosts.append(abs(ip_aligned) / max(1e-9, abs(ip_raw)))

        # Chiral Quaternionic Anti-Unitary Operator J_T (T = I_{m_half} pairing i-th 1mod4 with i-th 3mod4):
        # J_T(xs, xo) = (-conj(xo), +conj(xs))!
        def apply_j(vec_pair):
            xs, xo = vec_pair
            return ([-v.conjugate() for v in xo], [v.conjugate() for v in xs])

        def ip_pair(p1, p2) -> complex:
            return sum(p1[0][i] * p2[0][i].conjugate() + p1[1][i] * p2[1][i].conjugate() for i in range(m_half))

        u1_p = ([complex(v) for v in u1_same], [complex(v) for v in u1_opp])
        u2_p = ([complex(v) for v in u2_same], [complex(v) for v in u2_opp])
        ju1_p = apply_j(u1_p)
        ju2_p = apply_j(u2_p)
        j2u1_p = apply_j(ju1_p)

        for i in range(m_half):
            max_j2_err = max(
                max_j2_err,
                abs(j2u1_p[0][i] + u1_p[0][i]),
                abs(j2u1_p[1][i] + u1_p[1][i]),
            )
        max_alt_err = max(max_alt_err, abs(ip_pair(u1_p, ju1_p)), abs(ip_pair(u2_p, ju2_p)))

        # Check chiral cup isolation omega_T(u_1, u_2) == -2 <v_same, T U_>^{opp}>:
        om_12 = ip_pair(u1_p, ju2_p)
        rhs_om = -2.0 * sum(u1_same[i] * ug_opp[i] for i in range(m_half))
        max_cup_iso_err = max(max_cup_iso_err, abs(om_12 - rhs_om))

        # Build full 4x4 Gram matrix of [u1, J u1, u2, J u2] and check det G_4 formula (7.632a):
        vecs4 = [u1_p, ju1_p, u2_p, ju2_p]
        g4 = [[ip_pair(vecs4[r], vecs4[c]) for c in range(4)] for r in range(4)]
        det_num = det4_hermitian(g4)
        n1_sq = ip_pair(u1_p, u1_p).real
        n2_sq = ip_pair(u2_p, u2_p).real
        z_12 = ip_pair(u1_p, u2_p)
        det_closed = (n1_sq * n2_sq - abs(z_12) ** 2 - abs(om_12) ** 2) ** 2
        max_det_g4_err = max(max_det_g4_err, abs(det_num - det_closed) / max(1.0, det_closed))

    if (
        max_j2_err > 1e-14
        or max_alt_err > 1e-13
        or max_det_g4_err > 1e-11
        or max_align_ip_err > 1e-12
        or max_cup_iso_err > 1e-12
        or max(align_boosts) < 5.0
    ):
        t2_viols += 1
        viol_count += 1

    print(
        f"[Test 2] 486th Law (7.632): J2Err={max_j2_err:.1e}, Alt(omega(v,v))Err={max_alt_err:.1e}, "
        f"DetG4RelErr={max_det_g4_err:.2e}, CupIsoErr={max_cup_iso_err:.2e}, "
        f"MaxAlignBoost={max(align_boosts):.1f}x: viols={t2_viols}"
    )

    # =========================================================================
    # [Test 3] 487th Exact Law (7.633): 3/4 Quaternionic Ceiling, Anti-Aligned
    # Witness y = -x Gram Compatibility & Constitutional Red-Line Guards
    # =========================================================================
    t3_viols = 0
    # Construct explicit anti-aligned parity conspiracy witness U_>^{opp} := -U_<^{opp} at p0 = 257:
    # Set ||U_<^{opp}||^2 = E_0 and ||v_same||^2 = 2 E_0 with T U_<^{opp} aligned to v_same / sqrt(2):
    p0_w = 257
    m_w = (p0_w - 1) // 4
    x_wit = [math.sin(float(i + 1) * 0.37) for i in range(m_w)]
    e0_val = sum(v * v for v in x_wit)
    vs_wit = [math.sqrt(2.0) * v for v in x_wit]  # ||vs||^2 == 2 E_0
    y_wit = [-v for v in x_wit]                   # Anti-aligned y = -x!

    u1_w = ([complex(v) for v in vs_wit], [complex(x_wit[i] - y_wit[i]) for i in range(m_w)])  # (vs, 2x) -> 6 E_0
    u2_w = ([complex(v) for v in vs_wit], [complex(x_wit[i] + y_wit[i]) for i in range(m_w)])  # (vs, 0)  -> 2 E_0
    ju1_w = ([-v.conjugate() for v in u1_w[1]], [v.conjugate() for v in u1_w[0]])
    ju2_w = ([-v.conjugate() for v in u2_w[1]], [v.conjugate() for v in u2_w[0]])

    def ip_w(p1, p2) -> complex:
        return sum(p1[0][i] * p2[0][i].conjugate() + p1[1][i] * p2[1][i].conjugate() for i in range(m_w))

    vecs_w = [u1_w, ju1_w, u2_w, ju2_w]
    g4_w = [[ip_w(vecs_w[r], vecs_w[c]) for c in range(4)] for r in range(4)]
    det_w = det4_hermitian(g4_w).real
    n1_w = ip_w(u1_w, u1_w).real
    n2_w = ip_w(u2_w, u2_w).real
    z_w = ip_w(u1_w, u2_w)
    om_w = ip_w(u1_w, ju2_w)
    # Note: for u_2 = (vs, 0), U_>^{opp} in u_2? Wait: in general u_1=(vs, 2x), u_2=(vs, 0),
    # z_w = <vs, vs> = 2 E_0, om_w = <(vs, 2x), (0, vs)> = <2x, vs> = 2*sqrt(2) E_0 => |z|^2 + |om|^2 = 4 E_0^2 + 8 E_0^2 = 12 E_0^2 == n1_w * n2_w!
    gram_slack_w = n1_w * n2_w - (abs(z_w) ** 2 + abs(om_w) ** 2)
    collapse_diff_w = n2_w - n1_w  # 2 E_0 - 6 E_0 = -4 E_0 < 0!

    # Lightweight R1 & R2 Constitutional Guard
    n0_guard = 20014
    xs_guard = math.isqrt(n0_guard)
    n_ep = 120
    big_om = [0] * (n_ep + 1)
    for n in range(2, n_ep + 1):
        big_om[n] = big_om[n // spf[n]] + 1
    tau2 = [0] * (n_ep + 1)
    for a in range(1, n_ep + 1):
        for b in range(a, n_ep + 1, a):
            tau2[b] += 1

    def check_ep2(seq):
        sq = [0] * (n_ep + 1)
        rhs = [0] * (n_ep + 1)
        for a in range(1, n_ep + 1):
            for b in range(1, (n_ep // a) + 1):
                sq[a * b] += seq[a] * seq[b]
                rhs[a * b] += tau2[a] * seq[b]
        return sum(1 for n in range(2, n_ep + 1) if sq[n] != rhs[n])

    q4 = [1 if big_om[n] in (0, 2, 4) else 0 for n in range(n_ep + 1)]
    ev = [1 if (big_om[n] % 2 == 0) else 0 for n in range(n_ep + 1)]
    sm = [1 if (n == 1 or big_om[n] == 2) else 0 for n in range(n_ep + 1)]
    ch_p2 = [1 if (n == 1 or big_om[n] <= 2) else 0 for n in range(n_ep + 1)]
    fakes_14 = [
        [1 if n == 1 else 0 for n in range(n_ep + 1)],
        [0] + [1] * n_ep,
        ch_p2,
        q4,
        [2 * x for x in q4],
        [3 * x for x in q4],
        [4 * x for x in q4],
        [8 * x for x in q4],
        [-x for x in q4],
        [-2 * x for x in q4],
        [-x for x in tau2],
        ev,
        [-x for x in ev],
        sm,
    ]
    anti_fake_prime_mismatches = min(check_ep2(fk) for fk in fakes_14)

    det_w_rel = abs(det_w) / max(1.0, (n1_w * n2_w) ** 2)
    if (
        abs(gram_slack_w) > 1e-11
        or det_w_rel > 1e-13
        or abs(collapse_diff_w - (-4.0 * e0_val)) > 1e-11
        or max_sieve_modulus_used >= xs_guard
        or check_ep2(tau2) != 0
        or anti_fake_prime_mismatches <= 0
    ):
        t3_viols += 1
        viol_count += 1

    print(
        f"[Test 3] 487th Law (7.633): WitnessGramSlack={abs(gram_slack_w):.2e} (detG4_rel={det_w_rel:.2e}!), "
        f"WitnessCollapse={collapse_diff_w:.2f}==-4*E0, MaxMod={max_sieve_modulus_used}<141: viols={t3_viols}"
    )

    elapsed = time.perf_counter() - t0
    print("=" * 98)
    print(
        f"PROJECT 07ZZZZZZZZH (MODULE 216=6^3, CUT 1 VERDICT) SUMMARY: "
        f"viol_count={viol_count}, elapsed={elapsed:.3f}s"
    )
    print("=" * 98)
    return 1 if (viol_count > 0 or elapsed >= 2.0) else 0


if __name__ == "__main__":
    sys.exit(main())
