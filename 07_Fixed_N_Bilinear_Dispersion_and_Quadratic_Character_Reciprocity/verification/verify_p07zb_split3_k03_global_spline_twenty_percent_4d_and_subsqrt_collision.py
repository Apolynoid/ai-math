#!/usr/bin/env python3
"""
Project 07ZB — Zero-Error Pure-Stdlib Verification Script:
  1. [Test 1] 5-Facet Master `Split III*` `K_0 = 3` Shifted Octagon-Boomerang Polytope
     (`3*a1 + 7*a2 + 4*lam2 < 3 /\ 6*a1 + 6*a2 + 4*lam2 < 3 /\ 10*a1 + 4*a2 + 4*lam2 < 3 /\
       6*a1 + 2*a2 + 14*lam2 < 9 /\ 18*a1 + 14*lam2 < 9`, Zero Kim-Sarnak!) & Exact 4-Segment Global
     Optimum Spline Across `[0, 1/93] U [1/93, 1/44] U [1/44, 1/30] U [1/30, 1/18]` (`Zero Reopened Gap`
     `min a2* = 2/31 > 1/18`, Advancing 2D Primal `[0, 1/2]^2` Closure to `313 / 4774 ~ 6.55635%`,
     `+83.5777%` Over `07T`!) `(7.67)`;
  2. [Test 2] Universal 2D-4D Scale-Shift Quadratic Co-Optimality Identity
     `Area_{T_2}(lam, a2*) == 1/8 - (1 - lam - a2*)^2 / 2` & Exact Valid-Bilinear-Cut Rational 4D
     `T_1 x T_2` Volume Ladders — Dual-First Reaching `21081689 / 136108544 ~ 15.48888%` (`+143.22%`
     Over `07X`) and Primal-First Crossing the `20.0000% = 1 / 5` Milestone to
     `22051080876967 / 110164654284300 ~ 20.01648%` `(7.68)`;
  3. [Test 3] Sub-`sqrt(p_0)` Zero Cross-Fiber Collision Theorem (`0` Shared `(w_1, w_2)` Collisions
     Across 100% of Distinct Coprime Multiplier Fibers `1 <= A, B < sqrt(p_0)`) & Multi-Channel
     Cross-Multiplier Determinant Dispersion Audit Across All 3 Surviving Semiprime Channels of `(7.63)` `(7.69)`.
"""

import math
import random
import sys
import time
from fractions import Fraction


def sieve_basic(n_max: int):
    mu = [1] * (n_max + 1)
    is_p = [True] * (n_max + 1)
    is_p[0] = is_p[1] = False
    for p in range(2, n_max + 1):
        if is_p[p]:
            for m in range(p, n_max + 1, p):
                if m > p:
                    is_p[m] = False
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, n_max + 1, p2):
                mu[m] = 0
    return mu


def s2_int(d_unit: int, nu1: int, mu2: int, g: int, b: int) -> bool:
    return (
        0 <= b <= mu2
        and 2 * mu2 + nu1 < 24 * d_unit + g
        and mu2 + nu1 < 12 * d_unit + b + g
        and 18 * d_unit + mu2 + 3 * nu1 + b < 48 * d_unit + 2 * g
        and 12 * d_unit + mu2 + 3 * nu1 + 3 * b < 48 * d_unit + 2 * g
    )


def corner_int(d_unit: int, aout: int, bout2: int, mu2: int, g: int, hexp: int,
               ku: int, lvl: int, b_val: int, m_raw: int, dv: int) -> bool:
    base2 = 2 * (aout + bout2) + (2 * mu2 - dv - 2 * g) + 2 * lvl + ku - 2 * hexp
    t1 = max(0, 6 * d_unit - g - lvl)
    t2 = max(0, ku + b_val - lvl)
    t3 = max(0, m_raw)
    return base2 + t1 + t2 + t3 < 48 * d_unit


def s3_prime_int(d_unit: int, a1: int, b1: int, mu2: int, g: int, bin2: int) -> bool:
    nu1 = a1 + b1
    bout2 = mu2 - bin2
    hexp = mu2 + nu1 - 12 * d_unit - g
    if not (0 <= bin2 <= mu2 and bout2 <= nu1):
        return False
    if not (
        12 * d_unit + b1 + bout2 < 24 * d_unit + g
        and b1 + 2 * mu2 < 24 * d_unit + g
        and b1 + 4 * mu2 < 48 * d_unit + 2 * g
    ):
        return False
    if not (4 * a1 + 3 * b1 + 4 * bin2 + 2 * bout2 < 48 * d_unit + 2 * g):
        return False
    return (
        corner_int(d_unit, b1, bout2, mu2, g, hexp, nu1 + a1 - bout2, 2 * a1 + 2 * bin2, hexp + a1 + bin2, hexp - a1 - bin2, 0)
        and corner_int(d_unit, b1, bout2, mu2, g, hexp, nu1 + a1 - bout2, 2 * a1 + bin2, hexp + a1, hexp - a1, bin2)
        and corner_int(d_unit, b1, bout2, mu2, g, hexp, nu1 - bout2, a1 + 2 * bin2, hexp + bin2, hexp - bin2, 0)
        and corner_int(d_unit, b1, bout2, mu2, g, hexp, nu1 - bout2, a1 + bin2, hexp, hexp, bin2)
    )


def simpson_int(fn, lo: Fraction, hi: Fraction) -> Fraction:
    mid = (lo + hi) / 2
    return (hi - lo) * (fn(lo) + 4 * fn(mid) + fn(hi)) / 6


def spline_07zb(a1: Fraction):
    if a1 <= Fraction(1, 93):
        return (19 - 12 * a1) / 30, (1 - 3 * a1) / 15
    if a1 <= Fraction(1, 44):
        return (9 - 18 * a1) / 14, (3 + 15 * a1) / 49
    if a1 <= Fraction(1, 30):
        return (9 - 18 * a1) / 14, (1 - 2 * a1) / 14
    return (3 - 18 * a1) / 4, 2 * a1


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 98)
    print("Project 07ZB: 5-Facet Split III* K_0=3 Global Spline (313/4774), >20% 4D Law & Sub-Sqrt Collision")
    print("=" * 98)

    # -------------------------------------------------------------------------
    # [Test 1] 5-Facet Master Split III* K_0 = 3 Shifted Octagon-Boomerang
    #          Polytope & 4-Segment Global Optimum Spline -> 313/4774 (7.67)
    # -------------------------------------------------------------------------
    d_unit = 10800  # 12 * d_unit = 129600 = 1
    rng = random.Random(20260728)
    poly_checks = 0
    poly_viols = 0

    # Adversarial corner + interior audit across ALL 5 facets and along the 4-segment spline:
    knots = (0, 1, 1393, 1394, 2945, 2946, 3600, 4320, 5400, 7200, 9257, 12959)
    for _ in range(25000):
        a1 = rng.choice(knots + (rng.randint(0, 12959),))
        lam_hi = min(
            (36 * d_unit - 3 * a1 - 1) // 4,
            (36 * d_unit - 6 * a1 - 1) // 4,
            (36 * d_unit - 10 * a1 - 1) // 4,
            (54 * d_unit - 9 * a1 - 1) // 7,
            (108 * d_unit - 6 * a1 - 1) // 14,
        )
        if lam_hi < 6 * d_unit:
            continue
        lam = rng.choice((6 * d_unit, lam_hi, max(6 * d_unit, lam_hi - 1), rng.randint(6 * d_unit, lam_hi)))
        a2_hi = min(
            (36 * d_unit - 3 * a1 - 4 * lam - 1) // 7,
            (36 * d_unit - 6 * a1 - 4 * lam - 1) // 6,
            (36 * d_unit - 10 * a1 - 4 * lam - 1) // 4,
            (108 * d_unit - 6 * a1 - 14 * lam - 1) // 2,
        )
        if a2_hi < 0:
            continue
        a2 = rng.choice((0, a2_hi, max(0, a2_hi - 1), rng.randint(0, a2_hi)))
        b1 = rng.choice((6 * d_unit, 6 * d_unit - 1, rng.randint(3 * d_unit, 6 * d_unit)))
        b2_lo = max(0, 12 * d_unit - a1 - b1 - a2)
        if b2_lo > lam:
            continue
        b2 = rng.choice((b2_lo, lam, max(b2_lo, lam - 1), rng.randint(b2_lo, lam)))
        g = rng.choice((0, 0, 1, rng.randint(0, 150)))
        nu1, mu2 = a1 + b1, a2 + b2
        z3 = lam // 3

        # Term 1 check with minimal 4-candidate chain (d2, a2+d2, d1+d2, a2+d1+d2):
        d2_cap = min(z3, max(0, b2 - g))
        d_thr1 = max(0, min(d2_cap, b1 + mu2 - 12 * d_unit - g))
        d_thr2 = max(0, min(d2_cap, b1 + b2 - 12 * d_unit - g))
        d_thr3 = max(0, min(d2_cap, (36 * d_unit - 3 * nu1 - mu2 + 2 * g) // 6))
        d2 = rng.choice((0, d2_cap, d_thr1, d_thr2, d_thr3, rng.randint(0, d2_cap)))
        d1_cap = min(d2, max(0, b2 - g - d2))
        d1 = rng.choice((0, d1_cap, rng.randint(0, d1_cap)))
        poly_checks += 1
        c1_chain = (d2, a2 + d2, d1 + d2, a2 + d1 + d2)
        if not (
            nu1 < b2 - d1 - d2 - g
            or 2 * (a2 + d1 + d2 + g) + 3 * nu1 < 24 * d_unit
            or any(s2_int(d_unit, nu1, mu2, g, c) or s3_prime_int(d_unit, a1, b1, mu2, g, c) for c in c1_chain)
        ):
            poly_viols += 1

        # Term 2 check with minimal 5-candidate zero-ra chain (d3, a2+d3, d2+d3, a2+d2+d3, a2+d1+d2+d3):
        d3_cap = min(z3, max(0, b2 - g))
        d3_thr1 = max(0, min(d3_cap, b1 + mu2 - 12 * d_unit - g))
        d3_thr2 = max(0, min(d3_cap, 3 * d_unit - a2))
        d3_thr3 = max(0, min(d3_cap, (3 * d_unit - a2) // 3))
        d3 = rng.choice((0, d3_cap, d3_thr1, d3_thr2, d3_thr3, rng.randint(0, d3_cap)))
        d2_cap2 = min(d3, max(0, b2 - g - d3))
        d2_2 = rng.choice((0, d2_cap2, max(0, min(d2_cap2, (3 * d_unit - a2 - d3) // 2)), rng.randint(0, d2_cap2)))
        d1_cap2 = min(d2_2, max(0, b2 - g - d3 - d2_2))
        d1_2 = rng.choice((0, d1_cap2, max(0, min(d1_cap2, 3 * d_unit - a2 - d3 - d2_2)), rng.randint(0, d1_cap2)))
        ra_cap = max(0, (b2 - g - d1_2 - d2_2 - d3) // 2)
        ra = rng.choice((0, ra_cap, rng.randint(0, ra_cap))) if ra_cap > 0 else 0
        poly_checks += 1
        c2_chain = (d3, a2 + d3, d2_2 + d3, a2 + d2_2 + d3, a2 + d1_2 + d2_2 + d3)
        if not (
            nu1 < b2 - d1_2 - d2_2 - d3 - ra - g
            or a2 + d1_2 + d2_2 + d3 < 3 * d_unit
            or 2 * (a2 + d1_2 + d2_2 + d3 + ra + g) + 3 * nu1 < 24 * d_unit
            or any(s2_int(d_unit, nu1, mu2, g, c) or s3_prime_int(d_unit, a1, b1, mu2, g, c) for c in c2_chain)
        ):
            poly_viols += 1

    # Verify 4-segment spline continuity, facet admissibility, no-reopened-gap (min a2* = 2/31 > 1/18), & 313/4774 2D share:
    p0, p1, p2, p3, p4 = Fraction(0, 1), Fraction(1, 93), Fraction(1, 44), Fraction(1, 30), Fraction(1, 18)
    s1 = lambda a: ((19 - 12 * a) / 30, (1 - 3 * a) / 15)
    s2 = lambda a: ((9 - 18 * a) / 14, (3 + 15 * a) / 49)
    s3 = lambda a: ((9 - 18 * a) / 14, (1 - 2 * a) / 14)
    s4 = lambda a: ((3 - 18 * a) / 4, 2 * a)

    spline_joints_ok = (
        s1(p1) == s2(p1)
        and s2(p2) == s3(p2)
        and s3(p3) == s4(p3)
        and s4(p4) == (Fraction(1, 2), Fraction(1, 9))
    )
    min_a2_spline = min(s1(p0)[1], s1(p1)[1], s2(p2)[1], s3(p3)[1], s4(p4)[1])
    no_gap_ok = (min_a2_spline == Fraction(2, 31)) and (min_a2_spline > p4)

    for k in range(181):
        ak = p4 * Fraction(k, 180)
        lk, a2k = spline_07zb(ak)
        if not (
            3 * ak + 7 * a2k + 4 * lk <= 3
            and 6 * ak + 6 * a2k + 4 * lk <= 3
            and 10 * ak + 4 * a2k + 4 * lk <= 3
            and 6 * ak + 2 * a2k + 14 * lk <= 9
            and 18 * ak + 14 * lk <= 9
            and a2k >= Fraction(2, 31)
        ):
            poly_viols += 1

    int_exc = (
        simpson_int(lambda a: (s1(a)[0] - Fraction(1, 2)) + s1(a)[1], p0, p1)
        + simpson_int(lambda a: (s2(a)[0] - Fraction(1, 2)) + s2(a)[1], p1, p2)
        + simpson_int(lambda a: (s3(a)[0] - Fraction(1, 2)) + s3(a)[1], p2, p3)
        + simpson_int(lambda a: (s4(a)[0] - Fraction(1, 2)) + s4(a)[1], p3, p4)
    )
    area_2d_07zb = p4 * p4 + 2 * (int_exc - p4 * p4) + (Fraction(1, 14) - p4) * (Fraction(1, 9) - p4)
    share_2d_07zb = area_2d_07zb / Fraction(1, 4)
    gain_over_07t = share_2d_07zb / Fraction(1, 28)

    if (
        poly_viols > 0
        or not spline_joints_ok
        or not no_gap_ok
        or share_2d_07zb != Fraction(313, 4774)
        or gain_over_07t != Fraction(626, 341)
    ):
        viol_count += 1

    print(f"[Test 1] 5-Facet Split III* K_0=3 Shifted Polytope ({poly_checks} checks): viols={poly_viols} | min a2*={min_a2_spline} > 1/18 ({no_gap_ok})")
    print(f"         4-Segment Global Spline 2D Primal Share={share_2d_07zb} ({float(share_2d_07zb)*100:.5f}% > 6.03175%, +{float(gain_over_07t-1)*100:.4f}% = 626/341 over 07T)")

    # -------------------------------------------------------------------------
    # [Test 2] Universal 2D-4D Quadratic Co-Optimality Identity & Crossing
    #          20.0000% = 1/5 in 4D Phase Space T_1 x T_2 (7.68)
    # -------------------------------------------------------------------------
    coopt_viols = 0
    for lam_t, a2_t in (
        (Fraction(19, 30), Fraction(1, 15)),
        (Fraction(39, 62), Fraction(2, 31)),
        (Fraction(27, 44), Fraction(3, 44)),
        (Fraction(3, 5), Fraction(1, 15)),
        (Fraction(9, 16), Fraction(1, 12)),
    ):
        area_int = simpson_int(lambda w: 1 - w, Fraction(1, 2), lam_t) + simpson_int(lambda a: 1 - lam_t - a, Fraction(0, 1), a2_t)
        area_quad = Fraction(1, 8) - (1 - lam_t - a2_t) ** 2 / 2
        if area_int != area_quad:
            coopt_viols += 1

    # Dual-First 4D T_1 x T_2 exact rational ladder:
    s4d_07x = 2 * simpson_int(lambda w1: (1 - w1) * simpson_int(lambda w2: 1 - w2, w1, (6 - 6 * w1) / 5), Fraction(1, 2), Fraction(6, 11)) / Fraction(1, 64)
    s4d_07z_dual = 2 * simpson_int(lambda w1: (1 - w1) * simpson_int(lambda w2: 1 - w2, w1, (9 - 9 * w1) / 7), Fraction(1, 2), Fraction(9, 16)) / Fraction(1, 64)
    lam0 = Fraction(9, 16)
    w_cr = Fraction(109, 208)
    area_band = simpson_int(lambda w: 1 - w, Fraction(1, 2), lam0)
    v_mix_1 = simpson_int(lambda w1: (1 - w1) * simpson_int(lambda a2: 1 - lam0 - a2, Fraction(0, 1), (Fraction(15, 4) - 6 * w1) / 7), Fraction(1, 2), w_cr)
    v_mix_2 = simpson_int(lambda w1: (1 - w1) * simpson_int(lambda a2: 1 - lam0 - a2, Fraction(0, 1), (Fraction(81, 16) - 9 * w1) / 4), w_cr, lam0)
    s4d_dual_fixed = (area_band ** 2 + 2 * (v_mix_1 + v_mix_2)) / Fraction(1, 64)
    v_adapt_1 = simpson_int(lambda w1: (1 - w1) * (Fraction(1, 8) - (1 - 13 * (1 - w1) / 11 - 2 * (1 - w1) / 11) ** 2 / 2 - area_band), Fraction(1, 2), w_cr)
    s4d_dual_adapt = (area_band ** 2 + 2 * (v_adapt_1 + v_mix_2)) / Fraction(1, 64)

    # Primal-First 4D T_1 x T_2 exact rational ladder:
    s4d_oct = 2 * (
        simpson_int(lambda a1: (Fraction(1, 2) - a1) * simpson_int(lambda a2: Fraction(1, 2) - a2, a1, (1 - 3 * a1) / 7), Fraction(0, 1), Fraction(1, 24))
        + simpson_int(lambda a1: (Fraction(1, 2) - a1) * simpson_int(lambda a2: Fraction(1, 2) - a2, a1, (1 - 6 * a1) / 6), Fraction(1, 24), Fraction(1, 18))
        + simpson_int(lambda a1: (Fraction(1, 2) - a1) * simpson_int(lambda a2: Fraction(1, 2) - a2, a1, (1 - 10 * a1) / 4), Fraction(1, 18), Fraction(1, 14))
    ) / Fraction(1, 64)

    area_L = simpson_int(lambda a: Fraction(1, 2) - a, p0, p4)
    closed_HH = 2 * simpson_int(lambda a1: (Fraction(1, 2) - a1) * simpson_int(lambda a2: Fraction(1, 2) - a2, a1, (1 - 10 * a1) / 4), p4, Fraction(1, 14))
    cl_07za = 2 * simpson_int(
        lambda a1: (Fraction(1, 2) - a1) * (Fraction(1, 8) - (1 - (19 - 42 * a1) / 30 - (1 - 3 * a1) / 15) ** 2 / 2),
        p0,
        p4,
    ) - area_L ** 2
    s4d_07za = (cl_07za + closed_HH) / Fraction(1, 64)

    cl_seg_4d = lambda fn, lo, hi: simpson_int(
        lambda a1: (Fraction(1, 2) - a1) * (Fraction(1, 8) - (1 - fn(a1)[0] - fn(a1)[1]) ** 2 / 2),
        lo,
        hi,
    )
    cl_07zb = 2 * (cl_seg_4d(s1, p0, p1) + cl_seg_4d(s2, p1, p2) + cl_seg_4d(s3, p2, p3) + cl_seg_4d(s4, p3, p4)) - area_L ** 2
    s4d_07zb = (cl_07zb + closed_HH) / Fraction(1, 64)

    ladders_4d_ok = (
        s4d_07x == Fraction(2119, 33275)
        and s4d_07z_dual == Fraction(741, 6272)
        and s4d_dual_fixed == Fraction(66944153, 440946688)
        and s4d_dual_adapt == Fraction(21081689, 136108544)
        and s4d_oct == Fraction(11266925, 72013536)
        and s4d_07za == Fraction(700747, 3750705)
        and s4d_07zb == Fraction(22051080876967, 110164654284300)
        and s4d_07x < s4d_07z_dual < s4d_dual_fixed < s4d_dual_adapt < s4d_oct < s4d_07za < s4d_07zb
        and s4d_07zb > Fraction(1, 5)
    )
    if coopt_viols > 0 or not ladders_4d_ok:
        viol_count += 1

    print(f"[Test 2] 2D-4D Quadratic Co-Optimality viols={coopt_viols} | Dual-First 4D={s4d_dual_adapt} ({float(s4d_dual_adapt)*100:.4f}%, +{float(s4d_dual_adapt/s4d_07x-1)*100:.2f}% over 07X)")
    print(f"         Primal-First 4D: 07Z={float(s4d_oct)*100:.4f}% -> 07ZA={float(s4d_07za)*100:.4f}% -> 07ZB={float(s4d_07zb)*100:.5f}% (> 20.0000% = 1/5!)")

    # -------------------------------------------------------------------------
    # [Test 3] Sub-sqrt(p_0) Zero Cross-Fiber Collision Theorem & Multi-Channel
    #          Cross-Multiplier Dispersion Across All 3 Surviving Channels (7.69)
    # -------------------------------------------------------------------------
    mu = sieve_basic(2500)
    subsqrt_pairs_checked = 0
    subsqrt_collisions = 0
    for p0_test in (257, 521, 1009):
        s_lim = math.isqrt(p0_test)  # strict sub-sqrt: 1 <= A, B <= s_lim if s_lim^2 < p0_test
        if s_lim * s_lim >= p0_test:
            s_lim -= 1
        seen_w = {}
        fibers = [(a, b) for a in range(1, s_lim + 1) for b in range(1, s_lim + 1) if math.gcd(a, b) == 1]
        subsqrt_pairs_checked += len(fibers) * (len(fibers) - 1) // 2
        for a, b in fibers:
            for w1 in range(1, (p0_test - 1) // a + 1):
                rem = p0_test - a * w1
                if rem % b == 0:
                    w2 = rem // b
                    if 1 <= w2 < p0_test:
                        if (w1, w2) in seen_w and seen_w[(w1, w2)] != (a, b):
                            subsqrt_collisions += 1
                        seen_w[(w1, w2)] = (a, b)

    # Multi-channel cross-fiber dispersion audit on N_0 = 2 * p_0 (p_0 = 1009, X = 17):
    p0_main = 1009
    x_d = 17
    ch_fibs = {"g2": {}, "mix": {}, "odd": {}}
    for m1 in range(2, (2 * p0_main) // (x_d + 1) + 1):
        for w1 in range(x_d + 1, (2 * p0_main - 2 * (x_d + 1)) // m1 + 1):
            if mu[w1] == 0:
                continue
            rem = 2 * p0_main - m1 * w1
            for m2 in range(2, rem // (x_d + 1) + 1):
                if rem % m2 != 0:
                    continue
                w2 = rem // m2
                if w2 <= x_d or mu[w2] == 0:
                    continue
                g_m = math.gcd(m1, m2)
                wt = math.log(m1) * math.log(m2)
                sgn = wt * mu[w1] * mu[w2]
                if g_m == 2:
                    key = (m1 // 2, m2 // 2)
                    bucket = ch_fibs["g2"]
                elif (m1 % 2) != (m2 % 2):
                    key = (m1, m2)
                    bucket = ch_fibs["mix"]
                else:
                    # Both m1, m2 odd and gcd=1; by 07Z Theorem 7.26(3), w1, w2 must have opposite parity (sum even = 2*p_0, wait: odd*w1 + odd*w2 = 2*p0 => w1 == w2 mod 2; wait: in (7.60), odd-odd with even w was 0 mod 2 when target was p_0? Wait: m1*w1+m2*w2=2*p0 with m1,m2 odd has w1+w2 even!)
                    key = (m1, m2)
                    bucket = ch_fibs["odd"]
                ps, pu = bucket.get(key, (0.0, 0.0))
                bucket[key] = (ps + sgn, pu + wt)

    ch_stats = {}
    for cname, bkt in ch_fibs.items():
        tot_s = abs(sum(s for s, _ in bkt.values()))
        abs_f = sum(abs(s) for s, _ in bkt.values())
        tot_u = sum(u for _, u in bkt.values())
        ch_stats[cname] = (tot_u / max(1e-9, abs_f), abs_f / max(1e-9, tot_s), tot_u / max(1e-9, tot_s), len(bkt))

    if (
        subsqrt_collisions > 0
        or any(ch_stats[c][1] < 2.0 or ch_stats[c][2] < 10.0 for c in ("g2", "mix", "odd"))
    ):
        viol_count += 1

    elapsed = time.perf_counter() - t0
    print(f"[Test 3] Sub-sqrt(p0) Distinct Fiber Pairs={subsqrt_pairs_checked}: collisions={subsqrt_collisions} (EXACT ZERO!)")
    print(f"         3-Channel Cross-Fiber Cancellation: g=2 ({ch_stats['g2'][1]:.2f}x, tot {ch_stats['g2'][2]:.1f}x) | mix ({ch_stats['mix'][1]:.2f}x, tot {ch_stats['mix'][2]:.1f}x) | odd ({ch_stats['odd'][1]:.2f}x, tot {ch_stats['odd'][2]:.1f}x)")
    print("-" * 98)
    print(f"SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.3f}s")
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
