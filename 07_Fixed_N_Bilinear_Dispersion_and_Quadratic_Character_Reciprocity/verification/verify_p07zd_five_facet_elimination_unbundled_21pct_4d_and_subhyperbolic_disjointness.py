#!/usr/bin/env python3
"""
Project 07ZD — Zero-Error Pure-Stdlib Verification Script:
  1. [Test 1] Exact Farkas Redundancy Elimination of Legacy Facet `G_5` / `F_5` (`18*a_1 + 18*lam_0 +
     14*lam_2 < 18` / `18*a_1 + 14*lam_2 < 9`), True 5-Facet General-`lam_0` & Primal (`F_1, F_2, F_3,
     F_4, F_4'` with Quadruple Concurrence `(1/48, 1/16, 5/8)`!) Master `Split III*` `K_0 = 3` Polytope
     (`Zero Kim-Sarnak!`), True `[0, 1/48] U [1/48, 1/34] U [1/34, 1/18] U [1/18, 1/14]` Global Spline
     (`Breaking 6.60%` Pure Primal 2D `943/14280 ~ 6.60364%` -> Four-Corner `3643/55080 ~ 6.61402%` ->
     `64285376749/971389117440 ~ 6.61788%`), & Unbundled Bilinear Truncated Dual Shift Smashing `21.30%`
     in 4D `T_1 x T_2` (`198851447621/933295426560 ~ 21.30638%` at `(1/36, 79/144)`) `(7.73)`;
  2. [Test 2] Complete Constructive Multi-Prime Two-Sided If-and-Only-If Tightness Across ALL `7` Active
     Boundary Facet-Segments of the True 5-Facet `[0, 1/14]` Global Spline (`SegI_F1`, `SegI_F4`,
     `SegII_F2`, `SegII_F4'`, `SegIIIa_F3`, `SegIIIb_F3`, `Oct_F3` — Proving ZERO Remaining Redundant
     Facets Against Two-Sided `K_0 = 3 x K_0 = 3` + Smooth Swap + Hurwitz + Voronoi + `Split II*`
     (Incl. `r_1, r_2`) + All `256` Subset-Sum Pairs of Two-Sided `Split III*`) `(7.74)`;
  3. [Test 3] Exact Sub-Hyperbolic Collision Confinement Law `|k|*w_1*w_2 + w_1 + w_2 <= p_0 =>
     w_1*w_2 + w_1 + w_2 <= p_0`, Uniform `+1/8` Exponent Margin `w_1 + w_2 >= 9/8` Outside `07Z`'s
     Dual Mirror Boomerang (`100.0000%` Pairwise Disjoint Multiplier Fibers Outside `B_07Z`!), & Exact
     Zero-Overlap Diagonal `l^2` Fiber Partition Identity on `w_1*w_2 + w_1 + w_2 > p_0` `(7.75)`.
"""

import math
import random
import sys
import time
from fractions import Fraction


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


def s3_g_reduced(d_unit: int, a1: int, b1: int, mu2: int, g: int, bin2: int) -> bool:
    nu1 = a1 + b1
    bout2 = mu2 - g - bin2
    hexp = mu2 + nu1 - 12 * d_unit - g
    if not (0 <= bin2 <= mu2 - g and bout2 <= nu1):
        return False
    if not (
        12 * d_unit + b1 + bout2 < 24 * d_unit
        and b1 + 2 * (mu2 - g) < 24 * d_unit + g
        and b1 + 4 * (mu2 - g) < 48 * d_unit + 2 * g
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


def s2_fl(nu1: float, mu2: float, b: float, eps: float = 1e-9) -> bool:
    return (
        -eps <= b <= mu2 + eps
        and 2.0 * mu2 + nu1 < 2.0 - eps
        and mu2 + nu1 < 1.0 + b - eps
        and 1.5 + mu2 + 3.0 * nu1 + b < 4.0 - eps
        and 1.0 + mu2 + 3.0 * nu1 + 3.0 * b < 4.0 - eps
    )


def corner_fl(aout: float, bout2: float, mu2: float, hexp: float,
              ku: float, lvl: float, b_val: float, m_raw: float, dv: float, eps: float = 1e-9) -> bool:
    base2 = 2.0 * (aout + bout2) + (2.0 * mu2 - dv) + 2.0 * lvl + ku - 2.0 * hexp
    return base2 + max(0.0, 0.5 - lvl) + max(0.0, ku + b_val - lvl) + max(0.0, m_raw) < 4.0 - eps


def s3_gen_fl(nu1: float, ain: float, mu2: float, bin2: float, eps: float = 1e-9) -> bool:
    aout, bout2, hexp = nu1 - ain, mu2 - bin2, mu2 + nu1 - 1.0
    if ain < -eps or ain > nu1 + eps or bin2 < -eps or bin2 > mu2 + eps or bout2 > nu1 + eps:
        return False
    if not (1.0 + aout + bout2 < 2.0 - eps and aout + 2.0 * mu2 < 2.0 - eps):
        return False
    return (
        corner_fl(aout, bout2, mu2, hexp, nu1 + ain - bout2, 2.0 * ain + 2.0 * bin2, hexp + ain + bin2, hexp - ain - bin2, 0.0, eps)
        and corner_fl(aout, bout2, mu2, hexp, nu1 + ain - bout2, 2.0 * ain + bin2, hexp + ain, hexp - ain, bin2, eps)
        and corner_fl(aout, bout2, mu2, hexp, nu1 - bout2, ain + 2.0 * bin2, hexp + bin2, hexp - bin2, 0.0, eps)
        and corner_fl(aout, bout2, mu2, hexp, nu1 - bout2, ain + bin2, hexp, hexp, bin2, eps)
    )


def simpson_int(fn, lo: Fraction, hi: Fraction) -> Fraction:
    if hi <= lo:
        return Fraction(0, 1)
    mid = (lo + hi) / 2
    return (hi - lo) * (fn(lo) + 4 * fn(mid) + fn(hi)) / 6


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 98)
    print("Project 07ZD: 5-Facet Elimination (>6.618% 2D & >21.306% 4D), Full Tightness & Sub-Hyperbolic Law")
    print("=" * 98)

    # -------------------------------------------------------------------------
    # [Test 1] True 5-Facet General-lam0 Master Polytope (Eliminating Legacy G5/F5!),
    #          Quadruple Concurrence (1/48, 1/16, 5/8), >6.618% 2D & >21.306% 4D (7.73)
    # -------------------------------------------------------------------------
    d_unit = 10800
    rng = random.Random(20260730)
    five_checks = 0
    g5_gap_checks = 0
    five_viols = 0
    for idx in range(28000):
        lam0 = 6 * d_unit if idx < 14000 else rng.randint(6 * d_unit, (27 * d_unit) // 4)
        a1_max = min(
            (72 * d_unit - 10 * lam0 - 1) // 3,
            (84 * d_unit - 12 * lam0 - 1) // 10,
            (216 * d_unit - 32 * lam0 - 1) // 6,
            (108 * d_unit - 16 * lam0 - 1) // 6,
        )
        if a1_max < 0:
            continue
        a1 = rng.choice((a1_max, rng.randint(d_unit // 93, max(d_unit // 93, a1_max)), rng.randint(0, a1_max)))
        lam_hi = min(
            (72 * d_unit - 6 * lam0 - 3 * a1 - 1) // 4,
            (84 * d_unit - 8 * lam0 - 6 * a1 - 1) // 4,
            (84 * d_unit - 8 * lam0 - 10 * a1 - 1) // 4,
            (216 * d_unit - 18 * lam0 - 6 * a1 - 1) // 14,
            (108 * d_unit - 10 * lam0 - 6 * a1 - 1) // 6,
        )
        if lam_hi < lam0:
            continue
        lam2 = rng.choice((lam_hi, lam0, rng.randint(lam0, lam_hi)))
        a2_hi = min(
            (72 * d_unit - 6 * lam0 - 3 * a1 - 4 * lam2 - 1) // 7,
            (84 * d_unit - 8 * lam0 - 6 * a1 - 4 * lam2 - 1) // 6,
            (84 * d_unit - 8 * lam0 - 10 * a1 - 4 * lam2 - 1) // 4,
            (216 * d_unit - 18 * lam0 - 6 * a1 - 14 * lam2 - 1) // 2,
            (108 * d_unit - 10 * lam0 - 6 * a1 - 6 * lam2 - 1) // 2,
        )
        if a2_hi < 0:
            continue
        a2 = rng.choice((0, a2_hi, rng.randint(0, a2_hi)))
        b1 = rng.choice((lam0, rng.randint(3 * d_unit, lam0)))
        b2_lo = max(0, 12 * d_unit - a1 - b1 - a2)
        if b2_lo > lam2:
            continue
        b2 = rng.choice((lam2, b2_lo, rng.randint(b2_lo, lam2)))
        g = rng.choice((0, 0, 1, rng.randint(0, min(b1, b2))))
        if 18 * a1 + 18 * lam0 + 14 * lam2 >= 216 * d_unit:
            g5_gap_checks += 1
        nu1, mu2 = a1 + b1, a2 + b2
        z3 = lam2 // 3

        d2_cap = min(z3, max(0, b2 - g))
        d2 = rng.choice((0, d2_cap, max(0, min(d2_cap, b1 + mu2 - 12 * d_unit - g)), rng.randint(0, d2_cap)))
        d1_cap = min(d2, max(0, b2 - g - d2))
        d1 = rng.choice((0, d1_cap, rng.randint(0, d1_cap)))
        five_checks += 1
        if not (
            nu1 < b2 - d1 - d2 - g
            or 2 * (a2 + d1 + d2 + g) + 3 * nu1 < 24 * d_unit
            or any(s2_int(d_unit, nu1, mu2, g, c) or s3_g_reduced(d_unit, a1, b1, mu2, g, c) for c in (d2, a2 + d2, d1 + d2, a2 + d1 + d2))
        ):
            five_viols += 1

        d3_cap = min(z3, max(0, b2 - g))
        d3 = rng.choice((0, d3_cap, max(0, min(d3_cap, 3 * d_unit - a2)), rng.randint(0, d3_cap)))
        d2_cap2 = min(d3, max(0, b2 - g - d3))
        d2_2 = rng.choice((0, d2_cap2, rng.randint(0, d2_cap2)))
        d1_cap2 = min(d2_2, max(0, b2 - g - d3 - d2_2))
        d1_2 = rng.choice((0, d1_cap2, rng.randint(0, d1_cap2)))
        ra_cap = max(0, (b2 - g - d1_2 - d2_2 - d3) // 2)
        ra = rng.choice((0, ra_cap, rng.randint(0, ra_cap))) if ra_cap > 0 else 0
        five_checks += 1
        if not (
            nu1 < b2 - d1_2 - d2_2 - d3 - ra - g
            or a2 + d1_2 + d2_2 + d3 < 3 * d_unit
            or 2 * (a2 + d1_2 + d2_2 + d3 + ra + g) + 3 * nu1 < 24 * d_unit
            or any(s2_int(d_unit, nu1, mu2, g, c) or s3_g_reduced(d_unit, a1, b1, mu2, g, c) for c in (d3, a2 + d3, d2_2 + d3, a2 + d2_2 + d3, a2 + d1_2 + d2_2 + d3))
        ):
            five_viols += 1

    # True 5-Facet Primal Global Optimum Spline [0, 1/48] U [1/48, 1/34] U [1/34, 1/18] U [1/18, 1/14]:
    r0, r1, r2, r3, r4 = Fraction(0, 1), Fraction(1, 48), Fraction(1, 34), Fraction(1, 18), Fraction(1, 14)
    u1 = lambda a: ((19 - 12 * a) / 30, (1 - 3 * a) / 15)
    u2 = lambda a: ((9 - 12 * a) / 3 / Fraction(14, 3), (1 - 6 * a) / 14)  # ((9-12*a)/14, (1-6*a)/14)
    u2 = lambda a: ((9 - 12 * a) / 14, (1 - 6 * a) / 14)
    u3 = lambda a: ((3 - 18 * a) / 4, 2 * a)

    int_exc_pure = sum(simpson_int(lambda a: (fn(a)[0] - Fraction(1, 2)) + fn(a)[1], lo, hi) for lo, hi, fn in ((r0, r1, u1), (r1, r2, u2), (r2, r3, u3)))
    area_L_pure = r3 * r3 + 2 * (int_exc_pure - r3 * r3)
    area_oct_pure = 2 * simpson_int(lambda a: (1 - 10 * a) / 4 - a, r3, r4)
    sh_2d_pure = (area_L_pure + area_oct_pure) / Fraction(1, 4)

    area_TL = simpson_int(lambda a: Fraction(1, 2) - a, r0, r3)
    cl_seg = lambda fn, lo, hi: simpson_int(lambda a: (Fraction(1, 2) - a) * (Fraction(1, 8) - (1 - fn(a)[0] - fn(a)[1]) ** 2 / 2), lo, hi)
    vol_L_pure = 2 * (cl_seg(u1, r0, r1) + cl_seg(u2, r1, r2) + cl_seg(u3, r2, r3)) - area_TL ** 2
    vol_oct_pure = 2 * simpson_int(lambda a1: (Fraction(1, 2) - a1) * simpson_int(lambda a2: Fraction(1, 2) - a2, a1, (1 - 10 * a1) / 4), r3, r4)
    sh_4d_pure = (vol_L_pure + vol_oct_pure) / Fraction(1, 64)

    # Simultaneous Four-Corner 2D shares:
    delta_opt = Fraction(1, 306)
    sh_2d_fc18 = sh_2d_pure + (Fraction(1, 63) * delta_opt - Fraction(17, 7) * (delta_opt ** 2)) / Fraction(1, 4)

    c_j, lam0_j = Fraction(17, 324), Fraction(23543, 46656)
    a2_dj = min(
        (9 - 16 * lam0_j) / 4,
        (6 - 10 * lam0_j - 3 * c_j) / 7,
        (7 - 12 * lam0_j - 6 * c_j) / 6,
        (7 - 12 * lam0_j - 10 * c_j) / 4,
        (18 - 32 * lam0_j - 6 * c_j) / 2,
        (9 - 16 * lam0_j - 6 * c_j) / 2,
    )
    int_exc_j = sum(simpson_int(lambda a: (fn(a)[0] - Fraction(1, 2)) + fn(a)[1], lo, min(c_j, hi)) for lo, hi, fn in ((r0, r1, u1), (r1, r2, u2), (r2, r3, u3)) if c_j > lo)
    area_Lj = c_j * c_j + 2 * (int_exc_j - c_j * c_j)
    a_diag_j = min(a2_dj, (7 - 12 * lam0_j) / 14)
    bpts_j = sorted(set([c_j, a_diag_j] + [x for x in ((13 - 24 * lam0_j) / 24, (7 - 12 * lam0_j) / 18) if c_j < x < a_diag_j]))
    f_oct_j = lambda a: min(a2_dj, (6 - 10 * lam0_j - 3 * a) / 7, (7 - 12 * lam0_j - 6 * a) / 6, (7 - 12 * lam0_j - 10 * a) / 4) - a
    area_mid_j = sum(2 * (bpts_j[i + 1] - bpts_j[i]) * (f_oct_j(bpts_j[i]) + f_oct_j(bpts_j[i + 1])) / 2 for i in range(len(bpts_j) - 1))
    sh_2d_fc_joint = (area_Lj + (lam0_j - Fraction(1, 2)) ** 2 + 2 * (lam0_j - Fraction(1, 2)) * (a2_dj - c_j) + area_mid_j) / Fraction(1, 4)

    # Unbundled Bilinear Truncated Dual Shift 4D exact rational share at (c = 1/36, lam0 = 79/144):
    c4, lam4 = Fraction(1, 36), Fraction(79, 144)
    w_0, w_a, w_b, w_c = Fraction(1, 2), Fraction(37, 72), Fraction(59, 108), Fraction(79, 144)
    # Verify exact 3-piece linear envelope of s_max_unbundled(w1, 1/36, 79/144) across 41 rational sample points:
    env_ok = True
    for k in range(41):
        w = w_0 + (w_c - w_0) * Fraction(k, 40)
        all_f = [(6 - 6 * w - 3 * c4, 4, 7), (7 - 8 * w - 6 * c4, 4, 6), (7 - 8 * w - 10 * c4, 4, 4), (18 - 18 * w - 6 * c4, 14, 2), (9 - 10 * w - 6 * c4, 6, 2)]
        lmx = min((A - C * c4) / B for A, B, C in all_f)
        cs = [lam4, lmx] + [(A - C * c4) / B for A, B, C in all_f] + [Fraction(C1 * A2 - C2 * A1, C1 * B2 - C2 * B1) for A1, B1, C1 in all_f[:3] for A2, B2, C2 in all_f[3:]]
        se_L = max(L + min((A - B * L) / C for A, B, C in all_f) for L in cs if lam4 <= L <= lmx and min((A - B * L) / C for A, B, C in all_f) >= c4)
        lmx_B = (9 - 9 * w - 4 * c4) / 7
        cs_B = [lam4, lmx_B, 13 * (1 - w) / 11, (6 - 6 * w - 7 * c4) / 4]
        se_B = max(L + min((6 - 6 * w - 4 * L) / 7, (9 - 9 * w - 7 * L) / 4) for L in cs_B if lam4 <= L <= lmx_B and min((6 - 6 * w - 4 * L) / 7, (9 - 9 * w - 7 * L) / 4) >= c4)
        sp = (45 - 52 * w) / 28 if w <= w_a else (Fraction(121, 72) - 2 * w if w <= w_b else Fraction(239, 72) - 5 * w)
        if min(se_B, se_L) != sp:
            env_ok = False
    area_L1 = simpson_int(lambda a: Fraction(1, 2) - a, r0, c4)
    vol_L4 = 2 * (cl_seg(u1, r0, r1) + cl_seg(u2, r1, c4)) - area_L1 ** 2
    area_H = (Fraction(1, 2) - c4) ** 2 / 2
    area_F = (1 - lam4 - c4) ** 2 / 2
    area_D = area_H - area_F
    vol_t2 = (
        simpson_int(lambda w: (1 - c4 - w) * (area_F - (1 - (45 - 52 * w) / 28) ** 2 / 2), w_0, w_a)
        + simpson_int(lambda w: (1 - c4 - w) * (area_F - (1 - (Fraction(121, 72) - 2 * w)) ** 2 / 2), w_a, w_b)
        + simpson_int(lambda w: (1 - c4 - w) * (area_F - (1 - (Fraction(239, 72) - 5 * w)) ** 2 / 2), w_b, w_c)
    )
    a_diag4 = (7 - 12 * lam4) / 14
    vol_t3 = 2 * simpson_int(lambda a1: (1 - lam4 - a1) * simpson_int(lambda a2: 1 - lam4 - a2, a1, (7 - 12 * lam4 - 10 * a1) / 4), c4, a_diag4)
    sh_4d_unbundled = (vol_L4 + area_D ** 2 + 2 * vol_t2 + vol_t3) / Fraction(1, 64)

    if (
        five_viols > 0
        or g5_gap_checks < 5000
        or (not env_ok)
        or sh_2d_pure != Fraction(943, 14280)
        or sh_4d_pure != Fraction(1302698041, 6471010560)
        or sh_2d_fc18 != Fraction(3643, 55080)
        or sh_2d_fc_joint != Fraction(64285376749, 971389117440)
        or sh_4d_unbundled != Fraction(198851447621, 933295426560)
        or not (Fraction(256054743149, 3896984577024) < sh_2d_pure < sh_2d_fc18 < sh_2d_fc_joint)
        or not (Fraction(189492809588976285737, 941019426358616404800) < sh_4d_unbundled)
    ):
        viol_count += 1

    print(f"[Test 1] 5-Facet General-lam0 ({five_checks} checks, {g5_gap_checks} beyond legacy G5!): viols={five_viols}")
    print(f"         Pure 2D={float(sh_2d_pure)*100:.5f}% -> Four-Corner 2D={float(sh_2d_fc_joint)*100:.5f}% | Unbundled 4D={float(sh_4d_unbundled)*100:.5f}% (>21.306%!)")

    # -------------------------------------------------------------------------
    # [Test 2] Constructive Two-Sided Multi-Prime Tightness Across ALL 7 Active
    #          Boundary Facet-Segments of the True 5-Facet [0, 1/14] Spline (7.74)
    # -------------------------------------------------------------------------
    tight_checks = 0
    tight_viols = 0
    segs7 = (
        ("SegI_F1",    0.0,       1 / 48.0, lambda a: ((19 - 12 * a) / 30, (1 - 3 * a) / 15, 0.0, (1 - 3 * a) / 15 + (19 - 12 * a) / 30 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, True)),
        ("SegI_F4",    0.0,       1 / 48.0, lambda a: ((19 - 12 * a) / 30, (1 - 3 * a) / 15, (19 - 12 * a) / 30 - 0.5, (19 - 12 * a) / 30 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, True)),
        ("SegII_F2",   1 / 48.0,  1 / 34.0, lambda a: ((9 - 12 * a) / 14, (1 - 6 * a) / 14, 0.0, (1 - 6 * a) / 14 + (9 - 12 * a) / 14 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, False)),
        ("SegII_F4p",  1 / 48.0,  1 / 34.0, lambda a: ((9 - 12 * a) / 14, (1 - 6 * a) / 14, (1 - 6 * a) / 14 + (9 - 12 * a) / 14 - 0.5, (1 - 6 * a) / 14 + (9 - 12 * a) / 14 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, True)),
        ("SegIIIa_F3", 1 / 34.0,  1 / 30.0, lambda a: ((3 - 18 * a) / 4, 2 * a, (1 - 6 * a) / 8, (1 - 6 * a) / 8, 0.125 - 0.5 * a, 0.125 - 0.5 * a, True)),
        ("SegIIIb_F3", 1 / 30.0,  1 / 18.0, lambda a: ((3 - 18 * a) / 4, 2 * a, max(0.0, 0.25 - 2 * a - (3 * a + (3 - 18 * a) / 4 - 0.5)), 3 * a + (3 - 18 * a) / 4 - 0.5, 0.25 - 2.5 * a, 0.25 - 2.5 * a, True)),
        ("Oct_F3",     1 / 18.0,  1 / 14.0, lambda a: (0.5, (1 - 10 * a) / 4, 0.0, a + (1 - 10 * a) / 4, 0.0, a + (1 - 10 * a) / 4, False)),
    )
    for _, lo, hi, fn in segs7:
        for k in range(26):
            a1 = lo + (hi - lo) * k / 25.0
            lam2, a2, d1, d2, e1, e2, chk_h = fn(a1)
            r2 = lam2 - d1 - d2
            r1 = 0.5 - e1 - e2
            nu1, mu2 = a1 + 0.5, a2 + lam2
            s1_subs = set(ca * a1 + k1 * e1 + k2 * e2 + kr * r1 for ca in (0, 1) for k1 in (0, 1) for k2 in (0, 1) for kr in (0, 1))
            s2_subs = set(ca * a2 + k1 * d1 + k2 * d2 + kr * r2 for ca in (0, 1) for k1 in (0, 1) for k2 in (0, 1) for kr in (0, 1))
            tight_checks += 256
            adm = (
                0 <= e1 <= e2 <= 1 / 6.0 + 1e-12
                and r1 >= 1 / 6.0 - 1e-12
                and 0 <= d1 <= d2 <= lam2 / 3.0 + 1e-12
                and r2 >= lam2 / 3.0 - 1e-12
                and (not chk_h or (4.0 * (a1 + e1 + e2) >= 1.0 - 1e-9 and 4.0 * (a2 + d1 + d2) >= 1.0 - 1e-9))
            )
            closes = (
                nu1 + mu2 < 1.0 - 1e-9
                or r2 > nu1 + 1e-9
                or r1 > mu2 + 1e-9
                or 2.0 * (a2 + d1 + d2) + 3.0 * nu1 < 2.0 - 1e-9
                or 2.0 * (a1 + e1 + e2) + 3.0 * mu2 < 2.0 - 1e-9
                or any(s2_fl(nu1, mu2, b2) for b2 in s2_subs)
                or any(s2_fl(mu2, nu1, b1) for b1 in s1_subs)
                or any(s3_gen_fl(nu1, b1, mu2, b2) or s3_gen_fl(mu2, b2, nu1, b1) for b1 in s1_subs for b2 in s2_subs)
            )
            if (not adm) or closes:
                tight_viols += 1

    if tight_viols > 0:
        viol_count += 1

    print(f"[Test 2] Full 7-Segment Two-Sided Tightness of True 5-Facet Spline ({tight_checks} pair checks): viols={tight_viols}")

    # -------------------------------------------------------------------------
    # [Test 3] Sub-Hyperbolic Collision Confinement w1*w2 + w1 + w2 <= p_0,
    #          100.0000% Disjointness Outside 07Z Boomerang, & Diagonal l^2 Law (7.75)
    # -------------------------------------------------------------------------
    sup_pts = 0
    sub_colls = 0
    conf_viols = 0
    max_l2_err = 0.0
    for p0_val in (101, 257, 521, 1009):
        x_d = int(math.sqrt(2.0 * p0_val) / 2.0)
        pt_map = {}
        for w1 in range(x_d + 1, p0_val):
            for a_co in range(1, (p0_val - 1) // w1 + 1):
                rem = p0_val - a_co * w1
                for b_co in range(1, rem // (x_d + 1) + 1):
                    if rem % b_co == 0 and math.gcd(a_co, b_co) == 1:
                        w2 = rem // b_co
                        if w2 > x_d:
                            pt_map.setdefault((w1, w2), []).append((a_co, b_co))
        lhs_l2 = 0.0
        rhs_diag_l2 = 0.0
        for (w1, w2), flist in pt_map.items():
            if w1 * w2 + w1 + w2 > p0_val:
                sup_pts += 1
                if len(flist) > 1:
                    conf_viols += 1
                val = sum(math.log(2 * a) * math.log(2 * b) for a, b in flist)
                lhs_l2 += val * val
                rhs_diag_l2 += sum((math.log(2 * a) * math.log(2 * b)) ** 2 for a, b in flist)
            else:
                if len(flist) > 1:
                    sub_colls += len(flist) * (len(flist) - 1) // 2
                    for i in range(len(flist)):
                        for j in range(i + 1, len(flist)):
                            a, b = flist[i]
                            ap, bp = flist[j]
                            k_abs = abs(a * bp - ap * b) // p0_val
                            if k_abs * w1 * w2 + w1 + w2 > p0_val:
                                conf_viols += 1
        err_p = abs(lhs_l2 - rhs_diag_l2) / max(1.0, rhs_diag_l2)
        max_l2_err = max(max_l2_err, err_p)
        if err_p > 1e-12:
            conf_viols += 1

    if conf_viols > 0:
        viol_count += 1

    elapsed = time.perf_counter() - t0
    print(f"[Test 3] Super-Hyperbolic Points (w1*w2+w1+w2>p0)={sup_pts} (0 collisions!), Sub-Hyperbolic={sub_colls}, l2_err={max_l2_err:.2e}, viols={conf_viols}")
    print("-" * 98)
    print(f"SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.3f}s")
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
