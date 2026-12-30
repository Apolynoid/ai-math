#!/usr/bin/env python3
"""
Project 07ZC — Zero-Error Pure-Stdlib Verification Script:
  1. [Test 1] Exact Truncated Dual Shift Ring Identity (`F_{X, >=c} - F_{W_0, >=c} == B_{(X, W_0]} -
     (Lambda_{<c} * 1 * mu_{(X, W_0]})`), 6-Facet General-`lam_0` Master `Split III*` `K_0 = 3` Shifted
     Polytope (`1/2 <= lam_0 <= lam_2`, Zero Kim-Sarnak!), & Simultaneous Four-Corner Excision Breaking
     BOTH `07ZB`'s 2D Primal `[0, 1/2]^2` Record (`313/4774 ~ 6.55635% -> 61669/939114 ~ 6.56672% ->
     256054743149/3896984577024 ~ 6.57059%`, Closing the High-Prime Top-Right Square & Wings!) AND
     `07ZB`'s 4D `T_1 x T_2` Record (`20.01648% -> 20.13697%`) `(7.70)`;
  2. [Test 2] Constructive Two-Sided Multi-Prime If-and-Only-If Tightness Across ALL Active Boundary
     Segments of `07ZB`'s `[0, 1/14]` Global Spline + `07Z` Octagon Against Two-Sided `K_0 = 3 x K_0 = 3`
     + Smooth Swap + Zero-Dual Hurwitz + `GL_2` Voronoi + `Split II*` (Including `r_1, r_2` Subfactors!)
     + All `256` Subset-Sum Pairs of Two-Sided Cross-Modulus `Split III*` `(7.71)`;
  3. [Test 3] Global Super-`sqrt(p_0)` Cross-Fiber Determinant Divisibility Law `p_0 | (A*B' - A'*B)`,
     Unique Single-Point Rational Collision Formula `(k*w_1, k*w_2) == (B' - B, A - A')`, & Opposite-Order
     Sign Law `(A - A')*(B' - B) == k^2 * w_1 * w_2 > 0` Across ALL Coprime Fibers `1 <= A, B < p_0` `(7.72)`.
"""

import math
import random
import sys
import time
from fractions import Fraction


def sieve_basic(n_max: int):
    mu = [1] * (n_max + 1)
    lam = [0.0] * (n_max + 1)
    is_p = [True] * (n_max + 1)
    is_p[0] = is_p[1] = False
    for p in range(2, n_max + 1):
        if is_p[p]:
            lp = math.log(p)
            pk = p
            while pk <= n_max:
                lam[pk] = lp
                pk *= p
            for m in range(p, n_max + 1, p):
                if m > p:
                    is_p[m] = False
                mu[m] = -mu[m]
            p2 = p * p
            for m in range(p2, n_max + 1, p2):
                mu[m] = 0
    return mu, lam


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
    mid = (lo + hi) / 2
    return (hi - lo) * (fn(lo) + 4 * fn(mid) + fn(hi)) / 6


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 98)
    print("Project 07ZC: General-lam0 Four-Corner Closure (>20.137% 4D), Spline Tightness & Global Collision")
    print("=" * 98)

    # -------------------------------------------------------------------------
    # [Test 1] Truncated Dual Shift Ring Identity, 6-Facet General-lam0 Master
    #          Polytope, & Simultaneous Four-Corner 2D + 4D Breakthroughs (7.70)
    # -------------------------------------------------------------------------
    n_max = 2500
    mu, lam = sieve_basic(n_max)
    x_lim, w0_lim, q_cut = 20, 35, 5

    hx_x = [0] * (n_max + 1)
    hx_w0 = [0] * (n_max + 1)
    hx_x[1] = hx_w0[1] = 1
    for u in range(1, w0_lim + 1):
        if mu[u] != 0:
            for m in range(u, n_max + 1, u):
                hx_w0[m] -= mu[u]
                if u <= x_lim:
                    hx_x[m] -= mu[u]

    fx_hi = [0.0] * (n_max + 1)
    fw0_hi = [0.0] * (n_max + 1)
    for q in range(q_cut + 1, n_max + 1):
        if lam[q] > 0.0:
            for d in range(x_lim + 1, n_max // q + 1):
                fx_hi[q * d] += lam[q] * hx_x[d]
            for d in range(w0_lim + 1, n_max // q + 1):
                fw0_hi[q * d] += lam[q] * hx_w0[d]

    b_band = [0.0] * (n_max + 1)
    lo_band = [0.0] * (n_max + 1)
    for u in range(x_lim + 1, w0_lim + 1):
        if mu[u] != 0:
            for m_big in range(2, n_max // u + 1):
                b_band[m_big * u] += math.log(m_big) * mu[u]
            for q in range(2, min(q_cut, n_max // u) + 1):
                if lam[q] > 0.0:
                    for m in range(1, n_max // (u * q) + 1):
                        lo_band[q * m * u] += lam[q] * mu[u]

    ring_err = max(abs((fx_hi[n] - fw0_hi[n]) - (b_band[n] - lo_band[n])) for n in range(1, n_max + 1))

    # Adversarial check of 6-Facet General-lam0 Split III* K_0=3 Polytope:
    d_unit = 10800
    rng = random.Random(20260729)
    gen_checks = 0
    gen_viols = 0
    for _ in range(30000):
        lam0 = rng.randint(6 * d_unit, (27 * d_unit) // 4)
        a1 = rng.randint(0, 10 * d_unit // 9)
        lam_hi = min(
            (72 * d_unit - 6 * lam0 - 3 * a1 - 1) // 4,
            (84 * d_unit - 8 * lam0 - 6 * a1 - 1) // 4,
            (84 * d_unit - 8 * lam0 - 10 * a1 - 1) // 4,
            (216 * d_unit - 18 * lam0 - 6 * a1 - 1) // 14,
            (108 * d_unit - 10 * lam0 - 6 * a1 - 1) // 6,
            (216 * d_unit - 18 * lam0 - 18 * a1 - 1) // 14,
        )
        if lam_hi < lam0:
            continue
        lam2 = rng.choice((lam0, lam_hi, rng.randint(lam0, lam_hi)))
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
        b2 = rng.choice((b2_lo, lam2, rng.randint(b2_lo, lam2)))
        g = rng.choice((0, 0, 1, rng.randint(0, min(b1, b2))))
        nu1, mu2 = a1 + b1, a2 + b2
        z3 = lam2 // 3

        d2_cap = min(z3, max(0, b2 - g))
        d2 = rng.choice((0, d2_cap, max(0, min(d2_cap, b1 + mu2 - 12 * d_unit - g)), rng.randint(0, d2_cap)))
        d1_cap = min(d2, max(0, b2 - g - d2))
        d1 = rng.choice((0, d1_cap, rng.randint(0, d1_cap)))
        gen_checks += 1
        if not (
            nu1 < b2 - d1 - d2 - g
            or 2 * (a2 + d1 + d2 + g) + 3 * nu1 < 24 * d_unit
            or any(s2_int(d_unit, nu1, mu2, g, c) or s3_g_reduced(d_unit, a1, b1, mu2, g, c) for c in (d2, a2 + d2, d1 + d2, a2 + d1 + d2))
        ):
            gen_viols += 1

        d3_cap = min(z3, max(0, b2 - g))
        d3 = rng.choice((0, d3_cap, max(0, min(d3_cap, 3 * d_unit - a2)), rng.randint(0, d3_cap)))
        d2_cap2 = min(d3, max(0, b2 - g - d3))
        d2_2 = rng.choice((0, d2_cap2, rng.randint(0, d2_cap2)))
        d1_cap2 = min(d2_2, max(0, b2 - g - d3 - d2_2))
        d1_2 = rng.choice((0, d1_cap2, rng.randint(0, d1_cap2)))
        ra_cap = max(0, (b2 - g - d1_2 - d2_2 - d3) // 2)
        ra = rng.choice((0, ra_cap, rng.randint(0, ra_cap))) if ra_cap > 0 else 0
        gen_checks += 1
        if not (
            nu1 < b2 - d1_2 - d2_2 - d3 - ra - g
            or a2 + d1_2 + d2_2 + d3 < 3 * d_unit
            or 2 * (a2 + d1_2 + d2_2 + d3 + ra + g) + 3 * nu1 < 24 * d_unit
            or any(s2_int(d_unit, nu1, mu2, g, c) or s3_g_reduced(d_unit, a1, b1, mu2, g, c) for c in (d3, a2 + d3, d2_2 + d3, a2 + d2_2 + d3, a2 + d1_2 + d2_2 + d3))
        ):
            gen_viols += 1

    # Exact Simultaneous Four-Corner 2D & 4D Shares (with zero illegal union):
    p0, p1, p2, p3, p4 = Fraction(0, 1), Fraction(1, 93), Fraction(1, 44), Fraction(1, 30), Fraction(1, 18)
    s1 = lambda a: ((19 - 12 * a) / 30, (1 - 3 * a) / 15)
    s2 = lambda a: ((9 - 18 * a) / 14, (3 + 15 * a) / 49)
    s3 = lambda a: ((9 - 18 * a) / 14, (1 - 2 * a) / 14)
    s4 = lambda a: ((3 - 18 * a) / 4, 2 * a)

    # 2D exact quadratic gain at c = 1/18, lam0 = 77/153 (delta = 1/306):
    delta_opt = Fraction(1, 306)
    quad_gain_area = Fraction(1, 63) * delta_opt - Fraction(17, 7) * (delta_opt ** 2)
    share_2d_c18 = Fraction(313, 4774) + quad_gain_area / Fraction(1, 4)

    # Jointly optimized 2D four-corner rational point (c = 17/324, lam0 = 23543/46656):
    c_j, lam0_j = Fraction(17, 324), Fraction(23543, 46656)
    a2_dj = min(
        (9 - 16 * lam0_j) / 4,
        (6 - 10 * lam0_j - 3 * c_j) / 7,
        (7 - 12 * lam0_j - 6 * c_j) / 6,
        (7 - 12 * lam0_j - 10 * c_j) / 4,
        (18 - 32 * lam0_j - 6 * c_j) / 2,
        (9 - 16 * lam0_j - 6 * c_j) / 2,
    )
    segs = ((p0, p1, s1), (p1, p2, s2), (p2, p3, s3), (p3, p4, s4))
    int_exc_j = sum(simpson_int(lambda a: (fn(a)[0] - Fraction(1, 2)) + fn(a)[1], lo, min(c_j, hi)) for lo, hi, fn in segs if c_j > lo)
    area_L_j = c_j * c_j + 2 * (int_exc_j - c_j * c_j)
    a_diag_j = min(a2_dj, (7 - 12 * lam0_j) / 14)
    bpts_j = sorted(set([c_j, a_diag_j] + [x for x in ((13 - 24 * lam0_j) / 24, (7 - 12 * lam0_j) / 18) if c_j < x < a_diag_j]))
    f_oct_j = lambda a: min(a2_dj, (6 - 10 * lam0_j - 3 * a) / 7, (7 - 12 * lam0_j - 6 * a) / 6, (7 - 12 * lam0_j - 10 * a) / 4) - a
    area_mid_j = sum(2 * (bpts_j[i + 1] - bpts_j[i]) * (f_oct_j(bpts_j[i]) + f_oct_j(bpts_j[i + 1])) / 2 for i in range(len(bpts_j) - 1))
    share_2d_joint = (area_L_j + (lam0_j - Fraction(1, 2)) ** 2 + 2 * (lam0_j - Fraction(1, 2)) * (a2_dj - c_j) + area_mid_j) / Fraction(1, 4)

    # 4D Primal-Then-Dual exact rational share at (c = 1/18, lam0 = 37/72):
    c_4, lam0_4 = Fraction(1, 18), Fraction(37, 72)
    area_L_4 = simpson_int(lambda a: Fraction(1, 2) - a, p0, p4)
    cl_seg = lambda fn, lo, hi: simpson_int(lambda a: (Fraction(1, 2) - a) * (Fraction(1, 8) - (1 - fn(a)[0] - fn(a)[1]) ** 2 / 2), lo, hi)
    vol_L_07zb = 2 * (cl_seg(s1, p0, p1) + cl_seg(s2, p1, p2) + cl_seg(s3, p2, p3) + cl_seg(s4, p3, p4)) - area_L_4 ** 2
    area_H_4 = (Fraction(1, 2) - c_4) ** 2 / 2
    area_F_rem = (1 - lam0_4 - c_4) ** 2 / 2
    area_D_rem = area_H_4 - area_F_rem
    w_k = 1 - c_4 - Fraction(11, 13) * lam0_4
    vol_t2_a = simpson_int(lambda w1: (1 - c_4 - w1) * (area_F_rem - (1 - 13 * (1 - w1 - c_4) / 11 - 2 * (1 - w1 - c_4) / 11) ** 2 / 2), Fraction(1, 2), w_k)
    vol_t2_b = simpson_int(lambda w1: (1 - c_4 - w1) * (area_F_rem - (1 - lam0_4 - (9 - 9 * (w1 + c_4) - 7 * lam0_4) / 4) ** 2 / 2), w_k, lam0_4)
    a_diag_4 = (7 - 12 * lam0_4) / 14
    vol_t3_4 = 2 * simpson_int(lambda a1: (1 - lam0_4 - a1) * simpson_int(lambda a2: 1 - lam0_4 - a2, a1, (7 - 12 * lam0_4 - 10 * a1) / 4), c_4, a_diag_4)
    share_4d_ptd = (vol_L_07zb + area_D_rem ** 2 + 2 * (vol_t2_a + vol_t2_b) + vol_t3_4) / Fraction(1, 64)

    if (
        ring_err > 1e-12
        or gen_viols > 0
        or share_2d_c18 != Fraction(61669, 939114)
        or share_2d_joint != Fraction(256054743149, 3896984577024)
        or share_4d_ptd != Fraction(189492809588976285737, 941019426358616404800)
        or not (Fraction(313, 4774) < share_2d_c18 < share_2d_joint)
        or not (Fraction(22051080876967, 110164654284300) < share_4d_ptd)
    ):
        viol_count += 1

    print(f"[Test 1] Truncated Dual Ring err={ring_err:.2e} | 6-Facet General-lam0 Polytope ({gen_checks} checks): viols={gen_viols}")
    print(f"         Four-Corner 2D={float(share_2d_joint)*100:.5f}% (> 6.55635%) | Primal-Then-Dual 4D={float(share_4d_ptd)*100:.5f}% (> 20.01648%!)")

    # -------------------------------------------------------------------------
    # [Test 2] Constructive Multi-Prime Two-Sided Tightness Across ALL Active
    #          Boundary Segments of 07ZB's [0, 1/14] Spline + Octagon (7.71)
    # -------------------------------------------------------------------------
    tight_checks = 0
    tight_viols = 0
    seg_specs = (
        ("SegI_F1",   0.0,      1 / 93.0, lambda a: ((19 - 12 * a) / 30, (1 - 3 * a) / 15, 0.0, (1 - 3 * a) / 15 + (19 - 12 * a) / 30 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, True)),
        ("SegI_F4",   0.0,      1 / 93.0, lambda a: ((19 - 12 * a) / 30, (1 - 3 * a) / 15, (19 - 12 * a) / 30 - 0.5, (19 - 12 * a) / 30 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, True)),
        ("SegII_F1",  1 / 93.0, 1 / 44.0, lambda a: ((9 - 18 * a) / 14, (3 + 15 * a) / 49, 0.0, (3 + 15 * a) / 49 + (9 - 18 * a) / 14 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, True)),
        ("SegIII_F2", 1 / 44.0, 1 / 30.0, lambda a: ((9 - 18 * a) / 14, (1 - 2 * a) / 14, 0.0, (1 - 2 * a) / 14 + (9 - 18 * a) / 14 - 0.5, 0.125 - 0.5 * a, 0.125 - 0.5 * a, False)),
        ("SegIV_F3",  1 / 30.0, 1 / 18.0, lambda a: ((3 - 18 * a) / 4, 2 * a, max(0.0, 0.25 - 2 * a - (a + 2 * a + (3 - 18 * a) / 4 - 0.5)), a + 2 * a + (3 - 18 * a) / 4 - 0.5, 0.25 - 2.5 * a, 0.25 - 2.5 * a, True)),
        ("Oct_F3",    1 / 18.0, 1 / 14.0, lambda a: (0.5, (1 - 10 * a) / 4, 0.0, a + (1 - 10 * a) / 4, 0.0, a + (1 - 10 * a) / 4, False)),
    )
    for _, lo, hi, fn in seg_specs:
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

    print(f"[Test 2] Two-Sided Multi-Prime Boundary Tightness across 6 active segments ({tight_checks} pair checks): viols={tight_viols}")

    # -------------------------------------------------------------------------
    # [Test 3] Global Super-sqrt(p_0) Determinant Divisibility Law p_0 | det,
    #          Unique Rational Collision Formula & Opposite-Order Sign Law (7.72)
    # -------------------------------------------------------------------------
    tot_pairs_all = 0
    tot_colls_all = 0
    coll_viols = 0
    for p0_val in (101, 257, 521):
        x_d = int(math.sqrt(2.0 * p0_val) / 2.0)
        pt_map = {}
        fib_set = set()
        for w1 in range(x_d + 1, p0_val):
            for a_co in range(1, (p0_val - 1) // w1 + 1):
                rem = p0_val - a_co * w1
                for b_co in range(1, rem // (x_d + 1) + 1):
                    if rem % b_co == 0 and math.gcd(a_co, b_co) == 1:
                        w2 = rem // b_co
                        if w2 > x_d:
                            fib_set.add((a_co, b_co))
                            pt_map.setdefault((w1, w2), []).append((a_co, b_co))
        nf = len(fib_set)
        tot_pairs_all += nf * (nf - 1) // 2
        per_pair = {}
        for (w1, w2), flist in pt_map.items():
            if len(flist) > 1:
                for i in range(len(flist)):
                    for j in range(i + 1, len(flist)):
                        a, b = flist[i]
                        ap, bp = flist[j]
                        det = a * bp - ap * b
                        tot_colls_all += 1
                        pk = tuple(sorted(((a, b), (ap, bp))))
                        per_pair[pk] = per_pair.get(pk, 0) + 1
                        if det == 0 or det % p0_val != 0:
                            coll_viols += 1
                        else:
                            k_q = det // p0_val
                            if k_q * w1 != (bp - b) or k_q * w2 != (a - ap) or (a - ap) * (bp - b) <= 0:
                                coll_viols += 1
        if any(cnt > 1 for cnt in per_pair.values()):
            coll_viols += 1

    if coll_viols > 0:
        viol_count += 1

    elapsed = time.perf_counter() - t0
    coll_free_pct = 100.0 * (1.0 - tot_colls_all / max(1, tot_pairs_all))
    print(f"[Test 3] Global Fiber Pairs={tot_pairs_all}, Super-sqrt Single-Point Collisions={tot_colls_all} ({coll_free_pct:.3f}% collision-free!), viols={coll_viols}")
    print("-" * 98)
    print(f"SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.3f}s")
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
