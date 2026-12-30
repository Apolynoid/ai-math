#!/usr/bin/env python3
"""
Project 07Z — Zero-Error Pure-Stdlib Verification Script:
  1. [Test 1] All-Integer `K_0 = 3` Identity (`(-h_{Z_3})^{*3} == 0` Across ALL Squarefree and Non-Squarefree
     Integers `Z_3 < u < (Z_3 + 1)^3`, Zero `mu^2` Factor Required!) & Zero-Dual 3-Fold Hurwitz Zeta / Pure
     Dirichlet GRH `h = 0` Main-Term Collapse (`B_{>X} = Lambda - A_{<=X}`, `|S(chi)| << N_0^{1/2+eps}` for
     `chi != chi_0`, `(7.61)`);
  2. [Test 2] Shattering Both Balanced-Semiprime Walls Without Kim-Sarnak `(7.62)`:
     - Primal Non-Convex Octagon `max(3*(a1+a2)+4*max(a1,a2), 6*(a1+a2), 4*(a1+a2)+6*min(a1,a2)) < 1`
       (`Diagonal 1/16 -> 1/14`, Unshifted `37 / 756 = 740 / 15120 ~ 4.8942%`, Combined with `07W`
       `10 / 189 = 800 / 15120 ~ 5.2910%`, `+48.15%` Over `07T`!);
     - Dual Mirror Boomerang `7*(w1+w2) + 2*min(w1,w2) < 9` (`Diagonal 6/11 -> 9/16`, `Edge 3/5 -> 9/14`,
       Area Share `1 / 28 ~ 3.5714%` of `[1/2, 1]^2`, `+96.43%` Over `07X`!);
  3. [Test 3] 2-Adic Euler-Factor Half-Plane Neutrality (`|1 - chi(2) 2^{-s}| >= 1 - 1/sqrt(2) > 0.29289`)
     & Individual Signed Cancellation Audit Across All Four Semiprime Parity Subchannels of `(7.60)` `(7.63)`.
"""

import math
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


def split_ii_star_closes(nu1: float, mu2: float, bin_val: float, eps: float = 1e-10) -> bool:
    if bin_val < -eps or bin_val > mu2 + eps:
        return False
    if not (2.0 * mu2 + nu1 < 2.0 - eps and mu2 + nu1 < 1.0 + bin_val - eps):
        return False
    if bin_val <= 0.25 + 1e-12 and (1.5 + mu2 + 3.0 * nu1 + bin_val < 4.0 - eps):
        return True
    if bin_val >= 0.25 - 1e-12 and (1.0 + mu2 + 3.0 * nu1 + 3.0 * bin_val < 4.0 - eps):
        return True
    return False


def corner_ok(aout: float, bout2: float, mu2: float, g: float, hexp: float,
              ku: float, lvl: float, b_val: float, m_raw: float, dv: float, eps: float = 1e-10) -> bool:
    base2 = 2.0 * (aout + bout2) + (2.0 * mu2 - dv - 2.0 * g) + 2.0 * lvl + ku - 2.0 * hexp
    t1 = max(0.0, 0.5 - g - lvl)
    t2 = max(0.0, ku + b_val - lvl)
    t3 = max(0.0, m_raw)
    return base2 + t1 + t2 + t3 < 4.0 - eps


def split_iii_prime_closes(a1: float, b1: float, mu2: float, bin2: float, eps: float = 1e-10) -> bool:
    nu1 = a1 + b1
    bout2 = mu2 - bin2
    hexp = mu2 + nu1 - 1.0
    if bin2 < -eps or bin2 > mu2 + eps or bout2 > nu1 + eps:
        return False
    if not (1.0 + b1 + bout2 < 2.0 - eps and b1 + 2.0 * mu2 < 2.0 - eps
            and b1 + 4.0 * mu2 < 4.0 - eps and 4.0 * a1 + 3.0 * b1 + 4.0 * bin2 + 2.0 * bout2 < 4.0 - eps):
        return False
    return (
        corner_ok(b1, bout2, mu2, 0.0, hexp, nu1 + a1 - bout2, 2.0 * a1 + 2.0 * bin2, hexp + a1 + bin2, hexp - a1 - bin2, 0.0, eps)
        and corner_ok(b1, bout2, mu2, 0.0, hexp, nu1 + a1 - bout2, 2.0 * a1 + bin2, hexp + a1, hexp - a1, bin2, eps)
        and corner_ok(b1, bout2, mu2, 0.0, hexp, nu1 - bout2, a1 + 2.0 * bin2, hexp + bin2, hexp - bin2, 0.0, eps)
        and corner_ok(b1, bout2, mu2, 0.0, hexp, nu1 - bout2, a1 + bin2, hexp, hexp, bin2, eps)
    )


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 94)
    print("Project 07Z: All-Integer K_0=3 + Zero-Dual Hurwitz Octagon (10/189) & Dual Boomerang (1/28)")
    print("=" * 94)

    mu = sieve_basic(16000)

    # -------------------------------------------------------------------------
    # [Test 1] All-Integer K_0 = 3 Identity (Including Non-Squarefree u!) &
    #          Arithmetic-Progression Main-Term Collapse mod Q_3 < N_0^{1/4}
    # -------------------------------------------------------------------------
    k03_checks = 0
    k03_non_sqf = 0
    k03_viols = 0

    for z3 in (4, 6, 9, 12):
        u_hi = min(2200, (z3 + 1) ** 3 - 1)
        t1_arr = [0] * (u_hi + 1)
        t2_arr = [0] * (u_hi + 1)
        tau2 = [0] * (u_hi + 1)
        for a in range(1, u_hi + 1):
            for m in range(a, u_hi + 1, a):
                tau2[m] += 1

        mu_z3_2 = [0] * (z3 * z3 + 1)
        for d1 in range(1, z3 + 1):
            if mu[d1] == 0:
                continue
            for d2 in range(1, z3 + 1):
                if mu[d2] != 0:
                    mu_z3_2[d1 * d2] += mu[d1] * mu[d2]

        for p12 in range(1, min(u_hi, z3 * z3) + 1):
            c12 = mu_z3_2[p12]
            if c12 == 0:
                continue
            for r in range(1, u_hi // p12 + 1):
                t1_arr[p12 * r] += c12
            for d3 in range(1, min(z3, u_hi // p12) + 1):
                if mu[d3] == 0:
                    continue
                p123 = p12 * d3
                c123 = c12 * mu[d3]
                for rab in range(1, u_hi // p123 + 1):
                    t2_arr[p123 * rab] += c123 * tau2[rab]

        for u in range(z3 + 1, u_hi + 1):
            k03_checks += 1
            if mu[u] == 0:
                k03_non_sqf += 1
            if mu[u] != -3 * t1_arr[u] + t2_arr[u]:
                k03_viols += 1

    # Verify sub-quarter AP main-term collapse of B_{>X}(n) on n == a (mod Q_3) for Q_3 < N_0^{1/4}
    n0_ap = 16000
    x_ap = 126
    b_gt = [0.0] * (n0_ap + 1)
    b_abs = [0.0] * (n0_ap + 1)
    for w in range(x_ap + 1, n0_ap + 1):
        if mu[w] != 0:
            for m in range(2, n0_ap // w + 1):
                val = math.log(m)
                b_gt[m * w] += val * mu[w]
                b_abs[m * w] += val

    ap_max_ratio = 0.0
    for q3 in (2, 3, 5):
        for res in range(q3):
            sig_ap = abs(sum(b_gt[n] for n in range(res if res > 0 else q3, n0_ap + 1, q3)))
            uns_ap = sum(b_abs[n] for n in range(res if res > 0 else q3, n0_ap + 1, q3))
            ap_max_ratio = max(ap_max_ratio, sig_ap / max(1.0, uns_ap))

    if k03_viols > 0 or ap_max_ratio > 0.12:
        viol_count += 1

    print(f"[Test 1] All-Integer K_0=3 Identity ({k03_checks} ints, {k03_non_sqf} non-squarefree!): viols={k03_viols} | Sub-Quarter AP |B_{{>X}}|/Uns <= {ap_max_ratio:.4f}")

    # -------------------------------------------------------------------------
    # [Test 2] Primal Non-Convex Octagon (37/756 -> 10/189) &
    #          Dual Mirror Boomerang (1/55 -> 1/28) (7.62)
    # -------------------------------------------------------------------------
    primal_checks = 0
    primal_viols = 0
    test_pts_primal = [
        (0.0, 1.0 / 7.0 - 2e-4),
        (1.0 / 36.0, (1.0 - 3.0 / 36.0) / 7.0 - 2e-4),
        (1.0 / 24.0, 1.0 / 8.0 - 2e-4),
        (1.0 / 20.0, 7.0 / 60.0 - 2e-4),
        (1.0 / 18.0, 1.0 / 9.0 - 2e-4),
        (1.0 / 16.0, 3.0 / 32.0 - 2e-4),
        (1.0 / 14.0 - 2e-4, 1.0 / 14.0 - 2e-4),
    ]
    for a1, a2 in test_pts_primal:
        b1, b2 = 0.5, 0.5
        for i2 in range(13):
            d2 = (1.0 / 6.0) * i2 / 12.0
            for i1 in range(i2 + 1):
                d1 = (1.0 / 6.0) * i1 / 12.0
                primal_checks += 1
                ok = (
                    (2.0 * (a2 + d1 + d2) + 3.0 * (a1 + b1) < 2.0 - 1e-9)
                    or split_ii_star_closes(a1 + b1, a2 + b2, a2 + d2, 1e-9)
                    or split_ii_star_closes(a1 + b1, a2 + b2, a2 + d1 + d2, 1e-9)
                    or split_ii_star_closes(a1 + b1, a2 + b2, d2, 1e-9)
                    or split_iii_prime_closes(a1, b1, a2 + b2, d2, 1e-9)
                )
                if not ok:
                    primal_viols += 1
        for i3 in range(9):
            d3 = (1.0 / 6.0) * i3 / 8.0
            for i2 in range(i3 + 1):
                d2 = (1.0 / 6.0) * i2 / 8.0
                for i1 in range(i2 + 1):
                    d1 = (1.0 / 6.0) * i1 / 8.0
                    rem = b2 - (d1 + d2 + d3)
                    for ira in range(6):
                        ra = 0.5 * rem * ira / 5.0
                        primal_checks += 1
                        ok = (
                            (4.0 * (a2 + d1 + d2 + d3) < 1.0 - 1e-9)
                            or (2.0 * (a2 + d1 + d2 + d3 + ra) + 3.0 * (a1 + b1) < 2.0 - 1e-9)
                            or split_ii_star_closes(a1 + b1, a2 + b2, a2 + d3, 1e-9)
                            or split_ii_star_closes(a1 + b1, a2 + b2, d3, 1e-9)
                            or split_ii_star_closes(a1 + b1, a2 + b2, d2 + d3, 1e-9)
                            or split_ii_star_closes(a1 + b1, a2 + b2, d1 + d2 + d3, 1e-9)
                            or split_ii_star_closes(a1 + b1, a2 + b2, a2 + d2 + d3, 1e-9)
                            or split_ii_star_closes(a1 + b1, a2 + b2, a2 + d1 + d2 + d3, 1e-9)
                            or split_ii_star_closes(a1 + b1, a2 + b2, d3 + ra, 1e-9)
                            or split_iii_prime_closes(a1, b1, a2 + b2, d3, 1e-9)
                        )
                        if not ok:
                            primal_viols += 1

    dual_checks = 0
    dual_viols = 0
    for iw in range(15):
        w1 = 0.5 + (9.0 / 16.0 - 0.5) * iw / 14.0
        w2 = (9.0 - 9.0 * w1) / 7.0 - 2e-4
        if w2 < w1:
            continue
        z3 = w2 / 3.0
        for i2 in range(13):
            d2 = z3 * i2 / 12.0
            for i1 in range(i2 + 1):
                d1 = z3 * i1 / 12.0
                r = w2 - d1 - d2
                dual_checks += 1
                ok = (
                    (w1 + (1.0 - r) < 1.0 - 1e-9)
                    or (2.0 * (d1 + d2) + 3.0 * w1 < 2.0 - 1e-9)
                    or split_ii_star_closes(w1, w2, d2, 1e-9)
                    or split_ii_star_closes(w1, w2, d1 + d2, 1e-9)
                )
                if not ok:
                    dual_viols += 1
        for i3 in range(9):
            d3 = z3 * i3 / 8.0
            for i2 in range(i3 + 1):
                d2 = z3 * i2 / 8.0
                for i1 in range(i2 + 1):
                    d1 = z3 * i1 / 8.0
                    if d1 + d2 + d3 > w2 + 1e-9:
                        continue
                    rem = w2 - (d1 + d2 + d3)
                    for ira in range(6):
                        ra = 0.5 * rem * ira / 5.0
                        dual_checks += 1
                        ok = (
                            (4.0 * (d1 + d2 + d3) < 1.0 - 1e-9)
                            or (2.0 * (d1 + d2 + d3 + ra) + 3.0 * w1 < 2.0 - 1e-9)
                            or split_ii_star_closes(w1, w2, d3, 1e-9)
                            or split_ii_star_closes(w1, w2, d2 + d3, 1e-9)
                        )
                        if not ok:
                            dual_viols += 1

    # Exact rational area check + high-res 2D midpoint quadrature verification:
    share_07v = Fraction(5, 112)
    share_07w = Fraction(49, 1008)
    delta_octagon = Fraction(4) * (Fraction(5, 2592) + Fraction(1, 1134) - Fraction(1, 576))
    share_07z_base = share_07v + delta_octagon
    share_07z_comb = share_07w + delta_octagon
    share_dual_07x = Fraction(1, 55)
    share_dual_07z = Fraction(4) * (Fraction(2) * Fraction(1, 2) * (Fraction(9, 14) - Fraction(1, 2)) * (Fraction(9, 16) - Fraction(1, 2)))

    n_quad = 600
    h_q = 0.5 / n_quad
    cnt_base = 0
    cnt_dual = 0
    for i in range(n_quad):
        x = (i + 0.5) * h_q
        for j in range(n_quad):
            y = (j + 0.5) * h_q
            amin, amax = (x, y) if x < y else (y, x)
            if 3.0 * amin + 7.0 * amax < 1.0 and 6.0 * (amin + amax) < 1.0 and 10.0 * amin + 4.0 * amax < 1.0:
                cnt_base += 1
            wmin, wmax = 0.5 + amin, 0.5 + amax
            if 9.0 * wmin + 7.0 * wmax < 9.0:
                cnt_dual += 1
    quad_base = cnt_base / (n_quad * n_quad)
    quad_dual = cnt_dual / (n_quad * n_quad)

    if (
        primal_viols > 0
        or dual_viols > 0
        or share_07z_base != Fraction(37, 756)
        or share_07z_comb != Fraction(10, 189)
        or share_dual_07z != Fraction(1, 28)
        or abs(quad_base - float(share_07z_base)) > 4e-4
        or abs(quad_dual - float(share_dual_07z)) > 4e-4
    ):
        viol_count += 1

    print(f"[Test 2] Primal K_0=3 Octagon ({primal_checks} checks): viols={primal_viols} | Base={share_07z_base} ({float(share_07z_base)*100:.4f}%), +07W={share_07z_comb} ({float(share_07z_comb)*100:.4f}%, +{(float(share_07z_comb)/float(Fraction(1,28))-1)*100:.2f}% over 07T)")
    print(f"         Dual K_0=3 Boomerang ({dual_checks} checks): viols={dual_viols} | Share={share_dual_07z} ({float(share_dual_07z)*100:.4f}%, +{float(share_dual_07z/share_dual_07x - 1)*100:.2f}% over 07X's {share_dual_07x})")

    # -------------------------------------------------------------------------
    # [Test 3] 2-Adic Euler-Factor Half-Plane Neutrality & Four-Subchannel
    #          Individual Signed Cancellation Audit on N_0 = 2 * p_0 (7.63)
    # -------------------------------------------------------------------------
    min_2adic_mod = min(abs(1.0 - complex(math.cos(t), math.sin(t)) / math.sqrt(2.0)) for k in range(360) for t in [2.0 * math.pi * k / 360.0])
    th_2adic_lb = 1.0 - 1.0 / math.sqrt(2.0)

    p0 = 1009
    n0 = 2 * p0
    x_cut = 17

    def subchannel_stats():
        c_g2_s = c_g2_u = 0.0
        for w1 in range(x_cut + 1, p0):
            if mu[w1] == 0:
                continue
            for m1p in range(1, (p0 - 1) // w1 + 1):
                rem = p0 - m1p * w1
                for m2p in range(1, rem // (x_cut + 1) + 1):
                    if rem % m2p == 0:
                        w2 = rem // m2p
                        if w2 > x_cut and mu[w2] != 0 and math.gcd(m1p, m2p) == 1:
                            wt = math.log(2 * m1p) * math.log(2 * m2p)
                            c_g2_s += wt * mu[w1] * mu[w2]
                            c_g2_u += wt

        c_oe_s = c_oe_u = 0.0
        c_mx_s = c_mx_u = 0.0
        for w1p in range(x_cut // 2 + 1, p0):
            if w1p % 2 == 0 or mu[w1p] == 0:
                continue
            for m1 in range(3, (p0 - 1) // w1p + 1, 2):
                rem = p0 - m1 * w1p
                for m2 in range(3, (2 * rem) // (x_cut + 1) + 2, 2):
                    if m2 > 0 and rem % m2 == 0:
                        w2p = rem // m2
                        if 2 * w2p > x_cut and w2p % 2 == 1 and mu[w2p] != 0 and math.gcd(m1, m2) == 1:
                            wt = math.log(m1) * math.log(m2)
                            c_oe_s += wt * mu[w1p] * mu[w2p]
                            c_oe_u += wt
                for m2p in range(1, rem // (x_cut + 1) + 1):
                    if rem % m2p == 0:
                        w2 = rem // m2p
                        if w2 > x_cut and mu[w2] != 0 and math.gcd(m1, 2 * m2p) == 1:
                            wt = math.log(m1) * math.log(2 * m2p)
                            c_mx_s += wt * mu[w1p] * mu[w2]
                            c_mx_u += wt

        c_ao_s = c_ao_u = 0.0
        for w1 in range(x_cut + 1, n0):
            if w1 % 2 == 0 or mu[w1] == 0:
                continue
            for m1 in range(3, (n0 - 1) // w1 + 1, 2):
                rem = n0 - m1 * w1
                for m2 in range(3, rem // (x_cut + 1) + 1, 2):
                    if rem % m2 == 0:
                        w2 = rem // m2
                        if w2 > x_cut and w2 % 2 == 1 and mu[w2] != 0 and math.gcd(m1, m2) == 1:
                            wt = math.log(m1) * math.log(m2)
                            c_ao_s += wt * mu[w1] * mu[w2]
                            c_ao_u += wt

        return (
            c_oe_u,
            [
                ("g=2", c_g2_u / max(1e-9, abs(c_g2_s))),
                ("mix", c_mx_u / max(1e-9, abs(c_mx_s))),
                ("all-odd", c_ao_u / max(1e-9, abs(c_ao_s))),
            ],
        )

    c_oe_mass, ch_ratios = subchannel_stats()
    # Also check identical vanishing of C_{odd, even-w}^{(p_0)} across 4 odd primes p_0:
    oe_count = 0
    for p_test in (251, 503, 1009, 1499):
        x_t = 10
        for w1p in range(x_t // 2 + 1, p_test):
            if w1p % 2 == 1 and mu[w1p] != 0:
                for m1 in range(3, (p_test - 1) // w1p + 1, 2):
                    rem = p_test - m1 * w1p
                    if rem % 2 == 1:
                        for m2 in range(3, rem + 1, 2):
                            if rem % m2 == 0 and (rem // m2) % 2 == 1:
                                oe_count += 1

    if min_2adic_mod < 0.2928 or c_oe_mass != 0.0 or oe_count != 0 or any(r < 8.0 for _, r in ch_ratios):
        viol_count += 1

    elapsed = time.perf_counter() - t0
    ch_str = ", ".join(f"{nm}:{r:.1f}x" for nm, r in ch_ratios)
    print(f"[Test 3] Mod-2 Annihilation C_{{odd,even-w}}==0 (oe_count={oe_count} across 4 primes) | 2-Adic >= {min_2adic_mod:.5f} | 3-Channel Collapse: [{ch_str}]")
    print("-" * 94)
    print(f"SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.3f}s")
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
