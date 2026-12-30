#!/usr/bin/env python3
"""
Project 07Y — Zero-Error Pure-Stdlib Verification Script:
  1. [Test 1] Dual-to-Primal Bridge Unification (`A_{W_2} - A_{W_1} == B_{(W_1, W_2]}` & `B_{>W_0} == -F_{W_0}`),
     Zero-Remainder 3-Term Joint Cross-Cut `(7.58)`, Master Shifted Hybrid Polytope (`7*a_2 + 6*w_1 + 4*lam_2 < 6`
     & `2*a_2 + 6*w_1 + 5*lam_2 < 6`, Unifying `07U`, `07W`'s `(5/9, 1/9)` Kink, and `07X`'s Boomerang) +
     4-Prime Balanced-Semiprime Tightness, and Exact 4D `T_1 x T_2` Rational Cartography;
  2. [Test 2] Macroscopic `(log N_0)^2` Unsigned (`3/(4*pi^2)`) vs `(log 2 - 1/2) N_0 log N_0` Single-Prime
     (`k = 1`) vs `O_{RH}(N_0^{3/4 + eps})` Signed Dual Density Cancellation Law `(7.59)` & Bilinear
     `(k_1, k_2)`-Stratum Alternating Cancellation Matrix on Semiprimes `N_0 = 2 * p_0`;
  3. [Test 3] Exact Semiprime `N_0 = 2 * p_0` Dual GCD Collapse `gcd(M_1, M_2) in {1, 2}` (`Zero` `p_0`-Divisible
     Moduli for All `X >= 2`!) & Zero-Remainder Four-Subchannel Prime-Target Parity Reduction onto `p_0` `(7.60)`.
"""

import math
import sys
import time
from fractions import Fraction


def sieve_arithmetic(n_max: int):
    mu = [1] * (n_max + 1)
    omega = [0] * (n_max + 1)
    is_prime = [True] * (n_max + 1)
    lam = [0.0] * (n_max + 1)
    is_prime[0] = is_prime[1] = False
    for p in range(2, n_max + 1):
        if is_prime[p]:
            lp = math.log(p)
            pk = p
            while pk <= n_max:
                lam[pk] = lp
                pk *= p
            for m in range(p, n_max + 1, p):
                if m > p:
                    is_prime[m] = False
                mu[m] = -mu[m]
                omega[m] += 1
            p2 = p * p
            for m in range(p2, n_max + 1, p2):
                mu[m] = 0
    return mu, omega, lam


def split_ii_star_closes(nu1: float, a2: float, b2: float, g: float, bin_val: float, eps: float = 1e-10) -> bool:
    mu2 = a2 + b2
    if bin_val < -eps or bin_val > mu2 + eps:
        return False
    if not (2.0 * mu2 + nu1 < 2.0 + g - eps and mu2 + nu1 < 1.0 + bin_val + g - eps):
        return False
    if bin_val <= 0.25 + 1e-12 and (1.5 + mu2 + 3.0 * nu1 + bin_val < 4.0 + 2.0 * g - eps):
        return True
    if bin_val >= 0.25 - 1e-12 and (1.0 + mu2 + 3.0 * nu1 + 3.0 * bin_val < 4.0 + 2.0 * g - eps):
        return True
    return False


def corner_ok(aout: float, bout2: float, mu2: float, g: float, hexp: float,
              ku: float, lvl: float, b_val: float, m_raw: float, dv: float, eps: float = 1e-10) -> bool:
    base2 = 2.0 * (aout + bout2) + (2.0 * mu2 - dv - 2.0 * g) + 2.0 * lvl + ku - 2.0 * hexp
    t1 = max(0.0, 0.5 - g - lvl)
    t2 = max(0.0, ku + b_val - lvl)
    t3 = max(0.0, m_raw)
    return base2 + t1 + t2 + t3 < 4.0 - eps


def split_iii_general_closes(nu1: float, ain: float, mu2: float, bin2: float, eps: float = 1e-10) -> bool:
    aout = nu1 - ain
    bout2 = mu2 - bin2
    hexp = mu2 + nu1 - 1.0
    if ain < -eps or ain > nu1 + eps or bin2 < -eps or bin2 > mu2 + eps or bout2 > nu1 + eps:
        return False
    if not (1.0 + aout + bout2 < 2.0 - eps and aout + 2.0 * mu2 < 2.0 - eps):
        return False
    return (
        corner_ok(aout, bout2, mu2, 0.0, hexp, nu1 + ain - bout2, 2.0 * ain + 2.0 * bin2, hexp + ain + bin2, hexp - ain - bin2, 0.0, eps)
        and corner_ok(aout, bout2, mu2, 0.0, hexp, nu1 + ain - bout2, 2.0 * ain + bin2, hexp + ain, hexp - ain, bin2, eps)
        and corner_ok(aout, bout2, mu2, 0.0, hexp, nu1 - bout2, ain + 2.0 * bin2, hexp + bin2, hexp - bin2, 0.0, eps)
        and corner_ok(aout, bout2, mu2, 0.0, hexp, nu1 - bout2, ain + bin2, hexp, hexp, bin2, eps)
    )


def poly_int_frac(coeffs, a: Fraction, b: Fraction) -> Fraction:
    res = Fraction(0)
    for k, c in enumerate(coeffs):
        res += Fraction(c) * (b ** (k + 1) - a ** (k + 1)) / (k + 1)
    return res


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 92)
    print("Project 07Y: Unified Primal-Dual Cross-Cut, Dual k-Prime Density Law & Semiprime Parity")
    print("=" * 92)

    mu, omega, lam = sieve_arithmetic(20000)

    # -------------------------------------------------------------------------
    # [Test 1] Dual-to-Primal Bridge, Joint Cross-Cut (7.58), Master Shifted
    #          Hybrid Polytope + Tightness, & Exact 4D T_1 x T_2 Cartography
    # -------------------------------------------------------------------------
    max_band_err = 0.0
    max_bridge_err = 0.0
    max_crosscut_err = 0.0
    bridge_checks = 0

    configs = [
        (400, 8, 26),
        (706, 10, 35),
        (1006, 12, 43),
        (1418, 14, 52),
        (2018, 17, 63),
    ]
    for n0, x_cut, w0_cut in configs:
        a_x = [0.0] * (n0 + 1)
        a_w0 = [0.0] * (n0 + 1)
        b_gt_x = [0.0] * (n0 + 1)
        b_band = [0.0] * (n0 + 1)
        b_gt_w0 = [0.0] * (n0 + 1)
        f_w0 = [0.0] * (n0 + 1)
        h_w0 = [0] * (n0 + 1)

        for u in range(1, w0_cut + 1):
            if mu[u] != 0:
                for m in range(1, n0 // u + 1):
                    n_val = u * m
                    h_w0[n_val] += mu[u]
                    if m >= 2:
                        lg_m = math.log(m)
                        a_w0[n_val] += mu[u] * lg_m
                        if u <= x_cut:
                            a_x[n_val] += mu[u] * lg_m

        for w in range(x_cut + 1, n0 + 1):
            if mu[w] != 0:
                for m in range(2, n0 // w + 1):
                    val = math.log(m) * mu[w]
                    b_gt_x[m * w] += val
                    if w <= w0_cut:
                        b_band[m * w] += val
                    else:
                        b_gt_w0[m * w] += val

        for d in range(w0_cut + 1, n0 + 1):
            if h_w0[d] != 0:
                for q in range(2, n0 // d + 1):
                    if lam[q] != 0.0:
                        f_w0[q * d] += lam[q] * h_w0[d]

        for n in range(1, n0 + 1):
            bridge_checks += 1
            max_band_err = max(max_band_err, abs((a_w0[n] - a_x[n]) - b_band[n]))
            max_bridge_err = max(max_bridge_err, abs(b_gt_w0[n] - (-f_w0[n])))

        d2_exact = sum(b_gt_x[n] * b_gt_x[n0 - n] for n in range(1, n0))
        term_i = sum(b_band[n] * b_band[n0 - n] for n in range(1, n0))
        term_ii = sum(b_band[n] * f_w0[n0 - n] for n in range(1, n0))
        term_iii = sum(f_w0[n] * f_w0[n0 - n] for n in range(1, n0))
        max_crosscut_err = max(max_crosscut_err, abs(d2_exact - (term_i - 2.0 * term_ii + term_iii)))

    if max_band_err > 1e-11 or max_bridge_err > 1e-11 or max_crosscut_err > 1e-10:
        viol_count += 1

    # Master Shifted Hybrid Polytope sufficiency & 4-prime balanced-semiprime tightness
    master_checks = 0
    master_viols = 0
    for iw in range(11):
        w1 = 0.5 + (6.0 / 11.0 - 0.5) * iw / 10.0
        lmax = (6.0 - 6.0 * w1) / 5.0
        for il in range(6):
            lam2 = 0.5 + (lmax - 0.5) * il / 5.0
            a2_cap = min((6.0 - 6.0 * w1 - 4.0 * lam2) / 7.0, (6.0 - 6.0 * w1 - 5.0 * lam2) / 2.0) - 1e-4
            if a2_cap <= 0.0:
                continue
            for ia in range(5):
                a2 = a2_cap * ia / 4.0
                for b2 in (0.5, 0.5 * (0.5 + lam2), lam2):
                    if w1 + a2 + b2 < 1.0 - 1e-9:
                        continue
                    for id2 in range(9):
                        d2p = 0.5 * b2 * id2 / 8.0
                        for id1 in range(id2 + 1):
                            d1p = 0.5 * b2 * id1 / 8.0
                            master_checks += 1
                            ok = 2.0 * (a2 + d1p + d2p) + 3.0 * w1 < 2.0 - 1e-9
                            if not ok:
                                for bv in (a2 + d1p + d2p, a2, d1p, d2p, a2 + d1p, a2 + d2p, d1p + d2p):
                                    if split_ii_star_closes(w1, a2, b2, 0.0, bv, 1e-9):
                                        ok = True
                                        break
                            if not ok:
                                master_viols += 1

    tight_checks = 0
    tight_viols = 0
    for iw in range(51):
        w1 = 0.5 + (6.0 / 11.0 - 0.5) * iw / 50.0
        a2 = (4.0 - 6.0 * w1) / 7.0
        b2 = 0.5
        e2p = 0.5 * w1
        d2p = w1 - 0.5 + a2
        tight_checks += 1
        ok = (
            (w1 + a2 + b2 < 1.0 - 1e-10)
            or (1.0 - e2p < w1 - 1e-10)
            or (w1 + a2 < a2 + b2 - 1e-10)
            or (2.0 * (a2 + d2p) + 3.0 * w1 < 2.0 - 1e-10)
            or (2.0 * e2p + 3.0 * (a2 + b2) < 2.0 - 1e-10)
        )
        for bv in (0.0, a2, d2p, a2 + d2p):
            if split_ii_star_closes(w1, a2, b2, 0.0, bv, 1e-10):
                ok = True
        for av in (0.0, e2p, 2.0 * e2p):
            if split_ii_star_closes(a2 + b2, 0.0, w1, 0.0, av, 1e-10):
                ok = True
            for bv in (0.0, a2, d2p, a2 + d2p):
                if split_iii_general_closes(w1, av, a2 + b2, bv, 1e-10) or split_iii_general_closes(a2 + b2, bv, w1, av, 1e-10):
                    ok = True
        if ok:
            tight_viols += 1

    # Exact rational 4D T_1 x T_2 shares (Vol(T_1 x T_2) = 1 / 64):
    # 07X Boomerang: 2 * int_{1/2}^{6/11} (1 - w1) * int_{w1}^{(6-6*w1)/5} (1 - w2) dw2 dw1
    c_07x = [
        Fraction(24, 25),
        Fraction(-62, 25),
        Fraction(27, 25),
        Fraction(11, 25),
    ]
    vol_07x_4d = poly_int_frac(c_07x, Fraction(1, 2), Fraction(6, 11))
    share_07x_4d = vol_07x_4d / Fraction(1, 64)

    # Term I at lam0 = 6/11: ([w - w^2/2]_{1/2}^{6/11})^2 / (1/64) = (21/121)^2 = 441 / 14641
    area_t_i = (Fraction(6, 11) - Fraction(18, 121)) - (Fraction(1, 2) - Fraction(1, 8))
    share_term_i_4d = (area_t_i * area_t_i) / Fraction(1, 64)

    # Dual-First Cross-Cut at lam0 = 6/11 with adaptive sub-shift lam2*(w1):
    # Compute high-resolution 4D share in T_1 x T_2:
    vol_ii_4d = 0.0
    m_w = 400
    lam0_f = 6.0 / 11.0
    dw1 = (lam0_f - 0.5) / m_w
    for iw in range(m_w):
        w1 = 0.5 + (iw + 0.5) * dw1
        lmax = (6.0 - 6.0 * w1) / 5.0
        # Optimal kink between 7*a2 + 6*w1 + 4*lam2 = 6 and 2*a2 + 6*w1 + 5*lam2 = 6 is lam_kink = (10 - 10*w1)/9?
        # Check: subtract -> 5*a2 - lam2 = 0 => lam2 = 5*a2 => 27*a2 = 6 - 6*w1 => a2 = (2 - 2*w1)/9, lam2 = (10 - 10*w1)/9!
        lam_k = max(lam0_f, min(lmax, (10.0 - 10.0 * w1) / 9.0))
        abot = max(0.0, min((6.0 - 6.0 * w1 - 4.0 * lam_k) / 7.0, (6.0 - 6.0 * w1 - 5.0 * lam_k) / 2.0))
        area_dual_band = (lam_k - 0.5 * lam_k * lam_k) - (lam0_f - 0.5 * lam0_f * lam0_f)
        area_prim_bot = abot * (1.0 - lam_k) - 0.5 * abot * abot
        vol_ii_4d += 2.0 * (1.0 - w1) * (area_dual_band + area_prim_bot) * dw1
    share_dualfirst_4d = float(share_term_i_4d) + vol_ii_4d * 64.0

    if master_viols > 0 or tight_viols > 0 or share_07x_4d != Fraction(2119, 33275) or share_term_i_4d != Fraction(441, 14641):
        viol_count += 1

    print(f"[Test 1] Bridge & Cross-Cut (7.58) ({bridge_checks} checks): band_err={max_band_err:.2e}, bridge_err={max_bridge_err:.2e}, eq58_err={max_crosscut_err:.2e}")
    print(f"         Master Shifted Hybrid ({master_checks} checks): viols={master_viols} | 4-Prime Tightness ({tight_checks} pts): viols={tight_viols}")
    print(f"         Exact 4D T1xT2 Shares: 07X={share_07x_4d} ({float(share_07x_4d)*100:.4f}%), Term_I={share_term_i_4d} ({float(share_term_i_4d)*100:.4f}%), DualFirst_07Y={share_dualfirst_4d*100:.4f}% (+{(share_dualfirst_4d/float(share_07x_4d)-1)*100:.2f}% over 07X)")

    # -------------------------------------------------------------------------
    # [Test 2] Macroscopic (log N_0)^2 / (log N_0)^1 vs O_{RH}(N_0^{3/4+eps})
    #          Dual Density Cancellation Law (7.59) & Semiprime (k1, k2) Matrix
    # -------------------------------------------------------------------------
    c_uns_th = 3.0 / (4.0 * math.pi * math.pi)
    c_k1_th = math.log(2.0) - 0.5
    density_viols = 0
    collapse_ratios = []

    for y_val in (4000, 10000, 20000):
        x_val = int(math.sqrt(y_val))
        s_uns = 0.0
        s_k1 = 0.0
        s_sig = 0.0
        for w in range(x_val + 1, y_val + 1):
            if mu[w] == 0:
                continue
            lg_fac = math.lgamma(y_val // w + 1)
            s_uns += lg_fac
            s_sig += mu[w] * lg_fac
            if omega[w] == 1:
                s_k1 += lg_fac
        ratio = s_uns / max(1e-9, abs(s_sig))
        collapse_ratios.append((y_val, s_uns / (y_val * math.log(y_val) ** 2), s_k1 / (y_val * math.log(y_val)), abs(s_sig) / (y_val ** 0.75), ratio))
        if ratio < 20.0 or s_k1 <= 0.0:
            density_viols += 1

    # Bilinear (k_1, k_2) stratum matrix on worst-case semiprime N_0 = 2 * 1009 = 2018:
    n0_sp = 2018
    x_sp = 17
    b_strata = {}
    for w in range(x_sp + 1, n0_sp + 1):
        if mu[w] == 0:
            continue
        k = omega[w]
        arr = b_strata.setdefault(k, [0.0] * (n0_sp + 1))
        for m in range(2, n0_sp // w + 1):
            arr[m * w] += math.log(m) * mu[w]

    d2_k11 = sum(b_strata[1][n] * b_strata[1][n0_sp - n] for n in range(1, n0_sp))
    d2_tot_sp = 0.0
    d2_abs_strata = 0.0
    for k1, arr1 in b_strata.items():
        for k2, arr2 in b_strata.items():
            blk = sum(arr1[n] * arr2[n0_sp - n] for n in range(1, n0_sp))
            d2_tot_sp += blk
            d2_abs_strata += abs(blk)

    stratum_cancel_factor = d2_abs_strata / max(1e-9, abs(d2_tot_sp))
    if d2_k11 <= 0.0 or stratum_cancel_factor < 10.0:
        density_viols += 1
    viol_count += density_viols

    y_last, r_uns, r_k1, r_rh, r_col = collapse_ratios[-1]
    print(f"[Test 2] Dual Density Law (7.59) at Y={y_last}: uns/(Y log^2 Y)={r_uns:.5f} (th={c_uns_th:.5f}), k1/(Y log Y)={r_k1:.5f} (th={c_k1_th:.5f}), |sig|/Y^(3/4)={r_rh:.4f} ({r_col:.1f}x collapse)")
    print(f"         Semiprime N0=2018 (k1,k2)-Strata: D2^(1,1)=+{d2_k11:.1f} (>0 macroscopic!), sum|D2^(k1,k2)|/|D2|={stratum_cancel_factor:.2f}x alternating cancellation")

    # -------------------------------------------------------------------------
    # [Test 3] Semiprime N_0 = 2 * p_0 Dual GCD Collapse gcd(M_1, M_2) in {1, 2}
    #          & Four-Subchannel Prime-Target Parity Reduction onto p_0 (7.60)
    # -------------------------------------------------------------------------
    gcd_checks = 0
    gcd_viols = 0
    max_eq60_err = 0.0

    for p0 in (353, 503, 1009, 1499):
        n0 = 2 * p0
        x_cut = max(2, int(math.sqrt(n0) / 2.5))
        b_gt = [0.0] * (n0 + 1)
        for w in range(x_cut + 1, n0 + 1):
            if mu[w] != 0:
                for m in range(2, n0 // w + 1):
                    b_gt[m * w] += math.log(m) * mu[w]
        d2_ref = sum(b_gt[n] * b_gt[n0 - n] for n in range(1, n0))

        for w1 in range(x_cut + 1, n0):
            if mu[w1] == 0:
                continue
            for m1 in range(2, (n0 - 1) // w1 + 1):
                rem = n0 - m1 * w1
                for m2 in range(2, rem // (x_cut + 1) + 1):
                    if rem % m2 != 0:
                        continue
                    w2 = rem // m2
                    if w2 <= x_cut or mu[w2] == 0:
                        continue
                    gcd_checks += 1
                    g_m = math.gcd(m1, m2)
                    if m1 >= p0 or m2 >= p0 or g_m not in (1, 2):
                        gcd_viols += 1

        # 4-subchannel prime-target reduction onto p_0 (7.60):
        c_g2 = 0.0
        for w1 in range(x_cut + 1, p0):
            if mu[w1] == 0:
                continue
            for m1p in range(1, (p0 - 1) // w1 + 1):
                rem = p0 - m1p * w1
                for m2p in range(1, rem // (x_cut + 1) + 1):
                    if rem % m2p != 0:
                        continue
                    w2 = rem // m2p
                    if w2 > x_cut and mu[w2] != 0 and math.gcd(m1p, m2p) == 1:
                        c_g2 += math.log(2 * m1p) * math.log(2 * m2p) * mu[w1] * mu[w2]

        c_odd_evenw = 0.0
        for w1p in range(x_cut // 2 + 1, p0):
            if w1p % 2 == 0 or mu[w1p] == 0:
                continue
            for m1 in range(3, (p0 - 1) // w1p + 1, 2):
                rem = p0 - m1 * w1p
                for m2 in range(3, (2 * rem) // (x_cut + 1) + 2, 2):
                    if m2 <= 0 or rem % m2 != 0:
                        continue
                    w2p = rem // m2
                    if 2 * w2p > x_cut and w2p % 2 == 1 and mu[w2p] != 0 and math.gcd(m1, m2) == 1:
                        c_odd_evenw += math.log(m1) * math.log(m2) * mu[w1p] * mu[w2p]

        c_mix = 0.0
        for w1p in range(x_cut // 2 + 1, p0):
            if w1p % 2 == 0 or mu[w1p] == 0:
                continue
            for m1 in range(3, (p0 - 1) // w1p + 1, 2):
                rem = p0 - m1 * w1p
                for m2p in range(1, rem // (x_cut + 1) + 1):
                    if rem % m2p != 0:
                        continue
                    w2 = rem // m2p
                    if w2 > x_cut and mu[w2] != 0 and math.gcd(m1, 2 * m2p) == 1:
                        c_mix += math.log(m1) * math.log(2 * m2p) * mu[w1p] * mu[w2]

        c_allodd = 0.0
        for w1 in range(x_cut + 1, n0):
            if w1 % 2 == 0 or mu[w1] == 0:
                continue
            for m1 in range(3, (n0 - 1) // w1 + 1, 2):
                rem = n0 - m1 * w1
                for m2 in range(3, rem // (x_cut + 1) + 1, 2):
                    if rem % m2 != 0:
                        continue
                    w2 = rem // m2
                    if w2 > x_cut and w2 % 2 == 1 and mu[w2] != 0 and math.gcd(m1, m2) == 1:
                        c_allodd += math.log(m1) * math.log(m2) * mu[w1] * mu[w2]

        max_eq60_err = max(max_eq60_err, abs(d2_ref - (c_g2 + c_odd_evenw - 2.0 * c_mix + c_allodd)))

    if gcd_viols > 0 or max_eq60_err > 1e-10:
        viol_count += 1

    elapsed = time.perf_counter() - t0
    print(f"[Test 3] Semiprime Dual GCD & Parity Reduction (7.60) ({gcd_checks} summands across 4 semiprimes): gcd_viols={gcd_viols}, eq60_err={max_eq60_err:.2e}")
    print("-" * 92)
    print(f"SUMMARY: viol_count = {viol_count}, elapsed = {elapsed:.3f}s")
    return 0 if viol_count == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
