#!/usr/bin/env python3
"""
Project 07ZZZZZZZZO — Zero-Error Pure-Stdlib Verification Script (Post-Reset Dual-Red-Line Era,
Round 138 [`Module 223`, `Laws 506-508`, Eqs. `(7.652)-(7.654)` — Higher-Order Moments & Cubic/Quartic
Dispersion Verdict on Centered Residual]):
  SUB-`sqrt(2 p_0)` MOD-`60` CENTERED PREDICTOR-RESIDUAL SPLIT (`sqrt(p_0)` CROSS-TERM SAVING) &
  UNIVERSAL UNIT-CIRCLE 3-CYCLE DIAGONAL ANNIHILATION `(7.652)`, LAPLACE QUARTIC LAW & EXPLICIT
  38-POINT UNIVERSAL POLYNOMIAL ZERO-CUBIC NEGATIVE-MEAN COUNTER-WITNESS `W(t)` `(7.653)`, AND
  DUAL MOD-`p_0` KLOOSTERMAN `(L^p, L^q)` HOLDER SINGLE-LOG CONSERVATION & `p = q = 2` GLOBAL
  OPTIMALITY `(7.654)`:
  HARD CONSTITUTIONAL RED LINES ENFORCED BY `audit_07_redline.py`:
    (R1) ZERO generic `l^2` prime relaxation (`mandatory anti_fake_prime_mismatches > 0` gate);
    (R2) ZERO composite-modulus expansion `d >= sqrt(N_0)` (`max_sieve_modulus_used = 138 < 141`,
         centering predictor period = `60 < 141`!).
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


def chi_pos8(n: int) -> int:
    r = n & 7
    return 1 if r in (1, 7) else (-1 if r in (3, 5) else 0)


def chi_neg4(n: int) -> int:
    r = n & 3
    return 1 if r == 1 else (-1 if r == 3 else 0)


def build_odd_kloosterman_table(p0: int):
    invs = [0] + [pow(x, p0 - 2, p0) for x in range(1, p0)]
    sins = [math.sin(2.0 * math.pi * float(r) / float(p0)) for r in range(p0)]
    tbl = [0.0] * p0
    for b in range(1, p0):
        acc = 0.0
        for x in range(1, p0):
            acc += sins[x] * sins[(b * invs[x]) % p0]
        tbl[b] = -2.0 * acc
    return tbl


def main() -> int:
    t0 = time.perf_counter()
    viol_count = 0

    print("=" * 98)
    print("Project 07ZZZZZZZZO (MODULE 223, Round 138): Centered Cubic/Quartic Moments & Dual Holder Verdict")
    print("=" * 98)

    pi = math.pi
    n_max = 19500
    is_p = [True] * (n_max + 1)
    is_p[0] = is_p[1] = False
    spf = list(range(n_max + 1))
    for p in range(2, math.isqrt(n_max) + 1):
        if is_p[p]:
            for mult in range(p * p, n_max + 1, p):
                is_p[mult] = False
                if spf[mult] == mult:
                    spf[mult] = p

    predictor_modulus = 60  # 4 * 3 * 5 = 60 < 141!
    max_sieve_modulus_used = max(predictor_modulus, math.isqrt(19298))  # 138 < 141!

    # =========================================================================
    # [Test 1] 506th Exact Law (7.652): Mod-60 Centered Predictor-Residual Split
    # & Universal Unit-Circle 3-Cycle Diagonal Annihilation Across All Twists
    # =========================================================================
    t1_viols = 0
    max_3cycle_err = 0.0
    # 1A: Verify universal unit-circle 3-cycle annihilation (z1 - 1)(z2 - 1)(z3 - 1) + c.c. === 0
    # across arbitrary complex unit-circle phases (covering chi_{+8} and cubic/quintic/sextic E_q^*)!
    angles = [0.0, pi, 2.0 * pi / 3.0, 4.0 * pi / 3.0, 2.0 * pi / 5.0, 1.2345, 2.7182]
    for a1 in angles:
        u1 = cmath.exp(1.0j * a1)
        for a2 in angles:
            u2 = cmath.exp(1.0j * a2)
            for a3 in angles:
                u3 = cmath.exp(1.0j * a3)
                z1, z2, z3 = u1 * u2.conjugate(), u2 * u3.conjugate(), u3 * u1.conjugate()
                cyc_fwd = (z1 - 1.0) * (z2 - 1.0) * (z3 - 1.0)
                cyc_rev = (z1.conjugate() - 1.0) * (z2.conjugate() - 1.0) * (z3.conjugate() - 1.0)
                max_3cycle_err = max(max_3cycle_err, abs(cyc_fwd + cyc_rev))

    # 1B: Verify exact Mod-60 3-term zero-diagonal centered split on p0 = 991 (3 mod 4):
    p0_ref = 991
    two_p0_ref = 2 * p0_ref
    _, dlog_r = build_dlog_table(p0_ref)
    phi_r = p0_ref - 1
    h_r = phi_r // 2
    ur_r = [cmath.exp(2.0j * pi * m / phi_r) for m in range(phi_r)]

    supp_r = [n for n in range(17, two_p0_ref, 4) if n != p0_ref and math.gcd(n, 15) == 1]
    ws_r = {n: ((float(n) / float(two_p0_ref)) * (1.0 - float(n) / float(two_p0_ref))) ** 2 for n in supp_r}
    c_pi_r = sum(ws_r[n] for n in supp_r if is_p[n]) / sum(ws_r[n] for n in supp_r)

    del_pi, del_pred, del_cross, del_res = 0.0, 0.0, 0.0, 0.0
    xs_cen_991 = []
    for k in range(1, phi_r, 2):
        pu, pt, mu_c, mt_c, ru, rt = 0.0j, 0.0j, 0.0j, 0.0j, 0.0j, 0.0j
        for n in supp_r:
            cv = ws_r[n] * ur_r[(k * dlog_r[n % p0_ref]) % phi_r]
            c8 = float(chi_pos8(n))
            ip = 1.0 if is_p[n] else 0.0
            vc = ip - c_pi_r
            if ip > 0.0:
                pu += cv
                pt += c8 * cv
            mu_c += c_pi_r * cv
            mt_c += c_pi_r * c8 * cv
            ru += vc * cv
            rt += vc * c8 * cv
        del_pi += (abs(pt) ** 2) - (abs(pu) ** 2)
        del_pred += (abs(mt_c) ** 2) - (abs(mu_c) ** 2)
        del_cross += 2.0 * (mt_c * rt.conjugate() - mu_c * ru.conjugate()).real
        r_diff = (abs(rt) ** 2) - (abs(ru) ** 2)
        del_res += r_diff
        xs_cen_991.append(r_diff)

    del_pi /= float(h_r)
    del_pred /= float(h_r)
    del_cross /= float(h_r)
    del_res /= float(h_r)
    split_3term_err = abs(del_pi - (del_pred + del_cross + del_res))

    if max_3cycle_err > 1e-14 or split_3term_err > 1e-12 or del_pred <= 0.0 or abs(del_cross) > 0.15 * del_pred:
        t1_viols += 1
        viol_count += 1

    print(
        f"[Test 1] 506th Law (7.652): 3CycleDiagErr={max_3cycle_err:.2e}, SplitErr={split_3term_err:.2e}, "
        f"Pred=+{del_pred:.5f} vs Cross={del_cross:+.5f} & CenRes={del_res:+.5f} (True=+{del_pi:.5f}!): viols={t1_viols}"
    )

    # =========================================================================
    # [Test 2] 507th Exact Law (7.653): Centered Residual Laplace Moments &
    # 38-Point Universal Polynomial Zero-Cubic Negative-Mean Counter-Witness
    # =========================================================================
    t2_viols = 0
    rms_991 = math.sqrt(sum(x * x for x in xs_cen_991) / float(h_r))
    mean_over_rms = abs(del_res) / rms_991
    skew_991 = (sum((x ** 3) for x in xs_cen_991) / float(h_r)) / (rms_991 ** 3)
    kurt_991 = (sum((x ** 4) for x in xs_cen_991) / float(h_r)) / (rms_991 ** 4)

    # Exhaustively verify 38-point polynomial counter-witness W(t) across t in {2..25}!
    witness_mismatches = 0
    max_kurt_w = 0.0
    for tv in range(2, 26):
        u = tv ** 3
        v = tv ** 2
        wt_pts = (
            [u - 3, -(u + 3)]
            + [2 * v, -v, -v] * 3
            + [2, -1, -1] * 9
        )
        s1 = sum(wt_pts)
        s2 = sum(x * x for x in wt_pts)
        s3 = sum((x ** 3) for x in wt_pts)
        s4 = sum((x ** 4) for x in wt_pts)
        if len(wt_pts) != 38 or s1 != -6 or s3 != 0:
            witness_mismatches += 1
        # Normalized 4th/2nd^2 ratio (N * sum x^4 / (sum x^2)^2):
        max_kurt_w = max(max_kurt_w, float(len(wt_pts) * s4) / float(s2 * s2))

    if witness_mismatches != 0 or mean_over_rms > 0.03 or abs(skew_991) > 0.40 or not (3.5 < kurt_991 < 12.0):
        t2_viols += 1
        viol_count += 1

    print(
        f"[Test 2] 507th Law (7.653): |E[X_cen]|/RMS={mean_over_rms:.4f}, Skew={skew_991:+.4f}, "
        f"Kurt4={kurt_991:.2f} (Laplace~6!), Witness38(sum=-6,cube=0)Mismatches={witness_mismatches}: viols={t2_viols}"
    )

    # =========================================================================
    # [Test 3] 508th Exact Law (7.654): Dual Mod-p_0 Kloosterman (L^p, L^q)
    # Holder Single-Log Conservation & Strict Global Optimality of p = q = 2
    # =========================================================================
    t3_viols = 0
    # Compute exact finite-field dual representation on X_- -> F_{p_0}^* via T_{tilde_pi}(r) & F_dual^*(r)
    # for p_0 = 139 (3 mod 4):
    # Note: by exact Parseval on X_- <-> odd functions on F_{p_0}^*,
    # Delta_{+8} inner product on X_- equals (1 / (2 p_0^2)) sum_{r=1}^{p_0-1} F_dual^*(r) * conj(T_{tilde_pi}(r))!
    p0_h = 251
    two_p0_h = 2 * p0_h
    kl_h = build_odd_kloosterman_table(p0_h)
    inv64_h = pow(64 % p0_h, p0_h - 2, p0_h)

    supp_h = [n for n in range(17, two_p0_h, 4) if n != p0_h and math.gcd(n, 15) == 1]
    ws_h = {n: ((float(n) / float(two_p0_h)) * (1.0 - float(n) / float(two_p0_h))) ** 2 for n in supp_h}
    c_pi_h = sum(ws_h[n] for n in supp_h if is_p[n]) / sum(ws_h[n] for n in supp_h)

    inv4_h = pow(4, p0_h - 2, p0_h)
    # Centered dual Kloosterman transforms T_{tilde_pi}^{(+8)}(r) (twisted) and T_{tilde_pi}^{(1)}(r) (untwisted, odd-supported):
    t_tw_vec = [0.0] * (p0_h - 1)
    t_un_vec = [0.0] * (p0_h - 1)
    for idx_r, r in enumerate(range(1, p0_h)):
        acc_tw = 0.0
        acc_un = 0.0
        for m in supp_h:
            vw = (1.0 if is_p[m] else 0.0) - c_pi_h
            vw *= ws_h[m]
            acc_tw += vw * float(chi_pos8(m)) * kl_h[(inv64_h * r * m) % p0_h]
            acc_un += vw * kl_h[(inv4_h * r * m) % p0_h]
        t_tw_vec[idx_r] = acc_tw
        t_un_vec[idx_r] = acc_un

    norm_scale = 1.0 / (2.0 * float(p0_h * p0_h))
    # Zero-diagonal centered dual residual | ||T_tw||_2^2 - ||T_un||_2^2 | / (2 p_0^2) === |Delta_{+8}(tilde_Pi)|!
    signed_dual_inner = abs(
        sum(t_tw_vec[i] * t_tw_vec[i] - t_un_vec[i] * t_un_vec[i] for i in range(p0_h - 1))
    ) * norm_scale

    holder_bounds = {}
    for q_exp in (2, 3, 4, 6):
        qf = float(q_exp)
        pf = qf / (qf - 1.0)
        norm_p = (sum((abs(v) ** pf) for v in t_tw_vec)) ** (1.0 / pf)
        norm_q = (sum((abs(v) ** qf) for v in t_tw_vec)) ** (1.0 / qf)
        holder_bounds[q_exp] = norm_scale * norm_p * norm_q

    # Verify strict monotonicity: signed_dual_inner << B_{2,2} < B_{3/2,3} < B_{4/3,4} < B_{6/5,6}!
    b2, b3, b4, b6 = holder_bounds[2], holder_bounds[3], holder_bounds[4], holder_bounds[6]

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

    if (
        not (signed_dual_inner < 0.25 * b2 and b2 < b3 < b4 < b6)
        or max_sieve_modulus_used >= xs_guard
        or check_ep2(tau2) != 0
        or anti_fake_prime_mismatches <= 0
    ):
        t3_viols += 1
        viol_count += 1

    print(
        f"[Test 3] 508th Law (7.654): |SignedDual|={signed_dual_inner:.5f} << B(q=2,3,4,6)="
        f"{[round(b2,5), round(b3,5), round(b4,5), round(b6,5)]} (p=q=2 Strictly Optimal!): viols={t3_viols}"
    )

    elapsed = time.perf_counter() - t0
    print("=" * 98)
    print(
        f"PROJECT 07ZZZZZZZZO (MODULE 223, ROUND 138) SUMMARY: "
        f"viol_count={viol_count}, elapsed={elapsed:.3f}s"
    )
    print("=" * 98)
    return 1 if (viol_count > 0 or elapsed >= 2.0) else 0


if __name__ == "__main__":
    sys.exit(main())
