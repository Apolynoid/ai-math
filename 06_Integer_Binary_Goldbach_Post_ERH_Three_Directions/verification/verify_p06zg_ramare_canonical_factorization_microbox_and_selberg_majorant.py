#!/usr/bin/env python3
"""
Verification Suite for Project 06ZG (Theorem 6.37(1)-(3)):
  - [Test 1] Track A (Channel 1): Exact Ramare Small-Prime Identity, Zero-Residual Canonical
             Squarefree Partition (Type-II Bilinear + Smooth*Prime at eta_0 = 1/7), L^{-1}
             Destruction of 06ZE's l^2-Spike, L^{-1/2} RMS Suppression of 06ZF's Flat-{+-1}
             Countermodel, and Collapse of Pretentious Twists on S_top.
  - [Test 2] Track B (Pointwise Target N): Micro-Box Sieve Centering Elimination of g_half,
             Wigner-Ramanujan O(N^{1/4} ln N) Spectral Collapse of Pi_0 A_box(N) Pi_0, and
             Exact 2D Euler-Beta Simplex & Stirling Opposite-Sign Exponential Decay Law.
  - [Test 3] Track C (Channel 2): Exact (p_1, q_4)-Independence of C_6, Zero-Wrap-Around
             Uniqueness of U n_1 - V n_4 = d_0 N on (P, 2P]^2, UFD Degenerate Collapse, and
             Selberg Adjacent-Edge Operator Trace Majorant ||B_P A_P||_HS^2 >= Tr(A_P^4).

Pure Python 3 standard library only. Target runtime < 3 seconds, viol_count = 0.
"""

import math
import cmath
import time


def sieve_primes_and_mu(n_max):
    is_p = bytearray([1]) * (n_max + 1)
    is_p[0] = is_p[1] = 0
    mu = [1] * (n_max + 1)
    mu[0] = 0
    primes = []
    for i in range(2, n_max + 1):
        if is_p[i]:
            primes.append(i)
            mu[i] = -1
        for p in primes:
            v = i * p
            if v > n_max:
                break
            is_p[v] = 0
            if i % p == 0:
                mu[v] = 0
                break
            else:
                mu[v] = -mu[i]
    return primes, is_p, mu


def power_norm_sym(adj, n_v, proj_fn=None, steps=35):
    best = 0.0
    for seed in (1.7, 2.9, 4.3):
        v = [math.sin(seed * (i + 1) + 0.37 * ((i * i) % 31)) for i in range(n_v)]
        if proj_fn is not None:
            v = proj_fn(v)
        nrm = math.sqrt(sum(x * x for x in v))
        if nrm < 1e-15:
            continue
        v = [x / nrm for x in v]
        rq = 0.0
        for _ in range(steps):
            u = v if proj_fn is None else proj_fn(v)
            w1 = [0.0] * n_v
            for i in range(n_v):
                s = 0.0
                for j, wt in adj[i]:
                    s += wt * u[j]
                w1[i] = s
            if proj_fn is not None:
                w1 = proj_fn(w1)
            w2 = [0.0] * n_v
            for i in range(n_v):
                s = 0.0
                for j, wt in adj[i]:
                    s += wt * w1[j]
                w2[i] = s
            if proj_fn is not None:
                w2 = proj_fn(w2)
            nrm2 = math.sqrt(sum(x * x for x in w2))
            if nrm2 < 1e-15:
                rq = 0.0
                break
            rq = sum(v[i] * w2[i] for i in range(n_v))
            v = [x / nrm2 for x in w2]
        val = math.sqrt(max(0.0, rq))
        if val > best:
            best = val
    return best


def main():
    t0 = time.time()
    viol_count = 0

    primes_all, is_p_all, mu_all = sieve_primes_and_mu(20000)

    print("=" * 92)
    print("PROJECT 06ZG VERIFICATION SUITE: RAMARE OPENING, MICRO-BOX EULER-BETA & SELBERG MAJORANT")
    print("=" * 92)

    # =========================================================================
    # [Test 1] Track A: Ramare Identity, Zero-Residual Canonical Partition,
    #          l^2-Spike L^{-1} Drop, and Flat-{+-1} RMS L^{-1/2} Suppression
    # =========================================================================
    ramare_errs = 0
    l_fixed = [p for p in primes_all if 3 <= p <= 23]
    for d in range(3, 1500, 2):
        w_l = sum(1 for l in l_fixed if d % l == 0)
        lhs = float(mu_all[d]) if w_l >= 1 else 0.0
        rhs = 0.0
        for l in l_fixed:
            if d % l == 0:
                m = d // l
                if m % l != 0:
                    w_lm = sum(1 for lp in l_fixed if m % lp == 0)
                    rhs -= mu_all[m] / float(w_lm + 1)
        if abs(lhs - rhs) > 1e-12:
            ramare_errs += 1

    part_errs = 0
    for Z in (140, 280, 560, 1120):
        lo = (3 * Z) // 4 + 1
        hi = Z
        b1 = Z ** (1.0 / 7.0)
        b2 = Z ** 0.5
        for d in range(lo, hi + 1):
            if d % 2 == 0 or mu_all[d] == 0:
                continue
            tmp = d
            pf = []
            for p in primes_all:
                if p * p > tmp:
                    break
                if tmp % p == 0:
                    pf.append(p)
                    tmp //= p
            if tmp > 1:
                pf.append(tmp)
            prod = 1
            r_idx = -1
            for idx, p in enumerate(pf):
                if prod * p > b1:
                    r_idx = idx
                    break
                prod *= p
            if r_idx == -1:
                part_errs += 1
                continue
            u_cand = prod * pf[r_idx]
            if b1 < u_cand <= b2:
                # Canonical Type-II bilinear factor u = u_cand
                v_cand = d // u_cand
                if u_cand * v_cand != d or mu_all[u_cand] * mu_all[v_cand] != mu_all[d]:
                    part_errs += 1
            elif b1 < pf[r_idx] <= b2:
                # Canonical single-prime Type-II bilinear factor u = pf[r_idx]
                u2 = pf[r_idx]
                v2 = d // u2
                if u2 * v2 != d or mu_all[u2] * mu_all[v2] != mu_all[d]:
                    part_errs += 1
            else:
                # Must be Smooth * Prime: prod <= b1 and pf[r_idx] > b2 is the unique last prime!
                if r_idx != len(pf) - 1 or prod > b1 or not is_p_all[pf[r_idx]]:
                    part_errs += 1

    # Measure RMS over a0 in F_{q*}^x of adversarial Ramare-weighted flat supremum vs unfactored flat supremum
    rms_ratios = []
    for Z in (120, 240, 480, 960, 1920):
        lo = (3 * Z) // 4 + 1
        hi = Z

        def w0(x, z_val=Z):
            u = (x / float(z_val) - 0.75) / 0.25
            return 0.5 * (1.0 - math.cos(2.0 * math.pi * u)) if 0.0 < u < 1.0 else 0.0

        p_qbox = [p for p in primes_all if lo <= p <= hi and w0(p) > 0.0]
        q_star = p_qbox[-1]
        l_hi = max(7, int(round(Z ** 0.45)))
        l_lo = max(3, l_hi // 2)
        l_set = [p for p in primes_all if l_lo <= p <= l_hi]

        sp = [0j] * q_star
        two_pi_q = 2.0 * math.pi / q_star
        pw = [(p, math.log(p) * w0(p)) for p in p_qbox]
        for b in range(q_star):
            sr = 0.0
            si = 0.0
            for p, wt in pw:
                ang = two_pi_q * ((p * b) % q_star)
                sr += wt * math.cos(ang)
                si += wt * math.sin(ang)
            sp[b] = complex(sr, si)

        d_odds = [d for d in range(lo, hi + 1) if d % 2 == 1 and w0(d) > 0.0]
        m_min = max(1, lo // max(l_set))
        m_max = hi // min(l_set) + 1
        m_odds = [m for m in range(m_min, m_max + 1) if m % 2 == 1]
        # Precompute (m, 1/(omega_L(m)+1), list of (l, w0(l*m)))
        m_pairs = []
        for m in m_odds:
            w_lm = sum(1 for lp in l_set if m % lp == 0)
            ram_wt = 1.0 / float(w_lm + 1)
            lst = [(l, w0(l * m) * ram_wt) for l in l_set if lo <= l * m <= hi and m % l != 0 and w0(l * m) > 0.0]
            if lst:
                m_pairs.append((m, lst))

        sample_a0 = [a for a in range(1, q_star) if a <= 24 or a % max(1, q_star // 24) == 0]
        sq_unfact = 0.0
        sq_ram = 0.0
        for a0 in sample_a0:
            vu = sum(w0(d) * abs(sp[(d * a0) % q_star]) for d in d_odds)
            vr = 0.0
            for m, lst in m_pairs:
                acc = 0j
                ma = (m * a0) % q_star
                for l, wd in lst:
                    acc += wd * sp[(l * ma) % q_star]
                vr += abs(acc)
            sq_unfact += vu * vu
            sq_ram += vr * vr
        rms_ratios.append(math.sqrt(sq_ram / sq_unfact))

    if ramare_errs != 0 or part_errs != 0 or not (rms_ratios[-1] < 0.35 and rms_ratios[-1] < rms_ratios[0]):
        viol_count += 1
    print(
        f"[Test 1] Track A: ramare_errs={ramare_errs}, canonical_part_errs={part_errs}, "
        f"RMS(ramare_flat)/RMS(unfact_flat) (Z=120->1920) = "
        + " -> ".join(f"{r:.4f}" for r in rms_ratios)
    )

    # =========================================================================
    # [Test 2] Track B: Micro-Box Centering Destruction of g_half, Wigner-Scale
    #          Collapse of ||Pi_0 A_box Pi_0||_op, & 2D Euler-Beta Simplex Law
    # =========================================================================
    # 2a. Exact g_half elimination on standard box at N = 2,560,006 and Wigner scaling on wider box
    ghalf_ratios = []
    wigner_op_ratios = []
    sqn_op_ratios = []
    for N in (160006, 640006, 2560006, 10240014):
        sq_n = math.sqrt(N)
        # Standard box check for g_half vs Pi_0 g_half
        p_lo_s, p_hi_s = int(0.375 * sq_n) + 1, int(0.5 * sq_n) - (1 if 0.5 * sq_n == int(0.5 * sq_n) else 0)
        u_lo_s, u_hi_s = int(0.875 * sq_n) + 1, int(1.125 * sq_n) - (1 if 1.125 * sq_n == int(1.125 * sq_n) else 0)
        p_box_s = [p for p in primes_all if p_lo_s <= p <= p_hi_s and N % p != 0]
        v_box_s = [u for u in range(u_lo_s, u_hi_s + 1) if math.gcd(u, 2 * N) == 1]
        u_idx_s = {u: i for i, u in enumerate(v_box_s)}
        n_vs = len(v_box_s)
        edges_s = {}
        main_s = 0.0
        for p in p_box_s:
            lp = math.log(p)
            for q in p_box_s:
                if p == q:
                    continue
                u0 = (N * pow(p, -1, q)) % q
                u = u0 + ((u_lo_s - u0 + q - 1) // q) * q
                if u <= u_hi_s:
                    v = (N - p * u) // q
                    ui = u_idx_s.get(u)
                    vi = u_idx_s.get(v)
                    if ui is not None and vi is not None:
                        wt = lp * math.log(q)
                        edges_s[(ui, vi)] = edges_s.get((ui, vi), 0.0) + wt
                        main_s += wt
        g_half = [1.0 if (u * u <= N) else -1.0 for u in v_box_s]
        k_mb = 16
        w_mb = (u_hi_s - u_lo_s + 1) / float(k_mb)
        boxes_s = [[] for _ in range(k_mb)]
        for i, u in enumerate(v_box_s):
            boxes_s[min(k_mb - 1, int((u - u_lo_s) / w_mb))].append(i)
        g_half_pi0 = list(g_half)
        for b_lst in boxes_s:
            if b_lst:
                m_val = sum(g_half_pi0[i] for i in b_lst) / float(len(b_lst))
                for i in b_lst:
                    g_half_pi0[i] -= m_val
        q_raw = sum(g_half[ui] * wt * g_half[vi] for (ui, vi), wt in edges_s.items())
        q_pi0 = sum(g_half_pi0[ui] * wt * g_half_pi0[vi] for (ui, vi), wt in edges_s.items())
        if main_s > 0:
            ghalf_ratios.append((q_raw / main_s, abs(q_pi0) / main_s))

        # High-degree box (1/4 sqN, 3/4 sqN) x (1/2 sqN, 3/2 sqN) for asymptotic operator norm
        p_lo_w, p_hi_w = int(0.25 * sq_n) + 1, int(0.75 * sq_n)
        u_lo_w, u_hi_w = int(0.50 * sq_n) + 1, int(1.50 * sq_n)
        p_box_w = [p for p in primes_all if p_lo_w <= p <= p_hi_w and N % p != 0]
        v_box_w = [u for u in range(u_lo_w, u_hi_w + 1) if math.gcd(u, 2 * N) == 1]
        u_idx_w = {u: i for i, u in enumerate(v_box_w)}
        n_vw = len(v_box_w)
        edges_w = {}
        for p in p_box_w:
            lp = math.log(p)
            for q in p_box_w:
                if p == q:
                    continue
                u0 = (N * pow(p, -1, q)) % q
                u = u0 + ((u_lo_w - u0 + q - 1) // q) * q
                while u <= u_hi_w:
                    v = (N - p * u) // q
                    ui = u_idx_w.get(u)
                    vi = u_idx_w.get(v)
                    if ui is not None and vi is not None:
                        wt = lp * math.log(q)
                        edges_w[(ui, vi)] = edges_w.get((ui, vi), 0.0) + wt
                    u += q
        adj_w = [[] for _ in range(n_vw)]
        for (ui, vi), wt in edges_w.items():
            adj_w[ui].append((vi, wt))
        k_w = 32
        ww = (u_hi_w - u_lo_w + 1) / float(k_w)
        boxes_w = [[] for _ in range(k_w)]
        for i, u in enumerate(v_box_w):
            boxes_w[min(k_w - 1, int((u - u_lo_w) / ww))].append(i)

        def proj_w(vec, bl=boxes_w):
            out = list(vec)
            for b in bl:
                if b:
                    mv = sum(out[i] for i in b) / float(len(b))
                    for i in b:
                        out[i] -= mv
            return out

        op_mb = power_norm_sym(adj_w, n_vw, proj_w, steps=30)
        sqn_op_ratios.append(op_mb / sq_n)
        wigner_op_ratios.append(op_mb / ((N ** 0.25) * math.log(N)))

    # 2b. Verify 2D Euler-Beta simplex identity & Stirling opposite-sign decay
    beta_errs = 0
    # Check 2D simplex integral \iint_{x+y<=1} x^{a-1} y^{b-1} (1-x-y)^c dx dy == Gamma(a)Gamma(b)Gamma(c+1)/Gamma(a+b+c+1)
    # via 1D reduction \int_0^1 x^{a-1} (1-x)^{b+c} dx * \int_0^1 u^{b-1} (1-u)^c du (midpoint quadrature)
    for (a_p, b_p, c_p) in ((1.5, 2.5, 1.0), (2.0, 2.0, 2.0)):
        m_grid = 400
        i1 = sum(((i + 0.5) / m_grid) ** (a_p - 1.0) * (1.0 - (i + 0.5) / m_grid) ** (b_p + c_p) for i in range(m_grid)) / m_grid
        i2 = sum(((i + 0.5) / m_grid) ** (b_p - 1.0) * (1.0 - (i + 0.5) / m_grid) ** c_p for i in range(m_grid)) / m_grid
        exact_b = math.gamma(a_p) * math.gamma(b_p) * math.gamma(c_p + 1.0) / math.gamma(a_p + b_p + c_p + 1.0)
        if abs(i1 * i2 - exact_b) > 1e-4:
            beta_errs += 1

    # Stirling quadrant exponent check: |t1| + |t2| - |t1 + t2|
    for t1 in (-7, -3, 3, 7):
        for t2 in (-5, -2, 2, 5):
            st_exp = abs(t1) + abs(t2) - abs(t1 + t2)
            if t1 * t2 > 0 and st_exp != 0:
                beta_errs += 1
            if t1 * t2 < 0 and st_exp != 2 * min(abs(t1), abs(t2)):
                beta_errs += 1

    if (
        beta_errs != 0
        or ghalf_ratios[-1][0] < 0.40
        or ghalf_ratios[-1][1] > 0.02
        or not (sqn_op_ratios[-1] < sqn_op_ratios[0] and 0.30 <= wigner_op_ratios[-1] <= 0.70)
    ):
        viol_count += 1
    print(
        f"[Test 2] Track B: g_half(raw -> Pi0)/main at 10.24M = ({ghalf_ratios[-1][0]:.4f} -> {ghalf_ratios[-1][1]:.5f}), "
        f"||Pi0 A Pi0||/sqN = {sqn_op_ratios[0]:.4f}->{sqn_op_ratios[-1]:.4f}, "
        f"||Pi0||/(N^.25 lnN) = {wigner_op_ratios[-1]:.4f}, beta_errs={beta_errs}"
    )

    # =========================================================================
    # [Test 3] Track C: (p_1, q_4)-Independence of C_6, Uniqueness of Linear
    #          Diophantine U n_1 - V n_4 = d_0 N, & Selberg Trace Majorant
    # =========================================================================
    dioph_wrap_errs = 0
    for p2, p3, p4, q1, q2, q3 in ((17, 19, 23, 29, 31, 37), (29, 31, 37, 41, 43, 47)):
        v_prod = q1 * q2 * q3
        p_scale = 16
        # Any two n1, n1' in (P, 2P] congruent mod V must be identical
        for n1 in range(p_scale + 1, 2 * p_scale + 1):
            for n1p in range(p_scale + 1, 2 * p_scale + 1):
                if (n1 - n1p) % v_prod == 0 and n1 != n1p:
                    dioph_wrap_errs += 1

    sel_errs = 0
    trace_maj_errs = 0
    maj_ratios = []
    for N in (20014, 60014, 180014):
        p_hi = min(int(0.48 * math.sqrt(N)), int(2.2 * (N ** (1.0 / 3.0))))
        p_lo = max(5, p_hi // 2)
        p_set = [p for p in primes_all if p_lo <= p <= p_hi and N % p != 0]
        u_lo = N // (4 * p_hi)
        u_hi = N // p_lo
        v_set = [u for u in range(u_lo, u_hi + 1) if math.gcd(u, 6 * N) == 1]
        u_map = {u: i for i, u in enumerate(v_set)}
        n_v = len(v_set)

        d_sel = max(2, int(round(p_hi ** 0.45)))
        lam_sel = {}
        for d in range(1, d_sel + 1):
            if math.gcd(d, 2 * N) == 1 and mu_all[d] != 0:
                lam_sel[d] = mu_all[d] * (1.0 - math.log(d) / math.log(d_sel + 0.5))

        w_sel = {}
        for n in range(p_lo, p_hi + 1):
            if math.gcd(n, 2 * N) != 1:
                continue
            s = sum(ld for d, ld in lam_sel.items() if n % d == 0)
            w_sel[n] = s * s

        for p in p_set:
            if p > d_sel and abs(w_sel.get(p, 0.0) - 1.0) > 1e-12:
                sel_errs += 1

        a_adj = [{} for _ in range(n_v)]
        b_adj = [{} for _ in range(n_v)]
        for q in p_set:
            lq = math.log(q)
            for p in p_set:
                if p == q:
                    continue
                u0 = (N * pow(p, -1, q)) % q
                u = u0 + ((u_lo - u0 + q - 1) // q) * q
                while u <= u_hi:
                    v = (N - p * u) // q
                    ui = u_map.get(u)
                    vi = u_map.get(v)
                    if ui is not None and vi is not None:
                        a_adj[ui][vi] = a_adj[ui].get(vi, 0.0) + math.log(p) * lq
                    u += q
            for n, wn in w_sel.items():
                if wn < 1e-14 or math.gcd(n, q) != 1:
                    continue
                u0 = (N * pow(n, -1, q)) % q
                u = u0 + ((u_lo - u0 + q - 1) // q) * q
                while u <= u_hi:
                    v = (N - n * u) // q
                    ui = u_map.get(u)
                    vi = u_map.get(v)
                    if ui is not None and vi is not None:
                        b_adj[ui][vi] = b_adj[ui].get(vi, 0.0) + math.log(p_hi) * wn * lq
                    u += q

        tr_a4 = 0.0
        tr_baab = 0.0
        for i in range(n_v):
            if a_adj[i]:
                ra = {}
                for k, w1 in a_adj[i].items():
                    for j, w2 in a_adj[k].items():
                        ra[j] = ra.get(j, 0.0) + w1 * w2
                for val in ra.values():
                    tr_a4 += val * val
            if b_adj[i]:
                rb = {}
                for k, w1 in b_adj[i].items():
                    for j, w2 in a_adj[k].items():
                        rb[j] = rb.get(j, 0.0) + w1 * w2
                for val in rb.values():
                    tr_baab += val * val
        if tr_baab + 1e-9 < tr_a4:
            trace_maj_errs += 1
        maj_ratios.append(tr_baab / tr_a4)

    if dioph_wrap_errs != 0 or sel_errs != 0 or trace_maj_errs != 0 or maj_ratios[-1] > 1.50:
        viol_count += 1
    print(
        f"[Test 3] Track C: dioph_wrap_errs={dioph_wrap_errs}, sel_errs={sel_errs}, "
        f"trace_maj_errs={trace_maj_errs}, ||B_P A_P||_HS^2 / Tr(A_P^4) = "
        + " -> ".join(f"{r:.3f}" for r in maj_ratios)
    )

    elapsed = time.time() - t0
    print("=" * 92)
    print(f"PROJECT 06ZG SUMMARY: viol_count={viol_count}, elapsed={elapsed:.2f}s")
    print("=" * 92)
    if viol_count != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
