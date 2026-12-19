"""
verify_r15_01.py — Round 15 Surgical Structure & Identity Probe (1 / 2 Quota, < 5s)
1. Perspective 1 (Thm 15.1): Verifies at m = 6 (deg M = 12, prime M & composite M = q1*q2),
   deg(c_j) = 5 > m_Y = 4 = (2/3)m, across ALL 256 pairs (d1, d2) in P_{<4}^2 that the inhomogeneous
   mod-M reciprocal solution count never exceeds |ker_{F2[T]}(L_{d1, d2})| (viol == 0).
2. Perspective 2: Probes the dual-field composite inversion permutation Phi(y) = ((y^{-1} mod q1) ^ Delta)^{-1} mod (q1 ^ Delta)
   for twin irreducibles (Delta = T^2 + T) across m = 4..8 (and Delta = 1 sqf twins):
   measures ANF algebraic degree, fixed points, cycle lengths, differential uniformity, and
   max_{c1,c2 != 0} |C(q1, q2; c1, c2)| / 2^{m/2}.
3. Perspective 3 (Thm 15.3): Verifies across 100% of x in M_m (m = 4, 5; prime & comp M in M_{2m}):
   - 1_{gcd(x,M)=1} == det_{F2}(H_m(x))
   - Res_inf(x^{-1}_M / M) == det_{F2}(H_{m-1}(x)) == 1_{deg(a_s((M mod x)/x)) == 1}
   - Res_inf(a * x^{-1}_M / M) == det_{F2}[h_0..h_{m-2}, b_a]
   and computes exact Boolean ANF degree of f_M(x) = det(H_m)*det(H_{m-1}).
"""
import time
import numpy as np

t0 = time.time()

def poly_deg(a: int) -> int:
    return a.bit_length() - 1 if a > 0 else -1

def poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res

def poly_divmod(a: int, b: int):
    db = poly_deg(b)
    q, r = 0, a
    while r > 0:
        dr = poly_deg(r)
        if dr < db:
            break
        sh = dr - db
        q ^= (1 << sh)
        r ^= (b << sh)
    return q, r

def poly_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, poly_divmod(a, b)[1]
    return a

def poly_inv_mod(a: int, m: int) -> int:
    t, new_t = 0, 1
    r, new_r = m, a
    while new_r != 0:
        q, rem = poly_divmod(r, new_r)
        t, new_t = new_t, t ^ poly_mul(q, new_t)
        r, new_r = new_r, rem
    return t

def res_inf(num: int, den: int) -> int:
    d = poly_deg(den)
    rem = poly_divmod(num, den)[1]
    return (rem >> (d - 1)) & 1

def monic_shell(deg: int):
    b = 1 << deg
    return [b ^ u for u in range(b)]

def is_irred(p: int) -> bool:
    d = poly_deg(p)
    if d < 1:
        return False
    for k in range(1, d // 2 + 1):
        for f in monic_shell(k):
            if poly_divmod(p, f)[1] == 0:
                return False
    return True

def fwht_axis0(arr: np.ndarray) -> np.ndarray:
    out = arr.astype(np.float64, copy=True)
    n0 = out.shape[0]
    tail = out.shape[1:]
    step = 1
    while step < n0:
        ov = out.reshape(n0 // (2 * step), 2, step, *tail)
        a, b = ov[:, 0].copy(), ov[:, 1].copy()
        ov[:, 0], ov[:, 1] = a + b, a - b
        step <<= 1
    return out

def anf_degree(truth_bin: np.ndarray) -> int:
    # Mobius transform over F_2^m
    a = truth_bin.astype(np.uint8, copy=True)
    n = a.shape[0]
    step = 1
    while step < n:
        ov = a.reshape(-1, 2, step)
        ov[:, 1, :] ^= ov[:, 0, :]
        step <<= 1
    nz = np.nonzero(a)[0]
    if len(nz) == 0:
        return 0
    return max(int(idx).bit_count() for idx in nz)

print("=== 1. PERSPECTIVE 1: Thm 15.1 Char-2 Frobenius Kernel Dominance at m_Y = (2/3)m ===")
m = 6
mY = 4  # (2/3)*6 = 4, while deg(c_j) = 5 > m_Y!
M_prime = next(p for p in monic_shell(12) if is_irred(p))
q1_6 = next(p for p in monic_shell(6) if is_irred(p))
q2_6 = next(p for p in monic_shell(6) if p != q1_6 and is_irred(p))
M_comp = poly_mul(q1_6, q2_6)
cj = (1 << 5) ^ 19  # degree 5 > m_Y = 4

for label, M_val in [("prime_deg12", M_prime), ("comp_deg12", M_comp)]:
    invs = {}
    for u in range(1 << mY):
        y = cj ^ u
        if poly_gcd(y, M_val) == 1:
            invs[u] = poly_inv_mod(y, M_val)
    viol = 0
    tot_inhom = 0
    tot_hom = 0
    for d1 in range(1 << mY):
        for d2 in range(1 << mY):
            c_inhom = 0
            c_hom = 0
            for x in range(1 << mY):
                Lx = poly_mul(d2, poly_mul(x, x ^ d1))
                for z in range(1 << mY):
                    Lz = poly_mul(d1, poly_mul(z, z ^ d2))
                    if (Lx ^ Lz) == 0:
                        c_hom += 1
                    if (x in invs) and ((x ^ d1) in invs) and (z in invs) and ((z ^ d2) in invs):
                        if (invs[x] ^ invs[x ^ d1]) == (invs[z] ^ invs[z ^ d2]):
                            c_inhom += 1
            if c_inhom > c_hom:
                viol += 1
            tot_inhom += c_inhom
            tot_hom += c_hom
    print(f"  {label}: viol={viol} | E_+(Y_j)=tot_inhom={tot_inhom} <= tot_hom={tot_hom} "
          f"(E_+ / |Y_j|^2 = {tot_inhom / ((1 << mY) ** 2):.4f})")

print("\n=== 2. PERSPECTIVE 2: Dual-Field Inversion S-Box Phi(y) & Twin Correlation Peak ===")
Delta_twin = 6  # T^2 + T (minimal twin-irreducible shift over F_2)
for mp in [4, 5, 6, 7, 8, 9, 10]:
    Q = 1 << mp
    irreds = [p for p in monic_shell(mp) if is_irred(p)]
    irred_set = set(irreds)
    twins = [(p, p ^ Delta_twin) for p in irreds if (p ^ Delta_twin) in irred_set and p < (p ^ Delta_twin)]
    if not twins:
        # fallback smallest Delta between two irreducibles
        q1, q2 = irreds[0], irreds[1]
        Delta_use = q1 ^ q2
    else:
        q1, q2 = twins[0]
        Delta_use = Delta_twin
    inv1 = np.zeros(Q, dtype=np.int32)
    inv2 = np.zeros(Q, dtype=np.int32)
    for r in range(1, Q):
        inv1[r] = poly_inv_mod(r, q1)
        inv2[r] = poly_inv_mod(r, q2)
    # Phi(y) = inv2[inv1[y] ^ Delta_use]
    Phi = np.array([int(inv2[int(inv1[y]) ^ Delta_use]) for y in range(Q)], dtype=np.int32)
    # Fixed points and cycles
    fp = int(np.sum(Phi == np.arange(Q)))
    vis = np.zeros(Q, dtype=bool)
    cyc_lens = []
    for i in range(Q):
        if not vis[i]:
            cur, ln = i, 0
            while not vis[cur]:
                vis[cur] = True
                cur = int(Phi[cur])
                ln += 1
            cyc_lens.append(ln)
    # Differential uniformity (m <= 7 exact)
    if mp <= 7:
        du = 0
        for a in range(1, Q):
            diffs = Phi ^ Phi[np.arange(Q) ^ a]
            cnts = np.bincount(diffs, minlength=Q)
            du = max(du, int(np.max(cnts)))
    else:
        du = -1
    # Algebraic degree of coordinate bits of Phi
    adeg = max(anf_degree(((Phi >> b) & 1)) for b in range(mp))
    # Exact C(q1, q2; c1, c2) across ALL nonzero (c1, c2) via 2x FWHT!
    # Notice Res_inf(c1 * inv1[r] / q1) is a linear functional of inv1[r];
    # Build matrix J(y1, y2) = sum_{r != 0, Delta} delta_{y1, inv1[r]} delta_{y2, inv2[r ^ Delta]}
    J = np.zeros((Q, Q), dtype=np.float64)
    for r in range(Q):
        if r != 0 and r != Delta_use:
            J[inv1[r], inv2[r ^ Delta_use]] += 1.0
    W_table = fwht_axis0(fwht_axis0(J).T).T  # Exact 2D Walsh over (u, v) in (F_2^m)^2; u != 0 <=> c1 != 0!
    W_nz = np.abs(W_table[1:, 1:])
    max_C = float(np.max(W_nz))
    rms_C = float(np.sqrt(np.mean(W_nz ** 2)))
    # Also check Delta = 1 squarefree pair (q1 irred, q2 = q1 ^ 1 sqf) for C(q1; 1, 1) and max |C|
    c11_d1 = None
    for p in irreds:
        p2 = p ^ 1
        # check squarefree of p2
        sqf_ok = True
        for kd in range(1, mp // 2 + 1):
            for f in monic_shell(kd):
                if poly_divmod(p2, poly_mul(f, f))[1] == 0:
                    sqf_ok = False
                    break
            if not sqf_ok:
                break
        if sqf_ok:
            s11 = 0
            for r in range(2, Q):
                if poly_gcd(r ^ 1, p2) == 1:
                    u1 = poly_inv_mod(r, p)
                    u2 = poly_inv_mod(r ^ 1, p2)
                    ph = res_inf(u1, p) ^ res_inf(u2, p2)
                    s11 += (-1 if ph else 1)
            c11_d1 = s11
            break
    print(f"  m={mp} (Delta={Delta_use}): ANF_deg={adeg}/{mp-1} | fixed_pts={fp} | cycles={sorted(cyc_lens, reverse=True)[:4]} | "
          f"diff_unif={du} | max|C|/2^(m/2)={max_C / np.sqrt(Q):.4f} (RMS/2^(m/2)={rms_C / np.sqrt(Q):.4f}) | Delta=1 S(q1(q1+1);1)={c11_d1}")

print("\n=== 3. PERSPECTIVE 3: Thm 15.3 Exact F_2 Hankel Determinant & BM Last-Jump Identity ===")
def gf2_det(mat: np.ndarray) -> int:
    A = mat.copy().astype(np.uint8)
    n = A.shape[0]
    if n == 0:
        return 1
    row = 0
    for col in range(n):
        piv = -1
        for r in range(row, n):
            if A[r, col]:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != row:
            A[[row, piv]] = A[[piv, row]]
        for r in range(row + 1, n):
            if A[r, col]:
                A[r] ^= A[row]
        row += 1
    return 1

def laurent_neg_coeffs(num: int, den: int, count: int):
    # Returns [T^{-1}, T^{-2}, ..., T^{-count}] of num / den
    d = poly_deg(den)
    rem = poly_divmod(num, den)[1]
    out = []
    for _ in range(count):
        rem <<= 1
        if poly_deg(rem) >= d:
            out.append(1)
            rem ^= den
        else:
            out.append(0)
    return out

def last_cf_deg(r0: int, x: int) -> int:
    a, b = x, r0
    last_d = 0
    while b != 0:
        last_d = poly_deg(a) - poly_deg(b)
        a, b = b, poly_divmod(a, b)[1]
    return last_d

for mh in [4, 5]:
    Mp = next(p for p in monic_shell(2 * mh) if is_irred(p))
    q1h = next(p for p in monic_shell(mh) if is_irred(p))
    q2h = next(p for p in monic_shell(mh) if p != q1h and is_irred(p))
    Mc = poly_mul(q1h, q2h)
    a_gen = (1 << (2 * mh - 1)) ^ 5
    for lbl, Mv in [(f"m={mh}_prime", Mp), (f"m={mh}_comp", Mc)]:
        if poly_gcd(a_gen, Mv) != 1:
            a_use = 1
        else:
            a_use = a_gen
        err_cop, err_h1, err_bm, err_ha = 0, 0, 0, 0
        f_truth = np.zeros(1 << mh, dtype=np.uint8)
        for u in range(1 << mh):
            xv = (1 << mh) ^ u
            h_seq = laurent_neg_coeffs(Mv, xv, 2 * mh)
            b_seq = laurent_neg_coeffs(a_use, xv, mh)
            Hm = np.array([[h_seq[i + j] for j in range(mh)] for i in range(mh)], dtype=np.uint8)
            Hm1 = Hm[:mh - 1, :mh - 1]
            dm = gf2_det(Hm)
            dm1 = gf2_det(Hm1)
            cop = 1 if poly_gcd(xv, Mv) == 1 else 0
            if dm != cop:
                err_cop += 1
            if cop:
                invx = poly_inv_mod(xv, Mv)
                ph1 = res_inf(invx, Mv)
                pha = res_inf(poly_mul(a_use, invx), Mv)
                bm_bit = 1 if last_cf_deg(poly_divmod(Mv, xv)[1], xv) == 1 else 0
                if dm1 != ph1:
                    err_h1 += 1
                if bm_bit != ph1:
                    err_bm += 1
                H_mod = Hm.copy()
                H_mod[:, mh - 1] = np.array(b_seq, dtype=np.uint8)
                dma = gf2_det(H_mod)
                if dma != pha:
                    err_ha += 1
                f_truth[u] = ph1
        deg_f = anf_degree(f_truth)
        print(f"  {lbl}: err(cop,H_{{m-1}},BM_last,H_a)=({err_cop},{err_h1},{err_bm},{err_ha}) | ANF_deg(phi_1)={deg_f}/{mh}")

print(f"Elapsed: {time.time() - t0:.3f}s")
