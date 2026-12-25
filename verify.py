#!/usr/bin/env python3
"""
Standalone Python-stdlib-only deterministic verifier for an explicit 4-edge-colouring
of K_18 with exact odd girth 7 (establishing R_4({C_3, C_5}) >= 19) and its direct
C_5-free lexicographic blow-ups K_72 and K_144 (related to Erdős Problem #554).

Note on priority: the blow-up R_k(C_5) bounds (73, 145, ...) are not new after
Luis Boza (Zenodo 22086832, 24 August 2026) and Steiner (arXiv:2608.02537, August 2026).

Usage:
  python3 verify.py              # Full verification + baselines + negative controls
  python3 verify.py --self-test  # Planted-fault negative control + clean control
"""

import json
import os
import sys
import time
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
DATA_PATH = os.path.join(HERE, "data", "k18_og7_4col.json")


def mat_mul(A, B):
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    Ci[j] += aik * Bk[j]
    return C


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def check_valid_coloring(mat, N, K):
    if len(mat) != N:
        raise ValueError(f"VIOLATION: expected {N} rows, got {len(mat)}")
    for i in range(N):
        if len(mat[i]) != N:
            raise ValueError(f"VIOLATION: row {i} has length {len(mat[i])}, expected {N}")
        if mat[i][i] != -1:
            raise ValueError(f"VIOLATION: diagonal ({i},{i}) is {mat[i][i]}, expected -1")
        for j in range(i + 1, N):
            c = mat[i][j]
            if c != mat[j][i]:
                raise ValueError(f"VIOLATION: asymmetric entry ({i},{j})={c} != ({j},{i})={mat[j][i]}")
            if not (0 <= c < K):
                raise ValueError(f"VIOLATION: invalid color {c} at ({i},{j}) for K={K}")


def trace_check_odd_girth_ge_7(mat, N, K):
    """Exact algebraic proof via integer matrix powers: Tr(A_c^3)=0 and Tr(A_c^5)=0."""
    stats = []
    for c in range(K):
        A = [[1 if mat[i][j] == c else 0 for j in range(N)] for i in range(N)]
        A2 = mat_mul(A, A)
        A3 = mat_mul(A2, A)
        tr3 = mat_trace(A3)
        if tr3 != 0:
            raise ValueError(f"VIOLATION: color {c} has closed 3-walks (Tr(A^3)={tr3})")
        A5 = mat_mul(A3, A2)
        tr5 = mat_trace(A5)
        if tr5 != 0:
            raise ValueError(f"VIOLATION: color {c} has closed 5-walks (Tr(A^5)={tr5})")
        edges = sum(sum(row) for row in A) // 2
        stats.append((c, edges, tr3, tr5))
    return stats


def exact_odd_girth(adj):
    n = len(adj)
    best = 10**9
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
                elif (dist[u] + dist[v] + 1) % 2 == 1:
                    best = min(best, dist[u] + dist[v] + 1)
    return None if best == 10**9 else best


def find_monochromatic_c3(adj_masks, N):
    for u in range(N):
        m = adj_masks[u] & (~0 << (u + 1))
        t = m
        while t:
            lb = t & -t
            v = lb.bit_length() - 1
            t ^= lb
            cm = adj_masks[u] & adj_masks[v] & (~0 << (v + 1))
            if cm:
                w = (cm & -cm).bit_length() - 1
                return (u, v, w)
    return None


def find_monochromatic_c5(adj_masks, N):
    """Exact bitmask search for a simple 5-cycle u-a-b-d-e-u with u minimum and a < e."""
    for u in range(N):
        hi_u = ~0 << (u + 1)
        ma = adj_masks[u] & hi_u
        ta = ma
        while ta:
            lba = ta & -ta
            a = lba.bit_length() - 1
            ta ^= lba
            te = ma & (~0 << (a + 1))
            while te:
                lbe = te & -te
                e = lbe.bit_length() - 1
                te ^= lbe
                mb = adj_masks[a] & hi_u & ~(1 << e)
                tb = mb
                while tb:
                    lbb = tb & -tb
                    b = lbb.bit_length() - 1
                    tb ^= lbb
                    md = adj_masks[b] & adj_masks[e] & hi_u & ~(1 << a)
                    if md:
                        d = (md & -md).bit_length() - 1
                        return (u, a, b, d, e)
    return None


def build_c5_free_base(c_extra):
    """Bondy-Erdos C_5-free (c_extra+1)-coloring of K_{4 * 2^c_extra}."""
    N = 4 * (1 << c_extra)
    mat = [[-1] * N for _ in range(N)]
    for u in range(N):
        for v in range(u + 1, N):
            bu, bv = u // 4, v // 4
            if bu == bv:
                col = 0
            else:
                diff = bu ^ bv
                col = (diff & -diff).bit_length()
            mat[u][v] = mat[v][u] = col
    return N, c_extra + 1, mat


def lex_blowup(mat_outer, K_outer, mat_inner, K_inner):
    """
    Day-Johnson Lemma 2 lexicographic blow-up (outer * inner):
      V = V(outer) x V(inner)
      - edges within a fiber (x, y1)-(x, y2) get color K_outer + inner(y1, y2)
      - edges between fibers (x1, y1)-(x2, y2) (x1 != x2) get color outer(x1, x2)
    If outer has odd girth >= 7 and inner is C_5-free, the product is C_5-free in K_outer + K_inner colors.
    """
    N1, N2 = len(mat_outer), len(mat_inner)
    N = N1 * N2
    mat = [[-1] * N for _ in range(N)]
    for x1 in range(N1):
        for y1 in range(N2):
            u = x1 * N2 + y1
            for x2 in range(N1):
                for y2 in range(N2):
                    v = x2 * N2 + y2
                    if u >= v:
                        continue
                    if x1 == x2:
                        c = K_outer + mat_inner[y1][y2]
                    else:
                        c = mat_outer[x1][x2]
                    mat[u][v] = mat[v][u] = c
    return N, K_outer + K_inner, mat


def verify_c5_free_full(mat, N, K):
    check_valid_coloring(mat, N, K)
    masks = [[0] * N for _ in range(K)]
    for u in range(N):
        row = mat[u]
        for v in range(u + 1, N):
            c = row[v]
            masks[c][u] |= 1 << v
            masks[c][v] |= 1 << u
    for c in range(K):
        cyc = find_monochromatic_c5(masks[c], N)
        if cyc is not None:
            raise ValueError(f"VIOLATION: color {c} contains monochromatic C_5 {cyc}")


def build_k17_circulant():
    """Classical Z_17 odd-girth-7 4-coloring: Cay(Z_17, {+-1,+-3}) and x2, x4, x8 copies."""
    N = 17
    sets = [{1, 3}, {2, 6}, {4, 5}, {7, 8}]
    mat = [[-1] * N for _ in range(N)]
    for u in range(N):
        for v in range(u + 1, N):
            d = min(v - u, N - (v - u))
            for c, s in enumerate(sets):
                if d in s:
                    mat[u][v] = mat[v][u] = c
                    break
    return mat


def run_verification(verbose=True):
    t0 = time.time()
    data = json.load(open(DATA_PATH, "r", encoding="utf-8"))
    mat18 = data["matrix"]
    N, K = data["N"], data["K"]
    assert N == 18 and K == 4

    # 1. Exact baselines
    if verbose:
        print("=== 1. Baseline Reproduction ===")
    # K_4 (k=2, bipartite colors), K_8 (k=3, bipartite colors)
    for k_b in (2, 3):
        n_b = 1 << k_b
        mb = [[-1] * n_b for _ in range(n_b)]
        for u in range(n_b):
            for v in range(u + 1, n_b):
                diff = u ^ v
                c = (diff & -diff).bit_length() - 1
                mb[u][v] = mb[v][u] = c
        trace_check_odd_girth_ge_7(mb, n_b, k_b)
        if verbose:
            print(f"  [OK] Baseline K_{n_b} ({k_b} colors): Tr(A_c^3)=Tr(A_c^5)=0 (bipartite)")

    m17 = build_k17_circulant()
    check_valid_coloring(m17, 17, 4)
    trace_check_odd_girth_ge_7(m17, 17, 4)
    if verbose:
        print("  [OK] Baseline K_17 (4 colors, Cay(Z_17, {+-1,+-3}) family): Tr(A_c^3)=Tr(A_c^5)=0 -> R_4({C_3, C_5}) >= 18")

    # 2. Main witness K_18 (4 colors, odd girth 7)
    if verbose:
        print("\n=== 2. Main Witness: K_18 4-Coloring (Odd Girth 7) ===")
    check_valid_coloring(mat18, 18, 4)
    tr_stats = trace_check_odd_girth_ge_7(mat18, 18, 4)
    masks18 = [[0] * 18 for _ in range(4)]
    for u in range(18):
        for v in range(u + 1, 18):
            c = mat18[u][v]
            masks18[c][u] |= 1 << v
            masks18[c][v] |= 1 << u
    for c, edges, tr3, tr5 in tr_stats:
        assert find_monochromatic_c3(masks18[c], 18) is None
        assert find_monochromatic_c5(masks18[c], 18) is None
        adj_c = [[v for v in range(18) if mat18[u][v] == c] for u in range(18)]
        og = exact_odd_girth(adj_c)
        assert og == 7, f"Expected odd girth 7, got {og}"
        if verbose:
            print(f"  [OK] Color {c}: edges={edges:2d}, Tr(A^3)={tr3}, Tr(A^5)={tr5}, exact odd girth={og}")

    # 3. Direct full-graph materialization & C_5-free verification of K_72 (k=5) and K_144 (k=6)
    if verbose:
        print("\n=== 3. Direct Full-Graph C_5-Free Verification of Blow-Up Witnesses ===")
    _, _, m4 = build_c5_free_base(0)
    N72, K5, m72 = lex_blowup(mat18, 4, m4, 1)
    assert N72 == 72 and K5 == 5
    verify_c5_free_full(m72, N72, K5)
    if verbose:
        print("  [OK] K_72 (5 colors, 2556 edges): verified 0 monochromatic C_5 -> R_5(C_5) >= 73 (blow-up consequence; matches Boza 2026 Zenodo 22086832, not new)")

    _, _, m8 = build_c5_free_base(1)
    N144, K6, m144 = lex_blowup(mat18, 4, m8, 2)
    assert N144 == 144 and K6 == 6
    verify_c5_free_full(m144, N144, K6)
    if verbose:
        print("  [OK] K_144 (6 colors, 10296 edges): verified 0 monochromatic C_5 -> R_6(C_5) >= 145 (blow-up consequence; matches Boza 2026 Zenodo 22086832, not new)")

    # 4. Negative controls (mutating a single edge breaks odd-girth-7 / C_5-free)
    if verbose:
        print("\n=== 4. Negative Controls ===")
    mutated_k18_caught = False
    for new_c in range(4):
        if new_c == mat18[0][1]:
            continue
        m_bad = [row[:] for row in mat18]
        m_bad[0][1] = m_bad[1][0] = new_c
        try:
            trace_check_odd_girth_ge_7(m_bad, 18, 4)
        except ValueError as e:
            if verbose:
                print(f"  [OK] Negative control K_18 (flip edge (0,1) -> color {new_c}): rejected ({e})")
            mutated_k18_caught = True
            break
    assert mutated_k18_caught, "Negative control on K_18 failed to trigger violation"

    # Negative control on K_72: flip one intra-fiber edge inside fiber 0 from color 4 to a cross-color
    mutated_k72_caught = False
    for new_c in range(4):
        m_bad72 = [row[:] for row in m72]
        m_bad72[0][1] = m_bad72[1][0] = new_c
        try:
            verify_c5_free_full(m_bad72, 72, 5)
        except ValueError as e:
            if verbose:
                print(f"  [OK] Negative control K_72 (flip edge (0,1) -> color {new_c}): rejected ({e})")
            mutated_k72_caught = True
            break
    assert mutated_k72_caught, "Negative control on K_72 failed to trigger violation"

    dt = time.time() - t0
    if verbose:
        print(f"\nALL CHECKS PASSED in {dt:.3f}s.")
        print("Verified main witness: K_18 odd-girth-7 4-coloring -> R_4({C_3, C_5}) >= 19 (improves K_17 odd-girth-7 base).")
        print("Blow-up consequences (not new; matched/exceeded by Boza 2026 Zenodo 22086832 and asymptotically by Steiner arXiv:2608.02537):")
        print("        R_5(C_5) >= 73, R_6(C_5) >= 145, R_k(C_5) >= 4 * 2^((k-1) mod 4) * 18^floor((k-1)/4) + 1.")


def run_self_test():
    # Step 1: Planted fault must raise VIOLATION
    data = json.load(open(DATA_PATH, "r", encoding="utf-8"))
    mat18 = [row[:] for row in data["matrix"]]
    # Flip edge (0, 1) to create a monochromatic C_3/C_5
    planted_caught = False
    planted_msg = ""
    for new_c in range(4):
        if new_c == mat18[0][1]:
            continue
        m_bad = [row[:] for row in mat18]
        m_bad[0][1] = m_bad[1][0] = new_c
        try:
            trace_check_odd_girth_ge_7(m_bad, 18, 4)
        except ValueError as e:
            planted_caught = True
            planted_msg = str(e)
            break
    if not planted_caught:
        print("SELF-TEST FAILED: planted fault was not rejected!", file=sys.stderr)
        sys.exit(1)
    # Check if caller requested fault-exit mode or full self-test
    if "--fault-only" in sys.argv:
        print(planted_msg)
        sys.exit(10)

    # Step 2: Clean control must pass
    run_verification(verbose=False)
    print(f"PLANTED_FAULT_REJECTED: {planted_msg}")
    print("CONTROL_OK")
    sys.exit(0)


if __name__ == "__main__":
    if "--self-test" in sys.argv:
        run_self_test()
    else:
        run_verification(verbose=True)
