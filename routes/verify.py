"""Exact finite tests for a selective tensor and a bit lift."""
from fractions import Fraction as Q
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).parent
WORDS = [0,255,254,283,275,260,252,244,215,223,247,272,280,119,268,107,104,99,96]
DATA_SHA = "61d7963493bba8ffa9084c2f387a91dc59c9489a465f5d5350f9c010884e9809"


def need(ok, msg):
    if not ok:
        print("VIOLATION:", msg, file=sys.stderr)
        raise SystemExit(10)


def read_data():
    raw = (HERE / "martini.txt").read_bytes()
    need(hashlib.sha256(raw).hexdigest() == DATA_SHA, "reference bytes")
    a = [list(map(int, row.split())) for row in raw.splitlines()[1:]]
    need(len(a) == 18 and all(len(r) == 18 for r in a), "matrix dimensions")
    need(all(a[x][x] == -1 for x in range(18)), "diagonal")
    for x,y in combinations(range(18), 2):
        need(a[x][y] == a[y][x] in range(4), "edge")
    return a


def shells(a, c):
    n = len(a)
    A = [{j for j,t in enumerate(row) if t == c} for row in a]
    B = [set().union(*(A[y] for y in row)) for row in A]
    for x in range(n):
        for y in A[x]:
            need(not A[x] & A[y] and not B[x] & B[y], "odd closed walk")
    return A,B


def lift(a, k, words):
    n = len(a)
    m = 1 << k
    ab = [shells(a,c) for c in range(k)]
    def usable(u,v,c):
        x,b = divmod(u,m)
        y,d = divmod(v,m)
        if ((b ^ d) >> c) & 1:
            return x == y or y in ab[c][1][x]
        return y in ab[c][0][x]
    need(len(set(words)) == len(words) and all(0 <= u < n*m for u in words), "vertex list")
    for c in range(k):
        neigh = [{v for v in range(n*m) if usable(u,v,c)} for u in range(n*m)]
        for u in range(n*m):
            for v in neigh[u]:
                need(not neigh[u] & neigh[v], f"triangle in lift {c}")
    for u,v in combinations(words,2):
        need(any(usable(u,v,c) for c in range(k)), f"uncovered pair {u},{v}")
    def incompatible(x,y,mask):
        return not any(usable(m*x,m*y+mask,c) for c in range(k))
    if n == 18:
        cert = []
        for mask in range(1,m):
            inverse = {}
            def match(x, seen):
                for y in range(n):
                    if y not in seen and incompatible(x,y,mask):
                        seen.add(y)
                        if y not in inverse or match(inverse[y], seen):
                            inverse[y] = x
                            return True
                return False
            for x in range(n):
                need(match(x,set()), f"no matching at {mask}")
            row = [inverse[y] for y in range(n)]
            need(sorted(row) == list(range(n)), "permutation")
            for y,x in enumerate(row):
                need(x != y and mask & (1 << a[x][y]), "own bit")
                for z in range(n):
                    if a[x][z] == a[y][z]:
                        need(not (mask & (1 << a[x][z])), "alternate bit")
            cert.append(row)
        return cert
    for u in range(n*m):
        x,b = divmod(u,m)
        for y in range(n):
            if x != y:
                need(incompatible(x,y,x^y), "binary injection")


def selective(a, k, f, tau):
    n = len(a)
    v = range(n)
    prod = [[Q(1) for y in v] for x in v]
    row_bound = Q(1)
    for c in range(k):
        A,B = shells(a,c)
        p = Q(min(map(len,A)),n)
        D = (1/f/tau + tau/p) / 2
        row_bound *= 1 + ((1+D)**2 - 1) / f
        for x in v:
            for y in v:
                pos = Q(len(B[x]&B[y]),2*n)/tau + Q(n*len(A[x]&A[y]),2*len(A[x])*len(A[y]))*tau
                neg = Q(len(A[x]&B[y]),2*len(A[x])) + Q(len(B[x]&A[y]),2*len(A[y]))
                val = 1 + pos - neg
                need(0 <= val <= 1+D, "kernel range")
                if y in A[x]:
                    need(val == 0, "edge kernel")
                prod[x][y] *= val
        moment = sum(t*t for row in prod for t in row)
        need(all(sum(t*t for t in row) <= row_bound*n for row in prod), "row moment")
        need(sum(map(sum,prod)) >= n*n, "Schur positivity")
        need(sum(t != 0 for row in prod for t in row)*moment >= n**4, "support")
    return row_bound


def binary(k):
    return [[(x^y).bit_length()-1 for y in range(1<<k)] for x in range(1<<k)]


def main():
    a = read_data()
    if "--self-test" in sys.argv:
        if "--bad" in sys.argv:
            lift(a,4,[0,3*16+1])
        elif "--tight" in sys.argv:
            selective(binary(3),3,Q(100),Q(1))
        else:
            lift(a,4,WORDS)
            selective(binary(3),3,Q(2),Q(1))
            print("CONTROL_OK")
        return
    cert = lift(a,4,WORDS)
    for k in range(1,5):
        b = binary(k)
        lift(b,k,[x<<k for x in range(1<<k)])
        for tau in [Q(1,4),Q(1,2),Q(1)]:
            bound = selective(b,k,Q(2),tau)
    print(f"row_bound={bound} ({float(bound):.6f}), layers={len(cert)}")
    print(f"lift={len(WORDS)}/{len(a)} ({len(WORDS)/len(a):.6f})")
    print(json.dumps({"clique":sorted(WORDS),"matchings":cert},separators=(",",":")))
    data = {"script_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "constants":{"size":str(len(WORDS)), "base":str(len(a)), "diffs":str(len(cert))}}
    (HERE/"constants.json").write_text(json.dumps(data,indent=2)+"\n")


if __name__ == "__main__":
    main()
