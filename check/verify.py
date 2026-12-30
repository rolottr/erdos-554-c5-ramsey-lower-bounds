"""Finite tests of the transposed-neighbourhood bound and a regular tensor."""
import hashlib
import itertools
import json
from pathlib import Path
import sys
from fractions import Fraction as Q

SCALE = 10**6
SHIFT = Q(1, 2)


def need(ok, message):
    if not ok:
        print("VIOLATION:", message, file=sys.stderr)
        raise SystemExit(10)


def cycle(n):
    return [{(x + 1) % n, (x - 1) % n} for x in range(n)]


def independent(g, s):
    return all(not g[x] & s for x in s)


def check_graph(g):
    v = range(len(g))
    clean = [{y for y in g[x] if not g[x] & g[y]} for x in v]
    two = [set().union(*(clean[y] for y in g[x])) for x in v]
    for x in v:
        need(independent(g, clean[x]), f"first shell {x}")
        need(independent(g, two[x]), f"second shell {x} on {len(g)} vertices")
        zset = set().union(*(g[y] for y in clean[x]))
        need(zset == {z for z in v if x in two[z]}, f"transpose at {x}")
    for weights in ([1 for x in v], [1 + x*x for x in v]):
        mass = lambda a: sum(weights[i] for i in a)
        active = {x for x in v if g[x]}
        sets = [set(a) for r in range(1, len(active)+1)
                for a in itertools.combinations(sorted(active), r) if independent(g, set(a))]
        factor = [2+x%3 for x in v]
        nu = lambda a: sum(weights[i]*factor[i] for i in a)
        t = min((Q(mass(s.union(*(g[i] for i in s))), nu(s)) for s in sets), default=Q(1))
        lhs = sum(weights[x]*factor[x]*t*(t*nu(clean[x])-mass(clean[x])) for x in v)
        rhs = sum(weights[z]*nu(two[z])*t for z in v)
        need(lhs <= rhs <= mass(active)**2, f"weighted sum {lhs}, {rhs}")
    if clean == g and all(g):
        for x in v:
            for y in g[x]:
                need(not two[x] & two[y] and g[x] <= two[y], "tensor support")
                for c in (1, 3, 10):
                    u = lambda a, z: int(z in two[a]) - Q(c * int(z in g[a]), len(g[a]))
                    need(sum(u(x,z)*u(y,z) for z in v) == -2*c, "tensor edge")


def check_margin(k, scale):
    # W <= 3 sqrt(k), tau <= 3 sqrt(k) / (scale k^4)
    # Triangle error <= 1/4 and diagonal <= 1/4, after clearing denominators.
    need(16 * 64 * 2 * 3**4 * k**4 <= scale * k**4, "triangle budget")
    need(4 * 9 * k <= scale * k**4, "diagonal budget")
    for j in (0, 1, k//2, k):
        need((j+1)*(k+1) >= (min(j,k)+1)**2, "palette product")
    need(1 - SHIFT**2 > Q(1,2), "strict gap")


def main():
    if "--self-test" in sys.argv:
        if "--bad" in sys.argv:
            check_graph(cycle(5))
        elif "--tight" in sys.argv:
            check_margin(1, 10)
        else:
            check_graph(cycle(7))
            check_margin(1, SCALE)
            print("CONTROL_OK")
        return
    n = 5
    edges = list(itertools.combinations(range(n), 2))
    cycles = [(0,) + a + (0,) for a in itertools.permutations(range(1,n))]
    count = 0
    for mask in range(1 << len(edges)):
        g = [set() for _ in range(n)]
        for i, (x,y) in enumerate(edges):
            if mask >> i & 1:
                g[x].add(y)
                g[y].add(x)
        if any(all(y in g[x] for x,y in zip(p,p[1:])) for p in cycles):
            continue
        check_graph(g)
        count += 1
    for size in (7, 8, 9):
        check_graph(cycle(size))
    for k in (*range(1,101), 1000, 10**6, 10**12):
        check_margin(k, SCALE)
    margin = 1 - SHIFT**2 - Q(1,2)
    print(f"graphs={count} extra_cycles=3 gap={margin} ({float(margin):.6f})")
    data = {"script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "constants": {"scale": str(SCALE), "shift": str(SHIFT)}}
    Path(__file__).with_name("constants.json").write_text(json.dumps(data, indent=2)+"\n")


if __name__ == "__main__":
    main()
