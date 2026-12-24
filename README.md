# Erdős Problem #554 — Improved Multicolour Ramsey Lower Bounds for $C_5$ via an Explicit Odd-Girth-7 4-Colouring of $K_{18}$

> **Scope & Honesty Note:** This repository presents a **verified partial result** on the finite and asymptotic lower bounds for the multicolour Ramsey numbers $R_k(C_5)$ and the odd-girth Ramsey number $R_4(\{C_3, C_5\})$. It does **not** settle Erdős Problem #554 ($\lim_{k\to\infty} R_k(C_{2\ell+1}) / R_k(K_3) = 0$), which remains **OPEN**.

## Summary of New Verified Results

We exhibit an explicit 4-edge-colouring $\mathcal{A}_{18}$ of the complete graph $K_{18}$ (`data/k18_og7_4col.json` and `data/k18_og7_4col.txt`) in which **every** colour class has **exact odd girth $7$** (zero monochromatic $C_3$ and zero monochromatic $C_5$, equivalently $\operatorname{Tr}(A_c^3) = \operatorname{Tr}(A_c^5) = 0$ for all $c \in \{0,1,2,3\}$):

| Colour $c$ | Edges | $\operatorname{Tr}(A_c^3)$ | $\operatorname{Tr}(A_c^5)$ | Exact odd girth |
|---:|---:|---:|---:|---:|
| 0 | 38 | 0 | 0 | 7 |
| 1 | 47 | 0 | 0 | 7 |
| 2 | 43 | 0 | 0 | 7 |
| 3 | 25 | 0 | 0 | 7 |
| **Total** | **153** | **0** | **0** | **7** |

### Consequences for $R_4(\{C_3, C_5\})$ and $R_k(C_5)$ ($k \ge 5$)

1. **Odd-girth-7 Ramsey number:**
   $$R_4(\{C_3, C_5\}) \ge 19$$
   strictly improving on the $K_{17}$ ($2^4+1$) odd-girth-7 4-colouring of Day & Johnson (2017) (and the $\operatorname{Cay}(\mathbb{Z}_{17}, \{\pm 1, \pm 3\})$ circulant partition).
2. **Direct finite $C_5$-free colourings & general lower bound ($k \ge 5$):**
   By the lexicographic blow-up lemma (Day & Johnson 2017, Lemma 2): if $(H, \mathcal{A})$ is a $k_1$-colouring of $K_m$ with odd girth $\ge 7$ (so no colour has a closed 5-walk) and $(G, \mathcal{B})$ is a $C_5$-free $k_2$-colouring of $K_n$, then the blow-up $(H \ltimes G, \mathcal{A} * \mathcal{B})$ is a $C_5$-free $(k_1+k_2)$-colouring of $K_{mn}$ (any monochromatic $C_5$ in an outer colour projects to a closed 5-walk in $H$, which must contain a monochromatic $C_3$ or $C_5$, impossible; any monochromatic $C_5$ in an inner colour lies inside a single fiber isomorphic to $G$, also impossible).

   Applying this recursively with $\mathcal{A}_{18}$ ($m=18, k_1=4$) and the Bondy–Erdős $C_5$-free base colourings on $4 \cdot 2^c$ vertices ($c \in \{0,1,2,3\}$) yields, for every $k \ge 5$:
   $$R_k(C_5) \ge 4 \cdot 2^{(k-1)\bmod 4} \cdot 18^{\lfloor (k-1)/4 \rfloor} + 1 = \Omega\!\left(18^{k/4}\right) = \Omega\!\left(2.059767^k\right).$$

| $k$ | Bondy–Erdős / Radziszowski DS1.18 (2026) | Day–Johnson $K_{17}$ blow-up | **This work ($K_{18}$ blow-up)** | Verification method |
|---:|---:|---:|---:|---|
| 5 | 65 | 69 | **73** | Direct full-graph $K_{72}$ check (0 $C_5$) + blow-up |
| 6 | 129 | 137 | **145** | Direct full-graph $K_{144}$ check (0 $C_5$) + blow-up |
| 7 | 257 | 273 | **289** | Blow-up $K_{18} \ltimes K_{16}$ |
| 8 | 513 | 545 | **577** | Blow-up $K_{18} \ltimes K_{32}$ |
| 9 | 1025 | 1157 | **1297** | Iterated blow-up $K_{18^2} \ltimes K_4$ |
| Base | $2.000000$ | $17^{1/4} \approx 2.030543$ | **$18^{1/4} \approx 2.059767$** | $+1.44\%$ base increase |

## Dual Independent Verification

1. **Pure Python stdlib verifier (`verify.py`, < 1 s, zero external dependencies):**
   - Reproduces the $K_4$ ($k=2$), $K_8$ ($k=3$), and $\operatorname{Cay}(\mathbb{Z}_{17}, \{\pm 1, \pm 3\})$ ($k=4$) baselines.
   - Verifies $\mathcal{A}_{18}$ via **exact integer matrix-power traces** ($\operatorname{Tr}(A_c^3) = 0$ and $\operatorname{Tr}(A_c^5) = 0$ for all $c$) AND exact BFS odd-girth $= 7$ AND bitmask simple $C_3$/$C_5$ enumeration.
   - Materializes the full 72-vertex 5-colouring ($R_5(C_5) \ge 73$) and full 144-vertex 6-colouring ($R_6(C_5) \ge 145$) and checks directly (without relying on the blow-up lemma) that **zero** monochromatic $C_5$ exists.
   - Runs negative controls mutating a single edge of $K_{18}$ and $K_{72}$ to confirm violations are caught (`python3 verify.py --self-test`).
2. **Independent C++17 verifier (`verify_independent.cpp`):**
   - Independently loads `data/k18_og7_4col.txt`, runs direct nested-loop simple-$C_3$/$C_5$ enumeration on $K_{18}$, builds $K_{72}$ and $K_{144}$ from scratch, verifies 0 monochromatic $C_5$ on both, and checks the negative control.

```sh
python3 verify.py
python3 verify.py --self-test
g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent && ./verify_independent
```

## Prior Work & Credits

- **Bondy & Erdős (1973):** Classical lower bound $R_k(C_{2\ell+1}) \ge \ell \cdot 2^k + 1$ ($R_5(C_5) \ge 65, R_6(C_5) \ge 129$).
- **Day & Johnson (2017):** *Multicolour Ramsey Numbers of Odd Cycles*, J. Combin. Theory Ser. B (arXiv:1602.07607); rooted-round-colouring construction yielding $K_{17}$ with odd girth $7$ in 4 colours ($17^{1/4}$ base, $R_5(C_5) \ge 69$) and Lemma 2 lexicographic blow-up product.
- **Radziszowski (2026):** *Small Ramsey Numbers*, Electronic Journal of Combinatorics, Dynamic Survey DS1.18 (Table XIII lists $R_4(C_5) \in [33, 77]$, $R_5(C_5) \ge 65$, $R_6(C_5) \ge 129$).
- **Prior EPAD / GitHub work on #554:** Juan Soriano (`juankysoriano/erdos-554-adaptive`, lower bounds on $R_k(K_3)$), `brandonyee-cs/oddcycle-ramsey` (Lean 4 formalization of the Bondy–Erdős $n \cdot 2^k + 1$ bound), `AItoBit/erdos554-lean`.

## Repository Layout

- `data/k18_og7_4col.json` / `data/k18_og7_4col.txt` — Explicit $18 \times 18$ 4-colouring matrix of $K_{18}$ with odd girth 7.
- `verify.py` — Standalone Python stdlib deterministic verifier (`--self-test` included).
- `verify_independent.cpp` — Independent C++17 simple-cycle verifier.
- `search/tabu_search.cpp` — Reproducible C++17 bitmask conflict-edge Tabu search that discovered $\mathcal{A}_{18}$.
- `constants.json` — Machine-readable summary of verified constants and bounds.
- `logs/` — Verification logs from both independent verifiers.
- `SHA256SUMS` — SHA-256 integrity manifest.
