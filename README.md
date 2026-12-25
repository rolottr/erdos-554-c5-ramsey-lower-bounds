# Erdős Problem #554 — Explicit Odd-Girth-7 4-Colouring of $K_{18}$ ($R_4(\{C_3, C_5\}) \ge 19$)

> **Scope & Priority Note:** This repository presents a **verified partial result** related to Erdős Problem #554: an explicit 4-edge-colouring $\mathcal{A}_{18}$ of $K_{18}$ in which every colour class has exact odd girth $7$ (no monochromatic $C_3$ or $C_5$), establishing $R_4(\{C_3, C_5\}) \ge 19$. It does **not** settle Erdős Problem #554 ($\lim_{k\to\infty} R_k(C_{2\ell+1}) / R_k(K_3) = 0$), which remains **OPEN**.
>
> **Important priority clarification on $R_k(C_5)$:** None of the multicolour $C_5$ Ramsey lower bounds obtained by blowing up $\mathcal{A}_{18}$ ($R_5(C_5) \ge 73$, $R_6(C_5) \ge 145$, $R_7(C_5) \ge 289$, $R_8(C_5) \ge 577$, $R_9(C_5) \ge 1297$) is new. **Luis Boza**, *"New lower bounds for multicolor Ramsey numbers of the five-cycle"* (Zenodo 22086832, 24 August 2026, <https://zenodo.org/records/22086832>), already states $R_5(C_5) \ge 73$, $R_6(C_5) \ge 145$, $R_9(C_5) \ge 1297$, and strictly stronger bounds $R_7(C_5) \ge 297$ and $R_8(C_5) \ge 593$ (using colourings of $K_{16}$ and $K_{74}$). Asymptotically, **Steiner** (arXiv:2608.02537, August 2026, <https://arxiv.org/abs/2608.02537>) claims that $R_k(C_{2\ell+1})$ grows faster than any exponential for every fixed odd cycle, which overtakes any fixed exponential base such as $18^{1/4}$. The potentially new contribution of this repository is the explicit 18-vertex odd-girth-7 4-colouring $\mathcal{A}_{18}$ itself and the resulting bound $R_4(\{C_3, C_5\}) \ge 19$.

## Main Verified Witness: Odd-Girth-7 4-Colouring of $K_{18}$

We exhibit an explicit 4-edge-colouring $\mathcal{A}_{18}$ of the complete graph $K_{18}$ (`data/k18_og7_4col.json` and `data/k18_og7_4col.txt`) in which **every** colour class has **exact odd girth $7$** (zero monochromatic $C_3$ and zero monochromatic $C_5$, equivalently $\operatorname{Tr}(A_c^3) = \operatorname{Tr}(A_c^5) = 0$ for all $c \in \{0,1,2,3\}$):

| Colour $c$ | Edges | $\operatorname{Tr}(A_c^3)$ | $\operatorname{Tr}(A_c^5)$ | Exact odd girth |
|---:|---:|---:|---:|---:|
| 0 | 38 | 0 | 0 | 7 |
| 1 | 47 | 0 | 0 | 7 |
| 2 | 43 | 0 | 0 | 7 |
| 3 | 25 | 0 | 0 | 7 |
| **Total** | **153** | **0** | **0** | **7** |

This directly establishes the odd-girth-7 Ramsey lower bound:
$$R_4(\{C_3, C_5\}) \ge 19,$$
improving on the $K_{17}$ ($2^4+1$) odd-girth-7 4-colouring of Day & Johnson (2017) (and the $\operatorname{Cay}(\mathbb{Z}_{17}, \{\pm 1, \pm 3\})$ circulant partition), which gives $R_4(\{C_3, C_5\}) \ge 18$.

## Blow-Up Consequences for $R_k(C_5)$ (Not New After Boza 2026 & Steiner 2026)

By the lexicographic blow-up lemma (Day & Johnson 2017, Lemma 2): if $(H, \mathcal{A})$ is a $k_1$-colouring of $K_m$ with odd girth $\ge 7$ (so no colour has a closed 5-walk) and $(G, \mathcal{B})$ is a $C_5$-free $k_2$-colouring of $K_n$, then the blow-up $(H \ltimes G, \mathcal{A} * \mathcal{B})$ is a $C_5$-free $(k_1+k_2)$-colouring of $K_{mn}$ (any monochromatic $C_5$ in an outer colour projects to a closed 5-walk in $H$, which must contain a monochromatic $C_3$ or $C_5$, impossible; any monochromatic $C_5$ in an inner colour lies inside a single fibre isomorphic to $G$, also impossible).

Applying this recursively with $\mathcal{A}_{18}$ ($m=18, k_1=4$) and the Bondy–Erdős $C_5$-free base colourings on $4 \cdot 2^c$ vertices ($c \in \{0,1,2,3\}$) gives, for every $k \ge 5$:
$$R_k(C_5) \ge 4 \cdot 2^{(k-1)\bmod 4} \cdot 18^{\lfloor (k-1)/4 \rfloor} + 1 = \Omega\!\left(18^{k/4}\right) = \Omega\!\left(2.059767^k\right).$$

The table below records what follows from $\mathcal{A}_{18}$ alongside the prior bounds of Luis Boza (2026). **None of these $R_k(C_5)$ values is new:** Boza's Zenodo note (22086832, 24 August 2026, using colourings of $K_{16}$ and $K_{74}$) already establishes the same values for $k = 5, 6, 9$ and strictly stronger values for $k = 7, 8$, and Steiner (arXiv:2608.02537, August 2026) claims super-exponential asymptotic growth for every fixed odd cycle, overtaking any exponential base such as $18^{1/4}$.

| $k$ | Day–Johnson $K_{17}$ blow-up | From $\mathcal{A}_{18}$ ($K_{18}$ blow-up) | Boza (2026, Zenodo 22086832) | Verification in this repo |
|---:|---:|---:|---:|---|
| 5 | 69 | 73 | 73 (prior; matched) | Direct full-graph $K_{72}$ check (0 $C_5$) + blow-up |
| 6 | 137 | 145 | 145 (prior; matched) | Direct full-graph $K_{144}$ check (0 $C_5$) + blow-up |
| 7 | 273 | 289 | **297** (prior; stronger) | Blow-up $K_{18} \ltimes K_{16}$ |
| 8 | 545 | 577 | **593** (prior; stronger) | Blow-up $K_{18} \ltimes K_{32}$ |
| 9 | 1157 | 1297 | 1297 (prior; matched) | Iterated blow-up $K_{18^2} \ltimes K_4$ |

## Dual Independent Verification

1. **Pure Python stdlib verifier (`verify.py`, < 1 s, zero external dependencies):**
   - Reproduces the $K_4$ ($k=2$), $K_8$ ($k=3$), and $\operatorname{Cay}(\mathbb{Z}_{17}, \{\pm 1, \pm 3\})$ ($k=4$) odd-girth-7 baselines.
   - Verifies $\mathcal{A}_{18}$ via **exact integer matrix-power traces** ($\operatorname{Tr}(A_c^3) = 0$ and $\operatorname{Tr}(A_c^5) = 0$ for all $c$) AND exact BFS odd-girth $= 7$ AND bitmask simple $C_3$/$C_5$ enumeration.
   - Materializes the full 72-vertex 5-colouring ($K_{18} \ltimes K_4$) and full 144-vertex 6-colouring ($K_{18} \ltimes K_8$) and checks directly (without relying on the blow-up lemma) that **zero** monochromatic $C_5$ exists.
   - Runs negative controls mutating a single edge of $K_{18}$ and $K_{72}$ to confirm violations are caught (`python3 verify.py --self-test`).
2. **Independent C++17 verifier (`verify_independent.cpp`):**
   - Independently loads `data/k18_og7_4col.txt`, runs direct nested-loop simple-$C_3$/$C_5$ enumeration on $K_{18}$, builds $K_{72}$ and $K_{144}$ from scratch, verifies 0 monochromatic $C_5$ on both, and checks the negative control.

```sh
python3 verify.py
python3 verify.py --self-test
g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent && ./verify_independent
```

## Prior Work & Credits

- **Luis Boza (24 August 2026):** *New lower bounds for multicolor Ramsey numbers of the five-cycle*, Zenodo 22086832 (<https://zenodo.org/records/22086832>). Establishes $R_5(C_5) \ge 73$, $R_6(C_5) \ge 145$, $R_7(C_5) \ge 297$, $R_8(C_5) \ge 593$, and $R_9(C_5) \ge 1297$ using colourings of $K_{16}$ and $K_{74}$.
- **Steiner (August 2026):** arXiv:2608.02537 (<https://arxiv.org/abs/2608.02537>). Preprint claiming that $R_k(C_{2\ell+1})$ grows faster than any exponential in $k$ for every fixed odd cycle, which overtakes any fixed exponential base such as $18^{1/4}$.
- **Day & Johnson (2017):** *Multicolour Ramsey Numbers of Odd Cycles*, J. Combin. Theory Ser. B (arXiv:1602.07607); rooted-round-colouring construction yielding $K_{17}$ with odd girth $7$ in 4 colours ($R_4(\{C_3, C_5\}) \ge 18$) and Lemma 2 lexicographic blow-up product.
- **Bondy & Erdős (1973):** Classical lower bound $R_k(C_{2\ell+1}) \ge \ell \cdot 2^k + 1$.
- **Radziszowski (2026):** *Small Ramsey Numbers*, Electronic Journal of Combinatorics, Dynamic Survey DS1.18 (survey reference for classical small Ramsey numbers; predates Boza's August 2026 note).
- **Prior EPAD / GitHub work on #554:** Juan Soriano (`juankysoriano/erdos-554-adaptive`, lower bounds on $R_k(K_3)$), `brandonyee-cs/oddcycle-ramsey` (Lean 4 formalization of the Bondy–Erdős $n \cdot 2^k + 1$ bound), `AItoBit/erdos554-lean`.

## Repository Layout

- `data/k18_og7_4col.json` / `data/k18_og7_4col.txt` — Explicit $18 \times 18$ 4-colouring matrix of $K_{18}$ with odd girth 7.
- `verify.py` — Standalone Python stdlib deterministic verifier (`--self-test` included).
- `verify_independent.cpp` — Independent C++17 simple-cycle verifier.
- `search/tabu_search.cpp` — Reproducible C++17 bitmask conflict-edge Tabu search that discovered $\mathcal{A}_{18}$.
- `constants.json` — Machine-readable summary of verified witness parameters, blow-up consequences, and prior literature.
- `logs/` — Verification logs from both independent verifiers.
- `SHA256SUMS` — SHA-256 integrity manifest.
