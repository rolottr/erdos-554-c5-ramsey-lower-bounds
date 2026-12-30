# Erdős #554 — Five-cycle Ramsey bounds and finite witnesses

**Nicolas Fernando Martini** · [nmartini.dev@gmail.com](mailto:nmartini.dev@gmail.com) · v0.2.0

For every positive integer $k$, [`Pentagon.ramsey_five`](Pentagon.lean) proves in Lean 4 that

$$
R_k(C_5)\le 1+10^6 k^4\prod_{j=1}^k\left(\sqrt{j+1}+\tfrac12\right).
$$

**The five-cycle ratio remains open.** [Erdős #554](https://www.erdosproblems.com/554) asks whether $R_k(C_{2n+1})/R_k(K_3)\to0$ for every fixed $n\ge2$. The new upper bound has $k$-th root of order $\sqrt{k}$. Even the stronger reported triangle lower bound in [Soriano’s Note II](PRIOR_WORK.md) has a smaller base by a growing logarithmic factor. These estimates do not settle the limit.

## What changes in v0.2.0

The prior [five-cycle bound](Conjectures/Erdos554OddCycleRatios/Five.lean) uses the same prefactor and factors $\sqrt j+6$. Each new factor is smaller, since $\sqrt{j+1}-\sqrt j<1$. The key step in [the proof](check/proof.md) reverses the order of summation over two-step walks. This lets the second deletion use the whole active mass of its colour. `Pentagon.transpose_bound` proves the estimate, `Pentagon.palette` supplies the palette inequality and `Pentagon.pentagon_weight` combines them before the Ramsey conversion.

An elementary consequence, stated here outside Lean, is

$$
\prod_{j=1}^k\left(\sqrt{j+1}+\tfrac12\right)
\le \sqrt{(k+1)!}\,\exp(\sqrt k).
$$

Factor out each $\sqrt{j+1}$, use $1+x\le e^x$ and sum $1/(2\sqrt{j+1})\le\sqrt{j}-\sqrt{j-1}$.

[Prior work](PRIOR_WORK.md) records the release-day search, credits and statement comparison. The proof adapts work by Cinna Davis and OpenAI Codex, formalized by Farzan Ahmed Hossain with Claude Code, building on the local palette method of Axenovich, Cames van Batenburg, Janzer, Michel and Rundström. The Ramsey definition uses non-induced copies. This project has no formal bridge to the upstream ratio conjectures.

## Reproduce the checks

On Linux with Git, Elan, Python 3.10+, GNU coreutils and a C++17 compiler, run

```sh
./verify.sh
```

The first run downloads the pinned dependencies and Mathlib cache if needed. [Lean 4.34.1](lean-toolchain) and [Mathlib v4.34.1](lake-manifest.json) are pinned. The script checks the manifest, runs both legacy verifiers and their controls, and replays the following finite certificates.

| Packet | What is checked |
|---|---|
| [Weighted shells](check/proof.md) | All 806 labelled five-vertex graphs without a five-cycle, three longer cycles, two mass profiles and selected budget checks. |
| [Tensor and lift](routes/notes.md) | Binary examples and a 19-clique across several layers of the $K_{18}$ bit lift. For all 15 nonzero layer differences, perfect matchings of incompatible pairs prevent a two-layer clique larger than 18. Python and C++ compare the full [certificate](routes/witness.txt). |
| [Benchmarks](benchmarks/notes.md) | Exact independence number 24 for a 72-vertex circulant, rational Gram checks, a 144-vertex pendant example, scalar grids and four small lift fixtures. |

The finite checks include positive controls, planted errors and comparisons against recorded output hashes. Their scope is limited to the indicated examples. The lift supplies a clique witness without determining the maximum clique size of that lift.

Finally, the script clears the local project build, rebuilds `Defs`, `Five` and `Pentagon`, checks all dependency revisions, runs `leanchecker` on those three modules and audits the 54 named definitions, lemmas and theorems with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. External dependencies are trusted at their pinned versions. [CI](.github/workflows/verify.yml) runs the same command.

## Original v0.1.0 colouring

The [matrix](data/k18_og7_4col.txt) gives four colour classes of exact odd girth seven, proving $R_4(\{C_3,C_5\})\ge19$. The [Python](verify.py) and [C++](verify_independent.cpp) verifiers check the 18-vertex example and its 72- and 144-vertex blow-ups. The earlier compute files and their recorded outputs are unchanged.

| Colour | Edges | Odd girth |
|---:|---:|---:|
| 0 | 38 | 7 |
| 1 | 47 | 7 |
| 2 | 43 | 7 |
| 3 | 25 | 7 |

Using disjoint palettes in the Day–Johnson product, a five-cycle in an outer colour would project to a closed five-walk, excluded by odd girth. An inner-colour cycle would lie entirely in one fibre. Iterating with the Bondy–Erdős base gives $R_k(C_5)\ge4\cdot 2^{(k-1)\bmod 4}\cdot18^{\lfloor(k-1)/4\rfloor}+1$ for $k\ge5$.

| $k$ | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|
| From the colouring | 73 | 145 | 289 | 577 | 1297 |
| [Boza, 2026-08-24](https://zenodo.org/records/22086832) | 73 | 145 | 297 | 593 | 1297 |

Boza already matched or improved these five bounds. [Steiner’s superseding preprint](https://arxiv.org/abs/2608.02522v2) reports superexponential growth. The original verifier still cites its withdrawn predecessor.

See [CITATION.cff](CITATION.cff), [LICENSE](LICENSE) and [LICENSE.external](LICENSE.external) for citation and reuse.
