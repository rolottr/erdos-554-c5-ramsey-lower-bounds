# Two comparisons and their limitations

## A selective tensor estimate

Let a complete graph on $N$ vertices have a $C_5$-free $k$-edge-colouring. Suppose every set avoiding $r$ colours has size at most $N/f^r$ for some $f>1$ and all $1\le r\le k$. This is the inductive hypothesis available at a counterexample of least colour count to an upper bound $R_k(C_5)-1\le f(k)^k$ with nondecreasing $f$. In that application take $f=f(k)$ and use $N>f^k$.

For each selected colour $i$ take any subgraph of its edges in no monochromatic triangle, with all nonzero degrees at least $pN$. For instance peel all vertices of degree below this threshold. Write $h$ for the number of selected colours. Count both orientations of edges. Let $\rho$ be the fraction of all $N^2$ pairs left uncovered by the selected subgraphs, including the diagonal.

**Claim.** With $D=1/\sqrt{fp}$, for every real $q>1$,
$$
\rho \ \ge\ \left(1+\frac{(1+D)^q-1}{f}\right)^{-h/(q-1)} .
$$

Write $A_x$ for the neighbourhood of $x$ in one selected subgraph and $B_x$ for all two-step endpoints, allowing a return to $x$. Both are independent in the original colour by the clean-edge observation in [Five.lean](../Conjectures/Erdos554OddCycleRatios/Five.lean) of Davis and Hossain. Put $d_x=|A_x|/N$ and use uniform probability for scalar products of functions. Let $t=\sqrt{p/f}$ and form the vectors
$$
u_x= e_0 + \frac{1_{B_x}-(t/d_x)1_{A_x}}{\sqrt{2t}},
$$
where $e_0$ is an orthogonal extra unit vector. Use $u_x=e_0$ if $d_x=0$. On a selected edge $xy$, the $A$ sets are disjoint, the $B$ sets are disjoint, and $A_x\subset B_y$, $A_y\subset B_x$. Thus the Gram matrix $K$ vanishes there. Everywhere the two negative contributions are each at least $-1/2$, so $K$ is nonnegative.

For a fixed nonisolated row $x$, drop the negative terms and bound $1/d_y$ by $1/p$ when active. This gives
$$
K_{xy}\le 1+P(y),\qquad
P(y)=\sum_{z\in B_x}\frac{1_{B_z}(y)}{2tN}
+\sum_{z\in A_x}\frac{t\,1_{A_z}(y)}{2d_x p N}.
$$
The sum of coefficients is at most $(1/(tf)+t/p)/2=D$. Use $P=0$ on isolated rows. By the secant line bound,
$K_{xy}^q\le 1+((1+D)^q-1)P(y)/D$.
Let $W$ be the entrywise product of all selected kernels. Expand this last bound over colours. Each term involving $r$ colours is supported on an intersection of $r$ independent sets and hence has relative support at most $f^{-r}$. Averaging over $y$ and then $x$ gives
$\mathbb E W^q\le(1+((1+D)^q-1)/f)^h$.
The tensor vectors have common unit coordinate, so $\mathbb E W\ge1$ by taking the squared norm of their mean. Hölder's inequality on the support of $W$ proves the claim.

Taking $f=k^{9/20},p=k^{-11/10},q=6/5$ gives $D=k^{13/40}$ and $\rho\ge\exp(-O(k^{47/50}))$. This tolerates exponentially sparse errors. The triangle edges alone contribute $O(k/\sqrt N)$ by the Davis–Hossain triangle estimate, but peeling can discard up to $2kp=2k^{-1/10}$ in ordered density. The latter upper bound is too large. Individual moment lower bounds cannot be multiplied without control of correlations.

## A direct lift for odd girth at least seven

Assume no monochromatic triangle either. On $(x,a)\in V\times\{0,1\}^k$ put an edge of colour $i$ between distinct vertices if their $i$-bits agree and $xy$ has colour $i$, or if the bits differ and either $x=y$ or $x,y$ have a common $i$-neighbour. Each colour graph is triangle-free. A triangle with equal bits would project to a triangle. Otherwise the two equal-bit vertices would be adjacent in the independent second shell of the third, enlarged by its centre. Given a clique of the union, choose any available colour per pair.

Write $L(x,y)$ for the set of common-neighbour colours. Two distinct originals with colour $c$ fail to join exactly if the labels differ at $c$ and agree on $L(x,y)$. In the binary first-difference colouring the set $L$ consists of just the earlier bits, so the map $(x,a)\mapsto x\oplus a$ is injective on any lifted clique. This gives no gain on that family.

For the [Nicolas Fernando Martini colouring](https://github.com/rolottr/erdos-554-c5-ramsey-lower-bounds/blob/dc6451f43930b9da5e0bf03e82e69234cdebc84a/data/k18_og7_4col.txt) on <!-- const:base -->18<!-- /const --> vertices, all <!-- const:diffs -->15<!-- /const --> nonzero layer displacements have a perfect matching of incompatible pairs. Thus any two layers have clique size at most the original order. Nevertheless a clique of size <!-- const:size -->19<!-- /const --> exists across several layers. The [certificate](witness.txt) gives its vertices as $16x+a$, then one permutation of incompatible first endpoints for each displacement in increasing order.

Both conclusions extend to lexicographic powers using disjoint colour blocks and the first differing original coordinate. The lifted clique can be multiplied because an edge witnessed at the first differing block persists, and any different labels over a common original are compatible. For the matching obstruction take the first block where the two layer labels differ, match in that block and keep all other original coordinates equal. Common-neighbour colours in later blocks are impossible. Earlier label bits agree. Therefore the two-layer test fails even when $N/2^k=(18/16)^r$ diverges, while the full lift gives a factor at least $(19/18)^r$ on these powers. This example has bounded exponential base and says nothing decisive about colourings near the conjectured threshold.

## Scope of verification

The Python checker tests the selective moment at $q=2$ on the first-difference colourings for one through four bits and three rational kernel parameters, including every initial segment of the colours. It checks all pairs of the lift certificate, triangle-freeness of each lifted colour, the perfect matchings and the binary injection on these fixtures. These tests do not establish an optimal clique size. A separate C++ replay checks the finite Martini certificates. No general lift theorem improving the ratio is claimed.

Run `python3 verify.py` from this directory. The control is `--self-test`. Appending either `--bad` or `--tight` plants an uncovered pair or an invalid kernel bound, respectively. The C++ search reads martini.txt on standard input and stops at the first clique larger than the original order, with a five-million-node cap. It fixes the first word to zero by simultaneous XOR and prunes using a greedy colouring of the candidates. The certificate does not depend on completeness of the search.

Compile replay.cpp with C++17 and run it here with no arguments. It reads witness.txt and martini.txt, recomputes lifted edge masks, checks every triangle and each matching at every translate, and emits the same JSON record as the last line from verify.py. The replay's `--bad` option changes one vertex and exits 10. Its restored `--self-test` prints CONTROL_OK. The release script compares the two JSON records byte for byte. Both implementations share the definition and source matrix and were developed together.
