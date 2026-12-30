# Finite checks for the five-cycle product

Take the shift $s=$ <!-- const:shift -->1/2<!-- /const --> and the prefactor $A=$ <!-- const:scale -->1000000<!-- /const --> times $k^4$. Put $b(j)=s+\sqrt{j+1}$ and $F(d)=\prod_{j=1}^d b(j)$.
Following Axenovich, Cames van Batenburg, Janzer, Michel and Rundström (ACJMR26) and the sharper Davis–Hossain argument, suppose a smallest violating coloured graph has $Z=\sum_x 1/F(d_x)>A$, where $d_x$ counts incident colours. Normalize the summands to masses $\mu_x$ and put $\nu_x=b(d_x)\mu_x$. Write $W=\sum_x\nu_x$.
For one colour, let $m$ denote its active mass. Deleting the neighbours of any independent set $S$ of active vertices gives $\nu(S)\le\mu(S)+\mu(N(S))\le m$.

Let $S_x$ consist of neighbours of $x$ on edges in no triangle of this colour. The set $T_z=\{x:z\in N(S_x)\}$ consists of endpoints of two-step walks from $z$ with a triangle-free last edge. Both sets are independent. In $T_z$ adjacent endpoints with the same intermediate vertex give a triangle on a clean edge. Distinct intermediates give a pentagon, since neither endpoint is adjacent to $z$.
Apply deletion twice, exchanging the order of summation in between. This retains the asymmetric weights,
$$
\sum_x\nu_x\sum_{y\in S_x}(\nu_y-\mu_y)
\le \sum_{z\text{ active}}\mu_z\nu(T_z)\le m^2 .
$$
Each ordered triangle edge can be charged at the larger weight $\nu_x\nu_y$. The Davis–Hossain triangle estimate with $\tau=3\sqrt{k}/A$ and $W\le3\sqrt k$ charges all such edges at most $8k\sqrt{2\tau W^3}\le1/4$. The diagonal costs at most $\tau W\le1/4$. Hence $W(W-1)\le\sum_c m_c^2+1/2$. For any palettes $P_x,P_y$,
$\sqrt{d_x+1}\sqrt{d_y+1}\ge1+|P_x\cap P_y|$. Averaging gives $(W-s)^2\ge1+\sum_c m_c^2$, contradicting the preceding bound.

The verifier tests the transpose, independence and weighted inequalities on labelled five-vertex graphs excluding pentagons and three longer cycles, with two mass profiles. It also checks a separate tensor identity in the triangle-free case, and the budget inequalities at selected integer scales. These are finite diagnostics. The general proof is in Pentagon.lean.
