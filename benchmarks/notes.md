# Finite benchmarks

The 72-vertex circulant has steps ±1, ±8, ±30 and ±35. Translation lets the search fix vertex 0. Branching on membership in an independent set and pruning by a disjoint matching gives independence number 24. The centre and its 23 vertices at distance two attain this size. Closed walks of lengths three and five are absent.

Write $A_x$ for the neighbours of $x$ and $B_x$ for the endpoints of two-step walks, including $x$. With degree $d$ and $c>0$, set $v_x=1_{B_x}-(c/d)1_{A_x}$. The Gram matrix with entries $1+\langle v_x,v_y\rangle/(2c)$ has diagonal $153/56$ at $c=14$. At $c=24$ its entrywise mean is one and its second moment is $118135/82944$. Translation reduces both calculations to a single row.

The other checks have limited scope.

* A checks the deletion budget and two test sets on circulants of orders 30 and 72. It makes no claim about a new off-diagonal Ramsey bound.
* B computes a Rayleigh quotient and separately evaluates a conditional Hoffman bound. A negative Rayleigh quotient alone gives an upper bound on the least eigenvalue.
* C adds one leaf per vertex and tests 80 choices of constant core weight, leaf weight and scale. The product of core and leaf diagonal excesses is at least six on this grid.
* D tests a scalar inequality at 45 points. Products of moments of individual colours do not in general control the moment of their product.
* The [bit lift](../routes/notes.md) has clique numbers 8 and 14 for the binary and cyclic seven-vertex fixtures respectively. The cyclic 17-vertex fixture has a maximal clique of size 34. Its maximum size is undetermined here. On the four-bit vector space, among 56 pairs with at least two common-neighbour colours, any bipartition of the colours leaves at least 16 pairs with all these colours on one side.

The triangle constant comes from [prior work](../PRIOR_WORK.md). The baseline check tests its factorization and compares the two five-cycle factors for the first 50 indices. All decisions use integers or exact fractions.

| Constant | Value |
|---|---|
| baseline_k3_const_den | <!-- const:baseline_k3_const_den -->1244160<!-- /const --> |
| circ72_n | <!-- const:circ72_n -->72<!-- /const --> |
| circ72_deg | <!-- const:circ72_deg -->8<!-- /const --> |
| circ72_alpha | <!-- const:circ72_alpha -->24<!-- /const --> |
| circ72_tensor_diag_num | <!-- const:circ72_tensor_diag_num -->153<!-- /const --> |
| circ72_tensor_diag_den | <!-- const:circ72_tensor_diag_den -->56<!-- /const --> |
| wall_a_rc5kt_exp_num | <!-- const:wall_a_rc5kt_exp_num -->3<!-- /const --> |
| wall_a_rc5kt_exp_den | <!-- const:wall_a_rc5kt_exp_den -->2<!-- /const --> |
| wall_c_pendant_prod_lb | <!-- const:wall_c_pendant_prod_lb -->6<!-- /const --> |
| wall_c_graph_n | <!-- const:wall_c_graph_n -->144<!-- /const --> |
| wall_d_circ72_m2_num | <!-- const:wall_d_circ72_m2_num -->118135<!-- /const --> |
| wall_d_circ72_m2_den | <!-- const:wall_d_circ72_m2_den -->82944<!-- /const --> |
| wall_d_const_den | <!-- const:wall_d_const_den -->16<!-- /const --> |
| lift_be8_omega | <!-- const:lift_be8_omega -->8<!-- /const --> |
| lift_z7_omega | <!-- const:lift_z7_omega -->14<!-- /const --> |
| lift_z17_maximal_clique | <!-- const:lift_z17_maximal_clique -->34<!-- /const --> |
| lift_z24_2part_min_missed | <!-- const:lift_z24_2part_min_missed -->16<!-- /const --> |
