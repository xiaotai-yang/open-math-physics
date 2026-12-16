# P02 · Can the quantized value be nonzero?

**Open in this repository** · [All problems](../../README.md) · [Contribute](../../CONTRIBUTING.md)

A quantization theorem can restrict the possible answers to multiples of eight while leaving open whether any nonzero value occurs. The project here is to exhibit such a wavefunction family under the precise entropy assumptions below, or prove that these assumptions force zero.

## Target

Choose a fixed finite on-site dimension $q$ and pure spin states $\rho_i$ on square tori of side $L_i\to\infty$. For a site set $X$, write $\rho_X$ for its reduced state, $S(X)=-\operatorname{Tr}(\rho_X\log\rho_X)$ and $K_X=-\log\rho_X$ on its support, extended by zero on its kernel. Use natural logs. Extend local operators by the identity on the remaining sites. Juxtaposition of regions denotes union.

Split a disk into $A,B,C$ as specified below and measure

$$
J=i\,\operatorname{Tr}\big(\rho_i[K_{AB},K_{BC}]\big),\qquad c=3J/\pi .
$$

Here the factor multiplying the trace is the imaginary unit. **Does there exist a family satisfying H1–H3 and a single integer $m\ne0$ for which $c\to8m$ on every growing survey?** A construction with $m=1$ would suffice. An impossibility proof must cover all admissible families. No parent Hamiltonian is assumed.

## Test geometry

Use the maximum norm in the plane. Pick an integer class $k\ge0$, a lattice center $x_0$ and a positive integer radius $R$ with $100(k+1)R\le L_i$. In the lifted square of radius $4(k+1)R$ around the center, evaluate $u=f((x-x_0)/R)$ and reduce the selected sites modulo $L_i$.

The chart $f$ is a bijection of the plane. Both $f$ and its inverse are $(k+1)$-Lipschitz. Each agrees pointwise with one of at most $k+1$ smooth maps, where the choice may depend on the point. Require $\|f(0)\|_\infty\le1$ and $f$ equal to the identity outside a bounded set.

- Disk $E$ has $\|u\|_\infty\le1$. Its upper right, upper left and entire lower half are $A,B,C$.
- Ring $W$ has $1<\|u\|_\infty\le2$. Its upper and lower halves are $U,V$. Write $F$ for the complement of $EW$ in the torus.
- Ring quadrants $T_0,T_1,T_2,T_3$ run counterclockwise from upper right. Assign axis ties to the right and upper halves.
- A **growing survey** fixes $k$ and chooses a chart, center and radius for each $i$, with $R_i\to\infty$ and the size restriction eventually satisfied.

## Entropy tests

Use $I(X:Y\mid Z)=S(XZ)+S(YZ)-S(Z)-S(XYZ)$ and $I(X:Y)=I(X:Y\mid\varnothing)$.

**H1 · Uniform collars.** For each $k$ there are $C_0,\xi>0$ and nonnegative integers $p,R_0$ such that every allowed placement and chart in that class at every fitting $R\ge R_0$ obeys

$$
\max\{I(E:F),I(E:F\mid U)\}
\le C_0(1+P)^p\exp\left(-\frac{R}{(k+1)\xi}\right).
$$

Here $P$ in the bound is the sum of the inner vertex boundary sizes of $E,U,V$, counting sites with at least one nearest neighbor outside the respective region.

**H2 · One vanishing annulus test.** On at least one growing survey,

$$
\tfrac12 I(T_1:T_3\mid T_0T_2)\longrightarrow0.
$$

**H3 · Local limit.** For every fixed finite patch of the integer lattice, the entries of its reduced density matrix converge as the tori grow, using the same site basis and coordinates.

## First checks

1. If all amplitudes are real in a product basis, examine the transpose of the commutator. Can a product of local basis changes evade this obstruction? Include rank-deficient marginals.
2. For a candidate with complex amplitudes, check how conjugating the wavefunction changes $J$ and the entropy tests. Give a reproducible small-system calculation if useful.
3. Identify the exact missing estimate for a candidate family. A calculation on one square can test conventions but leaves H1's uniformity over charts unresolved.

Keep the existence question distinct from quantization conditional on H1–H3, or identification of $c$ with a thermal transport coefficient.
