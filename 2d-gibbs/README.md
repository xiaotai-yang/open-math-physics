# Are all 2D Gibbs states short-range entangled?

[Home](../README.md) · [Restricted cases](thermal-circuits.pdf) · [General interactions](noncommuting.pdf) · [Research notes](notes/)

**Open in this project.** At fixed positive temperature, can shared classical randomness and shallow local unitary circuits prepare every two-dimensional Gibbs state? Our drafts give restricted cases, estimates for general interactions and an obstruction to one attempted proof. They await independent verification.

## The precise question

Take an $L\times L$ square torus with fixed site dimension $q$. Allow any Hamiltonian $H=\sum_X h_X$ with Hermitian terms of diameter at most $R$ and $\sup_x\sum_{X\ni x}\lVert h_X\rVert\le J$. Fix $q,R,J$ and $0\le\beta\lt\infty$. There is no gap, symmetry, commutation or clustering assumption.

Let $D_\varepsilon(\rho)$ be the least depth $h$ for which a probability distribution over circuits $U_z$ satisfies

$$
\frac12\left\lVert\rho-\sum_z p_z U_z\Omega U_z^\dagger\right\rVert_1
\le\varepsilon,
\qquad \Omega=(|0\rangle\langle 0|)^{\otimes L^2}.
$$

Each branch uses at most $h$ layers of disjoint one-site and nearest-neighbor two-site unitaries on the original spins. Shared classical randomness is unrestricted. Each branch produces a pure state without ancillary registers, discards or postselection. The error is global and measured **after averaging**.

**Polylogarithmic depth.** The target is a pair of constants $K,k$ depending only on the fixed parameters such that, for all $L\ge 2$ and $0\lt\varepsilon\lt 1/2$,

$$
\sup_H D_\varepsilon\left(\frac{e^{-\beta H}}{\operatorname{Tr} e^{-\beta H}}\right)
\le K\left[\log(L/\varepsilon)\right]^k.
$$

**Weaker target.** For fixed accuracy, can one at least show that the supremum is $o(L)$? A bound on evolution time for a quasi-local Hamiltonian or a count of gates acting on entire blocks requires a separate argument to bound nearest-neighbor circuit depth.

## What the drafts establish in restricted cases

- For a Hamiltonian diagonal in a product basis, sample a classical spin configuration from the Gibbs distribution. One layer of on-site rotations prepares that branch. Long-range classical correlations can therefore coexist with depth one.
- [Theorem 1, p. 1](thermal-circuits.pdf#page=1) gives exact decompositions of depth independent of $L$ for commuting interactions, sufficiently small pairwise commutators and specified weak perturbations. The general commuting bound is doubly exponential in $1+\beta J$. The commuting Pauli class has a singly exponential bound. See the [hypotheses](thermal-circuits/front.tex).
- [Theorem 10, p. 14](thermal-circuits.pdf#page=14) gives a commuting toric-code family where the worst depth over sizes grows exponentially as temperature tends to zero. This leaves open the fixed-temperature question.

## Where the attempted proofs stopped

| Approach | Progress in the general draft | Missing step |
| --- | --- | --- |
| Recover a region from a buffer | [Theorem 46, p. 93](noncommuting/linear.tex) bounds conditional mutual information for a full partition. | The recovery channel can use the entire buffer and starts from a correlated marginal. How can we prepare that input and implement recovery with shallow pure branches? |
| Measure a thin grid and reverse the measurement | [Theorem 124, p. 276](noncommuting/conditionalcost.tex) reduces the input to a joint pure state on $O(L^2/E)$ sites, with $E=\log(L/\varepsilon)$. | The cost of preparing that joint state is missing. Couplings to the measured spins can correlate different rectangles. |
| Replace channels by unitary branches | [Theorem 125, p. 279](noncommuting/channelconvert.tex) converts a suitable bounded-storage channel preparation into layers of block unitaries. | The channel preparation is a hypothesis. Even a unitary of logarithmic diameter can be expensive to synthesize from two-site gates. |
| Apply one layer of disjoint thermal filters | [Theorem 131, p. 290](noncommuting/finefilters.tex) confines the remaining filters to small cells. | The inputs can cross cell boundaries. Normalizing the filtered branch is a joint operation, and its success probability can carry a volume cost. The input depth bound also exceeds the polylogarithmic target. |

**A shortcut that fails.** [Theorem 133, p. 299](noncommuting/obstruction.tex) constructs full-rank states from two layers of bounded, invertible local factors. Two regions a distance proportional to $L$ apart can still decode a Bell pair. The construction rules out an argument based on local invertibility alone. The same draft shows that these states stay a positive trace distance from the Gibbs family under consideration.

**A smaller next question.** In the [grid reduction](noncommuting/beyond.tex), can one prepare the conditional inputs to small *mean* trace distance over the outcomes? If the conditional errors are $\delta_x$, using the same reversal unitaries adds at most $\sum_x p_x\delta_x$ to the global error by convexity and unitary invariance. This allows rare bad outcomes. A proof still has to count the depth of every branch it keeps.

## Negativity at a distance

Let $A,C$ be disjoint regions, $r=\operatorname{dist}(A,C)$, and $\rho_{AC}$ the Gibbs marginal after tracing out the rest. Write $\Gamma_C$ for partial transpose on $C$. The [thermal area law](../thermal-area-law/README.md) controls a cut. Here we ask whether quantum entanglement survives **between separated regions**, even with very long boundaries.

### What logarithmic negativity measures

First trace out every site outside $A$ and $C$. In a product basis, partial transpose on $C$ swaps the two $C$ indices and leaves both $A$ indices in place.

$$
\langle i,\mu|\rho_{AC}^{\Gamma_C}|j,\nu\rangle
=\langle i,\nu|\rho_{AC}|j,\mu\rangle.
$$

The resulting matrix is Hermitian with trace one. If its eigenvalues are $\lambda_j$, the **logarithmic negativity** is

$$
E_N(A:C)=\ln\lVert\rho_{AC}^{\Gamma_C}\rVert_1
=\ln\left(1+2\sum_{\lambda_j\lt 0}|\lambda_j|\right).
$$

The trace norm here is the sum of absolute eigenvalues. The ordinary negativity $\mathcal N$ is the sum of the magnitudes of the negative eigenvalues, so $E_N=\ln(1+2\mathcal N)$. We use natural logarithms. [Vidal and Werner, equations (1)–(2)](https://arxiv.org/abs/quant-ph/0102117) use base two.

**Example.** For the Bell pair $(|00\rangle+|11\rangle)/\sqrt 2$, the four eigenvalues after partial transpose are $1/2,1/2,1/2,-1/2$. Thus $E_N=\ln 2$. A classical mixture giving equal probabilities to $00$ and $11$ has the same computational-basis statistics, but its partial transpose stays positive and $E_N=0$.

Every separable state stays positive under partial transpose because transposing one factor of each product state preserves positivity. Thus $E_N\gt 0$ certifies entanglement. A zero value only tells us the partial transpose is positive semidefinite. [Entangled states with this property exist](https://arxiv.org/abs/quant-ph/9703004).

### The separation bound

[Theorem 108, p. 249, equation (434)](noncommuting.pdf#page=249) proposes the following shape-independent bound at fixed $q,R,\beta J$.

$$
r\ge K\log^2(2L)
\quad\Longrightarrow\quad
E_N(A:C)=\log\lVert\rho_{AC}^{\Gamma_C}\rVert_1
\le K e^{-c\sqrt r}.
$$

In particular, for any fixed $M\gt 0$, separation $K_M\log^2(L/\varepsilon)$ suffices for error at most $(\varepsilon/L)^M$. The draft claims a stronger comparison with an ordinary marginal $\nu_{A\bar C}$ on $A$ and the copy of $C$ in the canonical purification.

$$
\left\lVert\rho_{AC}^{\Gamma_C}-\nu_{A\bar C}\right\rVert_1
\le K e^{-c\sqrt r}.
$$

Since $\nu$ is a density matrix, the triangle inequality and $\log(1+x)\le x$ give the negativity bound. The [earlier estimate, Theorem 105](noncommuting/crossnorm.tex), puts the transpose on $\nu$ instead. Partial transpose can increase trace norm, so moving it across the difference needs [the separate proof of Theorem 108](noncommuting/thermalpt.tex).

[Theorem 100, p. 233](noncommuting/pptgroups.tex) also compares the marginal to a separable state with the same two marginals when the smaller perimeter is $O(r)$. Its exponential error applies to tests bounded in operator norm both before and after partial transpose. A separate argument gives a stronger norm estimate under a geometric condition.

[Theorem 119, p. 264](noncommuting/quadratic.tex#L11-L38) gives constants $a_0,c,K\gt 0$ such that if $\min(|\partial A|,|\partial C|)\le a_0 r^2$, there is a separable $\gamma_{AC}$ with the same two marginals and

$$
\lVert\rho_{AC}-\gamma_{AC}\rVert_1\le K e^{-c r}.
$$

This controls all bounded tests on the two regions. A global ensemble must also account for the spins in the buffer and the cost of preparing each branch.

### Why this leaves the circuit question open

For exact preparation at depth $h$ and $r\gt 2h$, the two backward light cones are disjoint. Each branch has a product marginal on $A,C$, so their mixture is separable. With global error $\varepsilon$, the marginal is within trace distance $\varepsilon$ of a separable state. A small negativity bound alone gives no such branch decomposition.

A simple check illustrates the gap. For the pure GHZ state $(|0\cdots0\rangle+|1\cdots1\rangle)/\sqrt 2$, tracing out even one site leaves a classical mixture on the remaining sites. Every separated pair of regions therefore has zero negativity. Yet an exact pure-state decomposition of the full projector must reproduce the same vector in every branch, and distant spins in that vector are correlated. The light-cone argument forces linear depth. This example tests the inference from negativity alone and lies outside the finite-temperature Gibbs question.

## Proof files

| Manuscript | PDF | LaTeX |
| --- | --- | --- |
| Local circuit decompositions of two-dimensional thermal states | [20 pages](thermal-circuits.pdf) | [Main file](thermal-circuits/main.tex) · [All sections](thermal-circuits/) |
| Local recovery and preparation bounds in two-dimensional Gibbs states | [305 pages](noncommuting.pdf) | [Main file](noncommuting/main.tex) · [All sections](noncommuting/) |

Run pdfLaTeX on the main file from its own directory, repeating to resolve cross-references. [Submit a check or alternative argument](notes/).
