# Open 3 · Robust clustering with complex zeros

[Analytical manuscript (PDF)](open3.pdf) · [LaTeX source](open3.tex) · [Lean proof guide](LEAN.md) · [Implication table](../README.md#implications)

**Lean-verified result.** For every fixed spatial dimension $d\ge 3$, a noncommuting qubit family has robust clustering on every open subcube and complex partition-function zeros approaching the original Hamiltonians. This proves the counterexample formulation of Conjecture 3 and refutes both higher-dimensional implications in row 11. The [joint theorem](../lean/Gibbs/Open3.lean) and the [two table checks](../lean/CheckTables.lean#L163-L173) use the existing predicates. The accompanying manuscript remains an analytical draft for independent review.

## What the construction does

Each sample contains a grid of height $m$ and width $L=\lceil\exp((a+3)m)\rceil$. A positive transverse field of fixed strength acts on every grid edge, including the supports of the complex perturbations. Equation (2.4) rules out any decomposition into commuting terms of uniformly bounded range.

The real estimate covers arbitrary weak Hermitian interactions of each fixed finite range, even on the unused qubits. It bounds the covariance of arbitrary contractions on disjoint sets by $C_R |X||Y|\exp(-c_R\operatorname{dist}(X,Y))$, uniformly on all open restrictions. The complex perturbations are onsite and have incident norm of order $1/\log L$.

Three versions of the zero statement are distinguished on the first page.

- For the explicit model (2.3), the perturbation in (11.2) changes one side coefficient and one common path coefficient.
- Absorbing its real part into each sample gives a purely imaginary, common path perturbation. The real centers then vary slightly with the sample.
- Proposition 10 allows one fixed real side coefficient for the whole sequence and a common complex perturbation on the paths alone. It holds for almost every sufficiently small side coefficient. The count on page 20 includes multiplicity.

## Points for independent review

| Question | Argument |
| --- | --- |
| Why are cuts through a face or a path allowed? | Sections 2–3 derive the pins by restriction of specified terms. Lemma 2 constructs a representative for every connected defect list. Lemma 3 bounds the dependence on a defect by the smaller of two length scales. |
| How are off-diagonal tests preserved? | Lemma 4 and (4.4) keep the full density operator. Lemma 6 exchanges two copies after integrating independent input bits, so there is no cost exponential in the test support. |
| Can a weak quantum perturbation on each edge reverse the real sign? | Lemma 7 retains the field dependence of the quantum operators. The two completions lead to two convergent logarithms and a positive effective path weight. |
| Can a defect influence a large area? | Lemma 8 estimates the *sum* of the changes in each tube before taking upper bounds. Section 9 retains the spatial dependence of long terms to prove decay also at distances much larger than $m$. |
| Is a strong boundary condition used to reach the zero? | Proposition 9 uses a large boundary change for comparison. Section 11 interpolates it back to a real coefficient at most $1/m$ and forces a zero by a second application of three circles. |

The construction builds on the earlier draft *Robust clustering without a complex zero-free neighborhood* [S]. It uses one pinned lateral face, treats transverse terms on the marked paths, and replaces the commuting-field polynomial step by analytic interpolation. All required estimates are in the manuscript.

## Rebuilding

From this directory, run the following with a TeX Live installation containing TikZ, Latin Modern and the AMS packages.

~~~sh
latexmk -pdf -interaction=nonstopmode -halt-on-error open3.tex
~~~

The manuscript has no numerical or simulation dependencies. The [Lean guide](LEAN.md#reproduce-the-checks) gives the build and replay commands, and identifies where the formal proof uses different analytic arguments from the manuscript.
