# Thermal area laws and the global Markov property

[Manuscript](join-area-laws-revised-lean.pdf) · [TeX](join-area-laws-revised-lean.tex) · [Bibliography](joint-area-laws.bib) · [Lean proof map](lean/) · [Reproduction and logs](lean/Verification.md)

For finite rectangular spin lattices of fixed local dimension and interaction range, write $t=\beta J$ with $J$ the per-site bound on incident interaction strengths. For a state $\rho$ and the Gibbs state $\sigma$, the mutual information across a cut satisfies

$$
I(A:A^c)_\rho \le D(\rho\Vert\sigma)+ C|\partial A|\min\{t,\sqrt t\}.
$$

At equilibrium the relative entropy vanishes. Theorem 2 bounds conditional mutual information across a buffer with additional exponential decay in its width. Theorem 3 supplies examples approaching both scales up to logarithmic factors. Theorem 4 gives a separable approximation with both physical marginals fixed exactly.

| Result | Formal statement or proof |
| --- | --- |
| Theorems 1–3, both propositions and four corollaries | [Manuscript statements](lean/JointAreaLaws/Manuscript.lean) · [Combined result](lean/JointAreaLaws/Paper.lean) |
| Lower bound at multiple distances for one Hamiltonian | [Simultaneous law](lean/JointAreaLaws/SimultaneousLaw.lean) |
| Theorem 4 in the crossing-edge convention | [Revised statement](lean/RevisedDraft.lean) · [Separability project](../thermal-separability/) |
| Verification | [Axiom audit and kernel replay](lean/verification-revised.txt) · [Build instructions](lean/README.md#later-tex-revision) |

The public edition updates the proof links and distinguishes the analytical entanglement lower bounds from the information lower bounds checked in Lean. The simulation claims use the [specified input and precision conventions](lean/README.md#conventions). Mathematical interpretation and the correspondence between the physical assumptions and the formal definitions merit independent review.

To rebuild the paper, run `latexmk -pdf join-area-laws-revised-lean.tex` in this directory. To build the combined proof package, run `python3 package.py --revised` inside `lean/`, extract the ZIP and run `python3 verify.py --fetch` from its top directory.
