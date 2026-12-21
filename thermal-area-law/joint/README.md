# Thermal area laws and the global Markov property

[Manuscript](join-area-laws-revised-lean.pdf) · [TeX](join-area-laws-revised-lean.tex) · [Bibliography](joint-area-laws.bib) · [Lean proof map](lean/) · [Reproduction and logs](lean/Verification.md)

For finite rectangular spin lattices of fixed local dimension and interaction range, write $t=\beta J$ with $J$ the per-site bound on incident interaction strengths. For a state $\rho$ and the Gibbs state $\sigma$, the mutual information across a cut satisfies

$$
I(A:A^c)_\rho \le D(\rho\Vert\sigma)+ C|\partial A|\min\lbrace t,\sqrt t\rbrace.
$$

At equilibrium the relative entropy vanishes. Theorem 2 bounds conditional mutual information across a buffer with additional exponential decay in its width. Theorem 3 supplies examples approaching both scales up to logarithmic factors. Theorem 4 gives a separable approximation with both physical marginals fixed exactly.

| Result | Formal statement or proof |
| --- | --- |
| Theorems 1–3, both propositions and four corollaries | [Manuscript statements](lean/JointAreaLaws/Manuscript.lean) · [Combined result](lean/JointAreaLaws/Paper.lean) |
| Lower bound at multiple distances for one Hamiltonian | [Simultaneous law](lean/JointAreaLaws/SimultaneousLaw.lean) |
| Theorem 4 in the crossing-edge convention | [Revised statement](lean/RevisedDraft.lean) · [Separability project](../thermal-separability/) |
| Two-way distillation and logarithmic negativity after Corollary 1 | [Theorem and upper bound](lean/JointAreaLaws/Distillable.lean) · [Proof guide](lean/Distillation.md) · [Statements and axioms](lean/distillation-statements.txt) |
| Verification | [Axiom audit and kernel replay](lean/verification-revised.txt) · [Build instructions](lean/README.md#later-tex-revision) |

The simulation claims use the [specified input and precision conventions](lean/README.md#conventions). Mathematical interpretation and the correspondence between the physical assumptions and the formal definitions merit independent review.

## Distillable entanglement across a thermal cut

[Page 22 of the manuscript](join-area-laws-revised-lean.pdf#page=22) states the new bound. The proof starts with a winding chain. A local decoder on each side of the cut identifies shared columns while preserving one coherent bit per selected register. Two-way communication and error correction convert those bits into Bell pairs. Stacking chains gives examples of arbitrary transverse size.

Write $b=\beta J$. In every positive dimension, for every prescribed set of positive transverse side lengths and every sufficiently large $b$, there exists a finite qubit box with interaction range at most 20 and a midpoint cut $A:A^c$. The same Hamiltonian works for all $\omega$ with $\tfrac12\lVert\omega-\sigma\rVert_1\le 1/5$. The [formal theorem](lean/JointAreaLaws/Distillable.lean#L31-L51) gives

$$
E_N(\omega)\ge E_D(\omega)\ge c|\partial A|\frac{\sqrt b}{\log^{3/2}(2+b)} .
$$

The rate is in nats per input copy. For arbitrary cuts of exact Gibbs states, the [upper bound](lean/JointAreaLaws/Distillable.lean#L88-L101) is $K|\partial A|\min\lbrace b,\sqrt b\rbrace$. The trace-distance neighborhood applies only to the lower-bound examples.

## Reproduce the Lean checks

Extract the [standalone distillation package](joint-area-laws-distillation.zip). From its `ThermalDistillation` directory run

~~~sh
shasum -a 256 -c SHA256SUMS
python3 verify.py --fetch
~~~

The [standalone replay](lean/verification-distillation.txt) covers 6,025 declarations in 259 modules. To regenerate the package from this repository, run `python3 package.py --distillation` in `lean/`. The [verification record](lean/Verification.md) compares this build with the [main manuscript](lean/verification-original.txt) and the [combined version with separability](lean/verification-revised.txt). To inspect both entanglement results after a regular build, run `lake env lean Inspect.lean` in `lean/`.

To rebuild the paper, run `latexmk -pdf join-area-laws-revised-lean.tex` in this directory. To build the combined proof package, run `python3 package.py --revised` inside `lean/`, extract the ZIP and run `python3 verify.py --fetch` from its top directory.
