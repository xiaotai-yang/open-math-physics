# Nearest-neighbor preparation of two-dimensional Gibbs states

**Proposed unconditional bound at fixed positive temperature.** For fixed global trace-distance error, the two manuscripts give a proposed proof of $O(\log L/\log\log L)$ nearest-neighbor depth on the $L\times L$ square torus. The arguments await independent mathematical review.

| Manuscript | Read | Source |
| --- | --- | --- |
| Nearest-neighbor preparation of two-dimensional Gibbs states | [Circuit paper · 147 pages](output/pdf/nearest-neighbor-gibbs.pdf) | [main.tex](main.tex) · [Theorem 1](statement.tex#L39-L54) |
| A starting decomposition on the square lattice | [Thermal companion · 41 pages](output/pdf/starting-decomposition.pdf) | [thermal.tex](thermal/thermal.tex) · [Starting resolution](thermal/claim.tex#L27-L55) |

## Scope

Fix the local dimension, interaction range and incident interaction strength bound $J$. The Hamiltonian may be inhomogeneous and noncommuting. The proof assumes no spectral gap, mixing or clustering. Each branch starts from a pure product state and uses only one-site and nearest-neighbor two-site unitaries on the original spins. The error is measured after averaging over the branches. The classical distribution can be nonuniform and its sampling cost is unrestricted.

For $b=\beta J$, $0\lt\varepsilon\lt 1/2$ and $E=\log(2L/\varepsilon)$, [Theorem 1](statement.tex) gives the proposed estimate

$$
D_\varepsilon(\rho)\le
\exp\big(\exp(C(1+b)^3)\big) + C\frac{E}{\log(2+E)},
\qquad E\le \frac{L^2}{[1+\log(2+L)]^p}.
$$

At fixed $b$, the first term is independent of $L$. The precision range includes fixed and inverse-polynomial error. It excludes $\varepsilon=e^{-cL^2}$ for fixed $c\gt 0$. [Corollary 3](input.tex#L156-L163) treats arbitrary block gates at every accuracy and bounds their diameter.

## How the two proofs fit together

The previous version assumed a starting decomposition and a weighted expansion. Both are intermediate results in this revision.

1. [Appendix H](thermal-words.tex#L13-L24) constructs the thermal comparison and derives the weighted expansion in [Section 2](input.tex#L81-L124).
2. The companion derives the local estimates used in [Appendix N](assembly.tex#L375-L385). Its [two-ring construction](thermal/nested.tex) gives the cubic temperature exponent. The [dependency statement](thermal/claim.tex#L50-L59) explains why this step can use the assembly lemmas without assuming the depth bound.
3. [Appendix L](pure-start.tex#L1-L16) supplies the mixed sites from pure product inputs. [Appendix G](optimal-scale.tex#L11-L22) uses those sites to derive the depth estimate.
4. [The end of Appendix N](assembly.tex#L596-L619) combines these results to prove Theorem 1. See also [Section 9 of the companion](output/pdf/starting-decomposition.pdf#page=40).

For a circuit-level review, follow [Sections 3–7](output/pdf/nearest-neighbor-gibbs.pdf#page=6) and Appendices A–G. The [review checklist](conclusion.tex#L123-L140) identifies the simultaneous column estimate, the multiplier bounds, and the time and space costs of the construction.

## Temperature dependence

The [single-exponential target](conclusion.tex#L84-L121) would replace the additive double exponential by $\exp(\mathrm{poly}(1+\beta J))$. That improvement remains open. The additional finite-circuit hypotheses below concern this stronger estimate.

- Appendix I reduces the additive cost to a single exponential in a polynomial of $1+b$ under stronger finite circuit hypotheses. It uses $E\le L^{2-\zeta}$ for fixed $0\lt\zeta\lt 2$. The initial short circuits and the smaller ordinary tori in this reduction are open.
- Appendix P gives a single-exponential criterion throughout the stated precision range. It uses normalized matrix blocks for a starting resolution retaining specified ordinary cell labels. The geometric argument allows such labels. Their elementary implementation is an additional hypothesis.
- Appendix R removes this label requirement for a uniform family of starting blocks. It adds small on-site fields in weak regions and corrects their positive average. Together with Appendix Q this gives the current sufficient conditions for a single exponential throughout the stated range.
- Appendix Q gives a different sufficient condition for small tori. It suffices to have a short measurement basis for every test density in a fixed energy window, with probability at least $1/B$ to end below the center plus $\log B$. Here $B=\exp(\mathrm{poly}(1+\beta J))$. The proof uses positive averages and a randomized quadratic iteration. Testing pure vectors suffices, and compression into a limited number of basis words is another sufficient test. Existence of these circuits remains open.
- Appendix S transfers the starting density exactly under a local change of couplings. The normalized matrix test and the energy test can be restricted to Hamiltonians with a polynomial in $1+b$ bits per coefficient. The circuit requirements in those tests remain assumptions.
- Appendix T removes the exponential cost of a cell inverse for local positive changes on the copy indices. It also treats well-separated positive changes known through a potentially very large classical distribution of short blocks. A suitable resolution of the modified starting state is still needed.
- Appendix U constructs an exact resolution into inputs made from entangled pairs and adjacent logarithmic-size blocks. Every label has controlled relative weight along the temperature path. The filtered local tests are inexpensive, although a second low eigenvalue can prevent the line projection from being accurate.
- Appendix V removes the inverse-probability cost from turning coarse conditional matrix logarithms into a high-precision finite ensemble. Each prefix matrix may be approximated in its logarithm at inverse-polynomial accuracy. Theorem 80 uses only the logarithms along a bounded number of paths on any branch. Obtaining short blocks for these logarithms remains open.
- Appendix O allows the starting matrix blocks to use the full circuit budget in work spins if the same prescription holds with separated center interactions deleted. The proof creates these work positions on the actual lattice.
- Appendix J implements a rectangular isometry from a supplied block with polylogarithmic work by borrowing occupied spins. Appendix K gives a finite comparison and a way to restore a small set of omitted sites. They provide sufficient conditions for steps of Appendix I.

## Build

Run `bash build.sh` from this directory with TeX Live and pdfLaTeX. The build makes three passes on each source, checks the logs and writes the two PDFs under `output/pdf/`. Auxiliary files go under `tmp/pdfs/`.

## Checks

Run the following with Python 3 and NumPy. The [recorded output](checks/results.txt) covers finite identities, including thermal expansions, physical work registers and positive transfer. The checks do not verify the asymptotic proof.

~~~sh
python3 -B checks/identities.py
python3 -B checks/scale_identities.py
python3 -B checks/thermal_words.py
python3 -B checks/circuit_cost.py
python3 -B checks/reset.py
python3 -B checks/conditioning.py
python3 -B checks/interfaces.py
python3 -B checks/reserved_space.py
python3 -B checks/full_accuracy.py
python3 -B checks/energy_return.py
python3 -B checks/artificial_fields.py
python3 -B checks/coefficient_grid.py
python3 -B checks/grouped_changes.py
python3 -B checks/positive_transfer.py
python3 -B checks/local_frames.py
python3 -B checks/logarithmic_completion.py
~~~

## Supporting notes

The [main bibliography](references.tex) and [companion bibliography](thermal/sources.tex) identify the prior work. The following earlier notes retain their own assumptions and review status.

| Topic | Supporting papers |
| --- | --- |
| Initial resolution and temperature scales | [Cubic temperature](../temperature/output/pdf/cubic-temperature.pdf) · [Reduced temperature](../temperature/output/pdf/reduced-temperature.pdf) · [Separated arcs](../temperature/output/pdf/separated-arcs.pdf) |
| Physical inputs and workspace | [Mixed slots](../temperature/output/pdf/mixed-slots.pdf) · [Point openings](../temperature/output/pdf/point-openings.pdf) · [Local workspace](../temperature/output/pdf/thermal-workspace.pdf) |
| Thermal expansions | [Comparison](../temperature/output/pdf/thermal-comparison.pdf) · [Logarithmic depth](../logarithmic-depth/output/pdf/logarithmic.pdf) · [Linear reduction](../temperature/output/pdf/linear-reduction.pdf) |
| Lower bounds and finite synthesis | [Patch witness](../logarithmic-depth/output/pdf/lower.pdf) · [Qubit obstruction](../temperature/output/pdf/qubit-obstruction.pdf) · [Two finite estimates](../temperature/output/pdf/two-inputs.pdf) · [Polar decomposition](../temperature/output/pdf/polar-scale.pdf) |
| Earlier circuit constructions | [Elementary depth](../elementary-depth/output/pdf/elementary-depth.pdf) · [Corridor reduction](../elementary-depth/output/pdf/corridor.pdf) |

OpenAI Codex assisted with the derivations, writing and finite checks.
