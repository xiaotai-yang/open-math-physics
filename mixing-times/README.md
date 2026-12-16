# 2 · Mixing times by model

[Home](../README.md) · [Proof index](proofs/README.md) · [Contribute](../CONTRIBUTING.md)

Analytical research drafts awaiting independent review · 16 December 2026

[One-page table](Mixing-by-model-table.pdf) · [Table with definitions and earlier models](Mixing-by-model.pdf) · [Detailed statements for the six questions](proofs/Statements/Six-mixing-questions.pdf)

Write $T=t_{\rm mix}(1/4)$ for worst-case trace-distance mixing under the continuous-time Chen–Kastoryano–Gilyén sampler. Each physical spin has three Pauli proposals, each running at rate one. We use shifted Metropolis acceptance. Parameters are fixed independently of the system size. In 2D, $N=L^2$ counts spins.

## Periodic quantum magnets

| Model | Dimensionless inverse temperature | Warmer regime | At the actual transition | Colder regime |
| --- | --- | --- | --- | --- |
| Shastry–Sutherland, field $J+J'$, small $g=J'/J>0$ | $b=\beta J'$ | $O(\log N)$ | $cN\le T\le N^C$ | $e^{\Theta(L)}$ |
| Four-spin chiral tiles, small $\epsilon>0$ | $b=\beta\epsilon^3$ | $O(\log N)$ | $cN\le T\le N^C$ | $e^{\Theta(L)}$ |

For dimers $b_0=4\log(1+\sqrt2)$ and $b_c=b_0+O(g)$. For chiral tiles $b_0=\frac23\log(1+\sqrt2)$ and $b_c=b_0+O(\epsilon)$. Fix $0<\Delta<b_0$ before choosing the coupling sufficiently small. The warmer and colder columns refer to $0<b\le b_0-\Delta$ and $b\ge b_0+\Delta$. Critical mixing is at $b_c$, fixed independently of $L$. The precise dynamical exponent is open in each case. The comparison uses a binary law with corrections to the nearest-neighbor Ising weight.

**Proofs.** The [critical mixing argument](proofs/Critical-mixing/Critical-mixing-by-squares.pdf) uses [fixed-coupling comparisons](proofs/Critical-mixing/Fixed-coupling-comparisons.pdf), [first gap loss](proofs/Critical-mixing/First-gap-loss.pdf), [boundary crossings](proofs/Critical-mixing/Gap-boundary-crossings.pdf) and the [static critical point](proofs/Critical-mixing/Static-critical-point.pdf). See [dimer I](proofs/Critical-mixing/Dimer-temperature-I.pdf), [dimer II](proofs/Critical-mixing/Dimer-temperature-II.pdf) and [chiral temperature](proofs/Critical-mixing/Chiral-critical-temperature.pdf) for the transition locations. For the endpoint regimes, see [orthogonal dimers, parts VIII, XIII and XXIII](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) and the [chiral Ising threshold](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf).

## Two-dimensional Heisenberg exchange

Use the open square and $H=\sum_{xy}J_{xy}\mathbf S_x\cdot\mathbf S_y$ with $\mathbf S=(X,Y,Z)/2$. For the independent random laws use a sufficiently large fixed finite $\beta$. For every $A>0$ each bound holds with probability at least $1-N^{-A}$ at all sufficiently large sizes, with constants allowed to depend on the law, $A$ and $\beta$. The same quantifiers apply to the proposed bounds.

| Model | Regime | Bound in the drafts | Remaining target |
| --- | --- | --- | --- |
| Unfrustrated signs | $J_{xy}=-a_{xy}s_xs_y$ with $s_x=\pm1$, $a_{xy}\ge0$ bounded and fixed finite range | $\Theta(\log N)$ for every sample at every fixed $0<\beta<\infty$ | Matching order |
| Critical bond dilution | Axial, $p=1/2$, retained exchange uniform on $[-1,1]$ | $e^{\Theta(\sqrt{\log N})}$ | Matching order |
| Dilution on all four continuous laws below | $0<p\le p_c(G)+\delta_\beta(G)$ | $e^{\Theta(\sqrt{\log N})}$ | Matching order |
| Full axial, biased unit signs | Both signs occur, one with sufficiently small positive probability at the chosen temperature | $e^{\Theta(\sqrt{\log N})}$ | Matching order |
| Full axial, fair signs and two magnitudes | Magnitude one with probability $0<p\le1/2+\delta_\beta(G_4)$, otherwise sufficiently small $a>0$ | $e^{\Theta(\sqrt{\log N})}$ | Matching order |
| Full axial, uniform signed | Uniform $[-1,1]$ | $T\ge e^{c\sqrt{\log N}}$ | Any $T\le N^C$ |
| Full axial, fair unit signs | $\Pr(J_e=1)=\Pr(J_e=-1)=1/2$ | $T\ge e^{c\sqrt{\log N}}$ | $T\le e^{C\sqrt{\log N}}$. Even a polynomial upper bound is open. |
| Denser continuous exchange | $p>p_c(G)+\delta_\beta(G)$, including $p=1$ | $T\ge e^{c\sqrt{\log N}}$ | $T\le e^{C\sqrt{\log N}}$ |

The four continuous laws use uniform $[-1,1]$ on axial edges, uniform $[-1,1]$ or $[0,1]$ when both diagonals are added, and uniform $[0,1]$ for all pairs at maximum distance one or two. Under dilution each bond is independently retained with probability $p$, otherwise set to zero. Each graph has its own bond threshold $p_c(G)$ and positive extension $\delta_\beta(G)$. The axial threshold is $1/2$.

The denser continuous row contains the full uniform signed axial case. A matching upper bound for that row would also imply the requested polynomial bound there. Fair unit signs are a different law. The finite-size tests remain conditional for these unresolved cases.

### Proofs by exchange law

| Rows | Supporting arguments |
| --- | --- |
| Unfrustrated signs | [Mixed-sign Heisenberg, Theorem 1](proofs/Earlier-inputs/Mixed-sign-Heisenberg.pdf) |
| Critical and diluted continuous laws | [Upper bound, Theorem 1 and Corollary 2](proofs/Random-exchange/Random-exchange-upper.pdf) and [continuous lower bound](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf). Use the newer upper bound here at the threshold. |
| Biased signs and two magnitudes | [One random square, Corollary 3](proofs/Upper-bound-tests/One-random-square.pdf), [unit exchange I](proofs/Random-exchange/Unit-exchange-I.pdf), [II](proofs/Random-exchange/Unit-exchange-II.pdf), [III](proofs/Random-exchange/Unit-exchange-III.pdf) and [IV](proofs/Random-exchange/Unit-exchange-IV.pdf). For two magnitudes see also the paragraph after Corollary 2 of the upper bound. |
| Dense continuous and uniform signed | [Uniform spin gap](proofs/Random-exchange/Uniform-spin-gap.pdf), [lower bound](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf) and [conditional tests](proofs/Upper-bound-tests/). Check the hypotheses before applying any upper bound. |
| Fair unit signs | [Unit exchange IV](proofs/Random-exchange/Unit-exchange-IV.pdf) and [open inequalities on page 12](proofs/Statements/Six-mixing-questions.pdf#page=12) |

## Earlier results in two and three dimensions

The following random estimates use probability tending to one. See [page 4 of the PDF](Mixing-by-model.pdf#page=4) for the Hamiltonians and conditional assumptions.

| Model | Regime | Mixing time |
| --- | --- | --- |
| Easy-axis XXZ and transverse-field Ising | Independent subcritical axial bonds, 2D | $e^{\Theta(\sqrt{\log N})}$ |
| Same two models | Independent subcritical axial bonds, 3D | $e^{\Theta((\log N)^{2/3})}$ |
| Same two models | Columnar dilution, $0<p<1$ in 2D or $0<p<1/2$ in 3D | $N^{\Theta(1)}$ |
| Same two models | Fully occupied in dimension $d=2,3$ | $e^{\Theta(L^{d-1})}$ |
| 3D isotropic Heisenberg | Independent subcritical bonds, specified laws | $T\le e^{C(\log N)^{2/3}}$. Matching lower bound conditional on local chiral order. |
| 3D isotropic Heisenberg | Columnar range-two exchange, $0<1-(1-p)^5<p_c(G_{24})$ | $T\le N^C$. The lower bound $N^c$ is conditional on local chiral order. |


## Extension to fixed dimension

For the low-temperature easy-axis XXZ and transverse-field Ising models with sufficiently small transverse terms, take $N=L^d$ with fixed $d\ge2$. The table uses the probability-tending-to-one convention. Here $p_c$ is the nearest-neighbor bond threshold, and columnar disorder repeats each bond decision under vertical translation.

| Dilution | Fixed retention probability | Draft mixing time |
| --- | --- | --- |
| Independent | $0<p<p_c(\mathbb Z^d)$ | $\exp[\Theta((\log N)^{(d-1)/d})]$ |
| Columnar | $0<p<p_c(\mathbb Z^{d-1})$ | $N^{\Theta(1)}$ |

See [Dilution in fixed dimension](dilution/Dilution-in-fixed-dimension.pdf) and [Gibbs mixing proofs, pp. 5 and 18–24](dilution/Gibbs-mixing-proofs.pdf). For the earlier regimes see the [strip estimates](proofs/Earlier-inputs/Gibbs-mixing-strips.pdf) and [supporting inputs](dilution/inputs/). The two 3D isotropic Heisenberg lower bounds above require the additional local chiral-order hypothesis.

## Source and review

- [Main table source](table-source/byModel.tex) builds the four-page edition. The first page is the one-page table.
- [Proof index](proofs/README.md) and [source-to-PDF map](proofs/Roots.tsv) cover the six questions. Compile from the [source directory](proofs/Source/).
- [Fixed-dimensional dilution source](dilution/Dilution-in-fixed-dimension.tex) and [earlier proof volume](dilution/source/regimes.tex) give the dilution arguments. Compile each from its own directory with pdfLaTeX. Earlier inputs are included as PDFs.

To contribute, choose one row, state its exact probability and temperature assumptions, and check one estimate. For an open upper bound, identify which additional premise would be needed. [Submission guide](../CONTRIBUTING.md)
