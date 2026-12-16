# Open Mathematical Physics

Research on quantum Gibbs sampling, thermal correlations and entanglement. Explore the [open questions](#open-questions), find the proofs behind a claim or [publish a research note](#publish-a-research-note).

| Collection | Results | Evidence |
| --- | --- | --- |
| [1 · Equivalences and restrictions](equivalences/README.md) | [Implication and inheritance tables](equivalences/gibbs-two-tables.pdf) · [Verification status](equivalences/gibbs-verification-status.pdf) | [Proofs](equivalences/gibbs-two-tables-proofs.pdf) · [LaTeX](equivalences/source/) · [Lean project](equivalences/lean/) |
| [2 · Mixing times by model](mixing-times/README.md) | [Linked table PDF](mixing-times/Mixing-by-model-table.pdf) · [Model definitions](mixing-times/Mixing-by-model.pdf) | [Proofs and source by model](mixing-times/README.md) |
| [3 · Thermal and dynamical area laws](thermal-area-law/README.md) | [Square-root mutual information bound](thermal-area-law/square-root.pdf) · [Dynamical area laws](thermal-area-law/README.md#dynamical-area-laws) | [Proofs and LaTeX](thermal-area-law/README.md#proof-files) |
| [4 · Short-range entanglement in 2D](2d-gibbs/README.md) | [Circuit question](2d-gibbs/README.md#the-precise-question) · [Negativity at a distance](2d-gibbs/README.md#negativity-at-a-distance) | [Restricted cases](2d-gibbs/thermal-circuits.pdf) · [Partial results and obstructions](2d-gibbs/noncommuting.pdf) |

The qubit formalization covers 31 positive cells and six refutations. Six proposed refutations await verification. The mixing-time, area-law and 2D circuit manuscripts are analytical drafts for independent review.

## Open questions

Choose a question below to work on. A counterexample, a proof for a special case or a precise gap in an argument can all help.

### Equivalences in three or more dimensions

The five open cells in the [implication table](equivalences/README.md#implications) reduce to three questions. Let $\mathcal{F}$ be the original family of open cubes and $\mathcal{F}^{\square}$ the family obtained by including every open subcube and removing interactions that cross its boundary. For a system $S$, write $\lambda_S$ for the sampler gap and $\alpha_S$ for the modified logarithmic Sobolev inequality (MLSI) constant governing relative entropy decay.

**1. Does a uniform spectral gap force uniform entropy decay?** On the original family, the proposed implication is

$$
\inf_{S\in\mathcal{F}}\lambda_S \gt 0
\quad\Longrightarrow\quad
\inf_{S\in\mathcal{F}}\alpha_S \gt 0.
$$

As a statement about *all* families, this is equivalent to asking whether rapid mixing implies a uniform MLSI. The [padding argument](equivalences/source/core.tex#L188-L201) explains why the two questions stand or fall together.

**2. Does the implication hold if every open restriction has a uniform gap?** Now both the hypothesis and the conclusion must hold across the larger family.

$$
\inf_{S\in\mathcal{F}^{\square}}\lambda_S \gt 0
\quad\Longrightarrow\quad
\inf_{S\in\mathcal{F}^{\square}}\alpha_S \gt 0.
$$

**3. Can robust clustering coexist with complex partition-function zeros arbitrarily close to the original system?** Seek a family with robust clustering on every open restriction, yet no uniform zero-free neighborhood on the original cubes. Such a family would refute both implications in row 11.

[Definitions and conjectures, pp. 2 and 6](equivalences/gibbs-two-tables.pdf#page=6) · [Planar result in Lean](equivalences/lean/Gibbs/Tables/Planar.lean) · [Submit an equivalence note](equivalences/notes/)

### Mixing times by model

Let $T_N=t_{\mathrm{mix}}(1/4)$ be the worst-case trace-distance mixing time for $N$ spins under the [sampler conventions](mixing-times/Mixing-by-model.pdf#page=2).

**Critical dynamics.** How does mixing time grow at the critical temperature of the Shastry–Sutherland and four-spin chiral-tile models? The drafts give polynomial bounds. Does the limit defining $z$ exist, and what is its value for each model?

$$
cN \le T_N(\beta_c) \le N^C,
\qquad
z=\lim_{L\to\infty}\frac{\log T_{L^2}(\beta_c)}{\log L}.
$$

Here $z$ measures growth with side length $L$. See the [lower bound](mixing-times/proofs/Critical-mixing/Static-critical-point.pdf) and [upper bound](mixing-times/proofs/Critical-mixing/Critical-mixing-by-squares.pdf).

**Random Heisenberg exchange in 2D.** Here $p$ is the [probability of retaining each allowed bond](mixing-times/README.md#what-p-means). How often can a sample mix unusually slowly? For each law below, fix a sufficiently low positive temperature. For every $A \gt 0$, can we choose a constant $C$ so that the following bound holds for all sufficiently large $N$?

$$
\Pr\left(T_N \gt B_N\right) \le N^{-A}.
$$

| Exchange law on the open square | Proposed upper bound $B_N$ |
| --- | --- |
| All nearest-neighbor bonds present, uniform exchange on $[-1,1]$ | $N^C$ |
| All nearest-neighbor bonds present, independent fair signs of unit magnitude | $\exp(C\sqrt{\log N})$ |
| [Four continuous laws](mixing-times/README.md#four-continuous-exchange-laws) above the covered dilution interval, $p \gt p_c(G)+\delta_\beta(G)$ | $\exp(C\sqrt{\log N})$ |

For the uniform signed nearest-neighbor law at full occupation, the third bound would imply the first. The fair-sign law is separate, and even a polynomial upper bound remains open there. [Precise targets](mixing-times/proofs/Source/sixopen.tex) · [Comparison of the bounds](mixing-times/notes/compare-heisenberg-bounds.md)

**Isotropic Heisenberg exchange in 3D.** Can one prove the [local chiral-order premise](mixing-times/dilution/source/live/premises.tex), or obtain matching lower bounds without it? The targets below should hold with probability tending to one.

$$
T_N \ge
\begin{cases}
\exp\left(c(\log N)^{2/3}\right) & \text{independent subcritical dilution}, \\
N^c & \text{range-two columnar dilution}.
\end{cases}
$$

[Model assumptions](mixing-times/README.md#parameters-and-open-questions) · [Submit a mixing-time note](mixing-times/notes/)

### Thermal mutual information

For a local Hamiltonian of strength at most $J$ on a finite lattice box, let $\sigma$ be its Gibbs state and let $a$ count cut edges. The [square-root area-law draft](thermal-area-law/square-root.pdf) gives

$$
I(A:A^c)_\sigma\le K a\min(\beta J,\sqrt{\beta J}).
$$

**Can the lower example match the upper bound?** Writing $b=\beta J$, the one-cut chains in [Theorem 3](thermal-area-law/square-root.tex#L68-L82) reach $c\sqrt b/\log^{3/2}(2+b)$ for large $b$. Can one reach $c\sqrt b$ with fixed local dimension and range?

[Entanglement, tensor representations and circuits](thermal-area-law/README.md#what-follows-from-the-proof) · [Submit a note](thermal-area-law/notes/)

### Dynamical area laws

**How fast can a local probe spread through a thermal state?** Let $P$ be a local contraction, $P(t)=e^{itH}Pe^{-itH}$ and $X(t)=\sigma^{1/4}P(t)\sigma^{1/4}$. For a fixed cut, $D_\varepsilon$ is the minimum operator Schmidt rank at absolute Hilbert–Schmidt error $\varepsilon$. The [dynamics draft](thermal-area-law/dynamics.pdf#page=4) gives

$$
\log D_\varepsilon(X(t))\le K_\varepsilon a\log(2+b)
\left(\sqrt{1+b}+\frac{J|t|}{\sqrt{1+b}}\right).
$$

For $|t|\le c\beta$, this retains square-root scaling up to a logarithm. Is the long-time slope proportional to $1/\sqrt b$ up to logarithms, or can its temperature dependence be improved? A physical local quench can already exceed square-root scaling at $t=\beta$.

[Probe growth](thermal-area-law/README.md#a-thermally-regularized-probe) · [Quench counterexamples](thermal-area-law/README.md#a-physical-local-quench) · [Sampler dynamics](thermal-area-law/README.md#a-gibbs-sampler-with-coherent-bath-records)

### Are 2D Gibbs states short-range entangled?

Fix the temperature, site dimension, interaction range and local strength on an $L\times L$ square torus. **Can every Gibbs state, including those of noncommuting Hamiltonians, be approximated by a mixture of shallow pure circuits?**

Let $D_\varepsilon$ be the smallest depth of nearest-neighbor unitary circuits on the original spins starting from a product state. Allow shared classical randomness and require global trace distance at most $\varepsilon$ after averaging. The [precise question](2d-gibbs/README.md#the-precise-question) is whether

$$
\sup_H D_\varepsilon(\rho_{\beta,L}(H))\le K[\log(L/\varepsilon)]^k.
$$

The [commuting draft](2d-gibbs/thermal-circuits.pdf) gives size-independent depth for restricted classes. In the general case, [Theorem 108](2d-gibbs/noncommuting/thermalpt.tex) bounds [logarithmic negativity](2d-gibbs/README.md#what-logarithmic-negativity-measures) between regions at distance $r$, with no restriction on their shape.

$$
r\ge K\log^2(2L)
\quad\Longrightarrow\quad
\log\lVert\rho_{AC}^{\Gamma_C}\rVert_1\le K e^{-c\sqrt r}.
$$

This leaves a global preparation problem. For example, the grid argument still needs a joint state on the unmeasured registers. Can we prepare it cheaply on average over the measurement outcomes?

[Where the proofs stopped](2d-gibbs/README.md#where-the-attempted-proofs-stopped) · [Negativity and its limits](2d-gibbs/README.md#negativity-at-a-distance) · [Submit a note](2d-gibbs/notes/)

## Publish a research note

Anyone can publish a new Markdown note without waiting for approval. Add a file to the notes folder for any collection, open a pull request and post a comment containing only `/merge`. [See the filename rules and example](CONTRIBUTING.md). These notes are **unreviewed**. The command cannot change existing files.

## Contribute a check

[Open a discussion](https://github.com/xiaotai-yang/open-math-physics/discussions) for a short calculation, [report a gap](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose) or [submit a note](CONTRIBUTING.md) from your fork. Identify the exact cell, model or lemma you checked. A precise obstruction is welcome.

You can use your own AI assistant. No shared credentials or model subscription are required by this repository. Give your assistant the [agent instructions](AGENTS.md) and a focused task.

> Read AGENTS.md and the equivalence tables. Focus on row 5 in dimensions at least three. Trace how the local proof uses open restrictions and isolate the first step that would require a new argument for the global case. Cite the exact theorem and draft a note for me to review before posting.
