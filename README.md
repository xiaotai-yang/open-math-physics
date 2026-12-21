# Open Mathematical Physics for Quantum Thermalization

How quickly do local quantum systems reach equilibrium? How much information crosses a cut, and how deep a circuit is needed to prepare a thermal state?

We study the Gibbs state of a local lattice Hamiltonian $H$ at inverse temperature $\beta \gt 0$, including systems with noncommuting interactions.

$$
\rho_\beta = \frac{e^{-\beta H}}{\operatorname{Tr}(e^{-\beta H})}.
$$

[Collections](#collections) · [Thermal area laws](#thermal-area-laws-and-separability) · [Open questions](#open-questions) · [Publish research](#publish-research) · [Contribute a check](#contribute-a-check)

## Collections

| Research area | Current results | Where to start |
| --- | --- | --- |
| **1 · [Equivalences and restrictions](equivalences/)** | Lean checks **45 of 48** qubit table entries. There are 31 proofs, 14 refutations and [three open cells](#equivalences-in-three-or-more-dimensions). | [Two tables](equivalences/gibbs-verification-status.pdf) · [Six-page guide](equivalences/gibbs-two-tables.pdf) · [Lean statements](equivalences/lean/CheckTables.lean) |
| **2 · [Mixing times by model](mixing-times/)** | Lean checks **four two-sided mixing laws**, including logarithmic mixing for unfrustrated planar Heisenberg exchange. | [Model table](mixing-times/Mixing-by-model-table.pdf) · [Eight bounds](mixing-times/lean/CheckMixing.lean) · [Planar proof guide](mixing-times/planar-gibbs/proof-guide.pdf) |
| **3 · [Thermal and dynamical area laws](thermal-area-law/)** | Lean checks the information bounds, fixed-marginal separability and a [distillable entanglement lower bound](thermal-area-law/joint/lean/Distillation.md). | [Joint paper](thermal-area-law/joint/join-area-laws-revised-lean.pdf) · [Separability guide](thermal-area-law/thermal-separability/output/pdf/proof-guide.pdf) · [Lean proof map](thermal-area-law/joint/lean/) |
| **4 · [Short-range entanglement in 2D](2d-gibbs/)** | Proposed **unconditional** nearest-neighbor depth $O(\log L/\log\log L)$ at fixed positive temperature and fixed error. Independent review is pending. | [Circuit paper](2d-gibbs/thermal-sre/nearest-neighbor/output/pdf/nearest-neighbor-gibbs.pdf) · [Thermal companion](2d-gibbs/thermal-sre/nearest-neighbor/output/pdf/starting-decomposition.pdf) · [Proof guide](2d-gibbs/thermal-sre/nearest-neighbor/) |

> [!NOTE]
> **How to read the evidence.** Lean checks the stated propositions under their formal hypotheses. Independent review is still needed to compare those hypotheses with the physical claims. Community contributions can appear before peer review. Numerical tests check finite examples.

## Thermal area laws and separability

How much information do regions $A$ and $C$ share given a buffer $B$? What remains after the buffer is discarded? The [joint manuscript](thermal-area-law/joint/) answers the first question with a conditional mutual information bound and the second with a separable approximation that preserves both marginals.

For a finite rectangular spin lattice, let $b=\beta J$, where $J$ bounds the sum of interaction norms at each site. Write $\sigma=\rho_\beta$, let $r$ be the graph distance between $A$ and $C$, and count nearest-neighbor edges crossing each boundary. Constants depend only on spatial dimension, local dimension and interaction range.

**Across a cut.** At equilibrium, [Theorems 1 and 2](thermal-area-law/joint/join-area-laws-revised-lean.pdf#page=3) give

$$
\begin{gathered}
 I(A:A^c)_\sigma \le K_1 |\partial A| \min\lbrace b,\sqrt b\rbrace,\\
 I(A:C\mid B)_\sigma \le K_2 |\partial A|\sqrt{1+b}
 \left(\frac{b}{1+b}\right)^{\lceil c r\rceil}.
\end{gathered}
$$

The second inequality assumes that $A,B,C$ partition the full lattice. For an arbitrary state $\rho$, both right-hand sides acquire the additional term $D(\rho\Vert\sigma)$. [Theorem 3](thermal-area-law/joint/lean/JointAreaLaws/Manuscript.lean) gives examples approaching the two information bounds up to logarithmic factors.

**Distillation across the cut.** For every sufficiently large $b$ and in every positive spatial dimension, [the Lean construction](thermal-area-law/joint/lean/JointAreaLaws/Distillable.lean#L31-L51) gives a qubit Hamiltonian of range at most 20 and a midpoint cut. Every state $\omega$ within trace distance $1/5$ of its Gibbs state satisfies

$$
E_N(\omega)\ge E_D(\omega)\ge c |\partial A|\frac{\sqrt b}{\log^{3/2}(2+b)}.
$$

Here $E_D$ is the rate of distillation by local operations and two-way classical communication, in nats per copy, and $E_N$ is logarithmic negativity. The [proof guide](thermal-area-law/joint/lean/Distillation.md) explains the decoding protocol. This example concerns the two sides of a full cut. The [distant-region question](#entanglement-across-a-thermal-buffer) asks what survives after removing a buffer.

**After discarding the buffer.** For disjoint nonempty $A,C$, put $a=\min\lbrace |\partial A|,|\partial C|\rbrace$. [Theorem 4](thermal-area-law/joint/lean/RevisedDraft.lean) gives a separable state $\gamma_{AC}$ with $\gamma_A=\sigma_A$ and $\gamma_C=\sigma_C$ satisfying the full trace-norm bound

$$
\lVert\sigma_{AC}-\gamma_{AC}\rVert_1
\le \min\left\lbrace 2,\ K\sqrt a\left(\frac{b}{1+b}\right)^{c' r}\right\rbrace.
$$

The [separability proof guide](thermal-area-law/thermal-separability/) explains how the boundary conventions relate. The [combined kernel replay](thermal-area-law/joint/lean/verification-revised.txt) checked 23,806 declarations across 1,197 modules. See the [reproduction instructions](thermal-area-law/joint/lean/README.md#later-tex-revision) and the [separate dynamics draft](thermal-area-law/dynamics.pdf).

## Open questions

[Sampler gap and entropy](#equivalences-in-three-or-more-dimensions) · [Mixing times](#mixing-times-by-model) · [Distant entanglement](#entanglement-across-a-thermal-buffer) · [Circuit depth](#are-2d-gibbs-states-short-range-entangled) · [Classical sampling](#classical-sampling-from-2d-gibbs-states)

### Equivalences in three or more dimensions

For qubits in two dimensions, [six properties](equivalences/lean/Gibbs/Tables/Planar.lean) of the exact on-site Chen–Kastoryano–Gilyén (CKG) sampler are equivalent and pass to every open subsquare. In dimensions $d\ge 3$, the three open cells in [rows 5 and 6](equivalences/README.md#implications) reduce to two questions.

Let $\mathcal F$ be a regular family of finite open cubes in $\mathbb Z^d$. Let $\mathcal F^\square$ also include all open subcubes, with boundary-crossing interactions removed and the Gibbs state and sampler recomputed. Write $\lambda_S$ for the CKG spectral gap and $\alpha_S$ for the modified logarithmic Sobolev inequality (MLSI) constant governing relative-entropy decay.

1. **Global gap to global MLSI.** If $\inf_{S\in\mathcal F}\lambda_S \gt 0$, must $\inf_{S\in\mathcal F}\alpha_S \gt 0$?
2. **Local gap to local MLSI.** Does the same implication hold with $\mathcal F^\square$ in both infima?

The [idle-qubit padding argument](equivalences/source/core.tex#L182-L194) shows that the first question is equivalent to asking whether rapid mixing always implies a uniform MLSI on these families. The [gap and entropy decay drafts](equivalences/ckg-gap-mlsi/) describe a [bounded-degree graph family](equivalences/ckg-gap-mlsi/output/transverse-network.pdf) with a uniform spectral gap and a vanishing MLSI constant. Its geometry leaves the fixed-dimensional lattice question open.

**Row 11 is settled.** In every dimension $d\ge 3$, a [noncommuting qubit family](equivalences/open-3/) has robust clustering on every open subcube, yet arbitrarily weak imaginary onsite fields produce partition-function zeros on the original cubes. [Lean checks both refutations](equivalences/lean/Gibbs/Open3.lean). In two dimensions, robust clustering still implies weak zero-freeness.

[Definitions and proofs](equivalences/gibbs-two-tables-proofs.pdf) · [CKG reading guide](equivalences/ckg-gap-mlsi/output/reader.pdf) · [Submit an equivalence note](equivalences/notes/)

### Mixing times by model

Let $T_N = t_{\mathrm{mix}}(1/4)$ be the worst-case trace-distance mixing time for $N = L^d$ spins under the exact CKG sampler ([sampler conventions](mixing-times/Mixing-by-model.pdf#page=2)). The [four verified laws](mixing-times/README.md#four-mixing-laws-checked-in-lean) include $T_N=\Theta(\log N)$ for unfrustrated planar Heisenberg exchange. The [planar paper](mixing-times/planar-gibbs/) gives an alternate analytical argument for review.

#### Critical dynamics in 2D

The [Shastry–Sutherland model](mixing-times/README.md#1-periodic-2d-models-with-thermal-transitions) here has strong diagonal dimers, $0 \lt J' \ll J$, and a field tuned to $h=J+J'$. For this model and the tuned four-spin chiral-tile model, the drafts propose polynomial mixing bounds at each model’s thermal critical point $\beta_c$. **Does the dynamical critical exponent $z$ exist, and what is its value for each model?**

$$
\begin{gathered}
cN \le T_N(\beta_c) \le N^C,\\
z = \lim_{L\to\infty}\frac{\log T_{L^2}(\beta_c)}{\log L}.
\end{gathered}
$$

The exponent $z$ measures growth with linear side length $L$. See the [lower bound](mixing-times/proofs/Critical-mixing/Static-critical-point.pdf) and [upper bound](mixing-times/proofs/Critical-mixing/Critical-mixing-by-squares.pdf).

#### Random Heisenberg exchange in 2D

On the open $L\times L$ square, consider random exchange at a fixed, sufficiently low positive temperature.

$$
H = \sum_{xy} J_{xy}\mathbf S_x \cdot \mathbf S_y.
$$

**How often can a disorder realization mix unusually slowly?** For each law below and every $A\gt 0$, can we choose $C$ so that the following bound holds for all sufficiently large $N$?

$$
\Pr\left(T_N \gt B_N\right) \le N^{-A}.
$$

| Exchange law on the open square | Proposed upper bound $B_N$ | Notes |
| --- | --- | --- |
| All nearest-neighbor bonds present, uniform $J_{xy} \in [-1,1]$ | $N^C$ | The stronger continuous-law target below implies this at $p=1$ |
| All nearest-neighbor bonds present, fair $\pm 1$ signs | $\exp\left(C\sqrt{\log N}\right)$ | Even a polynomial bound is open |
| [Four continuous bond-diluted laws](mixing-times/README.md#four-continuous-exchange-laws) above the covered interval, $p \gt p_c(G)+\delta_\beta(G)$ | $\exp\left(C\sqrt{\log N}\right)$ | Covers nearest-neighbor $[-1,1]$, face-diagonal $[-1,1]$ or $[0,1]$, and range-2 $[0,1]$ |

Here $p$ is the [probability of retaining an allowed bond](mixing-times/README.md#what-p-means). See the [precise target inequalities](mixing-times/proofs/Source/sixopen.tex) and the [comparison between the two continuous-law targets](mixing-times/notes/compare-heisenberg-bounds.md).

#### Isotropic Heisenberg exchange in 3D

For random diluted 3D Heisenberg models, the drafts give unconditional upper bounds. The matching lower bounds assume an unproved [local chiral-order premise](mixing-times/dilution/source/live/premises.tex). **Can one prove that premise, or obtain the lower bounds below (with probability tending to one) without it?**

$$
T_N \ge
\begin{cases}
\exp\left(c(\log N)^{2/3}\right) & \text{independent subcritical dilution}, \\
N^c & \text{range-two columnar dilution}.
\end{cases}
$$

[Full model table and assumptions](mixing-times/README.md#parameters-and-open-questions) · [Submit a mixing-time note](mixing-times/notes/)

### Entanglement across a thermal buffer

Can the entanglement of formation $E_F$ and logarithmic negativity $E_N$ each satisfy the following bound for arbitrary connected interfaces in two or more dimensions, with $b\ge 1$?

$$
\max\lbrace E_F(A:C),E_N(A:C)\rbrace\le K a\sqrt b e^{-c r/b}.
$$

The [buffer studies](thermal-area-law/distant-entanglement/) give proposed bounds for chains, strips and several restricted geometries. The [parallel bridges supplement](thermal-area-law/distant-entanglement/output/pdf/formation-bridges.pdf) allows arbitrarily many chains between two slabs but requires the chains to be separate inside the buffer. The [local replacement estimate](thermal-area-law/distant-entanglement/output/pdf/formation-local.pdf) identifies a sufficient condition for formation. Establishing it in the general geometry remains open.

A second question concerns [distillation](thermal-area-law/thermal-distillation/). Can local operations and classical communication achieve a matching lower bound up to logarithmic factors at every prescribed distance? The [collected drafts](thermal-area-law/distant-entanglement/output/pdf/thermal-entanglement.pdf) explain why examples for operations preserving positive partial transpose do not settle that question.

[Manuscripts](thermal-area-law/distant-entanglement/README.md#manuscripts) · [Finite checks](thermal-area-law/distant-entanglement/checks/) · [Submit an area-law note](thermal-area-law/notes/)

### Are 2D Gibbs states short-range entangled?

**Fixed positive temperature.** The [revised circuit paper](2d-gibbs/thermal-sre/nearest-neighbor/output/pdf/nearest-neighbor-gibbs.pdf) and [thermal companion](2d-gibbs/thermal-sre/nearest-neighbor/output/pdf/starting-decomposition.pdf) give a proposed **unconditional depth bound** of $O(\log L/\log\log L)$ on the $L\times L$ square torus at fixed global error. The local dimension, interaction range and strength bound are fixed. The model allows noncommuting interactions and assumes no gap, mixing or clustering. Both manuscripts await independent review.

[Appendix H](2d-gibbs/thermal-sre/nearest-neighbor/thermal-words.tex#L13-L24) derives the weighted expansion. The companion establishes the local estimates for the starting decomposition, and [Appendix N](2d-gibbs/thermal-sre/nearest-neighbor/assembly.tex#L596-L619) combines them to finish the proof of [Theorem 1](2d-gibbs/thermal-sre/nearest-neighbor/statement.tex#L39-L54). The precision range includes inverse-polynomial error and excludes $\varepsilon=e^{-cL^2}$ for fixed $c\gt 0$.

**What remains open?** The general question below asks for all accuracies. A separate [temperature question](2d-gibbs/thermal-sre/nearest-neighbor/conclusion.tex#L84-L121) asks whether the additive double exponential in inverse temperature can be reduced to a single exponential.

In the [circuit model](2d-gibbs/README.md#circuit-model-and-depth), each circuit starts from a product state and uses disjoint layers of one-site and nearest-neighbor two-site gates on the original spins. Shared classical randomness is unrestricted. Ancillas, postselection and final discards are excluded. Let $D_\varepsilon$ be the least maximum depth across branches for which the average output is within global trace distance $\varepsilon$ of the target. The question asks for constants $K,k$ independent of $L$ and $H$ such that

$$
\sup_H D_\varepsilon\bigl(\rho_{\beta,L}(H)\bigr)
\le K\left[\log\left(\frac{L}{\varepsilon}\right)\right]^k.
$$

- **Restricted cases.** The [earlier circuit draft](2d-gibbs/thermal-circuits.pdf) gives exact decompositions of size-independent depth for almost-commuting Hamiltonians and weak noncommuting perturbations of commuting Hamiltonians.
- **Larger gates.** The [three-layer draft](2d-gibbs/thermal-sre/punctures/) allows arbitrary block unitaries of polylogarithmic diameter. Compiling each block into nearest-neighbor gates introduces a separate depth cost.
- **Nearest-neighbor gates.** The [revised argument](2d-gibbs/thermal-sre/nearest-neighbor/README.md#how-the-two-proofs-fit-together) acts on the original spins. The depth counts layers of one-site and nearest-neighbor two-site gates.

The [temperature study](2d-gibbs/thermal-sre/temperature/) separates the cost of increasing accuracy from the initial temperature-dependent cost. The [negativity estimate](2d-gibbs/README.md#negativity-at-a-distance) controls distant regions. A global circuit construction also has to coordinate preparations across all regions in one ensemble.

[Earlier proof attempts](2d-gibbs/README.md#where-the-attempted-proofs-stopped) · [Lower-bound draft](2d-gibbs/thermal-sre/logarithmic-depth/output/pdf/lower.pdf) · [Submit a 2D Gibbs note](2d-gibbs/notes/)

### Classical sampling from 2D Gibbs states

Suppose a uniform quantum algorithm prepares the Gibbs state in time polynomial in the number of sites and $1/\varepsilon$. Can a classical algorithm sample the **entire outcome string** of a product measurement chosen in advance, to total variation error $\varepsilon$ in polynomial time?

The [planar sampling note](2d-gibbs/planar-sampling/output/pdf/planar-sampling.pdf) also asks this question for qubits with a uniform positive CKG gap. Both versions remain open. The circuit bounds above allow arbitrary classical mixing probabilities, so they give no algorithm for drawing the circuit label.

## Publish research

1. Choose a collection and cite the theorem, equation or table cell you address. Include the assumptions, evidence, remaining gaps and any AI assistance. The [note template](CONTRIBUTING.md#note-template) gives a short format.
2. Open a pull request against `main` and mark it ready for review.
3. For [eligible research files](CONTRIBUTING.md#eligible-files), the pull request author can post a new comment containing only `/merge`. Eligible Gibbs Lean edits also require the automated build and axiom audit to pass.

Changes to the [mixing-time Lean project](mixing-times/lean/), the [area-law](thermal-area-law/joint/lean/) and [separability](thermal-area-law/thermal-separability/lean/) Lean projects, scripts and the repository homepage go through maintainer review. See [CONTRIBUTING.md](CONTRIBUTING.md) for the full policy.

## Contribute a check

- [Open a discussion](https://github.com/xiaotai-yang/open-math-physics/discussions) to share a calculation or a proposed approach.
- [Open an issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose) to report a gap. Give the exact step, the assumptions it uses and a reproducible example if available.

OpenAI Codex assisted with derivations, manuscript preparation, programming and verification.
