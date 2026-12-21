# Open Mathematical Physics for Quantum Thermalization

We study **quantum Gibbs states at finite positive temperature** for local lattice Hamiltonians $H$, including those with noncommuting terms. At inverse temperature $\beta$ the state is

$$
\rho_\beta=\frac{e^{-\beta H}}{Z_\beta},
\qquad Z_\beta=\mathrm{Tr}(e^{-\beta H}).
$$

How quickly do Gibbs samplers reach equilibrium? How do correlations and entanglement grow across boundaries and in time? Can shallow local circuits prepare every two-dimensional thermal state?

[Collections](#collections) · [Open questions](#open-questions) · [Publish research](#publish-research) · [How to contribute](#contribute-a-check)

---

## Collections

| Collection | Core question | Main results | Proofs & sources |
| --- | --- | --- | --- |
| [1 · Equivalences and restrictions](equivalences/README.md) | Which dynamical and spatial properties imply one another, and which survive cutting down to open subcubes? | [45/48 verified · Tables (2 pp.)](equivalences/gibbs-verification-status.pdf) | [Six-page guide](equivalences/gibbs-two-tables.pdf) · [Proofs](equivalences/gibbs-two-tables-proofs.pdf) · [LaTeX](equivalences/source/) · [Lean 4](equivalences/lean/) |
| [2 · Mixing times by model](mixing-times/README.md) | How does worst-case Gibbs-sampler mixing time scale with system size across 2D and 3D spin models? | [Mixing-time table (1 p.)](mixing-times/Mixing-by-model-table.pdf) | [Model definitions](mixing-times/Mixing-by-model.pdf) · [Proofs & sources](mixing-times/README.md) · [Lean 4](mixing-times/lean/) |
| [3 · Thermal and dynamical area laws](thermal-area-law/README.md) | How does mutual information and entanglement across a cut scale with inverse temperature, both at equilibrium and under dynamics? | [Summary of results (2 pp.)](thermal-area-law/summary.pdf) | [Square-root draft](thermal-area-law/square-root.pdf) · [Dynamics draft](thermal-area-law/dynamics.pdf) · [All proofs & LaTeX](thermal-area-law/README.md#proof-files) |
| [4 · Short-range entanglement in 2D](2d-gibbs/README.md) | Can every 2D Gibbs state at fixed positive temperature be approximated by a mixture of shallow local unitary circuits? | [Summary of results (2 pp.)](2d-gibbs/summary.pdf) | [Restricted cases](2d-gibbs/thermal-circuits.pdf) · [General noncommuting draft](2d-gibbs/noncommuting.pdf) · [Overview](2d-gibbs/README.md) |

> [!NOTE]
> **Community edits can appear without peer review.** Check the cited evidence before relying on a result.
>
> **Collection 1 · 45 of 48 cells verified in Lean 4 for qubits.** The [two tables](equivalences/gibbs-verification-status.pdf) contain 31 proved cells and 14 refuted cells. Three cells remain [open](#equivalences-in-three-or-more-dimensions).
>
> **Collection 2 · Eight bounds verified in Lean 4.** The [four mixing laws](mixing-times/README.md#four-mixing-laws-checked-in-lean) cover unfrustrated planar exchange, two easy-axis dilution laws and a subcritical random-exchange model. The other mixing regimes and the proposed circuit bounds await independent review. The [area-law proof map](thermal-area-law/joint/lean/) lists the separate Lean results in Collection 3.

---

## Thermal states and sampling · December 2026

| Question | Start here | What the evidence covers |
| --- | --- | --- |
| How much information crosses a cut? | [Area laws and the global Markov property](thermal-area-law/joint/) · [Separability](thermal-area-law/thermal-separability/) | Lean checks the numbered statements listed in the proof maps. The [combined verification log](thermal-area-law/joint/lean/verification-revised.txt) includes the fixed-marginal separation bound. |
| How much entanglement survives a buffer? | [Formation, negativity and distillation](thermal-area-law/distant-entanglement/) | Analytical drafts distinguish general bounds, geometric restrictions and examples. |
| How deep must a preparation circuit be? | [Nearest-neighbor draft](2d-gibbs/thermal-sre/nearest-neighbor/) · [Temperature study](2d-gibbs/thermal-sre/temperature/) | The proposed $O(\log L/\log\log L)$ depth at fixed error and temperature depends on two thermal inputs. Both require independent review. |
| What follows from a sampler gap? | [Gap and entropy decay](equivalences/ckg-gap-mlsi/) · [Planar mixing](mixing-times/planar-gibbs/) · [Classical sampling](2d-gibbs/planar-sampling/) | The fixed-dimensional gap-to-MLSI problem and both whole-string classical sampling questions remain open. |

OpenAI Codex assisted with derivations, manuscript preparation, code and verification. The formal checks concern the specific Lean propositions. The other arguments are drafts for independent review.

## Open questions

Pick any question below to work on. A counterexample, a proof for a special case, a tighter bound, or a precise gap in a draft proof are all valuable contributions.

### Equivalences in three or more dimensions

In two dimensions, six core dynamical and spatial properties of the exact on-site Chen–Kastoryano–Gilyén (CKG) Gibbs sampler are all Lean-proved equivalent and pass to every open subsquare. In dimensions $d \ge 3$, three cells of the [implication table](equivalences/README.md#implications) remain open and reduce to **two conjectures**.

**Setup:** Let $\mathcal{F}$ be a regular family of finite open cubes in $\mathbb{Z}^d$, and let $\mathcal{F}^{\square}$ be the enlarged family obtained by including every open subcube (removing interactions that cross its boundary and recomputing the Gibbs state and sampler). For each system $S$, let $\lambda_S$ be the CKG spectral gap and let $\alpha_S$ be the modified logarithmic Sobolev inequality (MLSI) constant governing exponential decay of relative entropy.

**1. Global spectral gap ⇒ global MLSI?** Does a uniform spectral gap on the original cubes force uniform relative-entropy decay on those cubes?

$$
\inf_{S\in\mathcal{F}}\lambda_S \gt 0
\quad\Longrightarrow\quad
\inf_{S\in\mathcal{F}}\alpha_S \gt 0.
$$

As a universal statement over *all* regular families, this is equivalent to asking whether uniform rapid mixing implies a uniform MLSI; the [idle-qubit padding argument](equivalences/source/core.tex#L182-L194) shows the two questions stand or fall together.

**2. Local spectral gap ⇒ local MLSI?** Does the implication hold if the spectral gap is assumed uniformly across *every* open subcube?

$$
\inf_{S\in\mathcal{F}^{\square}}\lambda_S \gt 0
\quad\Longrightarrow\quad
\inf_{S\in\mathcal{F}^{\square}}\alpha_S \gt 0.
$$

**Row 11 is settled.** In every dimension $d \ge 3$, a [noncommuting qubit family](equivalences/open-3/) has robust clustering on every open subcube, yet arbitrarily weak imaginary onsite fields produce partition-function zeros on the original cubes. This [refutes both the global and local implications](equivalences/lean/Gibbs/Open3.lean). In two dimensions, robust clustering still implies zero-freeness.

**Start here:** [Definitions & conjectures, pp. 2 & 6](equivalences/gibbs-two-tables.pdf#page=6) · [Planar equivalence in Lean](equivalences/lean/Gibbs/Tables/Planar.lean) · [Collection 1 overview](equivalences/README.md) · [Submit an equivalence note](equivalences/notes/)

---

### Mixing times by model

Let $T_N = t_{\mathrm{mix}}(1/4)$ be the worst-case trace-distance mixing time for $N = L^d$ spins under the exact CKG sampler ([sampler conventions](mixing-times/Mixing-by-model.pdf#page=2)). Three sets of questions remain open across concrete 2D and 3D lattice models:

#### Critical dynamics in 2D
The [Shastry–Sutherland model](mixing-times/README.md#1-periodic-2d-models-with-thermal-transitions) here has strong diagonal dimers, $0 \lt J' \ll J$, and a field tuned to $h=J+J'$. For this model and the tuned four-spin chiral-tile model, the drafts establish polynomial mixing bounds at each model’s thermal critical point $\beta_c$. **Does the dynamical critical exponent $z$ exist, and what is its value for each model?**

$$
\begin{gathered}
cN \le T_N(\beta_c) \le N^C,\\
z = \lim_{L\to\infty}\frac{\log T_{L^2}(\beta_c)}{\log L}.
\end{gathered}
$$

Here $z$ measures growth with linear side length $L$. See the [lower bound](mixing-times/proofs/Critical-mixing/Static-critical-point.pdf) and [upper bound](mixing-times/proofs/Critical-mixing/Critical-mixing-by-squares.pdf).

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
| All nearest-neighbor bonds present, uniform $J_{xy} \in [-1,1]$ | $N^C$ | Implied by row 3 at $p=1$ |
| All nearest-neighbor bonds present, fair $\pm 1$ signs | $\exp\left(C\sqrt{\log N}\right)$ | Discrete law; even a polynomial bound is open |
| [Four continuous bond-diluted laws](mixing-times/README.md#four-continuous-exchange-laws) above the covered interval, $p \gt p_c(G)+\delta_\beta(G)$ | $\exp\left(C\sqrt{\log N}\right)$ | Covers nearest-neighbor $[-1,1]$, face-diagonal $[-1,1]$ or $[0,1]$, and range-2 $[0,1]$ |

Here $p$ is the [probability of retaining an allowed bond](mixing-times/README.md#what-p-means). See the [precise target inequalities](mixing-times/proofs/Source/sixopen.tex) and the [comparison between the two continuous-law targets](mixing-times/notes/compare-heisenberg-bounds.md).

#### Isotropic Heisenberg exchange in 3D
For random diluted 3D Heisenberg models, the upper bounds are drafted unconditionally, while the matching lower bounds currently assume an unproved [local chiral-order premise](mixing-times/dilution/source/live/premises.tex). **Can one prove that premise, or obtain the lower bounds below (with probability tending to one) without it?**

$$
T_N \ge
\begin{cases}
\exp\left(c(\log N)^{2/3}\right) & \text{independent subcritical dilution}, \\
N^c & \text{range-two columnar dilution}.
\end{cases}
$$

**Start here:** [Full model table & assumptions](mixing-times/README.md#parameters-and-open-questions) · [Submit a mixing-time note](mixing-times/notes/)

---

### Are 2D Gibbs states short-range entangled?

Fix a positive inverse temperature $\beta$, local site dimension $q$, interaction range $R$, and local interaction strength $J$ on an $L \times L$ square torus—with **no gap, symmetry, commutation, or clustering assumption**. **Can every 2D Gibbs state, including those of general noncommuting Hamiltonians, be approximated by a classical mixture of shallow local unitary circuits?**

Formally, let $D_\varepsilon(\rho)$ be the minimum depth of nearest-neighbor unitary circuits acting on the original spins from a product state (with unrestricted shared classical randomness, no ancillas, and no postselection) whose average output lies within global trace distance $\varepsilon$ of $\rho$. The [precise question](2d-gibbs/README.md#the-precise-question) asks whether there exist constants $K, k$ independent of $L$ and $H$ such that

$$
\sup_H D_\varepsilon\bigl(\rho_{\beta,L}(H)\bigr)
\le K\left[\log\left(\frac{L}{\varepsilon}\right)\right]^k.
$$

The [December 21 argument](2d-gibbs/thermal-sre/nearest-neighbor/) proposes a sublinear bound conditional on [two inputs](2d-gibbs/thermal-sre/nearest-neighbor/input.tex). The unconditional question remains open.

**What is known here.** Our [circuit draft](2d-gibbs/thermal-circuits.pdf#page=1) gives exact decompositions with depth independent of system size in two cases.

- Almost-commuting Hamiltonians
- Weak noncommuting perturbations of commuting Hamiltonians

For general noncommuting Hamiltonians, [Theorem 108](2d-gibbs/noncommuting/thermalpt.tex) bounds [logarithmic negativity](2d-gibbs/README.md#what-logarithmic-negativity-measures) between any two regions $A, C$ at distance $r$, with no restriction on their shape:

$$
\begin{gathered}
E_N(A:C)=\ln\lVert\rho_{AC}^{\Gamma_C}\rVert_1,\\
E_N(A:C)\le K e^{-c\sqrt r}
\quad\text{for }r\ge K\log^2(2L).
\end{gathered}
$$

**Why the circuit question stays open.** Vanishing negativity between distant regions does not automatically produce a global shallow-circuit ensemble. In one attempted approach, measuring a thin spatial grid decouples the remaining regions into rectangles, leaving a correlated joint state on the unmeasured registers—**can that conditional state be prepared cheaply on average over the measurement outcomes?**

**Start here:** [Where the proofs stopped](2d-gibbs/README.md#where-the-attempted-proofs-stopped) · [Negativity and its limits](2d-gibbs/README.md#negativity-at-a-distance) · [Submit a 2D Gibbs note](2d-gibbs/notes/)

---

## Publish research

Anyone with a GitHub account can contribute **proofs, tables, research notes, and Lean proofs**. The steps below cover the [eligible files](CONTRIBUTING.md#eligible-files).

1. Edit the research files in a collection, or add a Markdown note in its `notes/` folder.
2. Open a pull request against `main` and mark it ready for review.
3. As the author, post a new comment containing only `/merge`.

Proofs, tables, and notes publish automatically after the file checks pass. Eligible Gibbs source edits also require the automated Gibbs build and axiom audit. Changes to the [mixing-time Lean project](mixing-times/lean/) use a regular maintainer pull request. A successful Lean check applies to the formal statements as written. Readers should also compare the hypotheses with the physical claim.

See the [eligible files and checks](CONTRIBUTING.md#publish-research) and [research note template](CONTRIBUTING.md#note-template).

## Contribute a check

- [Open a discussion](https://github.com/xiaotai-yang/open-math-physics/discussions) to share a quick calculation or idea.
- [Open an issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose) to report a gap. Cite the table cell, model, theorem, or equation.
