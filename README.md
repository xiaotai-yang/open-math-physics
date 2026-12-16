# Open Mathematical Physics

We study **quantum Gibbs states at finite positive temperature** for local lattice Hamiltonians $H$, including those with noncommuting terms. At inverse temperature $\beta$ the state is

$$
\rho_\beta=\frac{e^{-\beta H}}{Z_\beta},
\qquad Z_\beta=\operatorname{Tr}(e^{-\beta H}).
$$

How quickly do Gibbs samplers reach equilibrium? How do correlations and entanglement grow across boundaries and in time? Can shallow local circuits prepare every two-dimensional thermal state?

[Collections](#collections) · [Open questions](#open-questions) · [Publish a research note](#publish-a-research-note) · [How to contribute](#contribute-a-check)

---

## Collections

| Collection | Core question | Main results | Proofs & sources |
| --- | --- | --- | --- |
| [1 · Equivalences and restrictions](equivalences/README.md) | Which dynamical and spatial properties imply one another, and which survive cutting down to open subcubes? | [Implication & inheritance tables](equivalences/gibbs-two-tables.pdf) · [Verification status](equivalences/gibbs-verification-status.pdf) | [Proofs](equivalences/gibbs-two-tables-proofs.pdf) · [LaTeX](equivalences/source/) · [Lean 4 project](equivalences/lean/) |
| [2 · Mixing times by model](mixing-times/README.md) | How does worst-case Gibbs-sampler mixing time scale with system size across 2D and 3D spin models? | [Linked table PDF](mixing-times/Mixing-by-model-table.pdf) · [Model definitions](mixing-times/Mixing-by-model.pdf) | [Proofs & sources by model](mixing-times/README.md) |
| [3 · Thermal and dynamical area laws](thermal-area-law/README.md) | How does mutual information and entanglement across a cut scale with inverse temperature, both at equilibrium and under dynamics? | [Square-root area law](thermal-area-law/square-root.pdf) · [Dynamical area laws](thermal-area-law/README.md#dynamical-area-laws) | [Proofs & LaTeX](thermal-area-law/README.md#proof-files) |
| [4 · Short-range entanglement in 2D](2d-gibbs/README.md) | Can every 2D Gibbs state at fixed positive temperature be approximated by a mixture of shallow local unitary circuits? | [Circuit question](2d-gibbs/README.md#the-precise-question) · [Negativity at a distance](2d-gibbs/README.md#negativity-at-a-distance) | [Restricted cases](2d-gibbs/thermal-circuits.pdf) · [General noncommuting draft](2d-gibbs/noncommuting.pdf) |

> [!NOTE]
> **Verification status:** Only **Collection 1** includes formal proofs. Its Lean 4 qubit formalization machine-checks **31 positive table cells and 6 counterexamples** (including a full equivalence of six properties in 2D); **6 proposed counterexamples** remain analytical drafts awaiting review. All manuscripts in **Collections 2, 3, and 4** are analytical drafts open for independent review.

---

## Open questions

Pick any question below to work on. A counterexample, a proof for a special case, a tighter bound, or a precise gap in a draft proof are all valuable contributions.

### Equivalences in three or more dimensions

In two dimensions, six core dynamical and spatial properties of the exact on-site Chen–Kastoryano–Gilyén (CKG) Gibbs sampler are all Lean-proved equivalent and pass to every open subsquare. In dimensions $d \ge 3$, five cells of the [implication table](equivalences/README.md#implications) remain open and reduce to **three conjectures**.

**Setup:** Let $\mathcal{F}$ be a regular family of finite open cubes in $\mathbb{Z}^d$, and let $\mathcal{F}^{\square}$ be the enlarged family obtained by including every open subcube (removing interactions that cross its boundary and recomputing the Gibbs state and sampler). For each system $S$, let $\lambda_S$ be the CKG spectral gap and let $\alpha_S$ be the modified logarithmic Sobolev inequality (MLSI) constant governing exponential decay of relative entropy.

**1. Global spectral gap ⇒ global MLSI?** Does a uniform spectral gap on the original cubes force uniform relative-entropy decay on those cubes?

$$
\inf_{S\in\mathcal{F}}\lambda_S \gt 0
\quad\Longrightarrow\quad
\inf_{S\in\mathcal{F}}\alpha_S \gt 0.
$$

As a universal statement over *all* regular families, this is equivalent to asking whether uniform rapid mixing implies a uniform MLSI; the [idle-qubit padding argument](equivalences/source/core.tex#L188-L201) shows the two questions stand or fall together.

**2. Local spectral gap ⇒ local MLSI?** Does the implication hold if the spectral gap is assumed uniformly across *every* open subcube?

$$
\inf_{S\in\mathcal{F}^{\square}}\lambda_S \gt 0
\quad\Longrightarrow\quad
\inf_{S\in\mathcal{F}^{\square}}\alpha_S \gt 0.
$$

**3. Can robust clustering coexist with nearby complex partition-function zeros?** Construct (or rule out) a family that satisfies robust exponential clustering on *every* open subcube in $\mathcal{F}^{\square}$, yet has no uniform complex zero-free neighborhood of the partition function on the original cubes $\mathcal{F}$. Such a family would refute both higher-dimensional implications in row 11 of the implication table.

**Start here:** [Definitions & conjectures, pp. 2 & 6](equivalences/gibbs-two-tables.pdf#page=6) · [Planar equivalence in Lean](equivalences/lean/Gibbs/Tables/Planar.lean) · [Collection 1 overview](equivalences/README.md) · [Submit an equivalence note](equivalences/notes/)

---

### Mixing times by model

Let $T_N = t_{\mathrm{mix}}(1/4)$ be the worst-case trace-distance mixing time for $N = L^d$ spins under the exact CKG sampler ([sampler conventions](mixing-times/Mixing-by-model.pdf#page=2)). Three sets of questions remain open across concrete 2D and 3D lattice models:

#### Critical dynamics in 2D
At the thermal critical point $\beta_c$ of both the Shastry–Sutherland dimer model and the tuned four-spin chiral-tile model, the drafts establish polynomial bounds. **Does the dynamical critical exponent $z$ exist, and what is its value for each model?**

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

### Thermal mutual information

Let $\sigma=\rho_\beta$ on a finite box in $\mathbb Z^D$. Write $J$ for the local interaction strength bound and $b=\beta J$ for the dimensionless inverse temperature. Let $a$ count nearest-neighbor edges crossing the cut $A:A^c$.

The [square-root area-law draft](thermal-area-law/square-root.pdf) gives the following upper bound. At low temperature it improves on the linear dependence on $b$.

$$
I(A:A^c)_\sigma \le K a\min(b,\sqrt b).
$$

**Can the lower bound match the square root without a logarithmic loss?** For large $b$, [Theorem 2](thermal-area-law/square-root.tex#L64-L71) constructs a chain with one cut edge and

$$
I(A:A^c)_\sigma \ge \frac{c\sqrt b}{\log^{3/2}(2+b)}.
$$

Can one reach $c\sqrt b$ with fixed local dimension and finite interaction range?

**Start here:** [Consequences for entanglement, MPS/MPOs & circuits](thermal-area-law/README.md#what-follows-from-the-proof) · [Submit an area-law note](thermal-area-law/notes/)

---

### Dynamical area laws

**Does the square-root scaling survive real-time evolution?** For a local operator $P$ with $\lVert P\rVert\le 1$, define its Heisenberg evolution and its thermally regularized form by

$$
\begin{aligned}
P(t) &= e^{itH} P e^{-itH},\\
X(t) &= \sigma^{1/4} P(t) \sigma^{1/4}.
\end{aligned}
$$

Across a fixed cut of $a$ edges, let $D_\varepsilon(X(t))$ be the minimum operator Schmidt rank achieving absolute Hilbert–Schmidt error at most $\varepsilon$. With $b=\beta J$, the [dynamics draft](thermal-area-law/dynamics.pdf#page=4) gives

$$
\begin{gathered}
\log D_\varepsilon(X(t)) \le K_\varepsilon a \log(2+b) f_b(t),\\
f_b(t)=\sqrt{1+b}+\frac{J\lvert t\rvert}{\sqrt{1+b}}.
\end{gathered}
$$

For thermal times $\lvert t\rvert \le c\beta$, both terms of $f_b(t)$ stay $O_c(\sqrt{1+b})$. By contrast, a **physical local quench** $e^{-itH} U \sigma U^\dagger e^{itH}$ can already exceed $\sqrt{b}$ scaling by $t = \beta$.

**Open question on long-time growth:** Can the temperature prefactor $(1+b)^{-1/2}$ multiplying $J|t|$ be tightened to $(1+b)^{-\alpha}$? A counterexample rules out $\alpha \gt 3/4$ (even up to logs), leaving the range $1/2 \le \alpha \le 3/4$ open.

**Start here:** [Regularized probes](thermal-area-law/README.md#a-thermally-regularized-probe) · [Quench counterexamples](thermal-area-law/README.md#a-physical-local-quench) · [Sampler bath dynamics](thermal-area-law/README.md#a-gibbs-sampler-with-coherent-bath-records)

---

### Are 2D Gibbs states short-range entangled?

Fix a positive inverse temperature $\beta$, local site dimension $q$, interaction range $R$, and local interaction strength $J$ on an $L \times L$ square torus—with **no gap, symmetry, commutation, or clustering assumption**. **Can every 2D Gibbs state, including those of general noncommuting Hamiltonians, be approximated by a classical mixture of shallow local unitary circuits?**

Formally, let $D_\varepsilon(\rho)$ be the minimum depth of nearest-neighbor unitary circuits acting on the original spins from a product state (with unrestricted shared classical randomness, no ancillas, and no postselection) whose average output lies within global trace distance $\varepsilon$ of $\rho$. The [precise question](2d-gibbs/README.md#the-precise-question) asks whether there exist constants $K, k$ independent of $L$ and $H$ such that

$$
\sup_H D_\varepsilon\bigl(\rho_{\beta,L}(H)\bigr)
\le K\left[\log\left(\frac{L}{\varepsilon}\right)\right]^k.
$$

Even a sublinear bound $o(L)$ at fixed $\varepsilon$ remains open.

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

## Publish a research note

Anyone with a GitHub account can publish a new Markdown research note **without waiting for maintainer approval**:

1. Add a new Markdown file directly inside one of the four `notes/` folders (`equivalences/notes/`, `mixing-times/notes/`, `thermal-area-law/notes/`, or `2d-gibbs/notes/`), leaving all existing files unchanged.
2. Open a ready-for-review pull request against `main`.
3. As the pull request author, post a standalone conversation comment containing only `/merge`.

An automated workflow validates the filename and path, then squash-merges the note as an **unreviewed** community submission. It cannot modify existing files. See [CONTRIBUTING.md](CONTRIBUTING.md) for filename rules, the note template, and review standards.

## Contribute a check

- **Short calculation or idea:** [Open a GitHub Discussion](https://github.com/xiaotai-yang/open-math-physics/discussions).
- **Specific flaw, gap, or task:** [Open an Issue](https://github.com/xiaotai-yang/open-math-physics/issues/new/choose) citing the exact table cell, model, theorem, or equation.
- **New research note:** Publish directly via `/merge` ([instructions](CONTRIBUTING.md#publish-a-new-note-without-review)).
- **Edits to existing proofs, tables, or Lean code:** Open a regular pull request for maintainer review.

### Using your own AI assistant

You are welcome to use any AI assistant with your own account—no shared credentials or subscriptions are required. Point your assistant to [AGENTS.md](AGENTS.md) and give it a single, concrete step. For example:

> Read `AGENTS.md` and the equivalence tables. Focus on row 5 in dimensions at least three. Trace how the local proof uses open restrictions and isolate the first step that would require a new argument for the global case. Cite the exact theorem and draft a note for me to review before posting.
