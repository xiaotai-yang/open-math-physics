# 3 · Thermal and Dynamical Area Laws

[Home](../README.md) · [Two-page summary (PDF)](summary.pdf) · [Main proof (PDF)](square-root.pdf) · [LaTeX](square-root.tex) · [Dynamical area laws](#dynamical-area-laws) · [Dynamics PDF](dynamics.pdf) · [Research notes](notes/)

This collection investigates **how much mutual information and entanglement can cross a spatial cut in a quantum lattice system at low temperature**—first at thermal equilibrium, and then under three kinds of real-time dynamics.

> [!NOTE]
> **Verification scope.** The [joint manuscript](joint/) and [thermal separability paper](thermal-separability/) include Lean proofs for the statements listed in their proof maps. The earlier area-law and dynamics manuscripts below and the new buffer studies require independent mathematical review.

## Recent work

- [Distillable entanglement across a thermal cut](joint/lean/Distillation.md) gives the new Lean proof, including its two-way protocol and the trace-distance guarantee. [Theorem statements](joint/lean/JointAreaLaws/Distillable.lean) · [Standalone source ZIP](joint/joint-area-laws-distillation.zip) · [Kernel replay](joint/lean/verification-distillation.txt)

- [Area laws and the global Markov property](joint/) gives the information bounds, their hypotheses and Lean entry points.
- [Thermal separability](thermal-separability/) gives a trace-norm approximation preserving both marginals. See also the [short analytical proof](boundary/) and [earlier separation examples](thermal-separation/).
- [Entanglement across a thermal buffer](distant-entanglement/) collects 26 studies and two formation supplements. The earlier [formation](thermal-formation/output/pdf/formation.pdf), [prefactor](thermal-prefactor/output/pdf/prefactor.pdf) and [distillation](thermal-distillation/) notes supply intermediate arguments.

---

## The earlier square-root draft

Consider a finite rectangular box $\Lambda\subset\mathbb Z^D$ with local dimension at most $d$. For the Hamiltonian $H=\sum_X h_X$, assume interaction range $R\ge 1$ and local strength $\sup_x\sum_{X\ni x}\lVert h_X\rVert\le J$. Let $b=\beta J$.

$$
\sigma=\frac{e^{-\beta H}}{\mathrm{Tr}(e^{-\beta H})},
\qquad g(b)=\min\bigl(b,\sqrt b\,\log(2+b)\bigr).
$$

Count the nearest-neighbor edges crossing the cut $A:A^c$ and call that number $a$. Using natural logarithms, the mutual information across the cut is

$$
I(A:A^c)_\sigma=S(\sigma_A)+S(\sigma_{A^c})-S(\sigma).
$$

[Theorem 1.1](square-root.tex#L152-L159) bounds mutual information, reflected entropy $S_R$, and logarithmic negativity $E_N$ on every cut. The constant $K$ depends only on $D,d,R$.

$$
\max\bigl\{I(A:A^c)_\sigma,S_R(\sigma),E_N(\sigma)\bigr\}
\le S_R^{(1/2)}(\sigma)
\le K a g(b).
$$

**How sharp is the power?** The [one-dimensional shuttle construction](square-root.tex#L827-L846) gives a sequence of chains with a single cut edge as $b$ tends to infinity. Stacking independent copies across $a$ cut edges gives examples in every fixed dimension with distillable entanglement $E_D$ satisfying

$$
\frac{1}{2}I(A:A^c)_\sigma\ge E_D(\sigma)
\ge c a\frac{\sqrt b}{\log^4(2+b)}.
$$

The [winding-chain construction](joint/lean/Distillation.md) improves this denominator from $\log^4(2+b)$ to $\log^{3/2}(2+b)$ for a family of finite-range qubit examples. The lower bound survives perturbations of trace distance at most $1/5$. On the exact Gibbs state the [upper bound](joint/lean/JointAreaLaws/Distillable.lean#L88-L101) is $O(a\sqrt b)$ at low temperature. Can the remaining logarithmic gap be closed at fixed local dimension and interaction range?

---

## What follows from the proof

Let $s_j$ be the Schmidt coefficients of the normalized canonical purification $\mathrm{vec}(\sqrt{\sigma})$ across the doubled cut $AA':A^c(A^c)'$. The [proof of Theorem 1.1](square-root.tex#L486-L501) bounds their sum $m$ by grouping the coefficients into blocks and controlling the tail of each block. The [entropy inequalities](square-root.tex#L222-L233) then give

$$
\begin{aligned}
m &= \sum_j s_j,\\
I(A:A^c)_\sigma &\le S_R(\sigma)\le S_R^{(1/2)}(\sigma) = 2\log m,\\
2\log m &\le K a g(b).
\end{aligned}
$$

### Entanglement across a cut

The reflected entropy $S_R$ is the entropy of the squared Schmidt coefficients. The canonical purification is a candidate for the entanglement of purification $E_P$. Since Rényi entropy of order one half bounds von Neumann entropy from above, we get

$$
\begin{aligned}
E_P(\sigma) &\le S_R(\sigma)\le 2\log m,\\
E_N(\sigma) &= \ln\lVert\sigma^{\Gamma_A}\rVert_1\le 2\log m.
\end{aligned}
$$

For the logarithmic negativity $E_N$, taking the partial transpose of the pure projector across the doubled cut gives trace norm $m^2$, and tracing out the purifying copies contracts trace norm. Thus the square-root law also bounds [exact logarithmic negativity](../2d-gibbs/README.md#what-logarithmic-negativity-measures) across a cut. See the [measure hierarchy (p. 5)](square-root.pdf#page=5) for squashed entanglement, entanglement of formation, and related quantities; the [2D separation bound](../2d-gibbs/README.md#negativity-at-a-distance) asks what remains after tracing out a wide buffer.

### Tensor representations on a chain

On an $n$-site 1D chain, the Schmidt-sum estimate implies the **existence** of a matrix product state (MPS) approximating the canonical purification to vector error at most $\varepsilon \in (0,1)$ with bond dimension $D_{\mathrm{pur}}$ satisfying

$$
\log D_{\mathrm{pur}} = O\left(g(b) + \log(n/\varepsilon)\right).
$$

Tracing out the purifying copies gives a positive matrix product operator (MPO) of bond dimension at most $D_{\mathrm{pur}}^2$ within trace distance $\varepsilon$ of $\sigma$.

**Explicit algorithm:** For $0 < \varepsilon < 1/2$ and the input precision specified in [Theorem 1.4](square-root.tex#L203-L213), the deterministic construction bounds both $\log(\text{bond dimension})$ and $\log(\text{bit time})$ by

$$
O\left(\min(b, \sqrt{b}\log(2+b)) + \log(n/\varepsilon)\right).
$$

#### Proof sketch of the MPS and MPO truncation bound

Sort each cut's Schmidt coefficients in decreasing order and let $m_{\max}$ be the maximum Schmidt sum across all cuts. The tail error after rank $k$ satisfies

$$
\sum_{j \gt k} s_j^2 \le s_{k+1}\sum_{j \gt k} s_j \le \frac{m_{\max}^2}{k}.
$$

Project onto the top $k$ left Schmidt vectors of the original state at each cut, moving from right to left. Later projections act on smaller prefixes, preserving every previously established rank bound. Telescoping the contractions bounds the unnormalized vector error by $(n-1)m_{\max}/\sqrt{k}$, and renormalizing at most doubles it. Choosing $k \ge (2n m_{\max}/\varepsilon)^2$ and using $\log m_{\max} = O(g(b))$ yields $\log D_{\mathrm{pur}} = O(g(b) + \log(n/\varepsilon))$. Tracing out the purifying copies gives a positive MPO of bond dimension at most $k^2$ and trace distance at most $\varepsilon$.

### Circuit depth and approximate stationarity

- **Low-temperature circuit lower bound:** The [shuttle construction (Corollary 5.3)](square-root.pdf#page=21) exhibits a family requiring local circuit depth at least $c\sqrt{b}/\log^4(2+b)$ even at trace distance $0.20$ (under the stated gate and wire bounds). Here depth grows with inverse temperature $\beta$; by contrast, the [2D Gibbs question](../2d-gibbs/README.md) fixes $\beta$ and varies system size $L$.
- **Approximate stationarity (metastable states):** [Theorem 1.2](square-root.pdf#page=4) extends area-law bounds to states with small residual under each sitewise Gaussian-filtered Metropolis generator, with an error depending on the smaller subsystem volume. The [one-sided comparison](negativity-power.pdf) refines this residual bound for exact negativity on arbitrary cuts (conditional on its companion lemmas), leaving a boundary-dependent loss.

---

## Dynamical area laws

**Does the square-root temperature scaling survive real-time evolution?** The answer depends sharply on what evolves and which records are kept. The [dynamics manuscript](dynamics.pdf) collects **45 analytical notes** (with a linked table of contents), all awaiting independent verification.

| Dynamical setting | What is tracked | Does $\sqrt{b}$ scaling survive? | Headline behavior |
| --- | --- | :---: | --- |
| [Thermally regularized probe](#a-thermally-regularized-probe) | $X(t) = \sigma^{1/4} P(t) \sigma^{1/4}$ | **Yes** for $\lvert t \rvert \le c\beta$ (up to a logarithm) | Long-time slope exponent between $1/2$ and $3/4$ (**open**) |
| [Physical local quench](#a-physical-local-quench) | $\rho_t = e^{-itH} U \sigma U^\dagger e^{itH}$ | **No** (even at $t = \beta$) | Counterexamples exceed $b^{1/2}$ ($b^\alpha$ for $\alpha \lt 5/9$; $E_N \gtrsim b/\log b$) |
| [CKG sampler with coherent bath](#a-gibbs-sampler-with-coherent-bath-records) | Joint purification + jump records $\Xi$ | **Depends on rate convention** | Survives at $1/n$ per-site rate; fails at unit rate per site |

### A thermally regularized probe

Let $P$ be a contraction ($\lVert P \rVert \le 1$) supported on a bounded number of sites, and sandwich its Heisenberg evolution between two Gibbs factors:

$$
\begin{aligned}
P(t) &= e^{itH} P e^{-itH},\\
X(t) &= \sigma^{1/4} P(t) \sigma^{1/4}.
\end{aligned}
$$

Across a fixed cut of $a$ edges, let $D_\varepsilon(X)$ be the minimum number of product operators $L_j \otimes R_j$ whose sum approximates $X$ to **absolute** Hilbert–Schmidt error at most $\varepsilon$. The [arbitrary-time estimate, eq. (2)](dynamics/ThermalWords.tex#L18-L34) proves

$$
\begin{gathered}
\log D_\varepsilon(X(t)) \le K_\varepsilon a \log(2+b) f_b(t),\\
f_b(t)=\sqrt{1+b}+\frac{J\lvert t\rvert}{\sqrt{1+b}}.
\end{gathered}
$$

- **Thermal time window:** For $|t| \le c\beta$, both terms stay $O_c(\sqrt{1+b})$ in $f_b(t)$. Setting $P = I$ recovers $X(t) = \sqrt{\sigma}$, connecting directly to the equilibrium purification. For multi-point probes, relative time differences must be controlled against the intervening thermal factors.
- **Open question (long-time slope):** Can the factor $(1+b)^{-1/2}$ multiplying $J|t|$ be improved to $(1+b)^{-\alpha}$? The [long-time counterexample](dynamics/LongTimeLower.tex) rules out any uniform $\alpha \gt 3/4$ (even allowing logarithmic factors), leaving $1/2 \le \alpha \le 3/4$ open.

**Computing correlations on a chain.** The [deterministic algorithm](dynamics/Chain.tex) estimates regularized two-point functions and out-of-time-order correlators to additive error $\varepsilon$ for $\lvert t\rvert\le c\beta$. Its bit time satisfies

$$
\log\left(\frac{T_{\mathrm{bit}}}{n}\right)
\le O_c\left(1+\sqrt b\log(2+b)+\log\frac{n}{\varepsilon}\right).
$$

See also the [faster sparse construction](dynamics/SparseChain.tex).

### A physical local quench

Apply a single-site unitary $U$ to the Gibbs state and evolve under $H$:

$$
\rho_t = e^{-itH} U \sigma U^\dagger e^{itH}.
$$

Unlike the regularized probe, **square-root scaling can fail even at $t = \beta$ on a 1D chain with one cut edge**:

- **Super-square-root mutual information & entanglement:** [DirectionalLoading.tex](dynamics/DirectionalLoading.tex) constructs a family where $I$, $S_R$, and $E_N$ are all at least $c_\alpha b^\alpha$ for any chosen $1/2 \lt \alpha \lt 5/9$ (with interaction range fixed separately for each $\alpha$).
- **Near-linear negativity:** [NearLinear.tex](dynamics/NearLinear.tex) gives a family with $E_N(\rho_t) \ge c b / \log(2+b)$ via a rare component (without a comparable lower bound on mutual information).

**Upper bound at thermal times:** For any bounded-support quench and $|t| \le c\beta$, [QuenchUpper.tex](dynamics/QuenchUpper.tex) proves

$$
\begin{aligned}
I(A:A^c)_{\rho_t} &\le S_R(\rho_t)\\
&\le K_c\bigl[a\sqrt{1+b}+(ab)^{2/3}\bigr]\log(2+b).
\end{aligned}
$$

### A Gibbs sampler with coherent bath records

In the [CKG bath-record experiment](dynamics/CKG.tex), start from the canonical purification of $\sigma$ and run the Gibbs sampler while keeping each site's purifying reference and coherent jump record on that site's side of the cut. Although the physical marginal remains stationary at $\sigma$, the joint pure state $\Xi$ can accumulate entanglement across the cut. Writing $D_\varepsilon(\Xi)$ for approximate Schmidt rank in vector norm at fixed $0 \lt \varepsilon \lt 1$:

| Rate convention (at unit sampler time) | Entanglement of the joint pure state $\Xi$ |
| --- | --- |
| [Bounded total rate](dynamics/CKG.tex) (e.g., weight $1/n$ per site) | $\log D_\varepsilon(\Xi) = O_\varepsilon\left(a\sqrt{1+b}\log(2+b) + 1\right)$ |
| [Unit weight per site](dynamics/FourBins.tex) on a homogeneous critical Ising chain | Single cut requires $\log D_\varepsilon(\Xi) = \Omega_\varepsilon\left(b^{3/4}\right)$ with $b \propto n$ |
| [Unit weight per site](dynamics/LinkCounts.tex) on a range-five chain | Reaches order $b/\log(2+b)$; the [two baths alone](dynamics/LinkSpins.tex) yield this order of Bell pairs |

At fixed temperature, the [area bound](dynamics/PatchBound.tex) still holds at unit per-site rates; the counterexamples specifically target the temperature scaling under coherent jump records. See [RateQuestion.tex](dynamics/RateQuestion.tex) for a comparison of rate conventions.

---

## Proof files

| Draft | What to check | Source |
| --- | --- | --- |
| [Two-page summary](summary.pdf) | Compact overview of equilibrium and dynamical area laws | [summary.tex](summary.tex) |
| [Square-root area law](square-root.pdf) | Equilibrium and metastable states, a spin-chain algorithm, and matching powers up to logarithms | [square-root.tex](square-root.tex) · [Bibliography](arealaw.bib) |
| [Gibbs and metastable states](thermal-area-laws-proof-techniques.pdf) | Companion draft on proof techniques, entanglement measures, and circuit lower bounds | [thermal-area-laws-proof-techniques.tex](thermal-area-laws-proof-techniques.tex) |
| [Exact negativity under the sitewise test](negativity-power.pdf) | Dependence on stationarity residual, cut area, and smaller volume | [negativity-power.tex](negativity-power.tex) |
| [Dynamical area laws](dynamics.pdf) | Regularized probes, local quenches, algorithms, and coherent bath records | [dynamics/main.tex](dynamics/main.tex) · [all 45 notes](dynamics/) |

### Building the PDFs

To rebuild the [66-page manuscript](square-root.pdf), keep [square-root.tex](square-root.tex) and [arealaw.bib](arealaw.bib) in the same directory. The build uses the `unsrturl` BibTeX style from `urlbst` and scalable T1 fonts from `cm-super`. Run these commands from `thermal-area-law/`.

```sh
pdflatex square-root.tex
bibtex square-root
pdflatex square-root.tex
pdflatex square-root.tex
pdflatex square-root.tex
```

For the other standalone drafts, run `pdflatex` until cross-references stabilize. For `dynamics.pdf`, run `pdflatex main.tex` from inside `thermal-area-law/dynamics/`.

---

[← 2 · Mixing times](../mixing-times/README.md) · [Home](../README.md) · [Submit a check](notes/) · [Next: 4 · 2D Gibbs states →](../2d-gibbs/README.md)
