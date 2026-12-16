# 3 · Thermal and Dynamical Area Laws

[Home](../README.md) · [Main proof (PDF)](square-root.pdf) · [LaTeX](square-root.tex) · [Dynamical area laws](#dynamical-area-laws) · [Dynamics PDF](dynamics.pdf) · [Research notes](notes/)

This collection investigates **how much mutual information and entanglement can cross a spatial cut in a quantum lattice system at low temperature**—first at thermal equilibrium, and then under three kinds of real-time dynamics.

> [!NOTE]
> **Status:** All results in this collection are **analytical drafts awaiting independent verification** (there is no Lean formalization here).

---

## The claim

Consider a finite rectangular box $\Lambda \subset \mathbb{Z}^D$ with local site dimension at most $d$ and a local Hamiltonian $H = \sum_X h_X$ of interaction range $R \ge 1$ and local strength $\sup_x \sum_{X \ni x} \lVert h_X \rVert \le J$. Set

$$
\sigma = \frac{e^{-\beta H}}{\operatorname{Tr} e^{-\beta H}},
\qquad
b = \beta J,
\qquad
g(b) = \min(b, \sqrt{b}).
$$

Let $a$ count the nearest-neighbor edges crossing between a region $A$ and its complement $A^c$, and use natural logarithms with $I(A:B) = S(A) + S(B) - S(AB)$.

Improving on the classic $O(\beta J)$ thermal area law at low temperature, [Theorem 1](square-root.tex#L49-L54) bounds mutual information by the **square root** of $b$ per cut edge:

$$
I(A:A^c)_\sigma \le K a\,g(b) = K a \min(\beta J, \sqrt{\beta J}),
$$

where $K$ depends only on $D, d, R$. (More generally, for *any* state $\rho$, Theorem 1 gives $I(A:A^c)_\rho \le D(\rho \Vert \sigma) + K a\,g(b)$, and [Theorem 2](square-root.tex#L56-L62) bounds conditional mutual information $I(A:C \mid B)_\rho$ with exponential decay length $O(b)$.)

- **Intuition:** On a 1D chain with one cut edge ($a = 1$), quadrupling the inverse temperature $b$ from $100$ to $400$ at most **doubles** the mutual-information bound, uniformly in the chain length.
- **Open sharpness question:** [Theorem 3](square-root.tex#L68-L82) constructs 1D chains with one cut edge whose Gibbs states have $I(A:A^c)_\sigma \ge c\sqrt{b}/\log^{3/2}(2+b)$ for large $b$. Removing the $\log^{3/2}(2+b)$ factor with fixed local dimension and range remains open.

---

## What follows from the proof

The central estimate controls the sum $m = \sum_j s_j$ of the Schmidt coefficients of the normalized canonical purification $\operatorname{vec}(\sqrt{\sigma})$ across the doubled cut $AA' : A^c(A^c)'$:
- [Proposition 1 (at exponent $1/2$)](square-root.tex#L103-L119) proves $\log m = O(a\,g(b))$.
- A [positive block-matrix argument](square-root.tex#L117-L136) then gives $I(A:A^c)_\sigma \le 2\log m$.

### Entanglement across a cut

Because the canonical purification is an admissible purification for the entanglement of purification $E_P$, its squared Schmidt coefficients define the reflected entropy $S_R$, and the Rényi-$1/2$ entropy upper-bounds the von Neumann entropy, the same $2\log m$ estimate bounds multiple entanglement measures at equilibrium:

$$
E_P(\sigma) \le S_R(\sigma) \le 2\log m,
\qquad
E_N(\sigma) = \log\lVert\sigma^{\Gamma_A}\rVert_1 \le 2\log m.
$$

For the logarithmic negativity $E_N$, taking the partial transpose of the pure projector across the doubled cut gives trace norm $m^2$, and tracing out the purifying copies contracts trace norm. Thus the square-root law also bounds [exact logarithmic negativity](../2d-gibbs/README.md#what-logarithmic-negativity-measures) across a cut. See the [measure hierarchy (p. 5)](thermal-area-laws-proof-techniques.pdf#page=5) for squashed entanglement, entanglement of formation, and related quantities; the [2D separation bound](../2d-gibbs/README.md#negativity-at-a-distance) asks what remains after tracing out a wide buffer.

### Tensor representations on a chain

On an $n$-site 1D chain, the sharper Schmidt-sum estimate implies the **existence** of a matrix product state (MPS) approximating the canonical purification to vector error at most $\varepsilon \in (0,1)$ with bond dimension $D_{\mathrm{pur}}$ satisfying

$$
\log D_{\mathrm{pur}} = O\left(g(b) + \log(n/\varepsilon)\right).
$$

Tracing out the purifying copies gives a positive matrix product operator (MPO) of bond dimension at most $D_{\mathrm{pur}}^2$ within trace distance $\varepsilon$ of $\sigma$.

**Explicit algorithm:** The [deterministic construction (Theorem 1.4)](thermal-area-laws-proof-techniques.pdf#page=4) loses one logarithm in temperature, bounding both $\log(\text{bond dimension})$ and $\log(\text{bit time})$ by

$$
O\left(\min(b, \sqrt{b}\log(2+b)) + \log(n/\varepsilon)\right).
$$

<details>
<summary><strong>Proof sketch of the MPS/MPO truncation bound</strong></summary>

Sort each cut's Schmidt coefficients in decreasing order and let $m_{\max}$ be the maximum Schmidt sum across all cuts. The tail error after rank $k$ satisfies

$$
\sum_{j \gt k} s_j^2 \le s_{k+1}\sum_{j \gt k} s_j \le \frac{m_{\max}^2}{k}.
$$

Project onto the top $k$ left Schmidt vectors of the original state at each cut, moving from right to left. Later projections act on smaller prefixes, preserving every previously established rank bound. Telescoping the contractions bounds the unnormalized vector error by $(n-1)m_{\max}/\sqrt{k}$, and renormalizing at most doubles it. Choosing $k \ge (2n m_{\max}/\varepsilon)^2$ and using $\log m_{\max} = O(g(b))$ yields $\log D_{\mathrm{pur}} = O(g(b) + \log(n/\varepsilon))$. Tracing out the purifying copies gives a positive MPO of bond dimension at most $k^2$ and trace distance at most $\varepsilon$.

</details>

### Circuit depth and approximate stationarity

- **Low-temperature circuit lower bound:** The [shuttle construction (Corollary 5.3)](thermal-area-laws-proof-techniques.pdf#page=15) exhibits a family requiring local circuit depth at least $c\sqrt{b}/\log^4(2+b)$ even at trace distance $0.20$ (under the stated gate and wire bounds). Here depth grows with inverse temperature $\beta$; by contrast, the [2D Gibbs question](../2d-gibbs/README.md) fixes $\beta$ and varies system size $L$.
- **Approximate stationarity (metastable states):** [Theorem 1.2](thermal-area-laws-proof-techniques.pdf#page=3) extends area-law bounds to states with small residual under each sitewise shifted-Metropolis generator, with an error depending on the smaller subsystem volume. The [one-sided comparison](negativity-power.pdf) refines this residual bound for exact negativity on arbitrary cuts (conditional on its companion lemmas), leaving a boundary-dependent loss.

---

## Dynamical area laws

**Does the square-root temperature scaling survive real-time evolution?** The answer depends sharply on what evolves and which records are kept. The [dynamics manuscript](dynamics.pdf) collects **45 analytical notes** (with a linked table of contents), all awaiting independent verification.

| Dynamical setting | What is tracked | Does $\sqrt{b}$ scaling survive? | Headline behavior |
| --- | --- | :---: | --- |
| [Thermally regularized probe](#a-thermally-regularized-probe) | $X(t) = \sigma^{1/4} P(t) \sigma^{1/4}$ | **Yes** for $\lvert t \rvert \le c\beta$ (up to $\log$) | Long-time slope exponent between $1/2$ and $3/4$ (**open**) |
| [Physical local quench](#a-physical-local-quench) | $\rho_t = e^{-itH} U \sigma U^\dagger e^{itH}$ | **No** (even at $t = \beta$) | Counterexamples exceed $b^{1/2}$ ($b^\alpha$ for $\alpha \lt 5/9$; $E_N \gtrsim b/\log b$) |
| [CKG sampler with coherent bath](#a-gibbs-sampler-with-coherent-bath-records) | Joint purification + jump records $\Xi$ | **Depends on rate convention** | Survives at $1/n$ per-site rate; fails at unit rate per site |

### A thermally regularized probe

Let $P$ be a contraction ($\lVert P \rVert \le 1$) supported on a bounded number of sites, and sandwich its Heisenberg evolution between two Gibbs factors:

$$
P(t) = e^{itH} P e^{-itH},
\qquad
X(t) = \sigma^{1/4} P(t) \sigma^{1/4}.
$$

Across a fixed cut of $a$ edges, let $D_\varepsilon(X)$ be the minimum number of product operators $L_j \otimes R_j$ whose sum approximates $X$ to **absolute** Hilbert–Schmidt error at most $\varepsilon$. The [arbitrary-time estimate, eq. (2)](dynamics/ThermalWords.tex#L18-L34) proves

$$
\log D_\varepsilon(X(t))
\le K_\varepsilon a \log(2+b)
\left(\sqrt{1+b} + \frac{J|t|}{\sqrt{1+b}}\right).
$$

- **Thermal time window:** For $|t| \le c\beta$, both terms stay $O_c(\sqrt{1+b})$ inside the parentheses. Setting $P = I$ recovers $X(t) = \sqrt{\sigma}$, connecting directly to the equilibrium purification. For multi-point probes, relative time differences must be controlled against the intervening thermal factors.
- **Open question (long-time slope):** Can the factor $(1+b)^{-1/2}$ multiplying $J|t|$ be improved to $(1+b)^{-\alpha}$? The [long-time counterexample](dynamics/LongTimeLower.tex) rules out any uniform $\alpha \gt 3/4$ (even allowing logarithmic factors), leaving $1/2 \le \alpha \le 3/4$ open.
- **Computing correlations on a chain:** The [deterministic algorithm](dynamics/Chain.tex) estimates regularized two-point functions and out-of-time-order correlators (OTOCs) to additive error $\varepsilon$ for $|t| \le c\beta$ in bit time at most $n \exp\left[O_c\left(1 + \sqrt{b}\log(2+b) + \log(n/\varepsilon)\right)\right]$. See also the [faster sparse construction](dynamics/SparseChain.tex).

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
I(A:A^c)_{\rho_t} \le S_R(\rho_t)
\le K_c \left[a\sqrt{1+b} + (ab)^{2/3}\right]\log(2+b).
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
| [Square-root area law](square-root.pdf) | Complex powers, mutual & conditional mutual information, and 1D lower examples | [square-root.tex](square-root.tex) |
| [Gibbs and metastable states](thermal-area-laws-proof-techniques.pdf) | Earlier log-loss bound, entanglement hierarchy, chain algorithm, and circuit lower bounds | [thermal-area-laws-proof-techniques.tex](thermal-area-laws-proof-techniques.tex) |
| [Exact negativity under the sitewise test](negativity-power.pdf) | Dependence on stationarity residual, cut area, and smaller volume | [negativity-power.tex](negativity-power.tex) |
| [Dynamical area laws](dynamics.pdf) | Regularized probes, local quenches, algorithms, and coherent bath records | [dynamics/main.tex](dynamics/main.tex) · [all 45 notes](dynamics/) |

**Building the PDFs:** Run `pdflatex` repeatedly on each standalone `.tex` file until cross-references stabilize. For `dynamics.pdf`, run `pdflatex main.tex` from inside `thermal-area-law/dynamics/`.

---

[← 2 · Mixing times](../mixing-times/README.md) · [Home](../README.md) · [Submit a check](notes/) · [Next: 4 · 2D Gibbs states →](../2d-gibbs/README.md)
