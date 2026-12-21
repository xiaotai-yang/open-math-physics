# 4 · Are All 2D Gibbs States Short-Range Entangled?

[Home](../README.md) · [Earlier summary (PDF)](summary.pdf) · [Restricted cases (PDF)](thermal-circuits.pdf) · [General interactions (PDF)](noncommuting.pdf) · [Sublinear gate diameter](thermal-sre/thermal-sre.pdf) · [Research notes](notes/)

At fixed positive temperature, **can every two-dimensional Gibbs state—including those of arbitrary noncommuting local Hamiltonians—be approximated by a classical mixture of shallow local unitary circuits?**

> [!NOTE]
> **December 21, 2026.** The [revised circuit paper](thermal-sre/nearest-neighbor/output/pdf/nearest-neighbor-gibbs.pdf) and its [thermal companion](thermal-sre/nearest-neighbor/output/pdf/starting-decomposition.pdf) give a proposed **unconditional** nearest-neighbor depth bound of $O(\log L/\log\log L)$ at fixed positive temperature and fixed global error. Both manuscripts await independent review.

---

## Latest drafts

[Theorem 1](thermal-sre/nearest-neighbor/statement.tex#L39-L54) allows arbitrary noncommuting interactions within the local model below. [Appendix H](thermal-sre/nearest-neighbor/thermal-words.tex) derives the weighted expansion. The companion supplies the local estimates for the starting decomposition, and [Appendix N](thermal-sre/nearest-neighbor/assembly.tex#L596-L619) completes the proof. See the [reading guide and numerical checks](thermal-sre/nearest-neighbor/). These circuit results have no Lean formalization.

The [classical sampling note](planar-sampling/) asks whether the full outcome string of a nonadaptive product measurement can be sampled efficiently. Both the general and gapped versions remain open.

## The precise question

### Physical setup
Take a periodic $L\times L$ square with fixed site dimension $q$. Each interaction $h_X$ is Hermitian and acts on the sites in $X$. Fix the range $R$, local strength bound $J$ and inverse temperature $0\le\beta\lt\infty$.

$$
\begin{aligned}
H &= \sum_X h_X, & \mathrm{diam}(X)&\le R,\\
\rho_{\beta,L}(H) &= \frac{e^{-\beta H}}{\mathrm{Tr}(e^{-\beta H})},
& \sup_x\sum_{X\ni x}\lVert h_X\rVert &\le J.
\end{aligned}
$$

**No extra assumptions** are placed on $H$—no spectral gap, symmetry, commutation, or correlation-decay hypothesis.

### Circuit model and depth

Start every branch in the same product state $\Omega$. Choose a circuit $U_z$ with probability $p_z$ and average its output over $z$.

$$
\begin{aligned}
\Omega &= \bigl(\lvert 0\rangle\langle 0\rvert\bigr)^{\otimes L^2},\\
\widetilde\rho &= \sum_z p_z U_z \Omega U_z^\dagger.
\end{aligned}
$$

The preparation depth $D_\varepsilon(\rho)$ is the smallest depth $h$ for which the average output satisfies

$$
\frac12\left\lVert \rho-\widetilde\rho \right\rVert_1 \le \varepsilon.
$$

- **Allowed:** up to $h$ layers of disjoint single-site and nearest-neighbor two-site unitaries acting on the original $L^2$ spins, plus unrestricted shared classical randomness $z$.
- **Disallowed:** ancillary registers, tracing out/discarding qubits, or postselection—every branch outputs a pure state on the original spins.
- **Error metric:** global trace distance measured **after averaging** over the classical randomness.

### Targets
**All-accuracy target.** Can we choose $K,k$ depending only on $(q,R,J,\beta)$ so that this bound holds for every $L\ge 2$ and $0\lt\varepsilon\lt 1/2$?

$$
\sup_H D_\varepsilon\bigl(\rho_{\beta,L}(H)\bigr)
\le K\left[\log\left(\frac{L}{\varepsilon}\right)\right]^k.
$$

**Scope of the new bound.** Let $E=\log(2L/\varepsilon)$. The proposed proof covers $E\le L^2/[1+\log(2+L)]^p$ for a sufficiently large fixed $p$, including every fixed inverse power of $L$ as the error. In particular, at fixed error the proposed depth is sublinear. The all-accuracy question above and a [single-exponential additive cost in inverse temperature](thermal-sre/nearest-neighbor/conclusion.tex#L84-L121) remain open.

---

## General interactions with gates of growing diameter

[Corollary 20 of the earlier draft](thermal-sre/thermal-sre.pdf#page=25) allows an arbitrary unitary on each support. For some fixed $d_*,C,\delta,c>0$ the proposed bound is

$$
\sup_H \inf_{\sigma\in\mathsf U_{d_*,\,C L^{1-\delta}}}
\frac12 \left\|\rho_{\beta,L}(H)-\sigma\right\|_1 \le C L^{-c}.
$$

Here $\mathsf U_{d,w}$ consists of mixtures of outputs of $d$ layers of unitaries on the physical spins, with disjoint supports of diameter at most $w$ per layer. No ancillas or discards appear in the final circuits. The argument applies to the full state and uses estimates from the [noncommuting manuscript](noncommuting/). See the [proof guide](thermal-sre/README.md) for the dependencies and the error budget.

The [puncture manuscript](thermal-sre/punctures/gibbs-polylog-width.pdf) proposes the stronger gate-diameter bound $C[\log(L/\varepsilon)]^D$ at global trace distance $\varepsilon$ using three layers. See [the argument and checks](thermal-sre/punctures/) and the [counterexample to the earlier composition conjecture](thermal-sre/punctures/quantum-history-obstruction.pdf). The circuit model here allows arbitrary gates on bounded-diameter supports.

The [continuation on gate radii](thermal-sre/radius/) gives product estimates for mixed states at polylogarithmic separation and a conditional information bound for a full physical band of subpolynomial width. [The grid step](thermal-sre/radius/radius.pdf#page=152) still requires control after discarding the face spins. The [quantum history note](thermal-sre/history/) records a binary-test bound and the conjecture used for the earlier conditional estimates.

---

## What the drafts establish in restricted cases

[Theorem 1](thermal-circuits.pdf#page=1) gives exact decompositions with depth independent of system size under the [stated assumptions](thermal-circuits/front.tex#L35-L65) for two classes.

- Almost-commuting Hamiltonians
- Weak noncommuting perturbations of commuting Hamiltonians

---

## Where the attempted proofs stopped

These are earlier approaches. The [revised proof](thermal-sre/nearest-neighbor/README.md#how-the-two-proofs-fit-together) uses a different construction.

For commuting Hamiltonians, Gibbs operators factor cleanly into local pieces. For general **noncommuting** Hamiltonians, cutting a region couples its interior to the boundary through noncommuting terms, and four natural strategies each hit a distinct missing step in the [general draft](noncommuting.pdf):

| Attempted approach | Progress in the general draft | Missing step |
| --- | --- | --- |
| **Recover a region from a buffer** | [Theorem 46, p. 93](noncommuting/linear.tex) bounds conditional mutual information for a full partition. | The [checkerboard construction](thermal-sre/channel.tex) uses correlated marginals at sublinear diameter. Reducing the diameter further requires controlling many more corners. |
| **Measure a thin grid and reverse** | [Theorem 124, p. 276](noncommuting/conditionalcost.tex) reduces preparation to a joint pure state on $O(L^2/E)$ unmeasured sites, with $E = \log(L/\varepsilon)$. | Preparing that conditional joint state is still open: couplings to the measured grid spins can correlate distant rectangles. |
| **Convert channels into unitary branches** | [Theorem 125, p. 279](noncommuting/channelconvert.tex) converts a bounded-storage channel preparation into layers of block unitaries. | The [new channel preparation](thermal-sre/channel.tex) supplies the input at sublinear diameter. That construction alone gives no nearest-neighbor depth estimate. |
| **One layer of disjoint thermal filters** | [Theorem 131, p. 290](noncommuting/finefilters.tex) confines the remaining filters to small cells. | Inputs can cross cell boundaries; normalizing a filtered branch is a global operation whose success probability can incur a volume cost, and the input depth bound exceeds polylogarithmic. |

- **An obstruction to a natural shortcut:** [Theorem 133, p. 299](noncommuting/obstruction.tex) constructs full-rank states out of two layers of bounded, invertible local factors where two regions at distance $\Theta(L)$ can still decode a Bell pair. Thus **local invertibility alone cannot rule out long-range entanglement** (though the same draft shows these obstructive states stay a positive trace distance away from the Gibbs family).
- **A concrete next sub-question:** In the [grid reduction](noncommuting/beyond.tex), can one prepare the conditional states on the unmeasured sites to small **mean** trace distance over the measurement outcomes? If outcome $x$ (occurring with probability $p_x$) has conditional error $\delta_x$, applying the same reversal unitaries adds at most $\sum_x p_x \delta_x$ to the global error by convexity and unitary invariance—allowing rare bad outcomes, though every kept branch must still respect the depth budget.

---

## Negativity at a distance

Let $A, C$ be disjoint regions separated by distance $r = \mathrm{dist}(A, C)$, let $\rho_{AC}$ be the reduced Gibbs state after tracing out everything else, and write $\Gamma_C$ for the partial transpose on $C$. Whereas the [thermal area law](../thermal-area-law/README.md) bounds correlations across an adjacent cut, here we ask whether **quantum entanglement survives between separated regions**, even when their boundaries are arbitrarily long.

### What logarithmic negativity measures

In a product basis, partial transpose swaps the two indices of $C$ and leaves both indices of $A$ fixed.

$$
\langle i,\mu\mid\rho_{AC}^{\Gamma_C}\mid j,\nu\rangle
= \langle i,\nu\mid\rho_{AC}\mid j,\mu\rangle.
$$

The matrix $\rho_{AC}^{\Gamma_C}$ is Hermitian with trace one. Its trace norm is the sum of the absolute values of its eigenvalues $\lambda_j$. The **negativity** $\mathcal N$ counts the total magnitude of the negative eigenvalues.

$$
\mathcal N(A:C)=\sum_{\lambda_j\lt 0}\lvert\lambda_j\rvert.
$$

The **logarithmic negativity** is

$$
\begin{aligned}
E_N(A:C)
&= \ln\left\lVert\rho_{AC}^{\Gamma_C}\right\rVert_1\\
&= \ln\bigl(1+2\mathcal N(A:C)\bigr).
\end{aligned}
$$

We use natural logarithms. [Vidal and Werner, equations (1)–(2)](https://arxiv.org/abs/quant-ph/0102117) use base two.

**Example.** A Bell pair and a classical mixture can give the same outcomes in the computational basis.

$$
\begin{aligned}
\lvert\Phi^+\rangle
&= \frac{\lvert00\rangle+\lvert11\rangle}{\sqrt 2},\\
\rho_{\mathrm{mix}}
&= \frac{\lvert00\rangle\langle00\rvert+\lvert11\rangle\langle11\rvert}{2}.
\end{aligned}
$$

| State | Eigenvalues after partial transpose | $E_N$ |
| --- | --- | --- |
| Bell pair | $\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, -\tfrac{1}{2}$ | $\ln 2$ |
| Classical mixture | $\tfrac{1}{2}, \tfrac{1}{2}, 0, 0$ | $0$ |

**What the test certifies.** Partial transpose preserves positivity for every separable state, so $E_N\gt 0$ certifies entanglement. A zero result guarantees only a positive partial transpose (PPT). [PPT-entangled states exist](https://arxiv.org/abs/quant-ph/9703004).

### The separation bound

At fixed $(q, R, \beta J)$, the general draft proves three progressively stronger separation estimates depending on the geometry of $A$ and $C$:

#### 1. Shape-independent logarithmic negativity decay

[Theorem 108, p. 249, eq. (434)](noncommuting.pdf#page=249) applies to arbitrary shapes of $A$ and $C$. Once the separation satisfies $r\ge K\log^2(2L)$, the draft gives

$$
E_N(A:C)\le K e^{-c\sqrt r}.
$$

In particular, for any fixed $M \gt 0$, separation $K_M \log^2(L/\varepsilon)$ makes $E_N(A:C) \le (\varepsilon/L)^M$. The proof establishes a stronger trace-norm comparison against an actual density matrix $\nu_{A\bar C}$ (the marginal on $A$ and the purifying copy of $C$ in the canonical purification):

$$
\left\lVert \rho_{AC}^{\Gamma_C} - \nu_{A\bar C} \right\rVert_1 \le K e^{-c\sqrt{r}}.
$$

Since $\nu_{A\bar C}$ is a state, the triangle inequality and $\log(1+x) \le x$ yield the negativity bound. An earlier bound, [Theorem 105](noncommuting/crossnorm.tex), placed the partial transpose on $\nu$ instead. Because partial transposition can enlarge trace norm, moving it requires the separate proof of [Theorem 108](noncommuting/thermalpt.tex).

#### 2. PPT-bounded tests at linear perimeter

[Theorem 100, p. 233](noncommuting/pptgroups.tex) shows that when the smaller perimeter is $O(r)$, $\rho_{AC}$ is exponentially close to a separable state (with the same marginals on $A$ and $C$) against all tests bounded in operator norm both before and after partial transpose.

#### 3. Full trace-norm separability at quadratic perimeter

[Theorem 119, p. 264](noncommuting/quadratic.tex#L11-L38) gives constants $a_0, c, K \gt 0$ such that whenever the smaller perimeter satisfies

$$
\min\bigl(\lvert\partial A\rvert,\lvert\partial C\rvert\bigr)\le a_0 r^2,
$$

there is a separable state $\gamma_{AC}$ with the same two marginals satisfying

$$
\lVert \rho_{AC} - \gamma_{AC} \rVert_1 \le K e^{-cr}.
$$

This controls all bounded measurements on $A \cup C$, though a global circuit ensemble must also prepare the buffer spins and control branch depth.

### Why negativity alone does not control circuit depth

If a state admits an exact mixture of pure circuits of depth $h$, then whenever $r \gt 2h$ the backward light cones of $A$ and $C$ are disjoint: every branch has a product marginal on $A \cup C$, so the averaged marginal $\rho_{AC}$ is separable (or within trace distance $\varepsilon$ of separable at global error $\varepsilon$). Going in reverse—from small negativity to a global shallow-circuit decomposition—does not follow automatically.

**Sanity check.** Consider the pure GHZ state

$$
\lvert\mathrm{GHZ}\rangle =
\frac{\lvert 0\cdots 0\rangle + \lvert 1\cdots 1\rangle}{\sqrt 2}.
$$

Tracing out even a single spin leaves a classical mixture on the rest, so *every* separated pair of regions has $E_N = 0$. Yet an exact pure-state decomposition of a pure projector must put that same vector in every branch, and its long-range correlations force linear circuit depth by the light-cone bound. *(The pure GHZ state lies outside the finite-temperature Gibbs family, but cleanly illustrates why vanishing negativity at a distance alone cannot imply shallow global preparation.)*

---

## Proof files

| Manuscript | Length / PDF | LaTeX source |
| --- | --- | --- |
| Nearest-neighbor preparation of two-dimensional Gibbs states | [147 pages (PDF)](thermal-sre/nearest-neighbor/output/pdf/nearest-neighbor-gibbs.pdf) | [main.tex](thermal-sre/nearest-neighbor/main.tex) · [Proof guide](thermal-sre/nearest-neighbor/) |
| A starting decomposition on the square lattice | [41 pages (PDF)](thermal-sre/nearest-neighbor/output/pdf/starting-decomposition.pdf) | [thermal.tex](thermal-sre/nearest-neighbor/thermal/thermal.tex) |
| Earlier summary of results and questions | [2 pages (PDF)](summary.pdf) | [summary.tex](summary.tex) |
| Local circuit decompositions of two-dimensional thermal states | [20 pages (PDF)](thermal-circuits.pdf) | [main.tex](thermal-circuits/main.tex) · [all sections](thermal-circuits/) |
| Local recovery and preparation bounds in two-dimensional Gibbs states | [305 pages (PDF)](noncommuting.pdf) | [main.tex](noncommuting/main.tex) · [all sections](noncommuting/) |
| Constant layers of sublinear-diameter unitaries for two-dimensional Gibbs states | [26 pages (PDF)](thermal-sre/thermal-sre.pdf) | [main.tex](thermal-sre/main.tex) · [proof guide](thermal-sre/) |

Run `bash build.sh` in [nearest-neighbor](thermal-sre/nearest-neighbor/) to rebuild the revised paper and its companion. For the older papers, run pdfLaTeX on the linked entry file until cross-references stabilize.

---

[← 3 · Thermal area laws](../thermal-area-law/README.md) · [Home](../README.md) · [Submit a check or alternative argument](notes/)
