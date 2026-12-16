# 4 · Are All 2D Gibbs States Short-Range Entangled?

[Home](../README.md) · [Restricted cases (PDF)](thermal-circuits.pdf) · [General interactions (PDF)](noncommuting.pdf) · [Research notes](notes/)

At fixed positive temperature, **can every two-dimensional Gibbs state—including those of arbitrary noncommuting local Hamiltonians—be approximated by a classical mixture of shallow local unitary circuits?**

> [!NOTE]
> **Status — Open in this project.** The manuscripts here establish exact size-independent depth decompositions for restricted (commuting and near-commuting) classes, prove strong entanglement-at-a-distance bounds for general noncommuting Hamiltonians, and identify an obstruction to a natural shortcut. Global shallow circuit preparation for arbitrary noncommuting 2D interactions remains open. All drafts await independent verification (there is no Lean formalization here).

---

## The precise question

### Physical setup
Take an $L \times L$ periodic square torus with fixed local site dimension $q$. Allow **any** local Hamiltonian $H = \sum_X h_X$ with Hermitian terms of diameter at most $R$ and local interaction strength $\sup_x \sum_{X \ni x} \lVert h_X \rVert \le J$. Fix $q, R, J$, and $0 \le \beta \lt \infty$.

**No extra assumptions** are placed on $H$—no spectral gap, symmetry, commutation, or correlation-decay hypothesis.

### Circuit model and depth $D_\varepsilon(\rho)$
Let $D_\varepsilon(\rho)$ be the minimum circuit depth $h$ for which there exists a probability distribution $\{p_z\}$ over circuits $\{U_z\}$ such that

$$
\frac{1}{2}\left\lVert \rho - \sum_z p_z U_z \Omega U_z^\dagger \right\rVert_1 \le \varepsilon,
\qquad
\Omega = (|0\rangle\langle 0|)^{\otimes L^2}.
$$

What is allowed and disallowed:
- **Allowed:** up to $h$ layers of disjoint single-site and nearest-neighbor two-site unitaries acting on the original $L^2$ spins, plus unrestricted shared classical randomness $z$.
- **Disallowed:** ancillary registers, tracing out/discarding qubits, or postselection—every branch outputs a pure state on the original spins.
- **Error metric:** global trace distance measured **after averaging** over the classical randomness.

### Targets
**Main target (polylogarithmic depth).** Do there exist constants $K, k$ depending only on $(q, R, J, \beta)$ such that for all $L \ge 2$ and $0 \lt \varepsilon \lt 1/2$,

$$
\sup_H D_\varepsilon\left(\frac{e^{-\beta H}}{\operatorname{Tr} e^{-\beta H}}\right)
\le K\left[\log(L/\varepsilon)\right]^k\ ?
$$

**Weaker target (sublinear depth).** At fixed accuracy $\varepsilon$, can one at least show that the supremum is $o(L)$? *(Note: bounds on quasi-local Hamiltonian evolution time or on gates acting on whole blocks do not automatically give nearest-neighbor depth without a separate compilation argument.)*

---

## What the drafts establish in restricted cases

| Class of 2D Hamiltonians | Drafted depth bound | Reference & remarks |
| --- | --- | --- |
| **Classical (diagonal in a product basis)** | Exact depth $D_0 = 1$ | Sample a classical spin configuration from the Gibbs distribution and apply one layer of on-site rotations. Long-range classical correlations coexist with depth $1$. |
| **Commuting, small pairwise commutators, or weak noncommuting perturbations** | Exact depth $D_0$ independent of $L$ | [Theorem 1, p. 1](thermal-circuits.pdf#page=1) & [hypotheses](thermal-circuits/front.tex). Depth is doubly exponential in $1 + \beta J$ in general, and singly exponential for the commuting Pauli class. |
| **Commuting toric-code family (temperature scaling)** | Worst-case depth over $L$ grows exponentially as $\beta \to \infty$ | [Theorem 10, p. 14](thermal-circuits.pdf#page=14). Explains why $\beta$ must be held fixed; leaves the fixed-temperature question open. |

---

## Where the attempted proofs stopped

For commuting Hamiltonians, Gibbs operators factor cleanly into local pieces. For general **noncommuting** Hamiltonians, cutting a region couples its interior to the boundary through noncommuting terms, and four natural strategies each hit a distinct missing step in the [general draft](noncommuting.pdf):

| Attempted approach | Progress in the general draft | Missing step |
| --- | --- | --- |
| **Recover a region from a buffer** | [Theorem 46, p. 93](noncommuting/linear.tex) bounds conditional mutual information for a full partition. | The recovery channel acts on the entire buffer starting from a correlated marginal. How do we prepare that marginal and realize recovery using shallow pure branches? |
| **Measure a thin grid and reverse** | [Theorem 124, p. 276](noncommuting/conditionalcost.tex) reduces preparation to a joint pure state on $O(L^2/E)$ unmeasured sites, with $E = \log(L/\varepsilon)$. | Preparing that conditional joint state is still open: couplings to the measured grid spins can correlate distant rectangles. |
| **Convert channels into unitary branches** | [Theorem 125, p. 279](noncommuting/channelconvert.tex) converts a bounded-storage channel preparation into layers of block unitaries. | Assumes a channel preparation exists, and even a logarithmic-diameter block unitary can be costly to synthesize from nearest-neighbor two-site gates. |
| **One layer of disjoint thermal filters** | [Theorem 131, p. 290](noncommuting/finefilters.tex) confines the remaining filters to small cells. | Inputs can cross cell boundaries; normalizing a filtered branch is a global operation whose success probability can incur a volume cost, and the input depth bound exceeds polylogarithmic. |

- **An obstruction to a natural shortcut:** [Theorem 133, p. 299](noncommuting/obstruction.tex) constructs full-rank states out of two layers of bounded, invertible local factors where two regions at distance $\Theta(L)$ can still decode a Bell pair. Thus **local invertibility alone cannot rule out long-range entanglement** (though the same draft shows these obstructive states stay a positive trace distance away from the Gibbs family).
- **A concrete next sub-question:** In the [grid reduction](noncommuting/beyond.tex), can one prepare the conditional states on the unmeasured sites to small **mean** trace distance over the measurement outcomes? If outcome $x$ (occurring with probability $p_x$) has conditional error $\delta_x$, applying the same reversal unitaries adds at most $\sum_x p_x \delta_x$ to the global error by convexity and unitary invariance—allowing rare bad outcomes, though every kept branch must still respect the depth budget.

---

## Negativity at a distance

Let $A, C$ be disjoint regions separated by distance $r = \operatorname{dist}(A, C)$, let $\rho_{AC}$ be the reduced Gibbs state after tracing out everything else, and write $\Gamma_C$ for the partial transpose on $C$. Whereas the [thermal area law](../thermal-area-law/README.md) bounds correlations across an adjacent cut, here we ask whether **quantum entanglement survives between separated regions**, even when their boundaries are arbitrarily long.

### What logarithmic negativity measures

After tracing out all sites outside $A \cup C$, partial transposition on $C$ swaps the two $C$ indices in a product basis while leaving the $A$ indices fixed:

$$
\langle i,\mu \vert \rho_{AC}^{\Gamma_C} \vert j,\nu \rangle
= \langle i,\nu \vert \rho_{AC} \vert j,\mu \rangle.
$$

The resulting matrix $\rho_{AC}^{\Gamma_C}$ is Hermitian with trace $1$, but can have negative eigenvalues $\lambda_j \lt 0$. Its **logarithmic negativity** is

$$
E_N(A:C) = \ln\lVert \rho_{AC}^{\Gamma_C} \rVert_1
= \ln\left(1 + 2\sum_{\lambda_j \lt 0} |\lambda_j|\right),
$$

where the trace norm is the sum of absolute eigenvalues and $\mathcal{N} = \sum_{\lambda_j \lt 0} |\lambda_j|$ is the ordinary negativity ($E_N = \ln(1 + 2\mathcal{N})$). We use natural logarithms ([Vidal and Werner, eqs. (1)–(2)](https://arxiv.org/abs/quant-ph/0102117) use base $2$).

- **Example (Bell pair vs. classical mixture):** For the Bell state $(|00\rangle + |11\rangle)/\sqrt{2}$, the eigenvalues of $\rho^{\Gamma_C}$ are $(1/2, 1/2, 1/2, -1/2)$, giving $E_N = \ln 2$. By contrast, the classical 50/50 mixture of $|00\rangle\langle 00|$ and $|11\rangle\langle 11|$ has identical computational-basis correlations, yet $\rho^{\Gamma_C} \succeq 0$ and $E_N = 0$.
- **What $E_N$ does and doesn't certify:** Every separable state satisfies $\rho^{\Gamma_C} \succeq 0$ (transposing one factor of each product state preserves positivity), so $E_N \gt 0$ certifies entanglement. However, $E_N = 0$ only guarantees positive partial transpose (PPT)—[PPT-entangled states exist](https://arxiv.org/abs/quant-ph/9703004).

### The separation bound

At fixed $(q, R, \beta J)$, the general draft proves three progressively stronger separation estimates depending on the geometry of $A$ and $C$:

#### 1. Shape-independent logarithmic negativity decay

[Theorem 108, p. 249, eq. (434)](noncommuting.pdf#page=249) holds for *arbitrary* shapes of $A$ and $C$:

$$
r \ge K\log^2(2L)
\quad\Longrightarrow\quad
E_N(A:C) = \log\lVert\rho_{AC}^{\Gamma_C}\rVert_1 \le K e^{-c\sqrt{r}}.
$$

In particular, for any fixed $M \gt 0$, separation $K_M \log^2(L/\varepsilon)$ makes $E_N(A:C) \le (\varepsilon/L)^M$. The proof establishes a stronger trace-norm comparison against an actual density matrix $\nu_{A\bar C}$ (the marginal on $A$ and the purifying copy of $C$ in the canonical purification):

$$
\left\lVert \rho_{AC}^{\Gamma_C} - \nu_{A\bar C} \right\rVert_1 \le K e^{-c\sqrt{r}}.
$$

Since $\nu_{A\bar C}$ is a state, the triangle inequality and $\log(1+x) \le x$ yield the negativity bound. *(An earlier bound, [Theorem 105](noncommuting/crossnorm.tex), placed the partial transpose on $\nu$ instead; because partial transposition can enlarge trace norm, moving it requires the separate proof of [Theorem 108](noncommuting/thermalpt.tex).)*

#### 2. PPT-bounded tests at linear perimeter

[Theorem 100, p. 233](noncommuting/pptgroups.tex) shows that when the smaller perimeter is $O(r)$, $\rho_{AC}$ is exponentially close to a separable state (with the same marginals on $A$ and $C$) against all tests bounded in operator norm both before and after partial transpose.

#### 3. Full trace-norm separability at quadratic perimeter

[Theorem 119, p. 264](noncommuting/quadratic.tex#L11-L38) gives constants $a_0, c, K \gt 0$ such that whenever $\min(|\partial A|, |\partial C|) \le a_0 r^2$, there is a separable state $\gamma_{AC}$ with the same two marginals satisfying

$$
\lVert \rho_{AC} - \gamma_{AC} \rVert_1 \le K e^{-cr}.
$$

This controls all bounded measurements on $A \cup C$, though a global circuit ensemble must also prepare the buffer spins and control branch depth.

### Why this leaves the circuit question open

If a state admits an exact depth-$h$ pure-circuit mixture, then whenever $r \gt 2h$ the backward light cones of $A$ and $C$ are disjoint: every branch has a product marginal on $A \cup C$, so the averaged marginal $\rho_{AC}$ is separable (or within trace distance $\varepsilon$ of separable at global error $\varepsilon$). Going in reverse—from small negativity to a global shallow-circuit decomposition—does not follow automatically.

**Sanity check (the pure GHZ state):** For $(|0\cdots 0\rangle + |1\cdots 1\rangle)/\sqrt{2}$, tracing out even a single spin leaves a classical mixture on the rest, so *every* separated pair of regions has $E_N = 0$. Yet an exact pure-state decomposition of a pure projector must put that same vector in every branch, and its long-range correlations force linear circuit depth by the light-cone bound. *(The pure GHZ state lies outside the finite-temperature Gibbs family, but cleanly illustrates why vanishing negativity at a distance alone cannot imply shallow global preparation.)*

---

## Proof files

| Manuscript | Length / PDF | LaTeX source |
| --- | --- | --- |
| Local circuit decompositions of two-dimensional thermal states | [20 pages (PDF)](thermal-circuits.pdf) | [main.tex](thermal-circuits/main.tex) · [all sections](thermal-circuits/) |
| Local recovery and preparation bounds in two-dimensional Gibbs states | [305 pages (PDF)](noncommuting.pdf) | [main.tex](noncommuting/main.tex) · [all sections](noncommuting/) |

**Building the PDFs:** Run `pdflatex main.tex` from inside each manuscript's directory, repeating until cross-references stabilize.

---

[← 3 · Thermal area laws](../thermal-area-law/README.md) · [Home](../README.md) · [Submit a check or alternative argument](notes/)
