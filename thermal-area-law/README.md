# Thermal and dynamical area laws

[Home](../README.md) · [Main proof](square-root.pdf) · [LaTeX](square-root.tex) · [Dynamical area laws](#dynamical-area-laws) · [Dynamics PDF](dynamics.pdf) · [Research notes](notes/)

**How much information can cross a cut at low temperature?** The draft gives a bound proportional to the number of cut edges times the square root of inverse temperature, in units of the interaction strength. The results here are analytical drafts awaiting independent verification. No Lean verification of this theorem is included.

## The claim

Take a finite rectangular box in $\mathbb Z^D$ with local dimension at most $d$. Write $H=\sum_X h_X$ for a Hamiltonian with interaction range $R\ge 1$ and $\sup_x\sum_{X\ni x}\lVert h_X\rVert\le J$. Define

$$
\sigma=\frac{e^{-\beta H}}{\operatorname{Tr} e^{-\beta H}},
\qquad b=\beta J,\qquad g(b)=\min(b,\sqrt b).
$$

Let $a$ count nearest-neighbor edges crossing from $A$ to its complement. With natural logarithms, $I(A:B)=S(A)+S(B)-S(AB)$. [Theorem 1](square-root.tex#L49-L54) at equilibrium gives

$$
I(A:A^c)_\sigma\le K a g(b).
$$

Here $K$ depends only on $D,d,R$. In particular, on a chain with one cut edge, increasing $b$ from 100 to 400 doubles the upper bound. The bound is uniform in chain length.

**How sharp is the power?** [Theorem 3](square-root.tex#L68-L82) constructs chains with one cut edge and mutual information at least $c\sqrt b/\log^{3/2}(2+b)$ for large $b$. Removing the logarithmic loss in the first example remains open here.

## What follows from the proof

The key quantity is the sum $m=\sum_j s_j$ of the Schmidt coefficients of the normalized canonical purification $\operatorname{vec}(\sqrt{\sigma})$ across $AA':A^c(A^c)'$. [Proposition 1 at exponent one half](square-root.tex#L103-L119) bounds $\log m$ by $O(a g(b))$. The [positive block matrix argument](square-root.tex#L117-L136) bounds $I(A:A^c)_\sigma$ by $2\log m$.

### Entanglement across a cut

The reflected entropy $S_R$ is the entropy of the squared Schmidt coefficients. The canonical purification is an admissible choice for the entanglement of purification $E_P$. The Rényi entropy of order one half bounds the von Neumann entropy, hence

$$
E_P(\sigma)\le S_R(\sigma)\le 2\log m,
\qquad E_N(\sigma)=\log\lVert\sigma^{\Gamma_A}\rVert_1\le 2\log m.
$$

For the last inequality, the partial transpose of the pure projector across the doubled cut has trace norm $m^2$. Tracing out both copies contracts that norm. Thus the same square-root estimate bounds [exact logarithmic negativity](../2d-gibbs/README.md#what-logarithmic-negativity-measures) at equilibrium. See the [measure hierarchy](thermal-area-laws-proof-techniques.pdf#page=5) for squashed entanglement, entanglement of formation and related quantities. The [2D separation bound](../2d-gibbs/README.md#negativity-at-a-distance) asks what remains after tracing out a wide buffer.

### Tensor representations on a chain

Here is a direct consequence of the sharper Schmidt estimate. For $0\lt\varepsilon\lt 1$ on an $n$-site chain, the canonical purification admits a matrix product state (MPS) approximation of vector error at most $\varepsilon$ with bond dimension $D_{\rm pur}$ satisfying

$$
\log D_{\rm pur}=O\left(g(b)+\log(n/\varepsilon)\right).
$$

Indeed, sort each cut's coefficients in decreasing order and let $m_{\max}$ be the maximum Schmidt sum over the cuts. The tail after rank $k$ obeys

$$
\sum_{j\gt k}s_j^2\le s_{k+1}\sum_{j\gt k}s_j\le m_{\max}^2/k.
$$

Project onto the top $k$ left Schmidt vectors of the original state at each cut, starting at the rightmost cut. Later projections act on smaller prefixes, so they preserve each established rank bound. Telescoping the product of contractions bounds the vector error by $(n-1)m_{\max}/\sqrt k$. Normalizing at most doubles this error. Choose $k$ at least $(2nm_{\max}/\varepsilon)^2$ and use $\log m_{\max}=O(g(b))$. Tracing out the copies gives a positive matrix product operator (MPO) of bond at most $k^2$ and trace distance at most $\varepsilon$.

This is an existence argument. The [explicit deterministic construction, Theorem 1.4](thermal-area-laws-proof-techniques.pdf#page=4), has an extra logarithm in its temperature dependence. Its log bond dimension and log bit time are both bounded by

$$
O\left(\min(b,\sqrt b\log(2+b))+\log(n/\varepsilon)\right).
$$

### Circuit depth and approximate stationarity

- [The shuttle construction and Corollary 5.3](thermal-area-laws-proof-techniques.pdf#page=15) give a family requiring local circuit depth at least $c\sqrt b/\log^4(2+b)$ even at trace distance $0.20$, under the stated gate and wire bounds. This lower bound grows with inverse temperature. The [2D question](../2d-gibbs/README.md) instead fixes temperature and varies system size.
- [Theorem 1.2](thermal-area-laws-proof-techniques.pdf#page=3) treats states with small residual under each sitewise shifted-Metropolis generator. The error depends on the smaller volume. The [one-sided comparison](negativity-power.pdf) refines the residual bound for exact negativity on arbitrary cuts, conditional on the companion lemmas. A boundary-dependent loss remains.

## Dynamical area laws

**Does the square-root dependence survive time evolution?** The answer depends on what evolves and which systems we keep. The [dynamics manuscript](dynamics.pdf) collects 45 analytical notes with a linked contents page. The claims below await independent verification.

### A thermally regularized probe

Let $P$ act on a bounded number of sites with operator norm at most one. Place a Gibbs factor on either side of its Heisenberg evolution.

$$
P(t)=e^{itH}Pe^{-itH},
\qquad X(t)=\sigma^{1/4}P(t)\sigma^{1/4}.
$$

For one fixed cut, $D_\varepsilon(X)$ is the smallest number of product operators $L_j\otimes R_j$ whose sum approximates $X$ to **absolute** Hilbert–Schmidt error at most $\varepsilon$. The [arbitrary-time estimate, equation (2)](dynamics/ThermalWords.tex#L18-L34), gives

$$
\log D_\varepsilon(X(t))
\le K_\varepsilon a\log(2+b)
\left(\sqrt{1+b}+\frac{J|t|}{\sqrt{1+b}}\right).
$$

At times $|t|\le c\beta$ the two terms together cost at most $O_c(\sqrt{1+b})$ inside the parentheses. For $P=I$, the operator is exactly $\sqrt{\sigma}$, connecting this estimate to the equilibrium purification. For multiple probes the time differences must be controlled relative to the intervening thermal factors.

**Open question.** Can the factor $1/\sqrt{1+b}$ multiplying time be improved? The [long-time example](dynamics/LongTimeLower.tex) rules out a uniform replacement by $(1+b)^{-\alpha}$ with $\alpha\gt 3/4$, even allowing logarithmic factors. The gap between $1/2$ and $3/4$ remains.

**Computing correlations.** On a chain the [deterministic construction](dynamics/Chain.tex) estimates regularized two-point functions and out-of-time-order correlators to additive error $\varepsilon$ for $|t|\le c\beta$. Its bit time is at most $n\exp[O_c(1+\sqrt b\log(2+b)+\log(n/\varepsilon))]$. See also the [faster construction](dynamics/SparseChain.tex).

### A physical local quench

Apply a one-site unitary $U$ to the Gibbs state, then evolve under the same Hamiltonian.

$$
\rho_t=e^{-itH}U\sigma U^\dagger e^{itH}.
$$

For this mixed state the square-root bound can fail even at $t=\beta$ on a chain with one cut edge.

- [One family](dynamics/DirectionalLoading.tex) gives $I$, reflected entropy and logarithmic negativity all at least $c_\alpha b^\alpha$ for any chosen $1/2\lt\alpha\lt 5/9$. The interaction range is fixed separately for each exponent.
- [A second family](dynamics/NearLinear.tex) gives $E_N(\rho_t)\ge c b/\log(2+b)$. The argument uses a rare component and gives no comparable lower bound on mutual information.
- The [entropy upper bound](dynamics/QuenchUpper.tex) for a bounded-support quench at $|t|\le c\beta$ is

$$
I(A:A^c)_{\rho_t}\le S_R(\rho_t)
\le K_c\left[a\sqrt{1+b}+(ab)^{2/3}\right]\log(2+b).
$$

### A Gibbs sampler with coherent bath records

In the [Chen–Kastoryano–Gilyén (CKG) experiment](dynamics/CKG.tex) the physical Gibbs state stays stationary. Start with its canonical purification and retain each site's reference and coherent jump record on that site's side of the cut. The joint pure state $\Xi$ can acquire entanglement. Here $D_\varepsilon$ denotes approximate Schmidt rank in vector norm at fixed $0\lt\varepsilon\lt 1$.

| Rate convention at unit sampler time | Result for the joint state |
| --- | --- |
| [Bounded total rate](dynamics/CKG.tex), for example weight $1/n$ at each site | $\log D_\varepsilon(\Xi)=O_\varepsilon(a\sqrt{1+b}\log(2+b)+1)$ |
| [Unit weight at every site](dynamics/FourBins.tex) on a homogeneous critical Ising chain | A single cut requires $\log D_\varepsilon(\Xi)=\Omega_\varepsilon(b^{3/4})$ with $b$ proportional to chain length. |
| [Unit weights on a range-five chain](dynamics/LinkCounts.tex) | The same quantity can reach order $b/\log(2+b)$. The [two baths alone](dynamics/LinkSpins.tex) yield this order of Bell pairs. |

The [fixed-temperature area bound](dynamics/PatchBound.tex) survives at unit rates. The counterexamples concern its temperature dependence and the specified coherent record. [Compare the rate conventions](dynamics/RateQuestion.tex).

## Proof files

| Draft | What to check | Source |
| --- | --- | --- |
| [Square-root area law](square-root.pdf) | Complex powers, mutual information and lower examples | [TeX](square-root.tex) |
| [Gibbs and metastable states](thermal-area-laws-proof-techniques.pdf) | Earlier bound with a logarithmic loss, entanglement measures, chain algorithm and lower bounds | [TeX](thermal-area-laws-proof-techniques.tex) |
| [Exact negativity under the sitewise test](negativity-power.pdf) | Dependence on residual, area and smaller volume | [TeX](negativity-power.tex) |
| [Dynamical area laws](dynamics.pdf) | Regularized probes, quenches, algorithms and coherent bath records | [Main TeX](dynamics/main.tex) · [45 notes](dynamics/) |

Compile each standalone source with pdfLaTeX, repeating to resolve references. For the dynamics collection, run pdfLaTeX on the main file from its own directory. [Submit a check](notes/) of the ordered-time estimate, the tensor truncation argument or the remaining logarithmic gap.
