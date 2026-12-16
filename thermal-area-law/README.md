# Thermal mutual information and the square-root law

[Home](../README.md) · [Main proof](square-root.pdf) · [LaTeX](square-root.tex) · [Research notes](notes/)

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

**Away from equilibrium.** For every state $\rho$, the same argument gives

$$
I(A:A^c)_\rho\le D(\rho\Vert\sigma)+K a g(b).
$$

The relative entropy is the excess dimensionless free energy. Thus any information above the thermal bound costs at least that much excess free energy. The coefficient one is sharp. Extending the two far ends of a chain with uncoupled spins paired into Bell states across the cut increases both quantities by $2\log 2$ per pair while the Gibbs state of the new spins is maximally mixed.

**Across a buffer.** For a partition of the entire box into $A,B,C$, put $r=\operatorname{dist}(A,C)$. [Theorem 2](square-root.tex#L56-L63) gives, for $b\gt 0$,

$$
I(A:C\mid B)_\rho\le D(\rho\Vert\sigma)
+M a g(b)\left(\frac{b}{1+b}\right)^{c\max(0,r-R)}.
$$

At equilibrium the correction decays on a length scale of order $b$ at low temperature. This is a statement about conditioning on the entire buffer. Ordinary correlations can persist over longer distances.

**How sharp is the power?** [Theorem 3](square-root.tex#L68-L82) constructs chains with one cut edge and mutual information at least $c\sqrt b/\log^{3/2}(2+b)$ for large $b$. A different chain tests the decay length. Removing the logarithmic loss in the first example remains open here.

## What follows from the proof

The key quantity is the sum $m=\sum_j s_j$ of the Schmidt coefficients of the normalized canonical purification $\operatorname{vec}(\sqrt{\sigma})$ across $AA':A^c(A^c)'$. [Proposition 1 at exponent one half](square-root.tex#L103-L119) bounds $\log m$ by $O(a g(b))$. The [positive block matrix argument](square-root.tex#L117-L136) bounds $I_\rho-D(\rho\Vert\sigma)$ by $2\log m$.

### Entanglement across a cut

The reflected entropy $S_R$ is the entropy of the squared Schmidt coefficients. The canonical purification is an admissible choice for the entanglement of purification $E_P$. The Rényi entropy of order one half bounds the von Neumann entropy, hence

$$
E_P(\sigma)\le S_R(\sigma)\le 2\log m,
\qquad E_N(\sigma)=\log\lVert\sigma^{\Gamma_A}\rVert_1\le 2\log m.
$$

For the last inequality, the partial transpose of the pure projector across the doubled cut has trace norm $m^2$. Tracing out both copies contracts that norm. Thus the same square-root estimate bounds **exact logarithmic negativity** at equilibrium. See the [measure hierarchy](thermal-area-laws-proof-techniques.pdf#page=5) for squashed entanglement, entanglement of formation and related quantities. The [2D separation bound](../2d-gibbs/README.md#negativity-at-a-distance) asks what remains after tracing out a wide buffer.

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
- [Theorem 1.2](thermal-area-laws-proof-techniques.pdf#page=3) treats states with small residual under each sitewise shifted-Metropolis generator. The error depends on the smaller volume. The [one-sided comparison](negativity-power.pdf) refines the residual bound for exact negativity on arbitrary cuts, conditional on the companion lemmas. A boundary-dependent loss remains. Such residuals and the excess free energy above are different hypotheses.

## Proof files

| Draft | What to check | Source |
| --- | --- | --- |
| [Square-root area laws with excess free energy](square-root.pdf) | Complex powers, mutual information, conditional information and lower examples | [TeX](square-root.tex) |
| [Gibbs and metastable states](thermal-area-laws-proof-techniques.pdf) | Earlier bound with a logarithmic loss, entanglement measures, chain algorithm and lower bounds | [TeX](thermal-area-laws-proof-techniques.tex) |
| [Exact negativity under the sitewise test](negativity-power.pdf) | Dependence on residual, area and smaller volume | [TeX](negativity-power.tex) |

Compile each standalone source with pdfLaTeX, repeating to resolve references. [Submit a check](notes/) of the ordered-time estimate, the tensor truncation argument or the remaining logarithmic gap.
