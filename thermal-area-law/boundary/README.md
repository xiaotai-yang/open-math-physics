# Thermal separability with a boundary prefactor

**20 December 2026 · Analytical proof draft for independent review**

[Proof PDF, 14 pages](output/pdf/volume.pdf) · [Short proof guide](proof.md) · [TeX source](tex/volume.tex) · [Where the arguments come from](connections.md) · [Review notes](review.md)

## Integrated area-laws manuscript

[Full paper, 39 pages](../joint/join-area-laws-revised-lean.pdf) · [TeX](../joint/join-area-laws-revised-lean.tex) · [Bibliography](../joint/joint-area-laws.bib)

The [all-temperature theorem](../joint/join-area-laws-revised-lean.pdf#page=4) is Theorem 4. [Section 7](../joint/join-area-laws-revised-lean.pdf#page=18) assembles the proof. The two gaps are shown on page 20 and the recovery cuts on page 30. The paper reuses the finite-time Poisson and real-time estimates, treats the variational problem by adding identity columns and proves both the exact high-temperature cutoff and necessity of a linear low-temperature length in Appendix E. The new arguments are analytical and await independent review. See the [Lean proof map](../joint/lean/) and [separability statements](../thermal-separability/).

The standalone note below uses the equivalent inner-site convention for the boundary. The combined paper uses crossing edges throughout. The 52 original bibliography entries were reconstructed from the supplied PDF and checked against it.

## All temperatures

Let $\rho=e^{-\beta H}/\operatorname{Tr}e^{-\beta H}$ in a finite rectangular box in $\mathbb Z^D$. The site dimensions are at most $d$, the interaction range is at most $R$ and the sum of interaction norms at any site is at most $J$. Set $b=\beta J$, $r=\operatorname{dist}(A,C)$ and $a=\min(|\partial A|,|\partial C|)$. The inner boundary counts sites with a neighbor in the complement inside the box.

The proposed estimate in [Eq. (1)](output/pdf/volume.pdf#page=1) is

$$
\boxed{\displaystyle
\min_{\substack{\gamma\in\operatorname{SEP}(A:C)\\ \gamma_A=\rho_A,\ \gamma_C=\rho_C}}
\|\rho_{AC}-\gamma\|_1
\le \min\!\left\{2,\ K\sqrt a\left(\frac{b}{1+b}\right)^{cr}\right\}.}
$$

The norm is unhalved. Both marginals are exact. The constants depend only on $D,d,R$. No spectral gap, translation invariance or decay of ordinary correlations is assumed.

* For $b\ge1$ the decay length is of order $b$. At fixed small error the sufficient separation has order $b(1+\log a)$. The examples in the [December 18 draft](../thermal-separation/output/pdf/thermal-separation.pdf), Theorems 2 and 10, reach the two scales. The square root is a normalization since one can exchange fixed powers of $a$ for constants in the exponential rate.
* For $0<b\le1$ the rate is $c\log(1+1/b)$. In fact the distance is zero for $0\le b\le [2e\,k(4d)^k]^{-1}$ if every term involves at most $k$ sites. [Page 14](output/pdf/volume.pdf#page=14) proves this sufficient threshold. The Bell-state example on page 1 explains why the entire interval through $b=1$ cannot have an exact separability guarantee.

## Reading the proof

| Pages | Step |
| --- | --- |
| [2–3](output/pdf/volume.pdf#page=2) | A repeated test gives a separable approximation in the PPT measurement norm with error at most a constant times the cube root of the increase in mutual information. |
| [3–5](output/pdf/volume.pdf#page=3) | Two boundary values of one analytic function compare the canonical purifications at time zero. Equation (9) holds for general faithful tripartite states. |
| [5–6](output/pdf/volume.pdf#page=5) | A geometric dichotomy leaves a strip with controlled intermediate cuts or a small end. The latter uses a direct contour integral and a test filter. |
| [6–8](output/pdf/volume.pdf#page=6) | A real-power estimate on nested cuts yields $I(A:G\mid B)\le Kbp/(1+l)$ for a strip with front sizes at most $p$ and buffer length $l$. |
| [8–11](output/pdf/volume.pdf#page=8) | Two interior cuts and a single frequency threshold give exponential recovery of the canonical purification. |
| [11–13](output/pdf/volume.pdf#page=11) | Two lists of outputs, three stationary resets and a signed comparison give the unrestricted trace bound. |
| [14](output/pdf/volume.pdf#page=14) | A positive product expansion proves the exact high-temperature endpoint. |

## KMS comparison

For a partition $A,B,G$ let $N=AB$, $a=\min(|\partial A|,|\partial G|)$, $l=\operatorname{dist}(A,G)$, $\tau=|\sqrt\rho\rangle\langle\sqrt\rho|$ and $\tau^0=|\sqrt{\rho_N}\rangle\langle\sqrt{\rho_N}|$. For $b\ge1$, [Eq. (11)](output/pdf/volume.pdf#page=5), proved through page 11, states

$$
\|\tau_{A\bar N}-\tau^0_{A\bar N}\|_1
\le\min\{2,K\sqrt a\,e^{-cl/b}\}.
$$

For any contraction $X$ on $A$, replacing $\rho$ by $\rho_N$ increases $\operatorname{Tr}\sqrt\rho\,X^\dagger\sqrt\rho\,X$ by at most this amount. This bounds sensitivity to restriction and permits long-range classical correlations.

## Versions

The shorter proof replaces that exposition in the same TeX file. [The earlier XX-chain argument](tex/thermal-length.tex) is unchanged.

The main source compiled with the desktop LaTeX compiler and pdfLaTeX. The proof has been checked internally and still merits independent mathematical review. The notebook includes no numerical tests of the claim.
