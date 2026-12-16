# 2 · Mixing times by model

[Home](../README.md) · [Open questions](../README.md#mixing-times-by-model) · [Download the linked table](Mixing-by-model-table.pdf) · [Table and model definitions](Mixing-by-model.pdf) · [Community notes](notes/) · [Contribute](../CONTRIBUTING.md)

These analytical drafts await independent review. Each row links to its proof and available source. **Test** gives a sufficient condition for an open upper bound. **Premise** points to the extra hypothesis needed for a lower bound. A PDF without a source link is an earlier manuscript available here only as a PDF.

Write $T=t_{\mathrm{mix}}(1/4)$ for worst-case trace-distance mixing time and $N=L^d$ for the number of spins. The continuous-time Chen–Kastoryano–Gilyén sampler uses shifted Metropolis acceptance with each of the three single-site Pauli proposals running at rate one. Parameters and disorder laws stay fixed as the size grows.

**Reading the table.** In diluted models, $p$ is the [bond retention probability](#what-p-means). The four [Heisenberg exchange laws](#four-continuous-exchange-laws) specify which sites can interact and how strong their exchange is. The four [XXZ and Ising dilution cases](#four-dilution-cases-in-2d-and-3d) specify the dimension and how bonds are sampled.

[Periodic Hamiltonians](#periodic-magnets) · [Heisenberg Hamiltonian](#isotropic-heisenberg-exchange) · [XXZ and Ising Hamiltonians](#easy-axis-xxz-and-transverse-field-ising)

| Model | Regime | Mixing time $T$ | Proofs and source |
| --- | --- | --- | --- |
| [Shastry–Sutherland (SS) and chiral tiles](#periodic-magnets) | Warm, $0\lt b\le b_0-\Delta$<br>Critical, $b=b_c$<br>Cold, $b\ge b_0+\Delta$ | $O(\log N)$<br>$cN\le T\le N^C$<br>$\exp(\Theta(L))$ | [SS](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) · [Tiles](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf)<br>[Lower](proofs/Critical-mixing/Static-critical-point.pdf) · [TeX](proofs/Source/static.tex) · [Upper](proofs/Critical-mixing/Critical-mixing-by-squares.pdf) · [TeX](proofs/Source/squares.tex)<br>[SS](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) · [Tiles](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf) |
| Heisenberg, 2D | Unfrustrated, $0 \lt \beta \lt \infty$ | $\Theta(\log N)$ | [Thm. 1 PDF](proofs/Earlier-inputs/Mixed-sign-Heisenberg.pdf) · [Typst](proofs/Earlier-inputs/Mixed-sign-Heisenberg.typ) |
| Heisenberg, 2D | Nearest-neighbor bonds, $p=1/2$, uniform $[-1,1]$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | [Cases 1–4](#four-continuous-exchange-laws), $0 \lt p \le p_c+\delta_\beta$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, biased unit signs | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Upper-bound-tests/One-random-square.pdf) · [TeX](proofs/Source/criterion.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, two magnitudes | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, uniform $[-1,1]$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Polynomial-random-test.pdf) · [TeX](proofs/Source/hierarchy.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, fair unit signs | $T \ge \exp\left(c\sqrt{\log N}\right)$ | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| Heisenberg, 2D | [Cases 1–4](#four-continuous-exchange-laws), $p \gt p_c+\delta_\beta$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| Heisenberg, 3D | Independent, [cases 1–4](#four-continuous-exchange-laws), $0 \lt p \lt p_c(G)$ | $T \le \exp\left(C(\log N)^{2/3}\right)$ | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/percolation.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| Heisenberg, 3D | Columnar, [case 4](#four-continuous-exchange-laws), $0\lt 1-(1-p)^5\lt p_c(G_{24})$ | $T \le N^C$ | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/columnheis.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| Easy-axis XXZ | Independent, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Columnar, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Clean, $d=2,3$, $p=1$ | $\exp\left(\Theta(L^{d-1})\right)$ | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Independent, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Columnar, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Clean, $d=2,3$, $p=1$ | $\exp\left(\Theta(L^{d-1})\right)$ | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |

## Parameters and open questions

Use Pauli matrices $X,Y,Z$ and spin operators $\mathbf S=(X,Y,Z)/2$. Count each unordered bond once. In the first row, read the three bounds and their proof links in order from warm to critical to cold. SS and chiral tiles share the critical proofs. All other models use open boxes.

### Periodic magnets

**Shastry–Sutherland (SS).** On the periodic square, $\mathcal D$ is the covering by alternating diagonal dimers. The second sum runs over horizontal and vertical nearest-neighbor bonds. The field is $J+J'$.

$$
H_{\mathrm{SS}}=
J\sum_{xy\in\mathcal D}\mathbf S_x\cdot\mathbf S_y
+J'\sum_{\langle x,y\rangle}\mathbf S_x\cdot\mathbf S_y
-(J+J')\sum_x S_x^z.
$$

**Chiral tiles.** Group four spins on each tile and put $\mathbf T_i=\sum_{r=1}^4\mathbf S_{ir}$. Couple neighboring tiles by the exchange matrix $J_{rs}(\epsilon)$.

$$
H_{\mathrm{tile}}=\frac12\sum_i\mathbf T_i^2
+\sum_{\langle i,j\rangle}\sum_{r,s=1}^4
J_{rs}(\epsilon)\mathbf S_{ir}\cdot\mathbf S_{js}.
$$

See the [dimer coordinates and explicit coupling matrices](table-source/byPeriodic.tex#L1-L30). Use the temperature scale for the chosen model in all three regimes.

| Model | Scaled inverse temperature $b$ | Reference value $b_0$ | Actual transition $b_c$ |
| --- | --- | --- | --- |
| SS dimers | $\beta J'$ | $4\log(1+\sqrt 2)$ | $b_0+O(g)$ with $g=J'/J$ |
| Chiral tiles | $\beta\epsilon^3$ | $\frac{2}{3}\log(1+\sqrt 2)$ | $b_0+O(\epsilon)$ |

Fix $0\lt\Delta\lt b_0$ before choosing $g\gt 0$ or $\epsilon\gt 0$ sufficiently small. The critical bound uses $b_c$ for each model. Both dynamical exponents remain open. See [dimer parts VIII, XIII and XXIII](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) and the transition arguments for [dimers I](proofs/Critical-mixing/Dimer-temperature-I.pdf), [dimers II](proofs/Critical-mixing/Dimer-temperature-II.pdf) and [chiral tiles](proofs/Critical-mixing/Chiral-critical-temperature.pdf).

### What p means

In the dilution rows, **$p$ is the probability of keeping an allowed bond**. Draw the bonds once and keep them fixed during mixing. A missing bond contributes zero to the Hamiltonian. At $p=1$ every allowed bond is present, although its strength can still be random.

- **Independent dilution** uses a separate draw for each bond. At $p=1/2$ each bond has a 50% chance of being present.
- **Columnar dilution** uses one draw for a bond and all its vertical translates. For example, a retained horizontal link reappears at every height. Different translation families have independent draws.
- **$p_c(G)$** is the bond-percolation threshold on the corresponding infinite graph $G$, the infimum of retention probabilities at which an infinite connected component has positive probability. This threshold concerns connectivity. The inverse temperature $\beta$ sets the thermal regime.

### Isotropic Heisenberg exchange

$$
H_{\mathrm{Heis}}=\sum_{xy}J_{xy} \mathbf S_x\cdot\mathbf S_y.
$$

A positive $J_{xy}$ favors antiparallel spins and a negative one favors parallel spins. The unfrustrated row uses $J_{xy}=-a_{xy}s_xs_y$ with fixed site signs $s_x=\pm1$, bounded $a_{xy}\ge 0$ and fixed finite range. Its bound holds for each sample.

#### Four continuous exchange laws

First choose the allowed pairs from a row below. For each pair independently, set $J_{xy}=0$ with probability $1-p$. With probability $p$, draw the exchange uniformly from the indicated interval. The two middle rows use the same geometry. Case 2 allows both signs, while case 3 has only nonnegative exchange.

| Case | Allowed pairs | Exchange on a retained bond | 2D graph |
| --- | --- | --- | --- |
| 1 | Nearest neighbors | Uniform $[-1,1]$ | $G_4$ |
| 2 | Nearest neighbors and both diagonals of each unit square | Uniform $[-1,1]$ | $G_8$ |
| 3 | Same pairs as case 2 | Uniform $[0,1]$ | $G_8$ |
| 4 | All distinct sites differing by at most two in every coordinate | Uniform $[0,1]$ | $G_{24}$ |

In 2D the subscript counts the possible neighbors of an interior site before dilution. In 3D, cases 2 and 3 add face diagonals and case 4 uses the same coordinate rule in three dimensions.

**2D bounds.** The interval $0\lt p\le p_c(G)+\delta_\beta(G)$ extends slightly above each graph's threshold. Here $\delta_\beta(G)\gt 0$ depends on the temperature and graph. Case 1 at $p=1/2=p_c(G_4)$ is included and highlighted separately. Its [sharper upper bound](proofs/Random-exchange/Random-exchange-upper.pdf) supersedes the older polynomial estimate.

**Fully occupied nearest-neighbor cases.** All bonds are present. For biased unit signs, the strength is $+1$ or $-1$ with both signs possible and one sufficiently rare. For fair unit signs each occurs with probability $1/2$. For two magnitudes, use independent fair signs and let $r$ be the probability of magnitude one. The other magnitude is sufficiently small and positive. The bound requires $0\lt r\le 1/2+\delta_\beta(G_4)$. We use $r$ here to distinguish this choice of strength from bond retention. See [Corollary 3](proofs/Upper-bound-tests/One-random-square.pdf#page=11).

**Open upper bounds.** For uniform signed exchange on all nearest-neighbor bonds, seek any polynomial bound. A matching $T\le\exp(C\sqrt{\log N})$ for denser continuous exchange would cover this case. For fair unit signs even a polynomial bound remains open. See [the precise targets](proofs/Statements/Six-mixing-questions.pdf#page=12).

**3D columnar case.** Use case 4 and repeat the same exchange at every vertical translate. For a nearby pair of distinct base sites, the five possible relative heights are $-2,-1,0,1,2$. The probability that at least one link is present is $q=1-(1-p)^5$. The bound requires $0\lt q\lt p_c(G_{24})$ on the 2D base graph. The proposed 3D lower bounds $\exp(c(\log N)^{2/3})$ for independent dilution and $N^c$ for columnar dilution require [local chiral order](dilution/source/live/premises.tex). Both upper bounds are independent of that premise.

For random Heisenberg exchange use sufficiently large fixed finite $\beta$. In 2D, for each $A\gt 0$ the bounds hold with probability at least $1-N^{-A}$ for sufficiently large $N$. Constants may depend on $A$, temperature and the law. In 3D the probability tends to one.

### Easy-axis XXZ and transverse-field Ising

Let $E$ contain the retained nearest-neighbor bonds. Both models use the same dilution rules.

$$
H_{\mathrm{XXZ}}=-\sum_{xy\in E}
\left[J Z_x Z_y+u(X_x X_y+Y_x Y_y)\right].
$$

**Easy axis** means the $z$ coupling is stronger than the transverse couplings. The ferromagnet favors alignment along either $+z$ or $-z$. The draft requires $J\gt 0$, sufficiently large $\beta J$ and sufficiently small positive $u/J$.

$$
H_{\mathrm{TFIM}}=-J\sum_{xy\in E} Z_x Z_y-h\sum_x X_x.
$$

The Ising model uses the same low-temperature condition and sufficiently small positive $h/J$. Dilution removes bonds while the field acts on every site.

#### Four dilution cases in 2D and 3D

The two choices of dimension and two ways of drawing bonds give four cases for **each** Hamiltonian. Independent dilution uses the threshold in dimension $d$. Columnar dilution uses the threshold of the base in dimension $d-1$.

| Dimension | Draws | Range of $p$ | Mixing time $T$ |
| --- | --- | --- | --- |
| 2D | Independent | $0\lt p\lt 1/2$ | $\exp(\Theta(\sqrt{\log N}))$ |
| 3D | Independent | $0\lt p\lt p_c(\mathbb Z^3)$ | $\exp(\Theta((\log N)^{2/3}))$ |
| 2D | Columnar | $0\lt p\lt 1$ | $N^{\Theta(1)}$ |
| 3D | Columnar | $0\lt p\lt 1/2$ | $N^{\Theta(1)}$ |

The random bounds hold with probability tending to one. See the [extension to fixed dimension](dilution/Dilution-in-fixed-dimension.pdf). In the separate [clean case](dilution/Gibbs-mixing-proofs.pdf#page=20), all bonds are present with the same couplings and $T=\exp(\Theta(L^{d-1}))$ for $d=2,3$.

[Full bibliography and build instructions](proofs/README.md) · [Table source](table-source/model-table.tex) · [Model definitions](table-source/byModel.tex)
