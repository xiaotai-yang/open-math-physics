# 2 · Mixing Times by Model

[Home](../README.md) · [Open questions](../README.md#mixing-times-by-model) · [Linked table (PDF)](Mixing-by-model-table.pdf) · [Table & model definitions (PDF)](Mixing-by-model.pdf) · [Community notes](notes/) · [Edit proofs and tables](../CONTRIBUTING.md#publish-research)

[Planar Gibbs equivalence and Heisenberg mixing](planar-gibbs/) connects the six planar criteria with the unfrustrated exchange result. The alternate analytical proof is available for review.

This collection tracks **how worst-case Gibbs-sampler mixing time scales with system size** across concrete 2D and 3D quantum spin models—covering thermal phase transitions, random exchange disorder, and bond dilution.

> [!NOTE]
> **Verification.** Lean checks [four two-sided mixing laws](#four-mixing-laws-checked-in-lean). The broader manuscripts are analytical drafts awaiting independent review.
> - **Mixing time & sampler:** $T = t_{\mathrm{mix}}(1/4)$ denotes the worst-case trace-distance mixing time for $N = L^d$ spins under the continuous-time exact Chen–Kastoryano–Gilyén (CKG) sampler with shifted Metropolis acceptance and all three single-site Pauli proposals at unit rate. All model parameters and disorder laws remain fixed as $L \to \infty$.
> - **How to read the table:** **Lean** = both bounds formally checked for the stated regime. **Matched** = matching upper and lower bounds (or exact order) drafted; **Poly ($z$ open)** = polynomial bounds drafted, exact critical exponent $z$ open; **Open upper** = lower bound drafted, upper bound open (**Test** links to a conditional sufficient criterion); **Lower conditional** = upper bound drafted, matching lower bound assumes an unproved **Premise**. PDFs without a source link are earlier PDF-only manuscripts.

---

## Four mixing laws checked in Lean

Each theorem proves a lower and an upper bound for the same mixing time. The [eight statement checks](lean/CheckMixing.lean) display the inequalities separately. The links in the last column open the corresponding lower and upper bounds in Lean.

| # | Hypotheses in addition to the sampler conventions above | Order of $T$ | Lean theorem | Checked bounds |
| --- | --- | --- | --- | --- |
| 1 | 2D unfrustrated exchange, fixed finite range, bounded couplings, fixed $0<\beta<\infty$ | $\Theta(\log N)$ | [planar_heisenberg](lean/Magnets/Pressure/Theorem.lean) | [Lower](lean/CheckMixing.lean#L16-L21) · [Upper](lean/CheckMixing.lean#L23-L28) |
| 2 | XXZ and transverse-field Ising, independent nearest-neighbor bonds, $d\ge 2$, $0<p<p_c(\mathbb Z^d)$ | $\exp(\Theta((\log N)^{(d-1)/d}))$ | [subcritical_easy_axis](lean/Magnets/Dilution/Easy.lean) | [Lower](lean/CheckMixing.lean#L33-L45) · [Upper](lean/CheckMixing.lean#L47-L59) |
| 3 | Both easy-axis models, columnar bonds, $d\ge 2$, $0<p<p_c(\mathbb Z^{d-1})$ | $N^{\Theta(1)}$ | [columnar_easy_axis](lean/Magnets/Dilution/Easy.lean) | [Lower](lean/CheckMixing.lean#L61-L73) · [Upper](lean/CheckMixing.lean#L75-L87) |
| 4 | 2D [case 1](#four-continuous-exchange-laws) only, $0<p<1/2$, uniform $[-1,1]$ on retained bonds, sufficiently large fixed $\beta$ | $\exp(\Theta(\sqrt{\log N}))$ | [subcritical_heisenberg](lean/Magnets/Wire/Blueprint.lean) | [Lower](lean/CheckMixing.lean#L91-L103) · [Upper](lean/CheckMixing.lean#L105-L117) |

The first row holds for every sample with at least two sites. In rows 2 and 3, fix $\beta J$ sufficiently large and the positive ratio $u/J$ or $h/J$ sufficiently small, depending only on $d$. For each fixed $A>0$ the random bounds in rows 2–4 hold with failure probability at most $N^{-A}$ for all sufficiently large $N$, with constants allowed to depend on $A$. For each law and a common choice of the two dimensionless parameters, the [simultaneous estimate](lean/Magnets/Dilution/Simultaneous.lean) covers both easy-axis Hamiltonians on the same bond sample. It also allows zero perturbation.

For every finite exchange sample in these laws, [magnet_trace_minimum](lean/Magnets/Time/Attainment.lean#L80-L86) also proves that $T$ is positive and finite. The trace-distance test holds exactly for $t \ge T$, even on exceptional samples where the asymptotic bounds may fail.

The critical random-exchange point $p=1/2$, other exchange laws and the other regimes in the larger table have separate draft arguments. Their status is unchanged here.

[Proof guide](Four-mixing-laws.pdf) · [LaTeX](Four-mixing-laws.tex) · [Definitions](lean/Magnets/Targets.lean) · [Reproduce the checks](lean/README.md) · [Audit](lean/Verification.txt) · [Kernel replay](lean/KernelReplay.txt)

---

## Mixing-time summary table

**Reading the table.** Each **Lean** link opens both inequalities in the [statement checks](lean/CheckMixing.lean). Two dilution laws each apply to both XXZ and Ising, so four laws cover six rows. In diluted models, $p$ is the [bond retention probability](#what-p-means). The four [Heisenberg exchange laws](#four-continuous-exchange-laws) specify which sites can interact and how strong their exchange is. The four [XXZ and Ising dilution cases](#four-dilution-cases-in-2d-and-3d) specify the dimension and how bonds are sampled.

[Periodic Hamiltonians](#1-periodic-2d-models-with-thermal-transitions) · [Heisenberg Hamiltonian](#2-heisenberg-exchange-models-2d-and-3d) · [XXZ and Ising Hamiltonians](#xxz-and-ising-hamiltonians)

| Model | Regime | Mixing time $T$ | Status | Proofs & source |
| --- | --- | --- | --- | --- |
| **Heisenberg, 2D** | Unfrustrated, bounded couplings, fixed finite range, $0 \lt \beta \lt \infty$ | $\Theta(\log N)$ | [**Lean**](lean/CheckMixing.lean#L16-L28) | [Thm. 1 PDF](proofs/Earlier-inputs/Mixed-sign-Heisenberg.pdf) · [Typst](proofs/Earlier-inputs/Mixed-sign-Heisenberg.typ) |
| Heisenberg, 2D | [Case 1](#four-continuous-exchange-laws), $0 \lt p \lt 1/2$, uniform $[-1,1]$, sufficiently large fixed $\beta$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [**Lean**](lean/CheckMixing.lean#L91-L117) | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | Case 1, critical, $p = 1/2$, uniform $[-1,1]$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | [Case 1](#four-continuous-exchange-laws), $1/2 \lt p \le 1/2 + \delta_\beta$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | [Cases 2–4](#four-continuous-exchange-laws), $0 \lt p \le p_c + \delta_\beta$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, biased unit signs | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Upper-bound-tests/One-random-square.pdf) · [TeX](proofs/Source/criterion.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, two magnitudes | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, uniform $[-1,1]$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | **Open upper** | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Polynomial-random-test.pdf) · [TeX](proofs/Source/hierarchy.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, fair unit signs | $T \ge \exp\left(c\sqrt{\log N}\right)$ | **Open upper** | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| Heisenberg, 2D | [Cases 1–4](#four-continuous-exchange-laws), $p \gt p_c + \delta_\beta$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | **Open upper** | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| **Heisenberg, 3D** | Independent, [cases 1–4](#four-continuous-exchange-laws), $0 \lt p \lt p_c(G)$ | $T \le \exp\left(C(\log N)^{2/3}\right)$ | **Lower conditional** | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/percolation.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| Heisenberg, 3D | Columnar, [case 4](#four-continuous-exchange-laws), $0\lt 1-(1-p)^5\lt p_c(G_{24})$ | $T \le N^C$ | **Lower conditional** | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/columnheis.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| [Shastry–Sutherland (SS) and chiral tiles](#1-periodic-2d-models-with-thermal-transitions)<br>**SS only**<br>$0 \lt J' \ll J$, $h=J+J'$ | Warm, $0\lt b\le b_0-\Delta$<br>Critical, $b=b_c$<br>Cold, $b\ge b_0+\Delta$ | $O(\log N)$<br>$cN\le T\le N^C$<br>$\exp(\Theta(L))$ | Upper bound<br>Poly ($z$ open)<br>Matched | [SS](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) · [Tiles](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf)<br>[Lower](proofs/Critical-mixing/Static-critical-point.pdf) · [TeX](proofs/Source/static.tex) · [Upper](proofs/Critical-mixing/Critical-mixing-by-squares.pdf) · [TeX](proofs/Source/squares.tex)<br>[SS](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) · [Tiles](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf) |
| **Easy-axis XXZ** | Independent, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | [**Lean**](lean/CheckMixing.lean#L33-L59) | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Columnar, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | [**Lean**](lean/CheckMixing.lean#L61-L87) | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Clean, $d = 2, 3$, $p = 1$ | $\exp\left(\Theta(L^{d-1})\right)$ | Matched | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| **Transverse-field Ising** | Independent, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | [**Lean**](lean/CheckMixing.lean#L33-L59) | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Columnar, $d \ge 2$, $0 \lt p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | [**Lean**](lean/CheckMixing.lean#L61-L87) | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Clean, $d = 2, 3$, $p = 1$ | $\exp\left(\Theta(L^{d-1})\right)$ | Matched | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |

---

## Parameters and open questions

Use Pauli matrices $X,Y,Z$ and spin operators $\mathbf S=(X,Y,Z)/2$. Count each unordered bond once. In the SS and chiral tiles row, read the three bounds and their proof links in order from warm to critical to cold. SS and chiral tiles share the critical proofs. All other models use open boxes.

### 1. Periodic 2D models with thermal transitions

**Shastry–Sutherland (SS).** All three SS bounds use an even periodic $L\times L$ square with $L\ge 6$, antiferromagnetic exchanges $0 \lt J' \ll J$, and a field tuned to $h=J+J'$. The strong bonds of strength $J$ form the alternating diagonal dimers $\mathcal D$. The weaker bonds of strength $J'$ connect horizontal and vertical nearest neighbors. Write $g=J'/J$.

$$
\begin{aligned}
H_{\mathrm{SS}}
&= J\sum_{xy\in\mathcal D}\mathbf S_x\cdot\mathbf S_y\\
&\quad + J'\sum_{\langle x,y\rangle}\mathbf S_x\cdot\mathbf S_y\\
&\quad -(J+J')\sum_x S_x^z.
\end{aligned}
$$

**Chiral tiles.** Group four spins on each tile and put $\mathbf T_i=\sum_{r=1}^4\mathbf S_{ir}$. Couple neighboring tiles by the exchange matrix $J_{rs}(\epsilon)$.

$$
\begin{aligned}
H_{\mathrm{tile}}
&= \frac12\sum_i\mathbf T_i^2\\
&\quad +\sum_{\langle i,j\rangle}\sum_{r,s=1}^4
J_{rs}(\epsilon)\mathbf S_{ir}\cdot\mathbf S_{js}.
\end{aligned}
$$

See the [dimer coordinates and explicit coupling matrices](table-source/byPeriodic.tex#L1-L30). Use the temperature scale for the chosen model in all three regimes.

| Model | Dimensionless inverse temperature $b$ | Leading threshold $b_0$ | Actual transition $b_c$ |
| --- | :---: | :---: | :---: |
| Shastry–Sutherland dimers | $\beta J'$ | $4\log(1+\sqrt{2})$ | $b_0 + O(g)$ |
| Four-spin chiral tiles | $\beta\epsilon^3$ | $\frac{2}{3}\log(1+\sqrt{2})$ | $b_0 + O(\epsilon)$ |

**Order of limits.** Fix $0 \lt \Delta \lt b_0$ first, then choose $g \gt 0$ (SS) or $\epsilon \gt 0$ (tiles) sufficiently small. Hold the physical parameters fixed as $L \to \infty$. The polynomial bound in the critical row applies at the actual transition $b=b_c$. These three bounds give no general mixing-time classification for the rest of the window $b_0-\Delta \lt b \lt b_0+\Delta$.

**Open question:** Both dynamical critical exponents $z = \lim_{L\to\infty}\frac{\log T_{L^2}(\beta_c)}{\log L}$ remain open.

**References:** [Dimer parts VIII, XIII & XXIII](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) · [Dimers transition I](proofs/Critical-mixing/Dimer-temperature-I.pdf) · [Dimers transition II](proofs/Critical-mixing/Dimer-temperature-II.pdf) · [Chiral critical temperature](proofs/Critical-mixing/Chiral-critical-temperature.pdf)

---

### What p means

In the dilution rows, **$p$ is the probability of keeping an allowed bond**. Draw the bonds once and keep them fixed during mixing. A missing bond contributes zero to the Hamiltonian. At $p=1$ every allowed bond is present, although its strength can still be random.

- **Independent dilution** uses a separate draw for each bond. At $p=1/2$ each bond has a 50% chance of being present.
- **Columnar dilution** uses one draw for a bond and all its vertical translates. For example, a retained horizontal link reappears at every height. Different translation families have independent draws.
- **$p_c(G)$** is the bond-percolation threshold on the corresponding infinite graph $G$, the infimum of retention probabilities at which an infinite connected component has positive probability. This threshold concerns connectivity. The inverse temperature $\beta$ sets the thermal regime.

### 2. Heisenberg exchange models (2D and 3D)

On an open box with spin $1/2$ at each site, use

$$
H = \sum_{xy} J_{xy} \mathbf{S}_x \cdot \mathbf{S}_y,
\qquad
\mathbf{S} = \frac{1}{2}(X, Y, Z).
$$

- **Unfrustrated 2D exchange:** $J_{xy} = -a_{xy} s_x s_y$ with signs $s_x = \pm 1$, bounded $a_{xy} \ge 0$, and fixed finite range. The $\Theta(\log N)$ bound holds deterministically for every realization.
- **Random exchange probabilities:** Fix a sufficiently large finite $\beta$.
  - In **2D**, for every $A \gt 0$, the stated bounds hold with probability at least $1 - N^{-A}$ for all sufficiently large $N$ (constants may depend on $A$, $\beta$, and the disorder law).
  - In **3D**, the random bounds hold with probability tending to $1$ as $N \to \infty$.

#### Four continuous exchange laws

First choose the allowed pairs from a row below. For each pair independently, set $J_{xy}=0$ with probability $1-p$. With probability $p$, draw the exchange uniformly from the indicated interval. The two middle rows use the same geometry. Case 2 allows both signs, while case 3 has only nonnegative exchange.

| Case | Allowed pairs | Exchange on a retained bond | 2D graph |
| --- | --- | --- | --- |
| 1 | Nearest neighbors | Uniform $[-1,1]$ | $G_4$ |
| 2 | Nearest neighbors and both diagonals of each unit square | Uniform $[-1,1]$ | $G_8$ |
| 3 | Same pairs as case 2 | Uniform $[0,1]$ | $G_8$ |
| 4 | All distinct sites differing by at most two in every coordinate | Uniform $[0,1]$ | $G_{24}$ |

In 2D the subscript counts the possible neighbors of an interior site before dilution. In 3D, cases 2 and 3 add face diagonals and case 4 uses the same coordinate rule in three dimensions.

#### 2D disorder laws and open upper bounds

**2D bounds.** The interval $0\lt p\le p_c(G)+\delta_\beta(G)$ extends slightly above each graph's threshold. Here $\delta_\beta(G)\gt 0$ depends on the temperature and graph. Case 1 at $p=1/2=p_c(G_4)$ is included and highlighted separately. Its [sharper upper bound](proofs/Random-exchange/Random-exchange-upper.pdf) supersedes the older polynomial estimate.

- **Fully occupied nearest-neighbor bonds ($p = 1$):**
  - *Biased unit signs:* both $\pm 1$ occur, with one sign sufficiently rare.
  - *Two magnitudes:* independent fair signs, magnitude $1$ with probability $0 \lt r \le 1/2 + \delta_\beta(G_4)$, and a sufficiently small positive magnitude otherwise. Here $r$ controls bond strength and every bond is present ($p=1$). See [Corollary 3](proofs/Upper-bound-tests/One-random-square.pdf#page=11) for the lower-bound extension.
- **Open 2D upper bounds:**
  - *Uniform signed exchange.* With $J_{xy} \sim \mathrm{Unif}[-1,1]$ on every nearest-neighbor bond, seek any polynomial upper bound $T \le N^C$. Proving the sharper bound $T \le \exp\left(C\sqrt{\log N}\right)$ for denser continuous exchange ($p \gt p_c + \delta_\beta$) would automatically imply this at $p = 1$ ([comparison note](notes/compare-heisenberg-bounds.md)).
  - *Fair unit signs.* Each nearest-neighbor bond has $J_{xy} = +1$ or $-1$ with equal probability. Even a polynomial upper bound remains open.
  - See [the precise target inequalities (p. 12)](proofs/Statements/Six-mixing-questions.pdf#page=12).

#### 3D isotropic Heisenberg exchange (conditional lower bounds)

- **Independent dilution:** Uses the same four continuous laws on the corresponding 3D cubic graphs with $0 \lt p \lt p_c(G)$.
- **Columnar dilution:** Uses the range-two uniform $[0,1]$ law, repeating each exchange on all vertical translates. For a nearby pair of distinct base sites, the five possible relative heights are $-2,-1,0,1,2$. The probability that at least one link is present is $q=1-(1-p)^5$. The bound requires $0\lt q\lt p_c(G_{24})$ on the 2D base graph.
- **Open lower-bound question:** The upper bounds ($\exp\left(C(\log N)^{2/3}\right)$ and $N^C$) are proved unconditionally. The matching lower bounds ($\exp\left(c(\log N)^{2/3}\right)$ and $N^c$) currently require an unproved [local chiral-order premise](dilution/source/live/premises.tex).

---

### 3. Easy-axis XXZ and transverse-field Ising ($d \ge 2$)

#### XXZ and Ising Hamiltonians

Let $E$ contain the retained nearest-neighbor bonds. Both models use the same dilution rules.

$$
H_{\mathrm{XXZ}}=-\sum_{xy\in E}
\left[J Z_x Z_y+u(X_x X_y+Y_x Y_y)\right].
$$

**Easy axis** means the $z$ coupling is stronger than the transverse couplings. The ferromagnet favors alignment along either $+z$ or $-z$. The low-temperature bounds require $J\gt 0$, sufficiently large $\beta J$ and sufficiently small positive $u/J$.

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

For any fixed $A>0$ and all sufficiently large $N$, the [independent](lean/CheckMixing.lean#L33-L59) and [columnar](lean/CheckMixing.lean#L61-L87) bounds each hold with probability at least $1-N^{-A}$. In the separate clean case, all bonds are present with identical couplings and $T=\exp(\Theta(L^{d-1}))$ for $d=2,3$.

**References:** [Hamiltonians & dilution proofs](dilution/Dilution-in-fixed-dimension.pdf) · [Clean-case proofs](dilution/Gibbs-mixing-proofs.pdf#page=20)

---

**Sources & build guide:** [Full bibliography & build instructions](proofs/README.md) · [Unified table source](table-source/model-table.tex) · [Model definitions source](table-source/byModel.tex)

[← 1 · Equivalences](../equivalences/README.md) · [Home](../README.md) · [Next: 3 · Thermal area laws →](../thermal-area-law/README.md)
