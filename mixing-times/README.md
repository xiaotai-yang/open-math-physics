# 2 · Mixing Times by Model

[Home](../README.md) · [Open questions](../README.md#mixing-times-by-model) · [Linked table (PDF)](Mixing-by-model-table.pdf) · [Table & model definitions (PDF)](Mixing-by-model.pdf) · [Community notes](notes/) · [Contribute](../CONTRIBUTING.md)

This collection tracks **how worst-case Gibbs-sampler mixing time scales with system size** across concrete 2D and 3D quantum spin models—covering thermal phase transitions, random exchange disorder, and bond dilution.

> [!NOTE]
> **Status & conventions:** All manuscripts in this collection are **analytical drafts awaiting independent review** (there is no Lean formalization here).
> - **Mixing time & sampler:** $T = t_{\mathrm{mix}}(1/4)$ denotes the worst-case trace-distance mixing time for $N = L^d$ spins under the continuous-time exact Chen–Kastoryano–Gilyén (CKG) sampler with shifted Metropolis acceptance and all three single-site Pauli proposals at unit rate. All model parameters and disorder laws remain fixed as $L \to \infty$.
> - **How to read the table:** **Matched** = matching upper and lower bounds (or exact order) drafted; **Poly ($z$ open)** = polynomial bounds drafted, exact critical exponent $z$ open; **Open upper** = lower bound drafted, upper bound open (**Test** links to a conditional sufficient criterion); **Lower conditional** = upper bound drafted, matching lower bound assumes an unproved **Premise**. PDFs without a source link are earlier PDF-only manuscripts.

---

## Mixing-time summary table

| Model | Regime | Mixing time $T$ | Status | Proofs & source |
| --- | --- | --- | --- | --- |
| **Shastry–Sutherland** | Warm, $0 \lt b \le b_0 - \Delta$ | $O(\log N)$ | Matched (upper) | [Warm PDF](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) |
| Shastry–Sutherland | Critical, $b = b_c$ | $cN \le T \le N^C$ | Poly ($z$ open) | [Lower PDF](proofs/Critical-mixing/Static-critical-point.pdf) · [TeX](proofs/Source/static.tex)<br>[Upper PDF](proofs/Critical-mixing/Critical-mixing-by-squares.pdf) · [TeX](proofs/Source/squares.tex) |
| Shastry–Sutherland | Cold, $b \ge b_0 + \Delta$ | $\exp\left(\Theta(L)\right)$ | Matched | [Cold PDF](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) |
| **Chiral tiles** | Warm, $0 \lt b \le b_0 - \Delta$ | $O(\log N)$ | Matched (upper) | [Warm PDF](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf) |
| Chiral tiles | Critical, $b = b_c$ | $cN \le T \le N^C$ | Poly ($z$ open) | [Lower PDF](proofs/Critical-mixing/Static-critical-point.pdf) · [TeX](proofs/Source/static.tex)<br>[Upper PDF](proofs/Critical-mixing/Critical-mixing-by-squares.pdf) · [TeX](proofs/Source/squares.tex) |
| Chiral tiles | Cold, $b \ge b_0 + \Delta$ | $\exp\left(\Theta(L)\right)$ | Matched | [Cold PDF](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf) |
| **Heisenberg, 2D** | Unfrustrated, $0 \lt \beta \lt \infty$ | $\Theta(\log N)$ | Matched | [Thm. 1 PDF](proofs/Earlier-inputs/Mixed-sign-Heisenberg.pdf) · [Typst](proofs/Earlier-inputs/Mixed-sign-Heisenberg.typ) |
| Heisenberg, 2D | Nearest-neighbor bonds, $p = 1/2$, uniform $[-1,1]$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | Four continuous laws, $0 \lt p \le p_c + \delta_\beta$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, biased unit signs | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Upper-bound-tests/One-random-square.pdf) · [TeX](proofs/Source/criterion.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, two magnitudes | $\exp\left(\Theta(\sqrt{\log N})\right)$ | Matched | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, uniform $[-1,1]$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | **Open upper** | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Polynomial-random-test.pdf) · [TeX](proofs/Source/hierarchy.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, fair unit signs | $T \ge \exp\left(c\sqrt{\log N}\right)$ | **Open upper** | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| Heisenberg, 2D | Four continuous laws, $p \gt p_c + \delta_\beta$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | **Open upper** | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| **Heisenberg, 3D** | Independent, $0 \lt p \lt p_c(G)$ | $T \le \exp\left(C(\log N)^{2/3}\right)$ | **Lower conditional** | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/percolation.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| Heisenberg, 3D | Columnar, range two | $T \le N^C$ | **Lower conditional** | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/columnheis.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| **Easy-axis XXZ** | Independent, $d \ge 2$, $p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | Matched | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Columnar, $d \ge 2$, $p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | Matched | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Clean, $d = 2, 3$, $p = 1$ | $\exp\left(\Theta(L^{d-1})\right)$ | Matched | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| **Transverse-field Ising** | Independent, $d \ge 2$, $p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | Matched | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Columnar, $d \ge 2$, $p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | Matched | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Clean, $d = 2, 3$, $p = 1$ | $\exp\left(\Theta(L^{d-1})\right)$ | Matched | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |

---

## Parameters and open questions

### 1. Periodic 2D models with thermal transitions

- **Shastry–Sutherland orthogonal dimers:** field $J + J'$ with small coupling ratio $g = J'/J$.
- **Four-spin chiral tiles:** small coupling $\epsilon$.

The dimensionless inverse temperature $b$, leading transition point $b_0$, and exact transition $b_c$ are:

| Model | Dimensionless temperature $b$ | Leading threshold $b_0$ | Actual transition $b_c$ |
| --- | :---: | :---: | :---: |
| Shastry–Sutherland dimers | $\beta J'$ | $4\log(1+\sqrt{2})$ | $b_0 + O(g)$ |
| Four-spin chiral tiles | $\beta\epsilon^3$ | $\frac{2}{3}\log(1+\sqrt{2})$ | $b_0 + O(\epsilon)$ |

**Order of limits:** Fix $0 \lt \Delta \lt b_0$ first, then choose $g \gt 0$ or $\epsilon \gt 0$ sufficiently small. The critical rows sit at the exact transition $b = b_c$.

**Open question:** Both dynamical critical exponents $z = \lim_{L\to\infty}\frac{\log T_{L^2}(\beta_c)}{\log L}$ remain open.

**References:** [Dimer parts VIII, XIII & XXIII](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) · [Dimers transition I](proofs/Critical-mixing/Dimer-temperature-I.pdf) · [Dimers transition II](proofs/Critical-mixing/Dimer-temperature-II.pdf) · [Chiral critical temperature](proofs/Critical-mixing/Chiral-critical-temperature.pdf)

---

### 2. Heisenberg exchange models (2D and 3D)

On open boxes, the Hamiltonian and spin-$1/2$ convention are

$$
H = \sum_{xy} J_{xy} \mathbf{S}_x \cdot \mathbf{S}_y,
\qquad
\mathbf{S} = \frac{1}{2}(X, Y, Z).
$$

- **Unfrustrated 2D exchange:** $J_{xy} = -a_{xy} s_x s_y$ with signs $s_x = \pm 1$, bounded $a_{xy} \ge 0$, and fixed finite range. The $\Theta(\log N)$ bound holds deterministically for every realization.
- **Random exchange probabilities:** Fix a sufficiently large finite $\beta$.
  - In **2D**, for every $A \gt 0$, the stated bounds hold with probability at least $1 - N^{-A}$ for all sufficiently large $N$ (constants may depend on $A$, $\beta$, and the disorder law).
  - In **3D**, the random bounds hold with probability tending to $1$ as $N \to \infty$.

#### 2D disorder laws and open upper bounds

- **Four continuous diluted laws:** Retain each bond independently with probability $p \gt 0$, using one of four coupling laws:
  1. Nearest-neighbor edges, uniform on $[-1, 1]$;
  2. Nearest-neighbor + face diagonals, uniform on $[-1, 1]$;
  3. Nearest-neighbor + face diagonals, uniform on $[0, 1]$;
  4. Maximum-coordinate distance $1$ or $2$, uniform on $[0, 1]$.

  Each graph $G$ has its own bond-percolation threshold $p_c(G)$ and a temperature-dependent 2D extension $\delta_\beta(G) \gt 0$. The critical nearest-neighbor row ($p = 1/2$) lies inside this covered interval; its [sharper upper bound](proofs/Random-exchange/Random-exchange-upper.pdf) supersedes the older polynomial estimate.
- **Fully occupied nearest-neighbor bonds ($p = 1$):**
  - *Biased unit signs:* both $\pm 1$ occur, with one sign sufficiently rare.
  - *Two magnitudes:* independent fair signs, magnitude $1$ with probability $0 \lt p \le 1/2 + \delta_\beta(G_4)$, and a sufficiently small positive magnitude otherwise. See [Corollary 3](proofs/Upper-bound-tests/One-random-square.pdf#page=11) for the lower-bound extension.
- **Open 2D upper bounds:**
  - *Uniform signed exchange on all nearest-neighbor bonds ($J_{xy} \sim \mathrm{Unif}[-1,1]$):* seek any polynomial upper bound $T \le N^C$. Proving the sharper bound $T \le \exp\left(C\sqrt{\log N}\right)$ for denser continuous exchange ($p \gt p_c + \delta_\beta$) would automatically imply this at $p = 1$ ([comparison note](notes/compare-heisenberg-bounds.md)).
  - *Full fair unit signs ($J_{xy} = \pm 1$ with probability $1/2$ each):* a separate discrete law where even a polynomial upper bound remains open.
  - See [the precise target inequalities (p. 12)](proofs/Statements/Six-mixing-questions.pdf#page=12).

#### 3D isotropic Heisenberg exchange (conditional lower bounds)

- **Independent dilution:** Uses the same four continuous laws on the corresponding 3D cubic graphs with $0 \lt p \lt p_c(G)$.
- **Columnar dilution:** Uses the range-two uniform $[0,1]$ law, repeating one draw along each vertical column, with $0 \lt 1 - (1-p)^5 \lt p_c(G_{24})$ on the 2D base graph.
- **Open lower-bound question:** The upper bounds ($\exp\left(C(\log N)^{2/3}\right)$ and $N^C$) are proved unconditionally. The matching lower bounds ($\exp\left(c(\log N)^{2/3}\right)$ and $N^c$) currently require an unproved [local chiral-order premise](dilution/source/live/premises.tex).

---

### 3. Easy-axis XXZ and transverse-field Ising ($d \ge 2$)

Take open boxes with nearest-neighbor bonds, sufficiently large $\beta J$, and sufficiently small positive $u/J$ (easy-axis XXZ) or $h/J$ (transverse-field Ising). All random bounds hold with probability tending to $1$ as $N \to \infty$ for $p \gt 0$.

- **Independent retention:** one independent draw per bond.
- **Columnar retention:** repeat one random draw across all vertical translates of each bond.

| Dimension | Independent cutoff $p_c(\mathbb{Z}^d)$ | Independent mixing order | Columnar cutoff $p_c(\mathbb{Z}^{d-1})$ | Columnar mixing order |
| --- | :---: | :---: | :---: | :---: |
| 2D | $1/2$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | $1$ | $N^{\Theta(1)}$ |
| 3D | $p_c(\mathbb{Z}^3)$ | $\exp\left(\Theta((\log N)^{2/3})\right)$ | $1/2$ | $N^{\Theta(1)}$ |

**References:** [Hamiltonians & dilution proofs](dilution/Dilution-in-fixed-dimension.pdf) · [Clean ($p = 1$) proofs](dilution/Gibbs-mixing-proofs.pdf#page=20)

---

**Sources & build guide:** [Full bibliography & build instructions](proofs/README.md) · [Unified table source](table-source/model-table.tex) · [Model definitions source](table-source/byModel.tex)

[← 1 · Equivalences](../equivalences/README.md) · [Home](../README.md) · [Next: 3 · Thermal area laws →](../thermal-area-law/README.md)
