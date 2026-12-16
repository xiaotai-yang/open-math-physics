# 2 · Mixing times by model

[Home](../README.md) · [Open questions](../README.md#mixing-times-by-model) · [Download the linked table](Mixing-by-model-table.pdf) · [Table and model definitions](Mixing-by-model.pdf) · [Community notes](notes/) · [Contribute](../CONTRIBUTING.md)

These analytical drafts await independent review. Each row links to its proof and available source. **Test** gives a sufficient condition for an open upper bound. **Premise** points to the extra hypothesis needed for a lower bound. A PDF without a source link is an earlier manuscript available here only as a PDF.

Write $T=t_{\mathrm{mix}}(1/4)$ for worst-case trace-distance mixing time and $N=L^d$ for the number of spins. The continuous-time Chen–Kastoryano–Gilyén sampler uses shifted Metropolis acceptance with each of the three single-site Pauli proposals running at rate one. Parameters and disorder laws stay fixed as the size grows.

| Model | Regime | Mixing time $T$ | Proofs and source |
| --- | --- | --- | --- |
| Shastry–Sutherland | Warm, $0 \lt b \le b_0-\Delta$ | $O(\log N)$ | [Warm PDF](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) |
| Shastry–Sutherland | Transition, $b=b_c$ | $cN \le T \le N^C$ | [Lower PDF](proofs/Critical-mixing/Static-critical-point.pdf) · [TeX](proofs/Source/static.tex)<br>[Upper PDF](proofs/Critical-mixing/Critical-mixing-by-squares.pdf) · [TeX](proofs/Source/squares.tex) |
| Shastry–Sutherland | Cold, $b \ge b_0+\Delta$ | $\exp\left(\Theta(L)\right)$ | [Cold PDF](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf) |
| Chiral tiles | Warm, $0 \lt b \le b_0-\Delta$ | $O(\log N)$ | [Warm PDF](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf) |
| Chiral tiles | Transition, $b=b_c$ | $cN \le T \le N^C$ | [Lower PDF](proofs/Critical-mixing/Static-critical-point.pdf) · [TeX](proofs/Source/static.tex)<br>[Upper PDF](proofs/Critical-mixing/Critical-mixing-by-squares.pdf) · [TeX](proofs/Source/squares.tex) |
| Chiral tiles | Cold, $b \ge b_0+\Delta$ | $\exp\left(\Theta(L)\right)$ | [Cold PDF](proofs/Earlier-inputs/Chiral-Ising-threshold.pdf) |
| Heisenberg, 2D | Unfrustrated, $0 \lt \beta \lt \infty$ | $\Theta(\log N)$ | [Thm. 1 PDF](proofs/Earlier-inputs/Mixed-sign-Heisenberg.pdf) · [Typst](proofs/Earlier-inputs/Mixed-sign-Heisenberg.typ) |
| Heisenberg, 2D | Nearest-neighbor bonds, $p=1/2$, uniform $[-1,1]$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | Four laws, $0 \lt p \le p_c+\delta_\beta$ | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, biased unit signs | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Upper-bound-tests/One-random-square.pdf) · [TeX](proofs/Source/criterion.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, two magnitudes | $\exp\left(\Theta(\sqrt{\log N})\right)$ | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Upper PDF](proofs/Random-exchange/Random-exchange-upper.pdf) · [TeX](proofs/Source/randomupper.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, uniform $[-1,1]$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Polynomial-random-test.pdf) · [TeX](proofs/Source/hierarchy.tex) |
| Heisenberg, 2D | All nearest-neighbor bonds, fair unit signs | $T \ge \exp\left(c\sqrt{\log N}\right)$ | [Lower PDF](proofs/Random-exchange/Unit-exchange-IV.pdf) · [TeX](proofs/Source/binaryD.tex)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| Heisenberg, 2D | Four laws, $p \gt p_c+\delta_\beta$ | $T \ge \exp\left(c\sqrt{\log N}\right)$ | [Lower PDF](proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf)<br>[Test PDF](proofs/Upper-bound-tests/Unmodified-gap.pdf) · [TeX](proofs/Source/barepath.tex) |
| Heisenberg, 3D | Independent, $0 \lt p \lt p_c(G)$ | $T \le \exp\left(C(\log N)^{2/3}\right)$ | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/percolation.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| Heisenberg, 3D | Columnar, range two | $T \le N^C$ | [Upper PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/columnheis.tex)<br>[Premise PDF](dilution/Gibbs-mixing-proofs.pdf#page=6) · [TeX](dilution/source/live/premises.tex) |
| Easy-axis XXZ | Independent, $d \ge 2$, $p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Columnar, $d \ge 2$, $p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Easy-axis XXZ | Clean, $d=2,3$, $p=1$ | $\exp\left(\Theta(L^{d-1})\right)$ | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Independent, $d \ge 2$, $p \lt p_c(\mathbb{Z}^d)$ | $\exp\left(\Theta((\log N)^{(d-1)/d})\right)$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Columnar, $d \ge 2$, $p \lt p_c(\mathbb{Z}^{d-1})$ | $N^{\Theta(1)}$ | [Proof PDF](dilution/Dilution-in-fixed-dimension.pdf) · [TeX](dilution/Dilution-in-fixed-dimension.tex)<br>[Inputs PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |
| Transverse-field Ising | Clean, $d=2,3$, $p=1$ | $\exp\left(\Theta(L^{d-1})\right)$ | [Proof PDF](dilution/Gibbs-mixing-proofs.pdf) · [TeX](dilution/source/regimes.tex) |

## Parameters and open questions

**Periodic systems.** For Shastry–Sutherland dimers use field $J+J'$ and $g=J'/J$. The four-spin chiral tiles use the coupling $\epsilon$. The two temperature scales are

$$
\begin{array}{lccc}
\text{Model} & b & b_0 & b_c \\
\hline
\text{Dimers} & \beta J' & 4\log(1+\sqrt{2}) & b_0+O(g) \\
\text{Chiral tiles} & \beta\epsilon^3 & \frac{2}{3}\log(1+\sqrt{2}) & b_0+O(\epsilon)
\end{array}
$$

Fix $0 \lt \Delta \lt b_0$ before choosing $g \gt 0$ or $\epsilon \gt 0$ sufficiently small. The critical rows use the actual transition. Both dynamical exponents remain open. See [dimer parts VIII, XIII and XXIII](proofs/Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf), the transition arguments for [dimers I](proofs/Critical-mixing/Dimer-temperature-I.pdf), [dimers II](proofs/Critical-mixing/Dimer-temperature-II.pdf) and [chiral tiles](proofs/Critical-mixing/Chiral-critical-temperature.pdf).

**Heisenberg exchange.** On open boxes the Hamiltonian and spin convention are

$$
H = \sum_{xy} J_{xy} \mathbf{S}_x \cdot \mathbf{S}_y,
\qquad
\mathbf{S} = \frac{1}{2}(X,Y,Z).
$$

Unfrustrated exchange has $J_{xy}=-a_{xy}s_xs_y$, $s_x=\pm1$, bounded $a_{xy} \ge 0$ and fixed finite range. This row holds for each sample. For random exchange use sufficiently large fixed finite $\beta$. In 2D, for each $A \gt 0$ the bounds hold with probability at least $1-N^{-A}$ for sufficiently large $N$. Constants may depend on $A$, temperature and the law.

- **Four continuous laws.** Retain bonds independently with probability $p \gt 0$. Use uniform $[-1,1]$ on nearest-neighbor edges, uniform $[-1,1]$ or $[0,1]$ when adding face diagonals, or uniform $[0,1]$ at maximum-coordinate distance one or two. Each graph has its own threshold $p_c(G)$ and 2D extension $\delta_\beta(G) \gt 0$. The critical nearest-neighbor row is included in the wider interval. Its [sharper upper bound](proofs/Random-exchange/Random-exchange-upper.pdf) supersedes the older polynomial estimate.
- **Fully occupied nearest-neighbor bonds.** Biased unit signs require both signs with one sufficiently rare. For two magnitudes use independent fair signs, magnitude one with probability $0 \lt p \le 1/2+\delta_\beta(G_4)$ and a sufficiently small positive magnitude otherwise. See [Corollary 3](proofs/Upper-bound-tests/One-random-square.pdf#page=11) for the lower-bound extension.
- **Open upper bounds.** For uniform signed exchange on all nearest-neighbor bonds, seek any polynomial bound. A matching $T \le \exp\left(C\sqrt{\log N}\right)$ for denser continuous exchange would cover this case. Full fair unit signs are a separate law, where even a polynomial bound remains open. See [the precise targets](proofs/Statements/Six-mixing-questions.pdf#page=12).
- **3D isotropic exchange.** Independent dilution uses the same four continuous laws on the corresponding cubic graphs. Columnar exchange uses the range-two uniform $[0,1]$ law with $0 \lt 1-(1-p)^5 \lt p_c(G_{24})$ on its 2D base graph. The lower bounds $\exp\left(c(\log N)^{2/3}\right)$ and $N^c$, respectively, require [local chiral order](dilution/source/live/premises.tex). The upper bounds do not require it.

**Easy-axis XXZ and transverse-field Ising.** Take open boxes, nearest-neighbor bonds, sufficiently large $\beta J$ and sufficiently small positive $u/J$ or $h/J$, respectively. See [the Hamiltonians and proofs](dilution/Dilution-in-fixed-dimension.pdf) and [the clean case](dilution/Gibbs-mixing-proofs.pdf#page=20). Independent retention uses one draw per bond. Columnar retention repeats one draw over all vertical translates of a bond. Take $p \gt 0$. In 2D the independent and columnar cutoffs are $1/2$ and $1$. In 3D they are $p_c(\mathbb{Z}^3)$ and $1/2$. The independent orders specialize to $\exp\left(\Theta(\sqrt{\log N})\right)$ and $\exp\left(\Theta((\log N)^{2/3})\right)$, respectively. The random estimates for these two models and for 3D isotropic exchange hold with probability tending to one.

[Full bibliography and build instructions](proofs/README.md) · [Table source](table-source/model-table.tex) · [Model definitions](table-source/byModel.tex)
