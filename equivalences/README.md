# 1 · Equivalences and Restrictions

[Home](../README.md) · [Six-page guide (PDF)](gibbs-two-tables.pdf) · [Full proofs and appendices (PDF)](gibbs-two-tables-proofs.pdf) · [Verification report (PDF)](gibbs-verification-status.pdf) · [Verification table (XLSX)](gibbs-verification-status.xlsx) · [Edit proofs and tables](../CONTRIBUTING.md#publish-research)

This collection maps out **which dynamical thermalization properties and static correlation properties of quantum Gibbs states imply one another**, and **which properties survive restricting a system to every open subcube**.

> [!IMPORTANT]
> **43/43 proposed results verified in Lean 4 for qubits.** Of the 48 cells in the two tables, 31 are proved, 12 are refuted by counterexamples, and five remain open.
>
> In **two dimensions**, six properties of the exact on-site Chen–Kastoryano–Gilyén (CKG) Gibbs sampler are all equivalent, all six pass to every open subsquare, and they imply weak complex zero-freeness:
>
> **Spectral gap ⇔ Rapid mixing ⇔ MLSI ⇔ Complete MLSI ⇔ Boundary insensitivity ⇔ Robust clustering**
>
> The converse from weak zero-freeness to robust clustering fails even when every open subsquare is zero-free. In a separate example, removing one outer layer destroys zero-freeness.
>
> In **dimensions $d \ge 3$**, inheritance to open subcubes fails for **all six** properties (Lean-verified), and five implication cells remain open, reducing to three conjectures.

---

## Setup and conventions

- **Model & dynamics:** Finite open cubes $\Lambda \subset \mathbb{Z}^d$ at fixed positive temperature, under the exact on-site CKG sampler (all three single-site Pauli proposals at unit rate). The Lean formalization covers **qubits** with uniformly bounded interaction range and incident interaction strength; Hamiltonian terms may be inhomogeneous, many-body, and **noncommuting**. See [page 2 of the guide](gibbs-two-tables.pdf#page=2) for full hypotheses.
- **Global vs. Local families:**
  - **Global ($\mathcal{F}$):** constants must be uniform over the original family of open cubes.
  - **Local ($\mathcal{F}^{\square}$):** enlarges $\mathcal{F}$ to include *every* open subcube, deleting interaction terms that cross its boundary and recomputing both the Gibbs state and the CKG generator.
  - In the implication table below, the **2D** column applies to both $\mathcal{F}$ and $\mathcal{F}^{\square}$.

<details>
<summary><strong>Quick glossary of the seven properties</strong></summary>

| Property | Meaning (with uniform constants across the chosen family) |
| --- | --- |
| **Spectral gap** ($\mathcal{G}$) | Minus the CKG generator has a uniform positive spectral gap. |
| **Rapid mixing** ($\mathcal{R}$) | Worst-case trace-distance mixing time is at most $A\log(2+N)+B\log(1/\varepsilon)$ for all $0 \lt \varepsilon \lt 1/2$. |
| **MLSI** ($\mathcal{M}$) | Modified logarithmic Sobolev inequality: relative entropy to the Gibbs state decays exponentially at a uniform rate $\alpha \gt 0$. |
| **Complete MLSI** ($\mathcal{CM}$) | Uniform MLSI even after tensoring the sampler with the identity on an arbitrary finite quantum memory. |
| **Boundary insensitivity** ($\mathcal{B}$) | Arbitrary Hermitian changes outside the neighborhood of radius $r$ around a region $I$ (even coupled to a finite bath, with no strength or range bound) change the marginal on $I$ by at most $C_a e^{-c_a r}$ whenever $\mathrm{diam}(I) \le ar$. |
| **Robust clustering** ($\mathcal{C}$) | Exponential decay of covariances between arbitrary disjoint supports, stable under sufficiently weak finite-range Hermitian perturbations. |
| **Original zero-freeness** ($\mathcal{Z}$) | The partition function $Z(\beta H + W)$ stays nonzero for all sufficiently weak finite-range complex perturbations $W$ (with no arbitrary real boundary condition imposed). |

</details>

### Legend for table entries

- **`✓ Lean`** — Machine-checked proof in Lean 4 (**31 positive cells**).
- **`✗ Lean`** — Machine-checked counterexample in Lean 4 (**12 cells**).
- **`Open 1–3`** — Open conjecture in $d \ge 3$ (**5 cells**, reducing to the three questions on [page 6 of the guide](gibbs-two-tables.pdf#page=6) and summarized on the [homepage](../README.md#equivalences-in-three-or-more-dimensions)).

*(Each equivalence `⇔` counts as one cell and requires both directions.)*

---

## Implications

| Row | Claim | 2D | ≥3D global | ≥3D local |
| ---: | --- | :---: | :---: | :---: |
| 1 | Boundary insensitivity ⇔ MLSI | ✓ Lean | ✓ Lean | ✓ Lean |
| 2 | MLSI ⇔ complete MLSI | ✓ Lean | ✓ Lean | ✓ Lean |
| 3 | MLSI ⇒ rapid mixing | ✓ Lean | ✓ Lean | ✓ Lean |
| 4 | Rapid mixing ⇒ spectral gap | ✓ Lean | ✓ Lean | ✓ Lean |
| 5 | Rapid mixing ⇒ MLSI | ✓ Lean | **Open 1** | ✓ Lean |
| 6 | Spectral gap ⇒ MLSI | ✓ Lean | **Open 1** | **Open 2** |
| 7 | MLSI stability under weak perturbations | ✓ Lean | ✓ Lean | ✓ Lean |
| 8 | Boundary insensitivity ⇒ robust clustering | ✓ Lean | ✓ Lean | ✓ Lean |
| 9 | Robust clustering ⇒ boundary insensitivity | ✓ Lean | ✗ Lean | ✗ Lean |
| 10 | Boundary insensitivity ⇒ zero-freeness | ✓ Lean | ✓ Lean | ✓ Lean |
| 11 | Robust clustering ⇒ zero-freeness | ✓ Lean | **Open 3** | **Open 3** |
| 12 | Zero-freeness ⇒ robust clustering | ✗ Lean | ✗ Lean | ✗ Lean |

## Inheritance under all open restrictions

Does a property holding uniformly on the original cubes $\mathcal{F}$ automatically pass to every open subcube in $\mathcal{F}^{\square}$?

| Row | Property | 2D | ≥3D |
| ---: | --- | :---: | :---: |
| 1 | Spectral gap | ✓ Lean | ✗ Lean |
| 2 | Rapid mixing | ✓ Lean | ✗ Lean |
| 3 | MLSI | ✓ Lean | ✗ Lean |
| 4 | Boundary insensitivity | ✓ Lean | ✗ Lean |
| 5 | Robust clustering | ✓ Lean | ✗ Lean |
| 6 | Original zero-freeness | ✗ Lean | ✗ Lean |

> [!NOTE]
> In $d \ge 3$, all six failures of inheritance are witnessed by a single commuting family in Lean (an exposed low-temperature Ising plane whose couplings are canceled in the full cube by auxiliary spins above the cut).

---

## Trace a claim to its proof

- **Interactive PDF:** Download the [full proof PDF](gibbs-two-tables-proofs.pdf) to use its internal hyperlinks—click any table mark on page 1 to jump straight to its proof or conjecture. The last page links to each technical appendix.
- **Companion spatial tests:** [Separated complex fields](spatial-tests/boundary-zeros.pdf) · [Four real partition functions](spatial-tests/Four-partition-functions.pdf).
- **[Cell-by-cell Lean checks](lean/CheckTables.lean)** state each of the 43 results with its hypotheses. Open cells appear only in comments. The table below links to the proofs.

| Table cells covered | Lean file |
| --- | --- |
| Implications 1–4, 7, 8, and 10 in all dimensions | [Verified.both_seven](lean/Gibbs/Tables/Restrictions.lean#L35-L36) |
| Local rapid mixing implies local MLSI, row 5 | [local_rapid_mlsi](lean/Gibbs/Tables/Restrictions.lean#L8-L9) |
| Planar implications 5–6 and the six-property equivalence with inheritance | [Planar.lean](lean/Gibbs/Tables/Planar.lean) |
| Planar implications 9 and 11, plus robust clustering under restrictions | [Robust.lean](lean/Gibbs/Tables/Robust.lean) |
| Implications 9 and 12 fail for both global and local families in $d \ge 3$ | [Verified.gauge](lean/Gibbs/Loop/Counterexamples.lean#L43-L48) |
| Implication 12 fails in 2D even with zero-freeness on every open subsquare | [Verified.planar_zero_robust](lean/Gibbs/Terminals/Counterexample.lean#L10-L18) |
| Inheritance of zero-freeness fails in 2D, row 6 | [Verified.planar_zero_local](lean/Gibbs/Padding/Counterexample.lean#L8-L11) |
| All six higher-dimensional failures of inheritance | [Verified.failures](lean/Gibbs/Tables/Verified.lean) |

**Sources & verification:** [Modular LaTeX & finite checks](source/README.md) · [Single-file LaTeX](gibbs-two-tables-proofs.tex) · [Lean build & proof guide](lean/README.md) · [Axiom audit script](lean/Audit.lean) · [Recorded audit output](lean/Verification.txt)

---

## Where to contribute

- **Open 1 (global gap / rapid mixing $\Rightarrow$ MLSI in $d \ge 3$):** Pinpoint where open restrictions enter the local proof from rapid mixing (row 5) or from the spectral gap, and test whether a new argument or counterexample separates global from local behavior.
- **Open 2 (local spectral gap $\Rightarrow$ local MLSI in $d \ge 3$):** Test the higher-dimensional spectral-gap hypothesis across the entire restricted family $\mathcal{F}^{\square}$.
- **Open 3 (robust clustering $\Rightarrow$ zero-freeness in $d \ge 3$):** Distinguish the original weak complex zero-free condition from criteria allowing weaker perturbations, or check whether a higher-dimensional counterexample keeps robust clustering on every open cut.

---

[← Home](../README.md) · [Community notes](notes/) · [Submit a note](../CONTRIBUTING.md) · [Next: 2 · Mixing times →](../mixing-times/README.md)
