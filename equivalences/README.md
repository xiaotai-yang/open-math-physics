# 1 · Equivalences and restrictions

[Home](../README.md) · [Six-page guide](gibbs-two-tables.pdf) · [Proofs and 26 appendices](gibbs-two-tables-proofs.pdf) · [Verification report](gibbs-verification-status.pdf) · [Spreadsheet](gibbs-verification-status.xlsx)

The tables cover the exact on-site Chen–Kastoryano–Gilyén sampler on open cubes at fixed positive temperature. The Lean statements use qubits with uniformly bounded interaction range and incident strength. Terms may be noncommuting. See page 2 of the guide for the conventions.

**Global** requires uniform constants over the original family. **Local** includes every open-cube restriction, deleting crossing terms and recomputing the Gibbs state and generator. In the implication table the two-dimensional column covers both families. MLSI denotes the modified logarithmic Sobolev inequality. Its complete version allows an arbitrary finite quantum memory.

**Proved** and **Refuted** indicate Lean coverage of the formal statements. **Draft −** denotes a proposed counterexample awaiting verification. **Open** numbers refer to the three questions on page 6. An equivalence counts as one cell and requires both directions.

## Implications

| Row | Claim | 2D | ≥3D global | ≥3D local |
| ---: | --- | --- | --- | --- |
| 1 | Boundary insensitivity ⇔ MLSI | Proved | Proved | Proved |
| 2 | MLSI ⇔ complete MLSI | Proved | Proved | Proved |
| 3 | MLSI ⇒ rapid mixing | Proved | Proved | Proved |
| 4 | Rapid mixing ⇒ spectral gap | Proved | Proved | Proved |
| 5 | Rapid mixing ⇒ MLSI | Proved | Open 1 | Proved |
| 6 | Spectral gap ⇒ MLSI | Proved | Open 1 | Open 2 |
| 7 | MLSI stability under weak perturbations | Proved | Proved | Proved |
| 8 | Boundary insensitivity ⇒ robust clustering | Proved | Proved | Proved |
| 9 | Robust clustering ⇒ boundary insensitivity | Proved | Draft − | Draft − |
| 10 | Boundary insensitivity ⇒ zero-freeness | Proved | Proved | Proved |
| 11 | Robust clustering ⇒ zero-freeness | Proved | Open 3 | Open 3 |
| 12 | Zero-freeness ⇒ robust clustering | Draft − | Draft − | Draft − |

## Inheritance under all open restrictions

| Row | Property | 2D | ≥3D |
| ---: | --- | --- | --- |
| 1 | Spectral gap | Proved | Refuted |
| 2 | Rapid mixing | Proved | Refuted |
| 3 | MLSI | Proved | Refuted |
| 4 | Boundary insensitivity | Proved | Refuted |
| 5 | Robust clustering | Proved | Refuted |
| 6 | Original zero-freeness | Draft − | Refuted |

## Trace a claim to its proof

Download the [full PDF](gibbs-two-tables-proofs.pdf) to use its internal links. Select any mark on page 1 to reach its argument or conjecture. Page 105 indexes the appendices. The companion spatial tests treat [separated complex fields](spatial-tests/boundary-zeros.pdf) and [four real partition functions](spatial-tests/Four-partition-functions.pdf).

| Cells | Lean entry point |
| --- | --- |
| Implications 1–4, 7, 8 and 10, plus the local direction of row 5 | [Restrictions.lean](lean/Gibbs/Tables/Restrictions.lean) |
| Planar implications 5–6 and the six-property equivalence with inheritance | [Planar.lean](lean/Gibbs/Tables/Planar.lean) |
| Planar implications 9 and 11, plus robust clustering under restrictions | [Robust.lean](lean/Gibbs/Tables/Robust.lean) |
| All six higher-dimensional failures of inheritance | [Verified.lean](lean/Gibbs/Tables/Verified.lean) |

[Modular LaTeX and finite checks](source/README.md) · [Single-file LaTeX](gibbs-two-tables-proofs.tex) · [Lean build instructions](lean/README.md) · [Audit](lean/Audit.lean) · [Recorded output](lean/Verification.txt)

## Where to contribute

For Open 1, locate where a restriction enters a proof from rapid mixing or from the gap. For Open 2, test the higher-dimensional gap hypothesis on the entire restricted family. For Open 3, distinguish the original complex zero-free condition from criteria allowing weaker perturbations. For a draft refutation, identify the precise step you checked and whether it can be formalized.

[Community notes](notes/) · [Submit a note](../CONTRIBUTING.md) · [Mixing times](../mixing-times/README.md)
