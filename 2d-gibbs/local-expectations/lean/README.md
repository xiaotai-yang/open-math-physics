# Classical estimation of local observables in 2D Gibbs states, in Lean

A Lean 4 formalization, in progress, of *Classical estimation of local observables in two-dimensional quantum Gibbs states* (28 pages). All numbers of theorems, lemmas and equations refer to this paper.

**Status: incomplete.** Theorem 1 is not verified yet. The table below says what is proved.

The paper assumes intermediate results of two manuscripts on the preparation of two-dimensional Gibbs states. Here they are not assumed. They are taken from the Lean library [GibbsDepth](../../thermal-sre/nearest-neighbor/lean), which proves them. The dynamics is the exact sampler of the library [Gibbs](../../../equivalences/lean).

The first goal is the theorem at a fixed temperature, as in the abstract: for fixed `βJ`, range, support size `k` and `ξ > 0`, a randomized program with random access and running time at most `C n³ (1 + T) ε⁻² (2n (1 + T)/ε)^ξ` bit operations. The explicit dependence on `βJ` and `k` in Eq. (6) comes later.

## Definitions to read first

| File | Contents |
| --- | --- |
| [Model.lean](LocalExpectations/Model.lean) | Qubits on the torus, the Gibbs state, the generator (9), the semigroup `𝒬_t` and the time `τ_O(a)` of Eq. (4) |
| [Labels.lean](LocalExpectations/Labels.lean) | Words of labels, conditional variances, the form `𝒟(f)` of Eq. (14) and the transition `P_cl` |
| [Measurement.lean](LocalExpectations/Measurement.lean) | A measurement with its weights `π_z` and states `σ_z`, Eq. (13), and the comparison inequality (16) |
| [Machine.lean](LocalExpectations/Machine.lean) | Randomized programs with random access. The running time counts bit operations. A program may depend on the size of the problem and on the accuracy, but not on the data |

## Progress

"Proved" means a complete proof from the three standard axioms of Lean, with no open hypotheses beyond those in the statement. An empty status means that nothing has been formalized yet.

| Paper | Lean | Status |
| --- | --- | --- |
| Theorem 1, local thermal estimation | | |
| Proposition 1, comparison | | |
| Proposition 2, computation | | |
| Section 3.1, the transition `P_cl` and the form `𝒟` | [Chain.lean](LocalExpectations/Chain.lean) | Proved: conditional means as projections, reversibility, `0 ≤ P_cl ≤ 1`, Eq. (14) and the first identity of Eq. (15) |
| Lemma 1, bias under a change of measure | | |
| Section 3.3, Eqs. (20) and (21) | `tilted_le`, `abs_tail_le`, `prob_gibbs_path_le` | Proved, for the event of a deviation of at least `a + u` |
| Lemma 2, positive sums | | |
| Lemma 3, local random choices | | |
| Section 4.3, exact measurement | `exists_dilation`, `supportedOn_circuit_conj` in [Dilation.lean](LocalExpectations/Dilation.lean) | Partial: a list of local isometries on blank registers extends to a local unitary circuit |
| Lemma 4, decay in one branch | | |
| Lemma 5, local influence | | |
| Lemma 6, cost of a boundary | | |
| Lemma 7, the two thermal inner products | | |
| Lemma 8, localized filters | | |
| Lemma 9, normalizing the short gates | | |
| Lemma 10, stability under rounding | | |
| Appendices B and C | | |

## Build

```sh
lake exe cache get
lake build LocalExpectations
lake env lean Audit.lean
```

`Audit.lean` checks the axioms of every declaration in the library.
