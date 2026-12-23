# Classical estimation of local observables in 2D Gibbs states, in Lean

A Lean 4 formalization of *Classical estimation of local observables in two-dimensional quantum Gibbs states* (28 pages). All numbers of theorems, lemmas and equations refer to this paper.

**Status.** Theorem 1 is proved at every fixed temperature, without open hypotheses: `localEstimation` in [LocalAnalysisProof.lean](LocalExpectations/LocalAnalysisProof.lean), for the statement `LocalEstimation` in [TheoremOne.lean](LocalExpectations/TheoremOne.lean). The explicit dependence of the constant on `βJ` and on the support size `k` in Eq. (6) is not proved yet. The table below lists the parts.

The paper assumes intermediate results of two manuscripts on the preparation of two-dimensional Gibbs states. Here they are not assumed. They are taken from the Lean library [GibbsDepth](../../thermal-sre/nearest-neighbor/lean), which proves them. The dynamics is the exact sampler of the library [Gibbs](../../../equivalences/lean).

The theorem that is proved is the one in the abstract: for fixed `βJ`, range, support size `k` and `ξ > 0`, a randomized program with random access and running time at most `C n³ (1 + T) ε⁻² (2n (1 + T)/ε)^ξ` bit operations.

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
| **Theorem 1**, local thermal estimation | `localEstimation`, `localEstimationAt` in [LocalAnalysisProof.lean](LocalExpectations/LocalAnalysisProof.lean), the statement `LocalEstimationAt` in [TheoremOne.lean](LocalExpectations/TheoremOne.lean), the proof from Proposition 2 in [TheoremOneProof.lean](LocalExpectations/TheoremOneProof.lean) | **Proved at every fixed temperature.** The constant depends on `R`, `k`, `βJ` and `ξ`. Its explicit form in Eq. (6) is not proved |
| **Proposition 1**, comparison | `comparisonAt` in [PropositionOne.lean](LocalExpectations/PropositionOne.lean), `exists_instrument_comparison` in [InstrumentComparison.lean](LocalExpectations/InstrumentComparison.lean), `ComparisonAt` in [Statement.lean](LocalExpectations/Statement.lean) | **Proved at every fixed temperature.** The statement includes the decay of correlations in every branch, because otherwise a measurement with one label would satisfy it. The explicit constant `exp (exp (C (1 + b)⁴))` (`ComparisonTheorem`) is stated only |
| **Proposition 2**, computation | `propositionTwo`, `localAnalysis` in [LocalAnalysisProof.lean](LocalExpectations/LocalAnalysisProof.lean), `propositionTwo_of_rules` in [PropositionTwoProof.lean](LocalExpectations/PropositionTwoProof.lean), the statement `PropositionTwo` in [Implementation.lean](LocalExpectations/Implementation.lean) | **Proved at every fixed temperature.** The preparation of a label, one step of the chain and the mean in the branch of a label are programs with at most a constant times `(2^p 2n / η)^ξ` operations for one local computation. The explicit form of Eq. (17) is not proved |
| Section 3.1, the transition `P_cl` and the form `𝒟` | [Chain.lean](LocalExpectations/Chain.lean) | Proved: conditional means as projections, reversibility, `0 ≤ P_cl ≤ 1`, Eq. (14) and the first identity of Eq. (15) |
| Lemma 1, bias under a change of measure | `Measurement.abs_mean_sq_mul_le` in [BiasBound.lean](LocalExpectations/BiasBound.lean) | Proved, for every real center μ, together with Eqs. (11), (13) and (15) |
| Section 3.3, Eqs. (20) and (21) | `tilted_le`, `abs_tail_le`, `prob_gibbs_path_le` | Proved, for the event of a deviation of at least `a + u` |
| Lemma 2, positive sums | | |
| Lemma 3, local random choices | `random_choices_vertices`, `random_choices_edges`, `BoxChoices.mean_prod_number` in [RandomChoices.lean](LocalExpectations/RandomChoices.lean) | Proved, for the vertices and the edges of the mesh. The laws do not depend on the size of the mesh. λ need not be dyadic. No bound for the number of choices or for the smallest probability is given. A small gap in the paper's choice of boxes is repaired, see below |
| Section 4.1, the two passes | `localPassesAt`, `uniformPassesAt` in [UniformPasses.lean](LocalExpectations/UniformPasses.lean), definitions in [Passes.lean](LocalExpectations/Passes.lean) and [PassFamily.lean](LocalExpectations/PassFamily.lean) | Proved at a fixed temperature: the passes of the depth paper with bounds that do not depend on the volume. Every term of the references is bounded below. The data at a disk or a corridor depend only on the Hamiltonian near it and on the replacements at its ends |
| Section 4.3, exact measurement | `exists_instrument` in [LocalMeasurement.lean](LocalExpectations/LocalMeasurement.lean), `exists_measurementSetup` in [MeasurementSetup.lean](LocalExpectations/MeasurementSetup.lean), `Pattern.exists_layers`, `Pattern.exists_branchList` in [BranchVector.lean](LocalExpectations/BranchVector.lean), `HasOperations.heatBath_eq` in [BranchMeans.lean](LocalExpectations/BranchMeans.lean) | Proved: a bounded number of rounds of local steps that write digits. Every outcome has a probability bounded below, and the branch of every label, also with the steps near two sites left out, is a pattern of the two passes. Such a branch, Eq. (37), is a positive number times a constant number of layers of local gates on blank spins. The conditional law of one digit is a quotient of two means of local operators in such a branch |
| Lemma 4, decay in one branch | `exists_branch_decay_torus`, `exists_branch_decay` in [BranchDecay.lean](LocalExpectations/BranchDecay.lean) | Proved, for the output of every ordered part of the list of gates. The decay length is an explicit constant times the ninth power of the diameter of the first gates |
| Lemma 5, local influence | `Instrument.exists_localInfluence` in [LabelInfluence.lean](LocalExpectations/LabelInfluence.lean), `exists_branch_clusters` in [BranchLists.lean](LocalExpectations/BranchLists.lean) | Proved for the labels, in the form that Lemma 6 needs. The hypothesis, the decay of correlations in the vectors in which the measurements near two sites are left out, is proved for all label patterns of the two passes |
| Lemma 6, cost of a boundary | `LocalInfluence.condVar_le`, `LocalInfluence.sum_box_le` in [BoundaryCost.lean](LocalExpectations/BoundaryCost.lean) | Proved at a fixed temperature, by the row argument after the lemma: the constant is `exp (C (ℓ + 1))` with a C that depends on the temperature. The form (43) with `C Δ ℓ` is not proved |
| Lemma 7, the two thermal inner products | `neg_overlap_generator_le`, `Measurement.one_sub_overlap_le` in [ThermalForms.lean](LocalExpectations/ThermalForms.lean) | Proved, with the constants 2 and 4 card κ for card κ jumps, together with Eqs. (8)–(10), (45), and (48) for the jumps |
| Lemma 8, localized filters | `exists_localizedJump`, `exists_localizedTerm` in [LocalFilter.lean](LocalExpectations/LocalFilter.lean), with Eq. (50) in [CutBoxes.lean](LocalExpectations/CutBoxes.lean) | Proved. The parts are indexed by the scales of the thermal decomposition instead of all radii. The constant for the first part is 8 |
| Section 6.3, Eqs. (52)–(56) | `jumpForm_local_le`, `timeZero_local_le`, `comparison_of_local` in [LocalForms.lean](LocalExpectations/LocalForms.lean) | Proved, for any measurement that a unitary circuit reads off, from local parts of the jumps and of the energy and from the bounds (51) for their boxes. Together with Lemma 7 this gives (16) |
| Lemma 9, normalizing the short gates | `Nested.norm_correction_le`, `gprod_mulVec_eq_normal` in [Normalize.lean](LocalExpectations/Normalize.lean), `exists_normal_family` in [NormalizeFamilies.lean](LocalExpectations/NormalizeFamilies.lean), and Section 7.2 in [NearList.lean](LocalExpectations/NearList.lean) | Proved, also for gates that depend on the input bits: the unitary part and the corrections are local functions of the bits, with explicit bounds |
| Section 7.4, one expansion and the grid | `exists_branch_localMeans` in [BranchLocalMeans.lean](LocalExpectations/BranchLocalMeans.lean), `exists_branchMean` in [BranchMean.lean](LocalExpectations/BranchMean.lean), `quotient_of_unnormalized` in [LocalMean.lean](LocalExpectations/LocalMean.lean), `Letter.localSum_prod` in [GridAmplitude.lean](LocalExpectations/GridAmplitude.lean), the numbers in [AssemblyNumbersProof.lean](LocalExpectations/AssemblyNumbersProof.lean), definitions in [LocalWords.lean](LocalExpectations/LocalWords.lean) and [WordExpectation.lean](LocalExpectations/WordExpectation.lean) | Proved without random choices: the mean of a local operator in a branch is a quotient of two sums of products of local functions of the input bits, up to an explicit error. For all large tori the numbers of terms and of bits are at most a constant times `(2^p 2n / η)^ξ` |
| Section 7.1, the long gates | `exists_longGateWords` in [LongGates.lean](LocalExpectations/LongGates.lean), with [DysonWords.lean](LocalExpectations/DysonWords.lean), [StepWords.lean](LocalExpectations/StepWords.lean) and [CorrectionWords.lean](LocalExpectations/CorrectionWords.lean) | Proved: a thermal correction of a length between a small power of `log Q` and `log Q` is one plus a small sum of short words of local operators, up to an error `e^(-E)`. The operators are local functions of the input bits |
| Lemma 10, stability under rounding | `norm_flow_sub_le`, `exists_input_precision` in [Rounding.lean](LocalExpectations/Rounding.lean) | Proved without the factor `1 + nΔ` of Eq. (68), with the consequences for rounded data in Appendix A. The count of the input bits is not included |
| Eq. (6), explicit dependence on `βJ` | `LocalEstimationExplicit` in [ExplicitStatements.lean](LocalExpectations/ExplicitStatements.lean) | Stated for fixed `k`, with the constant `exp (exp (C (1 + βJ)⁴))`. In progress |
| Appendices B and C | | Not needed here. They find the coefficients of Lemma 2 by an algorithm. The programs in this formalization may contain finite tables, so only the sizes of these lists matter |

## Differences from the paper

- **Model of computation.** The paper speaks of an algorithm. Here there is one program for every choice of `L`, `T` and `ε`, with random access and with a count of all bit operations, and it has to work for all Hamiltonians, observables and layouts of the input. This is the same as for families of circuits. It is not proved that one algorithm generates these programs, so their finite tables count as part of the program and not as part of the running time.
- **Geometry.** The lattice is the periodic square `Site L`. An open square is included: a set of diameter at most `R` in the open square has diameter at most `R` on the torus, so its Hamiltonian is one on the torus whose terms across the boundary vanish.
- **Lemma 3.** The paper cuts each axis of the mesh into pieces with lengths in `[D, 1.08 D]`. This is not possible for some lengths of the axis below `13 D`, for example between `1.08 D` and `2 D`. Here a small mesh is treated as one box. The lemma is not affected.
- **Lemma 5.** The paper compares prefixes of the preparation of a branch. For the labels this is not needed: the measurements near a site can be done last, so the influence of a label is a statement about local operators in one vector. No local dependence of the preparation on the labels is used.
- **Section 7.** The paper samples the words of an expansion at random and accepts a proposed label with the right probability. Here all words with at most `N` letters are listed, so an update and a branch mean are computed deterministically. The number of words is larger than any power of `log n`, but smaller than any power of `n`. This gives the theorem at a fixed temperature with the factor `(n (1 + T) / ε)^ξ`, but not the explicit form of Eq. (17).
- **Lemma 10.** The drift is a real-time integral with a weight that does not depend on the spectrum. So the cutoff of the multiplier in the paper, and the factor `1 + nΔ`, are not needed.

## Build

```sh
lake exe cache get
lake build LocalExpectations
lake env lean Audit.lean
```

`Audit.lean` checks the axioms of every declaration in the library.
