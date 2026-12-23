# Nearest-neighbor circuit depth for 2D Gibbs states in Lean

A Lean 4 formalization, in progress, of *Nearest-neighbor circuit depth for two-dimensional Gibbs states* (research draft of 124 pages, 22 December 2026). All numbers of theorems, lemmas and equations refer to this draft. The manuscripts in the parent folder number their results differently.

**Status: incomplete.** The geometric half of the paper is proved as stated. For the circuits a weaker bound is proved: the depth is a power of `E = log(2L/ε)` instead of `E / log(2 + E)`. So **Theorem 1 is not verified yet**.

Proved, without open hypotheses, for every Hamiltonian with range `r₀` and total strength at most `J` per site on the `L × L` torus, every `β ≥ 0` and every `0 < ε < 1/2`:

- **Theorem 2 and Corollary 1**, with the exponent `3` of the paper. Corollary 1: the Gibbs state is within trace distance `ε` of a mixture of pure states, each prepared from a product state by three layers of arbitrary unitaries on disjoint blocks of diameter at most `C min {L, exp(C (1 + βJ)³) + E / log(2 + E)}`. See [`block_diameter_three`](GibbsDepth/TwoRingPressure.lean). Theorem 2 is [`initialEnsembleTiles_three`](GibbsDepth/InitialEnsembleTiles.lean), with exactly one maximally mixed input spin in each tile of side comparable to the mesh.
- **Nearest-neighbor circuits of polylogarithmic depth.** If `E ≤ L^c₀`, the Gibbs state is within trace distance `ε` of a mixture of states prepared by nearest-neighbor circuits on the spins of the torus alone, with depth at most `exp(exp(C (1 + βJ)³)) + C E^k`. For fixed `ε` the condition holds on all large tori, but not on small ones. See [`polylog_depth`](GibbsDepth/PolylogTheorem.lean).

The constants `C`, `c₀ > 0` and `k` depend only on the dimension `q` of a spin and on the range `r₀`.

Not proved yet: the depth `C E / log(2 + E)` and the range `E ≤ L² / [1 + log(2 + L)]^p` of Theorem 1. The theorem is stated exactly and reduced to Propositions 2 and 3 of the paper. About the sharp depth only **conditional** theorems are proved: for `E ≤ L^(2 - κ)` with any fixed `κ > 0` it follows from seven statements that are still open. They are listed in [What is left for Theorem 1](#what-is-left-for-theorem-1). Work on the project is paused at this point (23 December 2026).

The table below lists every numbered result of the paper and says which ones have a complete Lean proof.

## Reading the main statement

| File | Contents |
| --- | --- |
| [Model.lean](GibbsDepth/Model.lean) | The torus, local Hamiltonians, Gibbs states, layers, depth and `minDepth` |
| [Statement.lean](GibbsDepth/Statement.lean) | `DepthTheorem q r₀`, the statement of Theorem 1, and Propositions 2 and 3 |
| [Reduction.lean](GibbsDepth/Reduction.lean) | `depth_of_regimes`: Propositions 2 and 3 and the cubic mesh bound imply Theorem 1 |
| [SharpStatement.lean](GibbsDepth/SharpStatement.lean), [SlackStatement.lean](GibbsDepth/SlackStatement.lean) | `SharpLargeTheorem q r₀` and `SlackDepthTheorem q r₀`: the sharp depth for `E ≤ L^c₀`, and for `E ≤ L^(2 - κ)` with every `κ > 0` |
| [SharpReduction.lean](GibbsDepth/SharpReduction.lean) | `sharp_large_depth_of_open`, `slack_depth_of_open`: both follow from explicit statements that are still open |

`DepthTheorem`, `AboveThreshold`, `BelowThreshold`, `SharpLargeTheorem` and `SlackDepthTheorem` are definitions of propositions. No axiom asserts them, and every theorem that uses an unproved result takes it as an explicit hypothesis.

## Progress by numbered result

"Proved" means a complete proof from the three standard axioms. "Partial" says which part is proved. "Stated only" means that there is a definition of the statement and no proof.

| Paper | Lean | Status |
| --- | --- | --- |
| Theorem 1, depth of a Gibbs ensemble | `DepthTheorem`, `depth_of_regimes`, `polylog_depth` | Partial: stated, and reduced to Propositions 2 and 3 and the mesh bound (12). Proved with a power of E in place of E / log(2 + E), for E ≤ L^c₀. With the sharp depth it is reduced to open statements, see below |
| Theorem 2, initial ensemble | `InitialEnsembleTiles`, `initialEnsembleTiles_three`, `initialEnsemble_gibbs` | Proved as stated, for every tiling with sides between m and 2m, with c₁ = 1, for all tori of side at least m, and for every B. The later files use the form `InitialEnsemble`, proved in `initialEnsemble_three`. `initialEnsemble_four` is a shorter route with one ring and the exponent 4 |
| Lemma 1, weights after corrections | `transformed_ensemble`, `normalize_replace` | Proved |
| Proposition 1, ensemble at a larger length | `EnsembleAtLength`, `ensembleAtLength_of_steps`, `amplitudesAtLength_of_steps`, `weakFormChange` | Proved in its geometric form, from the initial ensemble at any mesh. The gates at the larger length are arbitrary unitaries on blocks, without circuits |
| Lemma 2, grouping a unitary frame | `block_grouping`, `box_grouping`, `hasDepth_of_blockLayers` | Proved, with constant 24 |
| Corollary 1, unrestricted block gates | `block_diameter_three`, `block_diameter`, `blockDiameter_of_initial` | Proved. The choice of length (21), the error, the block grouping, the small tori and the case q = 1 are included |
| Proposition 2, above the threshold | `AboveThreshold`, `FastUpdates.exists_reachAbove`, `smallAbove_of_inputs` | Partial: stated. For E ≤ L^(2 - κ) it is reduced to open statements, see below |
| Proposition 3, below the threshold | `BelowThreshold`, `smallBelow_of_inputs` | Partial: stated. For E ≤ L^(2 - κ) it is reduced to open statements, see below |
| Section 4.1, one angle, Eqs. (35)–(37) | `exists_angle`, `one_angle`, `one_angle_circuit` | Proved |
| Proposition 4, amplification | `amplification`, `HasBlock.amplify` | Proved, with circuits and with the rotation that adjusts the scale, and with error at most 11δ |
| Lemma 3, positive sums on an overlap graph | `polymerSum_pos`, `polymer_expansion` | Proved, including the matrix consequence (67) |
| Lemma 4, preserving a small marginal | `exists_pure_ensemble` | Proved, with the constant 32 |
| Lemma 5, entropy bound for a Gibbs state | `gibbs_norm_le`, `Interaction.gibbs_norm_le` | Proved, with the exponent of the paper and constant 3 |
| Proposition 5, thermal list | `thermal_list`, `thermal_factorization`, `correction_size_norm`, `exists_thermal_blocks` | Proved: the exact factorization (10) with the layers, sizes and counts of Eq. (11), for a sequential order of the restorations. Circuits of polynomial cost for the corrections are in `exists_thermal_blocks` |
| Proposition 6, thermal words | `exists_thermal_blocks`, `wnorm_thermal_gate_le`, `fewBody_gram` | Partial: circuits for all corrections with a cost polynomial in the length and in the logarithm of the error, instead of words with a nearly linear number of records. The bounds for the geometric argument, with Eq. (423), are included |
| Lemma 6, two strip bounds | `strip_edge`, `strip_axis`, `unrotated_product` | Proved for every state, singular ones included |
| Lemma 7, pressure integral | `pressure_integral`, `integrable_log_nu` | Proved, with the constant π/4 of the paper |
| Lemma 8, decay at each boundary term | `buffer_decay`, `buffer_decay_groups`, `buffer_cmi_decay` | Proved with explicit constants, for compatible marginals and for the Gibbs state. The proof corrects Eqs. (140) and (142), see below |
| Lemma 9, channel for the bounded tests | `bounded_tests_channel` | Proved, with the constant √2 of the paper |
| Lemma 10, averaging over receivers | `many_receivers`, `recorded_receivers` | Proved with constant 8, and the recorded version (201) |
| Lemma 11, partial-transpose tests to trace distance | `tests_to_trace` | Proved for every state, singular ones included |
| Lemma 12, measuring earlier emissions | `earlier_emissions`, `earlier_emissions_record` | Proved |
| Proposition 7, measurement on the copies | `copy_measurement`, `copy_measurement_two_scales`, `exterior_information` | Proved, for one and for two accuracies, with the exterior version (213) |
| Lemma 13, moving the unitary | `oriented_base`, `oriented_regular`, `oriented_errors`, `Scales.tiltAmp_cut` | Proved, Eqs. (214) and (249), with exact cuts, for the original interaction and after deleting any set of terms |
| Lemma 14, positive regrouping | `separated_signs`, `separated_signs_edges`, `positive_regrouping`, `positive_regrouping_edges` | Proved, for vertices and edges, with the matrix form (237)–(238) used in Section 11.4 |
| Lemma 15, entropy on reserved regions | `gibbs_norm_le_on`, `exists_density_on` | Proved for the disks and corridors: only the ordinary spins of the region are counted, and the other terms are arbitrary. The version for a pocket, Eq. (229), is not needed on the route taken here |
| Lemma 16, one mixed spin from a channel | `one_mixed_spin` | Proved, with references and the constant 32 |
| Proposition 8, assembly | `assembly`, `exact_replacement_list`, `exists_insertion_row`, `exists_firstPass`, `exists_secondPass` | Proved, without pockets: the abstract theorem of Section 11.4, and its hypotheses for the disks and corridors of the mesh with one ring |
| Lemma 17, locality after a change of basis | `CoreHam.line_locality`, `CoreHam.line_locality_self`, `exists_line_locality` | Proved for any list of gates with a bounded cost per length, with large terms and walls at the ends of a line. The conditions are verified for the lines of the mesh |
| Lemma 18, polar factor and logarithm | `polar_log_local`, `norm_root_conj_le`, `norm_relative_commutator_le`, `norm_root_conj_sub_le`, `polar_stable` | Proved, with Eqs. (254)–(255) and (263)–(268); the locality input (247) is a hypothesis here and is the subject of Lemma 17 |
| Proposition 9, moving a pressure correction | `BoundaryTest.pressure_move`, `LogTest.log_trace_amplitude`, `LogTest.norm_correction_le` | Proved, Eqs. (269)–(271), by a direct comparison of two Hamiltonians. The locality input (247) is a hypothesis, as for Lemma 18 |
| Lemma 19, recovery across a wide buffer | `exists_uniform_recovery`, `exists_uniform_recovery_poly`, `exists_uniform_recovery_closed` | Proved, for cuts whose lines may end at large terms, and in a simpler form for closed lines. The errors are `C_p m^(-p)` for every p, where the paper writes `m^(-p)`. The norms of the terms and the volume are assumed to be polynomial. The general form with ends is not applied to a concrete geometry |
| Corollary 2, compatible pressure | `exists_compatible_pressure`, `exists_compatible_pressure_poly`, `exists_compatible_pressure_closed` | Proved under the same conditions, with a polynomial bound on the norm of the added term |
| Proposition 10, linked operations | `linked_operations`, `linked_cut`, `AmpCut.exists_linked`, `CutFamily.pass` | Proved from explicit locality estimates near the two bands: for matrices, for a cut around a region of spins, and for one or several cuts of an amplitude given by a restoration. The estimates are verified for all cuts at the disks and at the corridors of the mesh |
| Lemma 20, partially matched strip | `partially_matched_strip_of_split`, `partially_matched_strip`, `exists_ordinary_reference` | Proved, with a better power of the errors. The first version needs only Lemma 8 across a strip away from the endpoints; the second is the paper's, with the reference state of Eq. (285), which is constructed for all ordinary Hamiltonians |
| Proposition 11, separate fields to a joint pressure | `pressure_le_of_fields`, `pressure_le_of_fields_of_reference` | Proved in both forms, Eqs. (325) and (326) |
| Proposition 12, opening the first ring | `exists_first_ring_comparison`, `exists_first_mesh_comparison` | Proved for openings of radius of order (1 + βJ) log s, any fixed power of log s marks, and a ring with log r = O((1 + βJ)² log s), with the error 2 (log s)^(-a) for every a. The paper needs the error 1/100 |
| Lemma 21, sweep step | `sweep_step`, `SweepGeometry.cmi_sweepState_le` | Proved, with the iteration (357) |
| Proposition 13, opening the main ring | `exists_two_ring_comparison`, `exists_first_trial`, `exists_two_ring_trials`, `exists_main_comparison` | Proved, with log r = O((1 + βJ)² log s) and with the error 2 r^(-a) for every a. The first squares at the marks of the main ring and the trials are those of Sections 15.1 and 15.2. A version with one ring is in `exists_ring_comparison` |
| Lemma 22, many strips | `many_strips_decay`, `many_strips_cmi_decay` | Proved, Eq. (376) with rate 1/2 and a constant that does not depend on the number of strips. The remark on vector errors at the ends is not included |
| Theorem 3, initial ensemble at the cubic scale | `initialEnsemble_three`, `meshPasses_two` | Proved, for the lengths in `LengthConsts.twoLengths` instead of Eq. (361), and without pockets, with one maximally mixed spin in each tile. The form (391) with all inputs in the state 0 is not included |
| Lemma 23, Gram estimate to an exact operation | `gram_match`, `exists_unitary_of_gram_eq` | Proved, with constant 6 |
| Lemma 24, stability under local perturbations | `local_stability`, `noise_cancellation` | Proved, with Eqs. (416)–(417) |
| Lemma 25, making room for quantum codes | `MakingRoom.noisy_resolution`, `making_room` | Proved, with the bounds of Section 17.4 for the weak product at the new length |
| Lemma 26, moving a change through a partial trace | `transport` | Proved, with the exponents of the paper |
| Lemma 27, positive product laws | `product_laws`, `transport_product_laws` | Proved |
| Proposition 14, one change of scale | `weakFormChange`, `local_replacement_patch`, `product_conversion_patch`, `circuitStep_of` | Partial: the geometric part is proved, with at most 100 layers. The version with the circuits of Sections 18.7–18.8 is reduced to three open statements, see below |
| Lemma 28, short classical labels | `short_labels` | Proved. Circuits for codes with such labels are in `exists_encoder` |
| Lemma 29, quantum compression | `quantum_compression` | Proved; circuit size not addressed |
| Lemma 30, reusing the input | `exists_exact_hiding`, `exists_encoder`, `exists_hiding_code` | Replaced: a simpler code that hides a product density from all few-site operators, exactly, with exact circuits for the encoder |
| Lemma 31, one operation on all columns | `local_replacement_patch` | Replaced: the comparison of the two Gram matrices is part of the exact replacement at one tile, for the simpler code. The version with circuits is `PatchVisit.patchVisit_of_transport`, with the transport as a hypothesis |
| Lemma 32, implementing the transport | `GradedTransportStatement`, `graded_identity`, `exists_coordinates` | Partial: replaced by a version with a formal parameter. It is stated, and proved in part: the identity for power series and the coordinates of the new densities, but not the bounds and the circuits |
| Lemma 33, explicit unitary extension | `exists_extension`, `exists_extension_two`, `gramBlocks` | Proved, with circuits for the unitary itself in place of its exponential form |
| Lemma 34, an invertible approximation | `ExactData` | Not needed on the route taken here: a weak gate `g` is given by exact blocks of `y` and `r` with `g - 1 = y (1 + r)⁻¹`, and no exact block of the inverse is needed |
| Lemma 35, repair on the data | `data_repair`, `ExactRoom.exact_repair` | Proved, with at most 442 layers. In `exact_repair` the common amplitude is that of the thermal list, and its approximate gates are constructed in the proof |
| Lemma 36, finite inverse blocks | `exists_finite_contraction`, `exp_contraction_poly`, `contraction_poly` | Proved, for every accuracy and every real time, with polynomial cost. The error of the given block of A stays in the bound. "Contraction" means a block at scale 1 |
| Proposition 15, physical inverse presentation | `CircuitScalesStatement`, `circuitScales_of_open` | Partial: stated in another form, with weak and unitary gates in place of the inverse list, and reduced to three open statements, see below |
| Lemma 37, uniform gap and locality | `exists_localRows`, `exists_gap_of_preparation`, `parent_gap` | Proved, for all sublists of a preparation whose gates are sorted by length |
| Lemma 38, localizing the line projection | `exists_line_projection`, `exists_line_projection_of_preparation` | Proved, without the factor L^C of Eq. (524) |
| Lemma 39, parallel execution of a sparse word | `ExecTheorem`, `Exec.Setup.sum_key_prod` | Partial: stated in another form. The geometry of the regions, the padding and the average over the key are proved, but not the circuits of the regions |
| Lemma 40, blank sites from low weight | `blank_sites`, `blank_sites_prescribed` | Proved, with constants α, κ that do not depend on q. The reversible code is a short recursion, see below |
| Lemma 41, workspace for a short preparation | `short_preparation_workspace`, `short_preparation_workspace_prescribed` | Proved |
| Lemma 42, addition using occupied helpers | `occupied_additions`, `depthOn_ctl_special` | Proved, on the torus and inside boxes. Half of the sites may be controls |
| Lemma 43, product word phase | `word_phase`, `word_phase_on`, `word_phase_exp`, `prepared_phase` | Proved, for every list of states, with the error C √m exp(-c L²) for m states |
| Lemma 44, products on a restricted chart | `ThermalExpansions`, `TorusExpansions` | Stated only, in another form: sums over words of local operations for the gates themselves |
| Lemma 45, time of the restricted calculations | `FastPhases`, `exists_phase_program` | Stated only. `exists_phase_program` gives the phase from the executor and a sum over words |
| Lemma 46, borrowed sites | `exists_weight_concentration`, `exists_blank_circuit` | Partial: proved for large tori, with a simpler proof. A unitary frame is not included and not needed, since it is applied last. On short tori one update starts from the word of zeros, so that Lemma 40 is enough (`exists_parallel_circuits`) |

## What is left for Theorem 1

Write `E = log(2L/ε)`. These two theorems are proved in [SharpReduction.lean](GibbsDepth/SharpReduction.lean), with the open statements as explicit hypotheses:

- `sharp_large_depth_of_open`: the depth `exp(exp(C (1 + βJ)³)) + C E / log(2 + E)` for `E ≤ L^c₀`, from the first four statements of the table.
- `slack_depth_of_open`: the same depth for `E ≤ L^(2 - κ)`, for every `κ > 0`, from all seven.

| Open statement | What it says | Proved towards it |
| --- | --- | --- |
| `RoomStatement` | Making room for the codes (Lemma 25 and Section 17.4) when all weak gates have exact circuits | All steps, in [ExactRoomFrame.lean](GibbsDepth/ExactRoomFrame.lean), [ExactRoomNoise.lean](GibbsDepth/ExactRoomNoise.lean) and [ExactRoom.lean](GibbsDepth/ExactRoom.lean). The assembly is missing |
| `PhysicalFramesStatement` | Exact circuits for the unitary gates of a change of scale, which borrow work sites near them | The algebra of the defects, in [PhysicalFramesAux.lean](GibbsDepth/PhysicalFramesAux.lean). The geometry is missing |
| `GradedTransportStatement` | The transport of Lemma 26 as a polynomial in a formal parameter, with circuits, in place of Lemma 32 | The identity for power series, in [GradedTransportAux.lean](GibbsDepth/GradedTransportAux.lean); the coordinates of the new densities, in [GradedTransportCoords.lean](GibbsDepth/GradedTransportCoords.lean). Some bounds and all circuits are missing |
| `FastPhases` | Circuits of depth `O(E / log E)` for the phases about local kernel projections, Sections 20–23 | The projection as a series in the gates, and programs for the phases from `ExecTheorem`, in [ProjectionExpansion.lean](GibbsDepth/ProjectionExpansion.lean) and [PhasePrograms.lean](GibbsDepth/PhasePrograms.lean). The expansion of the thermal gates, `ThermalExpansions`, is missing |
| `ExecTheorem` | A sum over words of local operations is executed in a depth of the order of the side of a box, in place of Lemma 39 | Everything except the circuits of the regions and the last assembly, in [ExecIdentity.lean](GibbsDepth/ExecIdentity.lean) and [ExecProgram.lean](GibbsDepth/ExecProgram.lean) |
| `SerialPreparationStatement` | One update of the whole torus, with the operations one after the other | The executor `serial_exec` in [SerialExec.lean](GibbsDepth/SerialExec.lean), and the steps for a sum over words in [SerialUpdate.lean](GibbsDepth/SerialUpdate.lean) |
| `TorusExpansions` | The product of all gates of a branch as one sum over words on a small torus | The algebra and the circuits of such sums, in [SparseCalculus.lean](GibbsDepth/SparseCalculus.lean) and [SparseCircuits.lean](GibbsDepth/SparseCircuits.lean) |

The remaining range `L^(2 - κ) ≤ E ≤ L² / [1 + log(2 + L)]^p` of Theorem 1 is not covered by these reductions. For it only the exact treatment of the weak gates in a bounded number of groups, Section 26, is proved (`circuitSum_of_branchSum` in [WeakGroups.lean](GibbsDepth/WeakGroups.lean)).

For the open statements there are only proofs or plans on paper, so one of them could still turn out to be wrong as it is stated. That would not affect the results that are marked as proved.

## Other proved ingredients

These are used in the paper without a number, or stated only as displayed equations.

| Result | Lean |
| --- | --- |
| Supports, partial expectation and averages over Weyl operators | [Support.lean](GibbsDepth/Support.lean), [Twirl.lean](GibbsDepth/Twirl.lean) |
| Lieb–Robinson bound and restriction of an evolution, Eqs. (96), (245), (525), (526) | [LiebRobinson.lean](GibbsDepth/LiebRobinson.lean) |
| Entropies of many registers: chain rules, continuity (52), records, channels, canonical vectors, pressure (54) | [Registers.lean](GibbsDepth/Registers.lean), [RegisterChannels.lean](GibbsDepth/RegisterChannels.lean) |
| A norm that charges for the size of a support, and evolutions in this norm | [CellWeights.lean](GibbsDepth/CellWeights.lean), [WeightedFlow.lean](GibbsDepth/WeightedFlow.lean), [WeightedEvolution.lean](GibbsDepth/WeightedEvolution.lean) |
| Products of gates: cones, ratios after a local change, norms, layering | [GateCalculus.lean](GibbsDepth/GateCalculus.lean) |
| Regular amplitudes and exact cuts, Section 12.2 with Eqs. (249)–(251), for any schedule and any rule of local gates | [RegularAmplitude.lean](GibbsDepth/RegularAmplitude.lean) |
| Replaced amplitudes: a restoration with new terms and additional seams, their regular form, their cuts and their dependence on local data, Section 16.2 | [SeamAmplitude.lean](GibbsDepth/SeamAmplitude.lean) |
| Lists of gates along lines and closed curves, with large gates at the ends of lines: a cost calculus that supplies the hypotheses of Lemma 17 and of Eq. (249) | [LineLists.lean](GibbsDepth/LineLists.lean) |
| Paired information and the isometry of a memory, Eqs. (147)–(153) and (204) | [PairedInformation.lean](GibbsDepth/PairedInformation.lean) |
| Correcting one marginal, Eqs. (305)–(309) | [MarginalFix.lean](GibbsDepth/MarginalFix.lean) |
| Lemmas 8 and 22 for registers: conditional information, compatible pressures and the split of a strip, from lower bounds on distances | [GibbsMarkov.lean](GibbsDepth/GibbsMarkov.lean) |
| The separation theorem: a pressure comparison for separate fields gives one for the full Hamiltonians, Sections 13.3, 14.4–14.6, 15.4 and 16.4, from bounds on conditional information as the only hypotheses on correlations, with one and with two length scales | [Separation.lean](GibbsDepth/Separation.lean), [SeparationTwoScale.lean](GibbsDepth/SeparationTwoScale.lean), [MarkovShields.lean](GibbsDepth/MarkovShields.lean) |
| Relative order from separable tests, Eqs. (365)–(367), and from comparisons of pressures, Eqs. (364)–(370) and (393)–(396) | [OrderCriterion.lean](GibbsDepth/OrderCriterion.lean), [OrderFromPressure.lean](GibbsDepth/OrderFromPressure.lean); for a cut around a region of spins, with Proposition 9 included, [OrderOnSpins.lean](GibbsDepth/OrderOnSpins.lean); for the disks of the mesh, Section 16.3, from the comparison of pressures at the ring and the regularity of the opened disks, [DiskOrder.lean](GibbsDepth/DiskOrder.lean) |
| The separation theorem with a reference state in place of a second accurate test, and the comparison of pressures for a disk with one ring, Sections 14.2–14.6, with all geometric and numerical conditions verified | [SeparationReference.lean](GibbsDepth/SeparationReference.lean), [RingMarkov.lean](GibbsDepth/RingMarkov.lean), [RingPressure.lean](GibbsDepth/RingPressure.lean) |
| The comparison of pressures for a ring with many sectors whose level lines pass through openings, Sections 15.3 and 15.4, as an abstract theorem | [SectorMarkov.lean](GibbsDepth/SectorMarkov.lean), [SectorPressure.lean](GibbsDepth/SectorPressure.lean) |
| The main ring with first squares at its marks, Section 15: one trial, the tree of trials, the chambers through the lateral openings, the absorption of the first squares into the openings of the ring, and all lengths | [FirstSquare.lean](GibbsDepth/FirstSquare.lean), [TwoRings.lean](GibbsDepth/TwoRings.lean), [TrialTree.lean](GibbsDepth/TrialTree.lean), [MainRing.lean](GibbsDepth/MainRing.lean), [TwoRingAbsorb.lean](GibbsDepth/TwoRingAbsorb.lean), [TwoRingScales.lean](GibbsDepth/TwoRingScales.lean), [TwoRingPressure.lean](GibbsDepth/TwoRingPressure.lean) |
| The comparison of pressures for a corridor, Section 16.4: separate fields on the two arms imply the inequality with error m^(-a), for any a, from the chamber structure and the clearance at the lines | [CorridorMarkov.lean](GibbsDepth/CorridorMarkov.lean), [CorridorPressure.lean](GibbsDepth/CorridorPressure.lean); for the corridors of the mesh, with all geometric hypotheses verified, [CorridorChambers.lean](GibbsDepth/CorridorChambers.lean) |
| Opening small squares by trials, Eqs. (342)–(346), and pressures from all assignments of successes, Section 14.2 | [Trials.lean](GibbsDepth/Trials.lean) |
| The geometry of a ring with openings, Section 14.3 | [RingGeometry.lean](GibbsDepth/RingGeometry.lean) |
| The geometry of a disk with openings: pieces, designated lines, heights, walls and counts, Section 16.1 | [DiskGeometry.lean](GibbsDepth/DiskGeometry.lean) |
| The mesh of disks and corridors: common marks at both ends of a corridor, splitting of all terms into squares and corridors, distances and counts, Section 16.1 | [MeshGeometry.lean](GibbsDepth/MeshGeometry.lean) |
| Closed curves and bands around the disks, with counts of the cells near curves and lines | [BandGeometry.lean](GibbsDepth/BandGeometry.lean) |
| The amplitude on the mesh with opened disks and fields, Section 16.2: the exact cuts at all disks and at all corridors, supports, zones, components, and the end regions of the lines | [MeshAmplitude.lean](GibbsDepth/MeshAmplitude.lean) |
| Lemma 17 on the mesh with opened disks, for terms far from the fields, at the ends of the lines and in the middle of a corridor | [MeshLocality.lean](GibbsDepth/MeshLocality.lean) |
| Proposition 10 for the cuts at all corridors of the replaced amplitude, for all openings and all fields with polynomially bounded norms, and the insertion of the corridors | [CorridorLinked.lean](GibbsDepth/CorridorLinked.lean), [MeshRegular.lean](GibbsDepth/MeshRegular.lean) |
| The relative order at a corridor from separable tests, Section 16.4, with an error that is any power of 1/m | [CorridorOrder.lean](GibbsDepth/CorridorOrder.lean) |
| The transport of changes to the output for both passes on the mesh, Section 11.4, with a coloring of the edges | [MeshTransport.lean](GibbsDepth/MeshTransport.lean) |
| Proposition 10 for the cuts at all disks of the mesh, and the insertion of the insides of the disks | [DiskLinked.lean](GibbsDepth/DiskLinked.lean) |
| The first pass of the assembly on the mesh, Section 16.3, with the regularity of the opened disks, Eq. (249), for one ring | [FirstPass.lean](GibbsDepth/FirstPass.lean), [OpenedRegular.lean](GibbsDepth/OpenedRegular.lean), [MeshLists.lean](GibbsDepth/MeshLists.lean) |
| The second pass of the assembly on the mesh, Section 16.4, and the initial ensemble with one ring | [SecondPass.lean](GibbsDepth/SecondPass.lean), [MeshTheorem.lean](GibbsDepth/MeshTheorem.lean) |
| The choice of all lengths of the mesh as functions of βJ and the cell size, as in Eq. (338) for one ring, the inequalities that the two passes need for any choice, and all numbers in the assembly | [MeshScales.lean](GibbsDepth/MeshScales.lean), [LengthFamily.lean](GibbsDepth/LengthFamily.lean), [InitialFromPasses.lean](GibbsDepth/InitialFromPasses.lean) |
| Tilings and colorings of the torus | [TorusGeometry.lean](GibbsDepth/TorusGeometry.lean) |
| Time-ordered exponentials with nonunitary generators | [Propagator.lean](GibbsDepth/Propagator.lean) |
| Comparison of an exact and a restricted schedule after a common similarity, Eq. (250) | [FlowProducts.lean](GibbsDepth/FlowProducts.lean) |
| Routing any permutation of an n₁ × n₂ box in depth 2(n₁ + n₂) | [Routing.lean](GibbsDepth/Routing.lean) |
| Preparing a branch by local updates in parallel: from circuits for the phases about local kernel projections and from blank sites to an exact ensemble with approximate circuits, Eq. (23). The circuits for the phases are a hypothesis | [LocalUpdates.lean](GibbsDepth/LocalUpdates.lean), [LocalUpdatesEnsemble.lean](GibbsDepth/LocalUpdatesEnsemble.lean) |
| The time averages in Eqs. (87) and (527) as finite sums of evolutions, with few terms and bounded coefficients | [Quadrature.lean](GibbsDepth/Quadrature.lean) |
| The difference of two evolutions as a nested average along paths of neighboring terms, with independent exponential gaps and factorial weights | [EvolutionWords.lean](GibbsDepth/EvolutionWords.lean) |
| Phases about kernel projections of local rows by circuits of polynomial depth, from blocks for the gates | [KernelPhase.lean](GibbsDepth/KernelPhase.lean) |
| Blocks for all gates of the thermal list with their frames, from blocks for single steps and single differences | [GateBlocks.lean](GibbsDepth/GateBlocks.lean), [SlowBlocks.lean](GibbsDepth/SlowBlocks.lean) |
| Operators that depend on registers: averages, ordered exponentials and nested commutators with one use of a block per level, with real parameters stored in binary on extra spins | [BlockRegisters.lean](GibbsDepth/BlockRegisters.lean) |
| The difference of two evolutions as a block at the scale of the Lieb–Robinson bound, with polynomial cost, Eqs. (94)–(98) | [LiebRobinsonWords.lean](GibbsDepth/LiebRobinsonWords.lean) |
| Blocks for the restoration steps and for the differences between two lengths, with polynomial cost | [ThermalBlocks.lean](GibbsDepth/ThermalBlocks.lean) |
| Absorption of rounding errors: weak local gates on a noisy product density give an exact mixture of pure product states, by Lemma 24 | [Absorption.lean](GibbsDepth/Absorption.lean) |
| One update of a known circuit state by weak local operators, exactly: on separated tiles with work spins from the known product input, or on one tile that may be the whole torus, after a compression that makes room | [KnownWord.lean](GibbsDepth/KnownWord.lean) |
| A product of layers of small gates as a product over tiles in four colours, exactly, with free sites near every tile | [TileProducts.lean](GibbsDepth/TileProducts.lean) |
| The assembly of the circuits of polylogarithmic depth, with all numbers | [PolylogDepth.lean](GibbsDepth/PolylogDepth.lean), [PolylogTheorem.lean](GibbsDepth/PolylogTheorem.lean) |
| Circuits in which all pairs of spins may interact: products, controlled circuits, synthesis, tests of words, and their embedding into the lattice | [FreeCircuits.lean](GibbsDepth/FreeCircuits.lean) |
| Blocks, Section 4.2: products with reuse of the work, linear combinations, selection by a register, partial matrix elements and traces, convergent series, Hamiltonian simulation, and the same circuits with nearest-neighbor gates in a box | [Blocks.lean](GibbsDepth/Blocks.lean) |
| Exact synthesis: every unitary on a connected region Λ has nearest-neighbor depth at most (144 q²)^\|Λ\| | [Synthesis.lean](GibbsDepth/Synthesis.lean) |
| Classical computation by free circuits in polylogarithmic depth: numbers in base q, sorting networks, prefix sums, tables, groups and joins of records, and their use inside blocks | [ClassicalFast.lean](GibbsDepth/ClassicalFast.lean), [ClassicalDigits.lean](GibbsDepth/ClassicalDigits.lean), [SortingNetwork.lean](GibbsDepth/SortingNetwork.lean), [ClassicalScans.lean](GibbsDepth/ClassicalScans.lean), [ClassicalTables.lean](GibbsDepth/ClassicalTables.lean), [ClassicalGroups.lean](GibbsDepth/ClassicalGroups.lean), [ClassicalJoin.lean](GibbsDepth/ClassicalJoin.lean), [ClassicalBlocks.lean](GibbsDepth/ClassicalBlocks.lean) |
| Sums with exponentially many terms as an average over a classical key, which is prepared once and copied to all regions of a box: a program for the regions gives circuits for the phases of the local updates | [KeyPreparation.lean](GibbsDepth/KeyPreparation.lean), [ExecGeometry.lean](GibbsDepth/ExecGeometry.lean) |
| One update of the whole torus without free sites, for a program with regions in parallel and for steps one after the other | [ParallelUpdate.lean](GibbsDepth/ParallelUpdate.lean), [SerialExec.lean](GibbsDepth/SerialExec.lean) |
| The local updates in depth `O(E / log E)`, with all numbers, from the change of scale with circuits and from circuits for the phases | [FastUpdates.lean](GibbsDepth/FastUpdates.lean) |
| The change of scale with circuits: the assembly of one step, its stages, the visits on the torus and on one patch, the repair with exact data, and the iteration, from the open statements above | [CircuitStep.lean](GibbsDepth/CircuitStep.lean), [CircuitStages.lean](GibbsDepth/CircuitStages.lean), [CircuitVisitsTorus.lean](GibbsDepth/CircuitVisitsTorus.lean), [PatchVisit.lean](GibbsDepth/PatchVisit.lean), [ExactRepair.lean](GibbsDepth/ExactRepair.lean), [ScaleIteration.lean](GibbsDepth/ScaleIteration.lean) |
| Codes that hide every product density exactly from operators on few sites, with exact encoders, and the uniform mixture of all messages as an average over unitaries | [ExactCodes.lean](GibbsDepth/ExactCodes.lean), [ExactHiding.lean](GibbsDepth/ExactHiding.lean), [CodeCircuits.lean](GibbsDepth/CodeCircuits.lean), [FinalCode.lean](GibbsDepth/FinalCode.lean) |
| Lemmas 23 and 33 with circuits, and a small block from the order of vanishing in a parameter | [GramBlocks.lean](GibbsDepth/GramBlocks.lean), [ColumnEncoders.lean](GibbsDepth/ColumnEncoders.lean), [GradedGram.lean](GibbsDepth/GradedGram.lean), [GradedBlocks.lean](GibbsDepth/GradedBlocks.lean) |
| Suzuki's product formulas of every even order for local terms, with an exact formula for the rest and its expansion into local terms | [ProductFormula.lean](GibbsDepth/ProductFormula.lean), [ResidualGenerator.lean](GibbsDepth/ResidualGenerator.lean) |
| Restoration steps as absolutely convergent sums over words of local events, with weights | [IntervalDyson.lean](GibbsDepth/IntervalDyson.lean), [LegWords.lean](GibbsDepth/LegWords.lean), [LegWeights.lean](GibbsDepth/LegWeights.lean), [StepWords.lean](GibbsDepth/StepWords.lean), [LegPieces.lean](GibbsDepth/LegPieces.lean) |
| Circuits for sums along chains, for truncated propagators, and for the main part of a restoration step | [ChainBlocks.lean](GibbsDepth/ChainBlocks.lean), [MainPropagator.lean](GibbsDepth/MainPropagator.lean), [MainBlocks.lean](GibbsDepth/MainBlocks.lean) |

## Differences from the paper

- **Lemma 8, Eqs. (140) and (142): an error in the proof, repaired here.** For a gate `G` inside `B`, Eq. (142) states `[VG, U] = [V, G U G†] G`. The two sides differ by `(G U G† - U) V G`, so this fails unless `G` and `U` commute, and with it the bound (140) with weight zero. The argument is correct for `V O - (V' O V'†) V` in place of the commutator, where `V'` is the product of the gates of `V` that do not meet `C`. The statement of the lemma is unchanged. See the header of [BufferDecay.lean](GibbsDepth/BufferDecay.lean).
- **Section 18.** The code of Eqs. (455)–(464) is replaced by a hiding code: a superposition of the words of a random linear code, with a one-site matrix at every site. Operators on few sites see a prescribed product density and no matrix elements between different messages. This suffices for the geometric form of Proposition 14.
- **Lemma 20 and Section 12.5.** There are two versions. If a strip can be tested to full accuracy, the completed strip is found by a minimization over fields on the overlap, and Lemma 8 bounds the minimum from below, because a field on the overlap is a term inside one end of a buffer. This version needs no reference density, and the corridors use it. Behind an opening of the ring no field acts, so the strip there cannot be tested, and the ring needs the paper's version with the reference density (285) and the estimate (286). [OrdinaryReference.lean](GibbsDepth/OrdinaryReference.lean) constructs it, with the error e^(-r s^(1/3)) for any r in place of m^(-p).
- **Lemma 40.** The code that produces blank sites is a recursion with controlled exchanges of blocks. The majority formulas, interval reversals and histograms of the paper are not needed.
- **Lemmas 42 and 43** use one recursion over the side of the box. A gate controlled by a set of letters is a commutator of two gates controlled by one letter in every block. The ladders of the paper are not needed.
- **Sections 18.7–18.8.** The exact replacement at one tile is known to exist from the geometric part. Its circuits are obtained from a formal parameter `t` in front of all small quantities: the difference of the two Gram matrices vanishes to a high order in `t` and has blocks of bounded scale for large `t`, so it is small at `t = 1`. The paper instead selects the terms of weighted expansions. This route still needs `GradedTransportStatement`.
- **Sections 20–25.** The product of all gates is written as `F U = U (U† F U)` with the unitary frame `U`, and `U` is applied at the end. So the local updates never need work space for a state with a frame.
- **Lemma 17** compares evolutions on nested regions of growing size instead of expanding in gate cores, Eq. (248).
- **Proposition 9** compares two Hamiltonians in one step with a contour identity. The paper differentiates the logarithm along a path.

## Build

The project uses the repository's pinned toolchain (Lean 4.29.1, mathlib v4.29.1) and reuses the Gibbs, area-law and separability libraries.

```sh
lake exe cache get
lake build GibbsDepth
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks every declaration in the library and fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`, including the one behind `sorry`.
