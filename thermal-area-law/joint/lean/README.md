# Joint thermal area laws in Lean

[JointAreaLaws.paper](JointAreaLaws/Paper.lean) collects the three main theorems, both propositions and all four numbered corollaries of the short TeX draft of *Optimal Scaling of Thermal Area Laws and Global Markov Property for Quantum Gibbs States*. It also includes versions of both simulation results valid for every 0 < ε < 1. The third theorem follows from the [simultaneous bound](JointAreaLaws/SimultaneousLaw.lean) in Appendix A of the longer draft. A single Hamiltonian works for every distance in the prescribed interval.

Start with [Manuscript.lean](JointAreaLaws/Manuscript.lean) to read the numbered statements in the original variables β, J and t. [Physical.lean](JointAreaLaws/Physical.lean) spells out the correlator machine specification. [Paper.lean](JointAreaLaws/Paper.lean) packages the dimensionless results into one theorem. The proofs may follow different arguments from the drafts.

## Distillable entanglement

[Distillable.lean](JointAreaLaws/Distillable.lean) formalizes the unnumbered sharpness example after Corollary 1. For fixed positive spatial dimension and arbitrary transverse side lengths, it gives finite-range qubit Gibbs states with

$$
\min\lbrace E_D(\omega; A:A^c), E_N(\omega; A:A^c)\rbrace
\ge c |\partial A| \frac{\sqrt{\beta J}}{\log^{3/2}(2+\beta J)}
$$

for every sufficiently large real $\beta J$ and every state $\omega$ at trace distance at most $1/5$ from the constructed Gibbs state. The [proof guide](Distillation.md) describes the decoder, the finite-round LOCC model, and the proof of the earlier $\log^4$ bound. The upper bound for both measures follows from the order-1/2 reflected entropy. These results are available alongside the original `JointAreaLaws.paper` theorem.

Run `python3 package.py --distillation` to produce the smaller `dist/joint-area-laws-distillation.zip`. The archive contains only the modules used by this development and its verification programs. Run `python3 verify.py --fetch` from the extracted `ThermalDistillation` directory.

## Replay

Run from the directory containing this README and `lakefile.toml`. The relative dependency in `lakefile.toml` imports the existing spectral, entropy, and matrix results from [Gibbs](../../../equivalences/lean/Gibbs/). Lean and Mathlib are pinned to 4.29.1.

With Elan and Python 3 installed, run `python3 verify.py --fetch` on a new checkout. It requests the Mathlib cache for the imported modules and checks the library. For subsequent runs use `python3 verify.py`. The original edition uses these verification commands after fetching dependencies.

```sh
export PATH="$HOME/.elan/bin:$PATH"
LEAN_NUM_THREADS=3 lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env lean --run Replay.lean
```

The thread counts are optional. They keep simultaneous elaboration jobs modest on a laptop. [Audit](Audit.lean) checks all imported project declarations and all local Gibbs dependencies. It rejects any transitive axiom beyond `propext`, `Quot.sound`, and `Classical.choice`, and checks that the named results are theorems. [Replay](Replay.lean) replays the project and Gibbs modules with the Lean kernel in dependency order, starting from the external imports. It uses the same kernel as the build.

A small Lean file can display the statements and the axiom set of the combined theorem.

```lean
import JointAreaLaws

#check JointAreaLaws.distillable_entanglement
#check JointAreaLaws.entanglement_area_law
#check JointAreaLaws.Manuscript.theorem3
#check JointAreaLaws.Manuscript.corollary3
#print JointAreaLaws.Physical.Run
#print JointAreaLaws.Results
#print JointAreaLaws.SimultaneousLowerBounds
#print JointAreaLaws.Input.HeatAtAll
#print JointAreaLaws.Input.ProbesAtAll
#print axioms JointAreaLaws.paper
```

For a portable copy, `python3 package.py` writes `dist/joint-area-laws-lean.zip`. The archive includes the local Gibbs sources it needs under `GibbsSupport` and a checksum list. It uses the same pinned external dependencies. After extraction, `shasum -a 256 -c SHA256SUMS` checks the source files. The build commands above work in the extracted directory.

### Later TeX revision

The TeX revision with an additional thermal separability theorem preserves every numbered statement above. The optional file `RevisedDraft.lean` proves `JointAreaLaws.Manuscript.theorem4` in the notation of that revision. It uses the neighboring `ThermalSeparability` library. Its inner boundary counts sites. The lemma `inner_le_edges` converts that bound to the smaller of the two counts of crossing edges, as in the revised manuscript. The distance uses the full trace norm with both marginals fixed.

The original library is a dependency of the neighboring project. To avoid a circular dependency, the additional theorem has a separate build. In the repository, run `python3 package.py --revised` to write `dist/joint-area-laws-revised.zip`. This edition includes both the original results and the needed separability modules. Extract it and run `python3 verify.py --fetch` inside `JointAreaLawsRevised`. The checker selects the expanded import graph automatically. To run the expanded replay directly, use `lake env lean --run Replay.lean --revised`. In a Lean file in that edition, use `import RevisedDraft` and `#check JointAreaLaws.Manuscript.theorem4`.

[Verification record](Verification.md) lists the manuscript versions and verification scope.

## Status

| Manuscript result | Lean declaration | What is established |
|---|---|---|
| Proposition 1 | [thermal_area_law](JointAreaLaws/Thermal.lean) and [thermal_log](JointAreaLaws/Endpoints.lean) | Proved for every real power in (0,1] |
| Proposition 2 | [real_time_locality](JointAreaLaws/RealTimeLaw.lean) | Proved for the [ordered norm](JointAreaLaws/Ordered.lean), including the factorial tail |
| Theorem 1 | [mutual_information](JointAreaLaws/Thermal.lean) | Proved, including singular input states and the exact excess term |
| Theorem 2 | [conditional_mutual_information](JointAreaLaws/Markov.lean) | Proved for arbitrary input states, including the ceiling in (6) |
| Theorem 3(i) | [matching_line](JointAreaLaws/Lower/Line.lean) | Proved across a single cut, with dimension 128, range 2 and the exact power of the logarithm |
| Theorem 3(ii) | [matching_lower_bounds](JointAreaLaws/Matching.lean) and [matching_from_simultaneous](JointAreaLaws/SimultaneousLaw.lean) | Proved at every positive integer distance, with a common dimension bound and prefactor for both parts |
| Longer draft, Appendix A, Theorem 3 | [simultaneous_lower_bounds](JointAreaLaws/SimultaneousLaw.lean) | Proved for one box, one square and one nearest-neighbor Hamiltonian at all distances 1 through rMax |
| Corollary 1 | [reflected_entropy](JointAreaLaws/Thermal.lean) | Proved, including the projective-norm identity |
| After Corollary 1 | [distillable_entanglement and entanglement_area_law](JointAreaLaws/Distillable.lean) | Robust qubit lower bounds and upper bounds for two-way distillable entanglement and logarithmic negativity |
| Corollary 2 | [gibbs_simulation](JointAreaLaws/SimulationLaws.lean) and [full_heat](JointAreaLaws/Input/AllHeat.lean) | Proved, including the normalized MPS, positive trace-one MPO, log Z and the bit bound |
| Corollary 3 | [correlator_simulation](JointAreaLaws/SimulationLaws.lean) and [full_correlators](JointAreaLaws/Input/AllTimes.lean) | Proved for both time regimes, including the OTOC, two-point estimate, train outputs and bit bounds |
| Corollary 4 | [dynamical_schmidt](JointAreaLaws/DynamicalLaw.lean) | Proved for all times, with no logarithmic correction to the thermal term |

## Conventions

* [Geometry](JointAreaLaws/Geometry.lean) uses a nonempty rectangular grid with side lengths `side i + 1` and site dimensions `spin i + 1`. The boundary counts each crossing grid edge once. The distance is an attained minimum for nonempty outer regions. [Endpoints](JointAreaLaws/Endpoints.lean) also treats empty outer regions and lower bounds on the separation.
* [Model](JointAreaLaws/Model.lean) uses dimensionless energy K = βH and per-site bound b = βJ. Real time s is t/β, so b|s| = J|t|. A local term is an exact identity extension. [Units](JointAreaLaws/Units.lean) constructs this model from raw local matrices and converts time and input scales. [Beta](JointAreaLaws/Beta.lean) proves the Boltzmann and partition identities and converts the witness Hamiltonians to physical units. Gibbs states use an arbitrary spectral frame. `Box.Local.excess` identifies relative entropy with the energy and entropy differences.
* [Simulation](JointAreaLaws/Simulation.lean) counts transitions of a deterministic finite-control [machine](JointAreaLaws/Machine.lean) using binary stacks. It proves existence of a single machine per choice of fixed parameters. Lean uses noncomputable definitions in the proof. No numerical simulator executable is included.

### Simulation input and output

An exact real parameter can contain infinitely many bits. A rational input has a finite encoding, but its length can still be arbitrarily large. The manuscript gives a bit bound without an input-length parameter. [BitModel](JointAreaLaws/BitModel.lean) fixes the following convention.

* The input contains the dimensions, a precision p, an accuracy field q = ⌈log₂(1/ε)⌉, b = βJ and the nonzero local tables in any order. The local entries represent h_Z/J. A correlation query also supplies Jt and the two probe tables. Values are rounded down on a grid of spacing 2⁻ᵖ, separately for real and imaginary parts. The front end uses p = a + ⌈log₂(n(2+b+|Jt|)/ε)⌉ with a fixed offset a. The Gibbs case uses t = 0. Runtime includes parsing and writing the result. Producing this finite input from an external description of arbitrary real numbers is outside the machine model.
* The log Z convention takes h_∅ = 0. For Corollary 3 the physical interface accepts the centered Hamiltonian for every input H. An arbitrary additive constant on the empty set is invisible to the local strength condition and can shift log Z by an arbitrarily long number. [Valid inputs](JointAreaLaws/Input/AllHeat.lean) exist for every Hamiltonian with this energy convention and every probe in the model. [EnergyOrigin](JointAreaLaws/EnergyOrigin.lean) proves that removing it leaves the Gibbs state, inserted words, OTOC and two-point function unchanged and gives the exact log Z correction. [EnergyOutput](JointAreaLaws/EnergyOutput.lean) proves two more facts. The machine produces the state tensors for every energy origin and an estimate of the centered log Z. For a physical constant c on empty support, subtract βc from this estimate to recover the original log Z. The theorem `Box.Local.no_uniform_logZ_budget` rules out an ordinary numerical answer for unbounded c within the stated budget, even for an arbitrary decoder of the output bits. At fixed length, b and accuracy, a finite time cap permits only finitely many outputs. The information and Schmidt laws allow the constant term.
* [DoubleLayer](JointAreaLaws/Train/DoubleLayer.lean) defines the exact normalized tensors specified by the rational train. It absorbs the inverse Hilbert–Schmidt norm in the first site and contracts the ancillary physical leg at each site to get the MPO, whose virtual labels are pairs of the original labels. The output string specifies both using a shared representation. The two scalar correlation estimates and log Z use rational coordinates.
* The bounds in [Simulation](JointAreaLaws/Simulation.lean) apply for n/ε ≥ 2. [FullPrecision](JointAreaLaws/Input/FullPrecision.lean) and [FullHeader](JointAreaLaws/Input/FullHeader.lean) cover every 0 < ε < 1 by increasing the fixed fractional precision offset by one. For the full interval the fast exponent includes a constant 1, which matters only when the asymptotic scale can approach zero. The long-time rate is unchanged. [GrowthRates](JointAreaLaws/GrowthRates.lean) proves the polynomial and almost-linear time implications for inverse-polynomial accuracy.

## Proof of the thermal bound

The proof makes four changes to the manuscript's argument.

1. [Averaging](JointAreaLaws/Average.lean) uses cyclic shifts on each axis. [Rotation](JointAreaLaws/Rotation.lean) charges a jump at the extra seam to an original crossing edge on the same coordinate line. [Smoothing](JointAreaLaws/Smoothing.lean) gives eight slabs per interpolation unit and at most 192 D R u times the area in misplaced or intermediate sites. No periodic interactions are added.
2. [Volume](JointAreaLaws/Volume.lean) proves the rectangular determinant estimate by orthogonalizing the columns of the remaining product. [Transfer](JointAreaLaws/Transfer.lean) and [Network](JointAreaLaws/Network.lean) apply it to a chain. [ProductFormula](JointAreaLaws/ProductFormula.lean) takes the exact thermal limit.
3. [Strip](JointAreaLaws/Strip.lean) uses Hadamard interpolation on the analytic determinant. The eight slabs give cubic decay after interpolation. [Skeleton](JointAreaLaws/Skeleton.lean) and [Minors](JointAreaLaws/Minors.lean) pass from that decay to projective cost by a finite sequence of cross approximations. The sum telescopes. This avoids choosing an extremizing dual functional on the projective space.
4. [MoveCut](JointAreaLaws/MoveCut.lean) restores the physical indices. [Temperature](JointAreaLaws/Temperature.lean) balances the two costs and proves the linear estimate separately with zero slabs. [Mutual](JointAreaLaws/Mutual.lean) and [Reflected](JointAreaLaws/Reflected.lean) convert the half power to the two information bounds.

## Proof of conditional mutual information

[Real-time locality](JointAreaLaws/Locality.lean) is proved in a dual form, by testing against continuous linear functionals bounded on AB–BC products. [PathsTime](JointAreaLaws/PathsTime.lean) uses finite paths of the original evolution with on-site unitary insertions. The [commutator estimate](JointAreaLaws/Bootstrap.lean) and [outer comparison](JointAreaLaws/Growth.lean) take infima over uniform bounds. This avoids differentiating any supremum over paths. [Shells](JointAreaLaws/Shells.lean) counts sites relative to the original boundary.

[Slope](JointAreaLaws/Slope.lean) computes the derivative at zero. [Functional](JointAreaLaws/Functional.lean) and [Horizontal](JointAreaLaws/Horizontal.lean) give the edge estimates. [Regularize](JointAreaLaws/Regularize.lean) removes the full-rank assumption. The conditional-information reduction uses a finite rectangle [barrier](JointAreaLaws/Barrier.lean). The real part of cos z + sin z − 1 vanishes quadratically along the imaginary axis at zero. Its growth on the horizontal edges permits the required exponential cutoff.


## Proof of the dynamical bound

[BlockGrams](JointAreaLaws/BlockGrams.lean) builds an exterior product bound from the actual square-root blocks. The extra zero terms in the decomposition complete the layer factors to an identity. Taking logarithms gives a [reference Hamiltonian](JointAreaLaws/Reference.lean) K below the dimensionless energy E. Its partition function is controlled by the real half-power estimate.

For z = 1/4 + is, [CoupledHeat](JointAreaLaws/CoupledHeat.lean) holds z fixed on K and varies only the coefficient of E − K. On the left of the interpolation strip positivity controls the entire perturbation. On the right the difference of the exterior fields is handled as a tensor product. Its lower spectral bound suffices, with no clipping of the fields. [ComplexStrip](JointAreaLaws/ComplexStrip.lean) interpolates the resulting determinants at fixed Schatten exponent. [Quarter](JointAreaLaws/Quarter.lean) chooses the layer width. The opposite partition-function phases cancel when a probe is inserted. Finally [Truncation](JointAreaLaws/Truncation.lean) proves the rank estimate by thresholding the actual rectangular singular spectrum.


## Proof of the chain lower bound

[Line](JointAreaLaws/Lower/Line.lean) proves Eq. (8) with c = 10⁻¹². The threshold is explicit and large. The proof is uniform in the real parameter b, including the intervals between consecutive choices of the integer m.

* The logical system has N = 2^m registers with N labels each. [Defects](JointAreaLaws/Lower/Defects.lean) bounds the number of missing labels by a sum of squares of recoloring amplitudes. [Hierarchy](JointAreaLaws/Lower/Hierarchy.lean) and [RegisterBound](JointAreaLaws/Lower/RegisterBound.lean) bound its free energy by averaging label permutations on dyadic intervals. The complete graph heat estimate comes from a binary exclusion walk.
* The physical construction follows the winding idea of Appendix G of the longer draft. It keeps a binary occupation string at every stage, including the inactive suffix. [Decode](JointAreaLaws/Lower/Decode.lean) shows that the only nontrivial move in decoded coordinates is a signed register swap. [Cells](JointAreaLaws/Lower/Cells.lean) and [Code](JointAreaLaws/Lower/Code.lean) implement the legal configurations. [Hamiltonian](JointAreaLaws/Lower/Hamiltonian.lean) gives a sum of local positive terms with incident norm at most 132 before rescaling.
* [PhysicalEnergy](JointAreaLaws/Lower/PhysicalEnergy.lean) and [Charge](JointAreaLaws/Lower/Charge.lean) prove a cubic cost in tape length. [Pressure](JointAreaLaws/Lower/Pressure.lean) compares the physical partition function to a product reference using one common three-dimensional low-energy space per tape. [Alternating](JointAreaLaws/Lower/Alternating.lean) supplies a zero-energy vector.
* [Readers](JointAreaLaws/Lower/Readers.lean) proves that each half recovers all its labels except the register meeting the cut. [AddressInformation](JointAreaLaws/Lower/AddressInformation.lean) turns their joint distribution into a lower bound for quantum mutual information, using exchangeability on the legal subspace and a separate bound on the illegal probability.


## Planar lower bound

[Far](JointAreaLaws/Plane/Far.lean) realizes a square of boundary between √b and 6√b and a physical qubit system at every prescribed positive integer distance. The one-channel bound is a constant times exp(−30π r/b). For r ≥ ζ b log b the exponential absorbs the full requested area prefactor.

The construction changes several details of the longer draft.

* [Parity](JointAreaLaws/Plane/Parity.lean) gives a relative-entropy proof of a conditional information lower bound from a single string observable. [Lead](JointAreaLaws/Plane/Lead.lean) uses a Majorana chain with classical boundary bits. [FirstPole](JointAreaLaws/Plane/FirstPole.lean) and [Hopping](JointAreaLaws/Plane/Hopping.lean) bound the end-to-end entry using a cotangent expansion and a scaled recurrence.
* [Tensor](JointAreaLaws/Wire/Tensor.lean) proves two-sided energy estimates for connecting two commuting binary controls by a path of local spins. [Ising](JointAreaLaws/Wire/Ising.lean) gives the local terms. Weakening the two ends of the difference matrix gives an inverse entry equal to the path length. [Gap](JointAreaLaws/Wire/Gap.lean) bounds the gap and partition sum.
* [Device](JointAreaLaws/Decode/Device.lean) bounds the information of a collection of leads from relative entropy and the entropy of the extra systems. [ConditionalHeat](JointAreaLaws/Decode/ConditionalHeat.lean) bounds the entropy cost of a classical readout from conditional partition sums.
* The router uses vacant slots and ordinary swaps. The bit at each address records whether that address occurs. [Cost](JointAreaLaws/Core/Cost.lean) estimates the entropy cost after reading these bits. [Routing](JointAreaLaws/Tree/Routing.lean) compares the delivered and intended observables. [Trial](JointAreaLaws/Tree/Trial.lean) bounds simultaneous occupation and the error on a coherent embedding.
* [Comparison](JointAreaLaws/Clock/Comparison.lean) proves the local clock comparison. [Ground](JointAreaLaws/Clock/Ground.lean) proves zero clock cost for the trial state. The collision comparison uses two private bits per digit and takes the same number of steps for every pair of words.
* [Free](JointAreaLaws/Device/Free.lean) proves a free-energy comparison between the router and the ideal bank of paths. [Bank](JointAreaLaws/Device/Bank.lean) identifies the ideal matrix exactly. [Assembly](JointAreaLaws/Device/Assembly.lean) transfers the information estimate using the memory visible inside the square.
* [Induction](JointAreaLaws/Links/Induction.lean) installs one path at a time. The entropy of that path and the relative entropy of the remaining device are both included in the estimate. The controls of distinct paths can overlap. [Touch](JointAreaLaws/Cells/Touch.lean) sums the disturbance in reverse order, charging a path only at its two ends.
* [Expansion](JointAreaLaws/Cells/Expansion.lean) uses four signed swaps for each matrix unit. Taking the Hermitian part of the two-site expansion gives real coefficients. [Board](JointAreaLaws/Cells/Board.lean) implements any collection of weak two-site terms given routes with bounded site occupancy and suitable length estimates.
* [Locality](JointAreaLaws/Router/Locality.lean) checks clock instructions on the entire raw Hilbert space. [Terms](JointAreaLaws/Router/Terms.lean) reconstructs the virtual matrix and [Supply](JointAreaLaws/Router/Supply.lean) checks the direct interaction budgets. [Information](JointAreaLaws/Router/Information.lean) gives the resulting conditional information bound subject to explicit geometric and numerical hypotheses.

* [Walk](JointAreaLaws/Plan/Walk.lean) routes weak edges through horizontal and vertical paths. [Lanes](JointAreaLaws/Plan/Lanes.lean) proves constant occupancy even at crossings. [Regions](JointAreaLaws/Plan/Regions.lean) adds a dimension-one site at the exact distance. [Outcome](JointAreaLaws/Plan/Outcome.lean) assembles the physical device.
* [Parameters](JointAreaLaws/Scales/Parameters.lean) through [Near](JointAreaLaws/Scales/Near.lean) prove all parameter inequalities. The logarithmic exponent is 10001. The local dimension and the threshold are very large, but fixed before b and r. [Matching](JointAreaLaws/Matching.lean) combines the bounds for small and large distances.

### One Hamiltonian for all distances

[Overlap](JointAreaLaws/Overlap/Monotone.lean) proves entropy submodularity on the box and the monotonicity needed to pass to the canonical exterior Cᵣ. The [long lead](JointAreaLaws/Ray/Track.lean) has a movable cut. A [backward recurrence](JointAreaLaws/Ray/Continuation.lean) controls an interior resolvent entry independently of the remaining lead length. A [parity detector](JointAreaLaws/Ray/Detector.lean) converts the signal into conditional information with the whole tail.

At shorter distances, [Schedule](JointAreaLaws/Simultaneous/Schedule.lean) chooses finitely many lead lengths before r is revealed. [Interlace](JointAreaLaws/Interlace/Install.lean) assigns distinct groups of columns and distinct horizontal crossing heights to the arrays. Each physical point belongs to at most two of these arrays. [Layers](JointAreaLaws/Layers/Finish.lean) adds the long lead and stacks the independent Hamiltonians. The total strength is at most three times the strength allocated to one layer. The on-site dimension stays constant. [Prices](JointAreaLaws/Simultaneous/Prices.lean) absorbs the loss from the long lead at the crossover, and [Uniform](JointAreaLaws/Simultaneous/Uniform.lean) proves the estimate at every requested distance with one set of constants.

## Simulation results

* [Sharp](JointAreaLaws/Sharp/Cut.lean) makes the number of spatial slabs independent of the interpolation point. Above a prescribed rank threshold, the remaining powers of the determinant size give a small projective residual. This yields the cube root in the joint temperature and accuracy term. [Probe](JointAreaLaws/Sharp/Probe.lean) combines two such approximants and a local insertion.
* [Sweep](JointAreaLaws/Train/Sweep.lean) combines separate cut subspaces into a single train with a sum of errors. [Stable](JointAreaLaws/Train/Stable.lean) bounds the site tensors as contractions. [Round](JointAreaLaws/Train/Round.lean) shrinks each tensor before rounding it to a binary grid. [Precision](JointAreaLaws/Train/Precision.lean) gives the required number of fractional bits in terms of the log bond bound B and x = log(n/ε).
* [Gibbs](JointAreaLaws/Train/Gibbs.lean) and [Correlators](JointAreaLaws/Train/Correlators.lean) prove the finite-output representation and accuracy results. The choice of cut subspaces in these existence proofs uses full matrices. It does not establish a runtime bound.
* [Gap](JointAreaLaws/Replica/Gap.lean) compares a shared endpoint space with two independent copies, using an alternating sum over permutations. The determinant after cutting one virtual bond is bounded uniformly in the number of time steps. [Split](JointAreaLaws/Stitch/Split.lean) then bounds the sum of two pressures after a separating boundary potential is introduced.
* [Value](JointAreaLaws/Search/Value.lean) gives a finite integer-coordinate search for two boundary potentials. Its query count and accuracy are conditional on an approximate score evaluator.
* [Sampling](JointAreaLaws/Sampling/HalfPlane.lean) recovers the value of a bounded analytic function in the right half-plane from a real grid, including a bound for amplification of node errors. [Weak](JointAreaLaws/Process/Weak.lean) applies the result to a product of time histories, using linear tests against arbitrary contractions.
* [Circuit](JointAreaLaws/Process/Circuit.lean) bounds the Schatten norm when a subset of the local energies is removed. Each such subset is called a flag pattern. [Flags](JointAreaLaws/Process/Flags.lean) bounds the relative error of the weighted sum of partition functions, including a sum conditioned on one specified removal. [Recover](JointAreaLaws/Process/Recover.lean) bounds the error in the original evolution after the search has controlled that sum.
* [Passes](JointAreaLaws/Flags/Passes.lean) proves a convergence bound for sequential scans. Each nonempty pattern is charged to the last updated site it contains. [Join](JointAreaLaws/Flags/Join.lean) shows that the loss upon joining two optimized intervals is controlled by the interaction across the join.
* [Transfer](JointAreaLaws/Kernel/Transfer.lean) extends the determinant estimate to histories with arbitrary contractive changes of basis at either end. [Count](JointAreaLaws/Scan/Count.lean) bounds the size of an incremental orthogonal basis by a triangular minor. [Compress](JointAreaLaws/Scan/Compress.lean) proves stability of the repeated doubling procedure, including choices in the interval between the two decision thresholds.
* [Assembly](JointAreaLaws/Channel/Assembly.lean) expresses the full contraction by a sum over spatial labels. [Link](JointAreaLaws/Channel/Link.lean) evaluates each buffer from the two neighboring bases by doubling a table of small matrices.
* [Build](JointAreaLaws/Step/Build.lean) constructs an elementary evolution from two endpoint gates and an interior list. [Model](JointAreaLaws/Field/Model.lean) proves that the boundary potentials cancel on retained groups.
* [View](JointAreaLaws/Conditioning/View.lean) represents an exterior mixture by a classical register. [Accessible](JointAreaLaws/Segment/Accessible.lean) splits the line at any group and [Grouped](JointAreaLaws/Segment/Grouped.lean) proves the resulting optimization bound from integer query accuracy.
* [Flags](JointAreaLaws/Loop/Flags.lean) evaluates the entire sum over removal patterns as a matrix product. [Capacity](JointAreaLaws/Boundary/Capacity.lean) bounds a contraction with prescribed labels at any set of virtual cuts.
* [Tree](JointAreaLaws/Numeric/Tree.lean) proves the error and integer size bounds for a product evaluated with a shared binary exponent, for any contraction tree. [Accuracy](JointAreaLaws/Numeric/Accuracy.lean) gives a rational approximation to the flagged log-partition function and [Queries](JointAreaLaws/Numeric/Queries.lean) controls the rounded search scores and the final log Z.
* [All](JointAreaLaws/Emit/All.lean) bounds the joint effect of rounding the physical tensors. [Correlations](JointAreaLaws/Port/Correlations.lean) gives four-layer transfers for the traces. [Quotient](JointAreaLaws/Numeric/Quotient.lean) converts the two rounded traces to a Gaussian rational.

* [Plan](JointAreaLaws/Rates/Plan.lean) specifies widths, thresholds, and precision. [Run](JointAreaLaws/Rates/Run.lean) gives certificates for weak evolution or interpolation on a grouped line, conditional on the column choices. [Optimize](JointAreaLaws/Rates/Optimize.lean) connects the numerical score error and the number of sweeps to the final pressure estimate on such a line.

## Uniform computation

[SimulationLaws](JointAreaLaws/SimulationLaws.lean) applies the concrete [program construction](JointAreaLaws/Serialize/Complete.lean) to the external input model via [Bridge](JointAreaLaws/Input/Bridge.lean).

* [Script](JointAreaLaws/Code/Script.lean) specifies four binary stacks, tests, sequential composition and iteration. [Compile](JointAreaLaws/Code/Compile.lean) and [Routine](JointAreaLaws/Code/Routine.lean) turn a proof about a uniform program into a bound on actual machine transitions, including output.
* [Context](JointAreaLaws/Code/Context.lean) treats a family of encoded values as computable if one fixed program produces those values on all inputs of the family. [Iteration](JointAreaLaws/Code/Iteration.lean) proves a bounded loop rule. [Rational](JointAreaLaws/Code/Rational.lean) includes the cost of reduction to lowest terms. [Block](JointAreaLaws/Code/Block.lean) and [Scalar](JointAreaLaws/Code/Scalar.lean) implement shared-exponent multiplication and final scalar operations.
* [Stream](JointAreaLaws/Code/Stream.lean) handles lists longer than the local workspace, with explicit charges for every visit. [Radix](JointAreaLaws/Code/Radix.lean) proves that stable binary sorting produces an ordered permutation in the required time class.
* [Source](JointAreaLaws/Input/Source.lean) and [Lengths](JointAreaLaws/Input/Lengths.lean) prove the exact bit convention, the linear count of terms for fixed range, and bounds for every record. [Table](JointAreaLaws/Input/Table.lean) parses both input formats.
* [Choose](JointAreaLaws/Input/Choose.lean) selects the smallest admissible integer width by rational comparisons. [Fast](JointAreaLaws/Input/Fast.lean), [Long](JointAreaLaws/Input/Long.lean) and [Window](JointAreaLaws/Input/Window.lean) establish the two rates and check the evolution parameters. [Cost](JointAreaLaws/Input/Cost.lean) converts scans with polynomial work in 2^u per site to the stated bit budget.

* [Shadow](JointAreaLaws/Shadow/Gauge.lean) accounts for the loss of accuracy in local numerical operations. It includes [complex exponentials](JointAreaLaws/Shadow/Exponential.lean), [basis compression](JointAreaLaws/Shadow/Compress.lean) and [interpolation](JointAreaLaws/Shadow/Interpolate.lean). [Engine](JointAreaLaws/Engine/Pool.lean) converts the local procedures into queries on encoded row records.
* [Fold](JointAreaLaws/Fold/Wiring.lean), [Walk](JointAreaLaws/Walk/Evaluator.lean) and [Merge](JointAreaLaws/Merge/Run.lean) implement the prefix and suffix products, integer search and joining of optimized intervals. [Regimes](JointAreaLaws/Output/Regimes.lean) gives the grouped algorithm in each temperature regime. [Expansion](JointAreaLaws/Output/Expansion.lean) combines a fixed number of product probes.
* [Perturbation](JointAreaLaws/Perturb/Stability.lean) uses an exponential path and Hölder's inequality to bound changes in the Gibbs square root and the inserted quarter powers. [Input allowance](JointAreaLaws/Input/Allowance.lean) budgets the error of reading both dimensionless energy and physical time. [Matrix units](JointAreaLaws/Input/Unit.lean) treat arbitrary disconnected supports.
* [Packing](JointAreaLaws/Packing/Padding.lean) uses a common site alphabet of cardinality d! to accommodate all local dimensions. Each unused or surplus degree of freedom is a spectator. [Assembly](JointAreaLaws/Packing/Assembly.lean) proves exact equality with the reconstructed energy tensored with an identity, including at the last group. [Wiring](JointAreaLaws/Wiring/Stream.lean) builds the required records from input in arbitrary order, using [stable sorting](JointAreaLaws/Code/Stable.lean). [Row](JointAreaLaws/Wiring/Row.lean) verifies the numerical interface to the grouped algorithm.
* [Scalar outputs](JointAreaLaws/Wiring/Run.lean) gives a binary machine for the OTOC and two-point function at the requested bit budgets. [Removal](JointAreaLaws/Remove/Trace.lean) proves that a suitably scaled partial trace contracts Hilbert–Schmidt error. [Correction](JointAreaLaws/Normalize/Correction.lean) computes log Z after removing spectator multiplicities. [Product](JointAreaLaws/Normalize/Product.lean) distributes the normalizing scalar across the chain without computing a possibly enormous exponential in one register.

* [Ribbon](JointAreaLaws/Ribbon/Operators.lean) combines the rational closed products and the finite probe expansion. [Unroll](JointAreaLaws/Unroll/Train.lean) splits the groups into site tensors, implements the partial trace by summing matching auxiliary labels, and opens the trace with two boundary matrices. [Serialization](JointAreaLaws/Serialize/Write.lean) computes and emits all site entries in the order of the binary output. [Complete](JointAreaLaws/Serialize/Complete.lean) joins the two temperature branches and bounds both train widths.
