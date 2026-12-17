# Finite-temperature Gibbs sampling in Lean

This project formalizes 45 of the 48 cells in the two tables.
It covers open lattice cubes, qubits, self-adjoint interaction terms of
uniformly bounded range and incident norm, and the exact CKG sampler.
Temperature is included in the interaction. Terms need not commute.
Three cells remain open. The names below identify exactly which
statements have been checked.

## Reproduce the checks

With elan installed, run the following commands at the archive root.

```sh
lake exe cache get
lake build Gibbs
lake env lean Audit.lean
lake env lean CheckTables.lean
lake env lean --run Replay.lean
```

The first run fetches dependencies and may require substantial disk space.
Lean 4.29.1 and mathlib v4.29.1 are pinned by the toolchain and manifest.
The source archive omits build products. `Verification.txt` records the
last successful run. `Audit.lean` traverses transitive dependencies of every
declaration in every imported project module, including the matrix library.
It fails if it encounters an axiom outside `propext`, `Quot.sound` and
`Classical.choice`. It also checks that selected results are theorems in the audited set.
Generated constants contribute to the totals. The audit checks dependency
use. Reading theorem statements is still essential to identify hypotheses.

### Additional checks

`CheckTables.lean` contains 45 explicit Lean examples, one per result.
Search for a table, row and column such as `2.6.1` to inspect its exact
quantifiers. These examples typecheck using the theorems in the project.
The three unproved statements appear only as comments. They are never
added as assumptions or axioms.

`Replay.lean` uses Lean's own kernel checker on the compiled declarations.
It starts the receiving environment with the external imports only and
replays each Gibbs module in dependency order. The toolchain creates
15 partial helpers named `._unsafe_rec` for implementing recursive
definitions. Lean's replay algorithm omits those helpers. It rechecks
the logical definitions and all theorem constants. The script rejects
any other partial declaration, unsafe declaration, or new project axiom.
The standard build and this replay use the same Lean kernel.

## How to check the table

The top-level results are in `Gibbs/Tables/`, especially
`Core.lean`, `Restrictions.lean`, `FiniteScale.lean`,
`OneRadius.lean`, `Robust.lean`, `Planar.lean` and `Verified.lean`.

* `Verified.both_seven` covers rows 1, 2, 3, 4, 7, 8 and 10
  of Table 1. Each is proved on both F and its open restrictions
  in every dimension. The planar column counts once.
* `local_rapid_mlsi` covers the local cell in row 5 of Table 1.
* `mlsi_planar_iff` and `Verified.planar` cover rows 3 and 4
  of Table 2 in the plane.
* `Verified.planar_robust` covers rows 9 and 11 of Table 1
  and row 5 of Table 2 in the plane.
* `Verified.planar_four` covers rows 5 and 6 of Table 1 and
  rows 1 and 2 of Table 2 in the plane. `Verified.planar_full`
  states all six equivalences and their inheritance together.
* `Verified.failures` gives one family witnessing all six failures
  of inheritance in the higher-dimensional column of Table 2.
* `Verified.gauge` (in `Gibbs/Loop/Counterexamples.lean`) covers both
  higher-dimensional columns of rows 9 and 12 of Table 1. Each witness
  meets the local hypothesis and fails even the global conclusion.
* [`Verified.open_three`](Gibbs/Open3.lean) covers both higher-dimensional
  cells of row 11. A single noncommuting family clusters robustly on every
  open restriction and admits arbitrarily weak imaginary onsite fields
  giving exact zeros on the original cubes. [`robust_not_zeroFree`](Gibbs/Open3/Counterexamples.lean)
  states just the two table failures. The [proof guide](../open-3/LEAN.md)
  tracks the range, norm, noncommutativity and quantifiers.
* `Verified.planar_zero_robust` (in `Gibbs/Terminals/Counterexample.lean`)
  covers the planar cell of row 12 in Table 1 on both conventions.
* `Verified.planar_zero_local` (in `Gibbs/Padding/Counterexample.lean`)
  refutes the planar inheritance of zero-freeness in Table 2, row 6.
  `Padding.zeros` gives arbitrarily weak onsite complex zeros.

The 45 results comprise 31 positive cells and 14 counterexample cells.
Each equivalence counts once, with both directions required. In dimensions
at least three, the three open cells ask whether global rapid mixing
implies global MLSI and whether a gap implies MLSI in each scope.

## Reading order

Start in `Gibbs/Tables/Model.lean`, `Dynamics.lean` and `Spatial.lean`.
`F` means the original family. `localize F` includes every open subcube
with exactly the terms whose assigned supports survive the cut. Each
property uses uniform constants on its stated family. `Regular F` fixes
a common interaction range and incident bound. A single finite system
with a size-dependent rate does not give a family theorem.

The following names are in the `Gibbs` namespace.

| Result | Entry point |
| --- | --- |
| Boundary insensitivity is equivalent to MLSI | `boundary_iff_mlsi` |
| Ordinary and complete MLSI are equivalent | `mlsi_iff_complete` |
| Stability under weak perturbations | `MLSI.stable_complete`, `MLSI.stable` |
| Local rapid mixing is equivalent to local complete MLSI | `local_rapid_iff` |
| Planar MLSI passes to all open squares | `mlsi_planar_iff`, `complete_planar_iff` |
| One-radius criterion including a uniform stable rate | `one_radius`, `single_radius_stable_complete` |
| MLSI implies rapid mixing | `MLSI.rapid` |
| Rapid mixing implies a gap | `Rapid.gap` |
| The dynamical chain on all open subcubes | `local_dynamical_chain` |
| MLSI implies a gap and boundary insensitivity | `MLSI.gap`, `MLSI.allSizes`, `MLSI.boundary` |
| Rapid mixing on all open subcubes gives boundary insensitivity there | `local_rapid_boundary` |
| Complete MLSI gives rapid mixing with an arbitrary finite memory | `CompleteMLSI.with_memory` |
| Gap gives ordinary covariance decay at the same Hamiltonian | `Gap.one_sided`, `Gap.clusters` |
| Qualitative and exponential boundary insensitivity are equivalent | `boundary_iff_qualitative`, `Qualitative.boundary` |
| Equivalent low-energy test on the doubled lattice | `boundary_iff_isolation` |
| One radius suffices, with uniform stability under weak real changes | `single_radius_boundary`, `single_radius_stable_boundary` |
| Qualitative boundary insensitivity gives a uniform gap | `Qualitative.gap`, `single_radius_gap` |
| Qualitative boundary insensitivity gives a gap stable under small real perturbations | `Qualitative.stable_gap` |
| Boundary insensitivity gives robust exponential clustering | `Boundary.robust`, `local_boundary_robust` |
| MLSI or rapid mixing on all subcubes gives robust exponential clustering | `MLSI.robust`, `local_rapid_robust` |
| Qualitative boundary insensitivity gives weak zero-freeness | `Qualitative.zeroFree`, `Boundary.zeroFree`, `local_boundary_zeroFree` |
| MLSI or rapid mixing on all subcubes gives weak zero-freeness | `MLSI.zeroFree`, `local_rapid_zeroFree` |
| Entropy production dominates the CKG patch energy, also with memory | `Production.physical`, `Production.complete` |
| The integrated jump rows are bounded by entropy production | `Production.rate_rows`, `Production.complete_rows` |
| Integrated CKG energy with singular inputs and memory allowed | `Decay.integrated` |
| Faithful-state production suffices for complete MLSI | `Decay.complete` with `Decay.Pointwise` as a hypothesis |
| One preparation controls all amplitudes and idle extensions | `Expense.uniform`, `Expense.Controls.complete`, `Expense.Controls.integrated` |
| Exact finite expansion on the prepared input space | `Expansion.uniform`, `Expansion.Gives.identity` |
| Operator identity for every local annihilator of the Gibbs purification | `Direction.uniform`, `Direction.Generates` |
| Entropy production controls the summed squared norms for arbitrary such directions with a common moment bound | `Smear.uniform` |
| A single change shielded by an unchanged band on two replicas | `Replica.clean_layer` |
| Entropy cost and overlap for the last change | `Planar.rare_test`, `Planar.last_change` |
| Sufficient shell criterion for the two-scale proof | `Planar.from_shells`, with the shell estimates as hypotheses |
| Planar boundary insensitivity passes to all open squares | `Boundary.planar`, `boundary_planar_iff` |
| In the plane, global MLSI gives boundary insensitivity, gap, robust clustering and zero-freeness on all open squares | `MLSI.planar` |
| Robust clustering on all cuts with complex zeros for d ≥ 3 | `robust_not_zeroFree`, `Verified.open_three` |
| All six failures of inheritance for d ≥ 3 | `restriction_counterexamples` |

The last theorem uses the assigned-support convention of Appendix V.
The original total Hamiltonian cancels. A cut leaves a low-temperature
Ising sheet. `Gibbs/Peierls` proves its correlation lower bound and
`Gibbs/Sheet` supplies the actual model and the complex zeros. The
witness is commuting and suffices to disprove the universal statements.
The stronger decorated example in the paper is outside this theorem.

## Proof of the converse

A useful way to follow the proof is to inspect the conclusions below
in order. Each is proved with its stated hypotheses.

1. `Bounds.conditioning` controls a conditional state after an exterior
   measurement. `Recovery.lattice_window` and `Bounds.bath_recovery` give
   a two-copy estimate and recovery with an arbitrary exterior bath.
2. `Bounds.shell_contraction` and `Bounds.amplify` improve a boundary
   estimate by iterating a finite shell test.
3. `Bounds.remote`, `Bounds.double` and `DoubleAt.purity` pass first to
   a distant register, then to doubled sites and a local purity test.
4. `Bounds.grid_input` and `CompactChange.Ready.joint` handle two replicas
   with a joint change on a compact region.
5. `Bounds.fill`, `Patch.Fills.local_unit` and `Patch.transfer` give a
   local unitary and an error bound for filling one patch. The auxiliary
   copy is only needed on that patch.
6. `Grid.front_next` and `Grid.Layer.error` implement the colored boxes on
   page 55. `Bounds.prepare` gives a data channel of depth 4^d. Every input
   is allowed. A test on a region of bounded diameter in units of the mesh
   has error at most a constant times the fourth power of the boundary
   error plus an exponentially small term. The constant is independent
   of total volume.
7. `Register.Parallel.range`, `Register.circuit` and
   `Bounds.unitary_preparation` give a unitary on data and auxiliary
   registers. It starts from on-site Bell vectors. The propagation radius
   works in both directions. `Register.size_memory` gives 4n+2 auxiliary
   qubits per site for n layers. The extra pair is idle.
8. `Bounds.improve_uniform` proves the quadratic improvement (page 56).
   Its two constants are fixed before passing to any subfamily. The
   initial test aspect is `Scale.need d` and the radius multiplies by
   `Scale.zoom d`. `Iteration.improve_broad` removes the diameter bound
   at a cost of the square root of the number of test sites.
9. `Iteration.criterion` proves a stretched-exponential estimate with
   exponent log 2 / log (Scale.zoom d) from the single test, uniformly
   across all sample families with the prescribed bounds and witness.
   `single_radius_iff` and `qualitative_iff_stretched` give the converses.
   `Qualitative.stable` and `Qualitative.robust_stretched` prove stability
   and stretched-exponential clustering after fixed-range perturbations.
   These statements allow arbitrary baths in the spatial hypothesis and
   disconnected, arbitrarily large regions in the decay estimate.
10. `Rotation.cancelled` proves the first-order cancellation on pages
    57–58. The projection selects the first core with a failed site.
    The small Cayley rotations, the comparison of the overlapping
    regions and the estimate for the new memory are all proved.
11. `Refinement.Good.improve`, `Refinement.uniform` and
    `Refinement.stages` iterate these corrections. At step n the spatial
    and vacuum errors are bounded by K exp(−2^n). The operator norm
    estimate for convergence in a fixed volume uses the number of sites.
12. `Refinement.Track.exact_limit` proves the limit is unitary and
    prepares the canonical Gibbs purification times a pure auxiliary
    state. `Refinement.Cascade.truncates` proves the local approximation
    estimate without a volume factor. It applies to both conjugations.
    `Refinement.placed_tensor` supplies arbitrary spectator registers.
13. `Refinement.preparation` packages the exact preparation from a single
    successful test. The constants depend on the common test radius.
    `Qualitative.exact_preparation` deduces it for every regular family
    with qualitative insensitivity. These results correspond to page 59.

The code uses integer radii cofinal with those in the proof, and uses a
smaller mesh conversion factor. For a boundary-test radius S the mesh
radius is z = 40 × 4^d × 128 S. The lattice spacing is 2z. The collar
trim in a layer is 40 × 128 S. The total propagation bound is 6z × 4^d.
The constants in the manuscript leave more room for subsequent steps.

## Local equilibrium on a fixed patch

These results concern the comparison on pages 46–48 for a general
matrix amplitude, including rank-deficient amplitudes. The entries in
the two frequency resolutions need not commute.

* `Ordered.Errors.comparison` proves the scalar multiplier estimate and
  the time derivative identity for the corrected orbit. `Ordered.pair`
  applies the estimate to the two ordered matrix decompositions. The
  code uses the frequency of ad D, equal to minus y in the paper.
* `Ordered.iterated` bounds nested commutators for a supported operator
  in terms of range, incident norm and support size.
  `Ordered.modular_curvature` bounds the other second derivative by
  4 l² + 20 if 1 + C ≤ exp l and U Q U† ≤ C Q. It uses a scalar tail
  estimate in place of Jensen's inequality.
* `Regularization.reference`, `Regularization.mix` and
  `Regularization.Mix.frame` construct the regularized state and the two
  compression columns. `Regularization.Mix.both` bounds the two errors.
* `Equilibrium.ModularTest.correct` gives an explicit exterior
  perturbation from commutator bounds, with both relative entropies and
  a trace norm estimate.
* `Regularization.exterior` combines these arguments. Its input
  `Filters` asks for an approximation and two bounds on each filtered
  Pauli word and its adjoint. Its output uses one exterior perturbation
  for every test and includes a Hilbert–Schmidt estimate for the copy.

* `Copy.part` is the reduction of the amplitude on all physical sites
  and the copy of the patch. `Copy.distance` sums the errors over matrix
  blocks and Pauli coefficients, giving the factor 16^|B| in the paper.
* `Copy.criterion` proves the trace distance conclusion of (32) from the
  corresponding filtered Pauli tests, with an explicit threshold and
  exponent D = 2(c + 2) for the input energy. Here c is the constant in
  the exponential filter bound and is independent of volume.

### From the exact generator to local equilibrium

The entry point is `Rows.local_equilibrium` in
`Gibbs/Rows/Equilibrium.lean`. It proves (32) for any normalized
matrix amplitude, including a singular one. For |B| ≤ n and n above
`Rows.minimum`, patch energy at most exp(−D n²) implies joint trace
norm error at most exp(−a n). The proof constructs a single exterior
Hamiltonian for the physical system and the copy of B. Both D and the
threshold are explicit functions of d, range, incident bound and a.

1. `Rows.exact_form` identifies each seed energy with the corresponding
   negative KMS quadratic form. `Rows.total_energy` and
   `Rows.eigen_energy` sum it over the exact sampler. `Rows.patch` keeps
   the Pauli seeds centred on B.
2. `Rows.pointwise` and `Rows.integrated` control residuals by that
   energy. Their common estimate uses real Gaussian averages in the two
   variables. `Rows.seed_decay` gives the uniform frequency tail via
   the commutator series and an exact Gaussian shift.
3. `Rows.cut_tested` integrates over a symmetric frequency interval.
   `Rows.Control.mul` applies the product rule with just one residual
   in each term. `Rows.word` estimates the product and the reversed
   adjoint order. `Rows.filters` chooses the bandwidth linear in n and
   supplies the tests required by `Copy.criterion`.

## Direct gap argument

Appendix W of the proof edition gives a shorter route to a gap. The
following steps prove it for every regular family in every fixed dimension.
No closure under restrictions, commutativity, rapid mixing or entropy
inequality enters this proof.

* `Parent.region_mean` represents the patch energy by the expectation
  of a positive matrix on the double. `Parent.localization` approximates
  that matrix on an enlarged patch with error at most C|B| exp(−cr).
  It applies finite propagation to the two individual factors of the
  squared residual, using frequency decay on one and locality on the
  other. No dynamics on an exterior-changed system enter the conclusion.
* `Direct.compare_inner` combines (32) with the doubled boundary test.
  `Direct.quadratic` bounds a localized test, less an explicit multiple
  of the patch Hamiltonian, by a scalar times the identity. It suffices
  to test pure states. `Direct.penalty_zero` checks the vacuum identity.
* `Direct.telescope` proves the signed error estimate in Appendix W. The
  Lean proof sandwiches the error between projections onto a failure
  inside a ball. It uses the same full-vacuum identity and a factor 4 in
  the approximation error. `Direct.Admissible` lists the quantitative
  hypotheses needed for the final summation.
* `Direct.Frame.estimate` lifts each test to the input of the exact
  preparation, compares the sum with the total energy and bounds each
  jump's multiplicity by the volume of a ball. `Direct.eigen_price`
  normalizes a centered eigenoperator and identifies its patch energy
  on the full region with the real part of its decay rate.
* `Direct.available` verifies the scalar hypotheses. With test radius s
  the patch reaches distance 7s. Set M = 3s^k with k at least 2 and
  k times the stretched exponent at least 2(d+1)+1. The initial error
  times the volume at M is at most 1/4 for large s. The remaining
  terms are bounded by 1/(r+1) − 1/(r+2) and sum to at most 1/4.
* `Direct.fixed_radius` and `Qualitative.gap` give a positive rate
  independent of system size. `single_radius_gap` chooses this rate
  uniformly across all families passing a given test. Applying the
  argument after perturbation proves `Qualitative.stable_gap`.
  The exponential covariance estimate for the gapped doubled operator
  now gives `Qualitative.robust` and `Boundary.robust`.

## Moving one operator through a perturbed Gibbs factor

The modules in `Gibbs/Insertion` prove the analytic estimate on
pages 16–19 of Appendix C. Start with `Insertion.single_insertion` in
`EndpointTests.lean`. At any sufficiently large integer n it works on
every finite region for simultaneous complex perturbations of incident
norm at most (J+1)/2^n. Here J bounds the real interaction. Both have
range at most R. There is no commutativity assumption.

* `Ends` bounds a linear functional at the two ends of a Gibbs factor
  with a support penalty. The set may be disconnected. `Insertions`
  bounds it at every intermediate time up to 1/2.
* `Split.propagate` controls a short real-time evolution with complex
  Hamiltonian. Only the terms near the original set are charged at the
  perturbation rate. The proof counts iterated commutators.
* `Control.insert` combines the short-time estimate with a weighted
  maximum modulus argument. `exchange` identifies the second endpoint.
* `Insertions.cross` bounds the difference of the two endpoints for
  another operator B in place of the total Hamiltonian. It needs the
  support and norm of a commutator with the difference of Hamiltonians
  throughout the interval.

## From the analytic estimate to nonvanishing

These results complete Appendix C on pages 14–19. For a short route
through the proofs, start in `Gibbs/Nonvanishing/Conclusion.lean`.

1. `Cross` applies the insertion estimate to an open CKG row and
   integrates the error. `Cross.Window.compare` bounds the cost of
   dropping terms at the edge of the window.
2. `LocalTest` shows that removing one site at a time suffices to detect
   a nonzero linear functional. `Triple.failure` bounds the norm lost
   on a low-energy projection using the same comparison as the gap proof.
3. `Probe.at_site` proves the removal estimate for a local test of the
   actual complex Gibbs operator. The adjoint perturbation gives the
   second side of the estimate. `Probe.conclude` detects the partition
   function from the trace on the unused register.
4. `Nonvanishing.available_all` uses n = m^(2d+3), s = n^4 and a support
   penalty of 1/(2 vol(d,4s)). The exponential threshold absorbs the
   energy coefficient. All polynomial losses are uniform in the system.
5. `Qualitative.zeroFree` takes the larger of the two interaction ranges,
   then chooses m and the positive radius (J+1)/2^n before choosing the
   sample and perturbation. There is no Hermiticity condition on the
   perturbation and no assumption on open restrictions of the sample.
   `local_boundary_zeroFree` uses the same theorem on the enlarged family.

## An exponential upgrade independent of the entropy argument

The new argument on pages 88–91 applies on the original family, including
arbitrary exterior baths, and also to any regular enlarged family.
It starts with the one-radius test, the resulting stretched-exponential
preparation, and the signed comparison used in the proof of the gap.

* `Qualitative.interior` localizes that comparison. Every doubled state
  of low energy on a collar passes a local test with constant accuracy.
  The threshold is independent of the aspect ratio.
* `Detector.Controls.local_bound` normalizes the state after applying
  the test observable. A spectral projection distinguishes it from the
  reference if its norm is large. `Detector.Trial.signal` iterates a
  contraction of the sum of two norms.
* `Averaging` treats the resolvent as the solution of a linear equation.
  `Front` proves a weighted finite-speed bound for the commutators of
  exponentially localized terms. `Shell.Truncates.approx` localizes the
  averaged observable.
* `Changed.Source.energy` needs frequency decay only on the original
  system. The changed row kills its own purification. Hence the estimates
  are independent of exterior dimension and interaction strength.
* `Upgrade.trial` combines the three errors. `Upgrade.squares` balances
  the number of averages against the spatial error. Interpolation gives
  exponential decay at every radius. See `Gibbs/Upgrade/Theorem.lean`
  and `Gibbs/Upgrade/Uniform.lean` for the final statements.

## Entropy production at a faithful state

For density matrices S and B and the Heisenberg generator L,
`Production.rate L B S` is −Re tr[S L(log S − log B)]. The results apply
at a single time. They do not assume decay of relative entropy.

1. `Endpoint.slope` proves a scalar strip inequality using three lines
   and a double zero on the disk. Its constant is π.
2. `Production.endpoint` applies this to the generator. The path value
   at zero vanishes, its derivative gives the rate, and the generator
   square gives the sign on the imaginary axis.
3. `Production.ckg` and `Production.idle` verify the generator hypotheses
   for every Hermitian seed list, with any finite idle extension.
4. `Production.physical` gives π times the full patch energy at √S as
   a lower bound on the rate. `Production.complete` gives the sum of the
   same energies over all blocks of √S with B = target ⊗ T, for every
   faithful memory state T. No commutation or product structure is
   imposed on S. `Production.complete_rows` includes the second estimate
   on page 38 via `Rows.integrated`.

## Arbitrary initial rank and a memory whose rank may change

For `Production.endpoint`, both matrices are faithful. The integrated
inequality in `Decay.integrated` is valid at arbitrary rank. It bounds
π times the time integral of the full energy by the actual entropy loss.

1. `Decay.support_le` and `Decay.support_has` differentiate the pairing
   with the logarithmic difference frozen at the observation time.
   Positivity of relative entropy makes this a lower supporting function.
2. `Decay.compare` uses a maximum on a closed interval with a small
   linear term subtracted. This works with lower supports at the right
   endpoint too. `Decay.spent` applies it to the sum of the entropy
   and an integral. `Decay.along` applies it to exponentially weighted
   entropy.
3. A small stationary product input regularizes the trajectory.
   `Decay.memory_limit` uses a conditional entropy continuity bound
   allowing the memory rank to change. For the integral,
   `Decay.root_limit` uses the Powers–Størmer inequality and
   `Decay.integral_lim` passes to the limit by dominated convergence.
4. `Decay.complete` reduces complete MLSI to a pointwise inequality at
   faithful states. Its premise, `Decay.Pointwise`, needs a common
   positive rate across all finite memory dimensions and all volumes.

## The initial number of failed tests

`Expense.uniform` extracts the stronger estimate in Appendix W before
restricting to vectors orthogonal to the reference. For a regular family
with qualitative boundary insensitivity, each sample admits one exact
preparation and a single collection of compressed local projections.
Their total quadratic form is at most a common constant times the
patch energy on **every** amplitude. The compressions are positive
contractions. They need not be projections on the data alone.

`Expense.Controls.memory` sums this comparison over the two memory
indices. `Expense.Controls.complete` bounds the failure count of the
initial square root by entropy production. This proves the endpoint
estimate needed on page 63 without expanding the tests in individual
rows. The coefficient expansion on page 60 is proved below.
`Expense.Controls.integrated` bounds the integrated count along the
physical trajectory, using its canonical square root at each time.
The lifted purification in the manuscript can be different.

## One operator for the two parts of a failed test

`Sandwich.uniform` is a stronger local input to the row expansion.
Choose any polynomial moment p and any tolerance ε. The physical
family need only satisfy the qualitative boundary test and regularity.
Fix constants for the exact preparation from `Expense.uniform`.
The theorem gives one patch width s and one parameter t for all
volumes, sites and preparations with those constants.

On an additional copy of the augmented registers let Z be the
involution obtained by conjugating a swap of the data registers by
the preparation W. It sends a data input with fresh registers to the
reference data with the transformed input in those registers. Pulling
a one-site failure back through Z gives T. With K the sum of exact
parent terms in the patch, `Sandwich.Splits` gives a single E with

    T (Y ⊗ Ω) = E (((1 + t K) Y) ⊗ Ω).

Here Ω denotes the fresh vacuum projection. E annihilates the
reference. Its norm is at most ε and the error of truncation to radius
2r is at most ε/r^p for every r ≥ 1. The identity holds for all
inputs, so each memory block may be used separately. The short proof
chooses E as T times the tensor product of the resolvent (1+t K)⁻¹
and a vacuum projection on a finite ball. See `Resolvent.cost`,
`Interchange.localized`, `Sandwich.patch_bound` and `Sandwich.single`.
## Replacing the patch parent by actual jumps

`JumpPatch.uniform` proves the same splitting with K replaced by the
sum A of squared physical jump rows on the patch. The identity in
`GramLine.integral` identifies the quadratic form in terms of the
accepted jumps at real frequencies. The regularity requirements and
the uniformity over the whole family are unchanged.

Here is the key estimate. For each seed P and unit amplitude, write
H(t) for the integral of squared row norms at time shift t. Thus H(0)
is the unshifted jump cost. H(t) is a finite exponential sum on the
real line. Continue this sum analytically. At t+iy the two Gaussian
windows are displaced in opposite directions by 2y. Cauchy–Schwarz
after translation bounds the modulus by exp(3y²+1) H(t). Multiplication
by exp(3z²) removes the growth on vertical lines. Three lines on the
segment from 0 to 2t gives

    H(t) ≤ exp(12t²+1) √H(0) √M,

where M bounds H uniformly by `GramLine.bounded`. Splitting the time
integral at T and applying the scalar product bound in `GramLine.pay`
yields `GramLine.operator`. Up to constants, each parent term is bounded
by exp(-T) times the identity plus exp(24T²+2+T) times the unshifted
Gram matrix. No relative comparison at zero error is assumed.

`JumpPatch.comparison` sums the inequalities. The larger resolvent
parameter still has a polynomially bounded logarithm. The matrix A
remains exponentially localized by `JumpPatch.localized`, and
`JumpPatch.vanish` proves exact annihilation. This removes analytic
continuation from the finite-list approximation of the rows.

## A single finite frequency list for the whole family

`FinitePatch.uniform` replaces the physical Gram matrix in the
resolvent splitting by a finite sum. For any prescribed moment and
error tolerance, the patch size, frequency cells and coefficient
bounds are shared by all sites, volumes and admissible preparations.
The remainder kills the target exactly. The equality in
`FinitePatch.Gives.action` holds on every input with the extra
register in its vacuum state.

Write V(u) for the actual doubled row and M(I) for its integral on a
cell I. On I freeze just the left factor of the Gram matrix, giving
V(uᵢ)† M(I). The right factor is exactly the row of a filtered physical
letter. A common continuity bound comes from the scalar Fourier kernel.
Compactness and the uniform frequency tails give disjoint Borel cells
of measure at most one. The construction also compares the frequency
envelope at the center with its values in the cell. This ensures that
the exponential spatial bound for the approximation error stays
uniform as the cells are refined. See `Binning.select`,
`Binning.res_diff`, `Moment.small` and `FinitePatch.choose`.

There is no factor counting the cells in the estimate for entropy
production. Integrate (V−M)†(V−M) ≥ 0 on each cell with M its unnormalized
integral and use disjointness. The resulting operator inequality is
`Binning.dominate`. The entropy bound with arbitrary quantum memory is
`Binning.complete`. The comparison with logarithmic weights is
a separate step.

## Exact expansion in physical rows

`Expansion.uniform` proves the operator identity on pages 60–62.
Choose any two finite orders p and q. One set of frequency cells and
one bound b work for every sample and preparation with the given
constants. `Expansion.Gives.identity` holds on the whole input space.
For a coefficient M from i to j, both its norm and the error of
approximating it on the ball of radius 2r about i multiplied by r^p
are bounded by b/(3+dist(i,j))^q. The list can depend on p and q.

* `Reduction.uniform` compresses the swap identity against the pure
  data reference. This leaves a remainder E that kills the product
  vacuum and can be made as small as needed in a prescribed moment.
* `Nearest.resolve` orders the sites by distance from i, breaking ties
  in any fixed order. A configuration outside the vacuum has one
  first failure. The coefficient for j is E times the projection
  requiring success at all earlier sites. A distant first failure
  gives a small coefficient because E nearly acts on earlier sites.
* `Feedback.inverse` removes the remainder in one finite linear solve.
  If the kernel B of these coefficients is sufficiently small, I−B is
  injective by the maximum norm. Its inverse U satisfies U=I+BU.
  Bounds for U start finite because the volume is finite. Substitution
  halves the bound up to an additive constant. Finite induction makes
  it uniform, also for the required localization and distance weights.
* `Expansion.remove` applies U to all inputs and all letters at once.
  The proof never requires an individual test to preserve the input
  space. Matrix products keep their order throughout.

## Operators that annihilate the Gibbs purification

The same list works for every sufficiently localized operator A with
Aψ = 0. `Direction.joint` proves the expansion on the entire input
subspace even if A acts on auxiliary registers. `Direction.native`
compresses the coefficients to remove the pure auxiliary register.
The resulting data identity is an operator equality. The uniform
theorem `Direction.uniform` chooses the frequency cells only once.
The coefficient estimates are linear in the chosen moment bound on A.
For orders p,q one can use 2p+q+d+2 input moments.

For a state on the doubled system the quantity `Detector.amp` is the
Hilbert–Schmidt norm of an operator times the state's square root.
`Smear.avg` sums the one-site failure amplitudes with inverse polynomial
weights. `Smear.first_bound` controls an annihilator in this norm by the
local average. If the adjoint also annihilates the vacuum, the mean
is bounded by a constant times the square of that average. This is
`Smear.quadratic`. The proof applies the first estimate to the adjoints
of the first-failure coefficients. Cauchy–Schwarz and summation give
the desired bound without counting the volume.

`Smear.uniform` is an additional consequence for the exact sampler.
For *any* family of doubled data operators Aᵢ annihilating the Gibbs
purification with (d+2)-moment at most a, the sum of the squared norms
of Aᵢ acting on the memory blocks of √S is at most K a² I(S)/π.
This holds for faithful inputs and faithful reference memory states
of all dimensions. It uses no lower bound on their eigenvalues.
The analogous estimate on arbitrary amplitudes in terms of failure
count is `Smear.memory`. The initial unweighted bounds still need
the logarithmic comparisons in the subsequent entropy argument.

## Logarithms without an eigenvalue cutoff

Pages 65–66 and 70 now use one integral. For positive definite matrices
X and Z, write R(X,t) = ((1−t)1+tX)⁻¹ and

    K(X,Z,A) = ∫₀¹ R(X,t) A R(Z,t) dt.

`Loewner.chain` gives K(X,Z,XA−AZ) = log(X)A−A log(Z), also for
rectangular A. `Levels.logarithm` checks the spectral formula for log.
The map K(X,X,·) is positive and sends X to the identity. The two
logarithm tangents `Loewner.lower` and `Loewner.upper` follow from
the resolvent identity. `Levels.coeff` and `Loewner.inverse_affine`
give the two scalar integral representations of the logarithmic metric.

If Q is Hermitian with QXQ ≤ b²X, completing a square bounds the two
signs of i[X,Q] by 2bX. Apply K(X,X,·) to get the commutator with
log(X). The same estimate holds with a commuting positive summand
when ‖Q‖ ≤ b. Testing a Sylvester equation in extremal eigenvectors
gives the square-root estimate `LogBound.bridge`.
`LogBound.on_row` and `LogBound.on_col` bound the commutators of
all three weights on the rectangular amplitude space for each such
letter with the indicated sandwich bounds. These estimates have no
dimension dependence.

## From exact filtered letters to all local observables

Theorem `FilteredList.uniform` constructs the two positive levels for
the amplitude Y, including a column correction of trace ε. It works
with arbitrary row and column spin embeddings into finite dimensions,
a real column embedding, and YY† positive definite. The two embeddings
can leave the memory untouched. The frequency cutoff is chosen before
the system size, the cell partition or the dimensions. The constants
may depend on the number of cells, which is fixed in the expansion.

* `Envelope.fixed` maximizes trace on 0 ≤ G ≤ L + Φ(G). Replacing a
  maximizer by the right side proves equality. `Envelope.correction`
  uses this once on each side. The trace bound is four times a weighted
  sum of squared residual norms plus twice the input noise trace.
* `FilteredList.reverse` closes the list of actual frequency cells
  and cutoff Pauli tests under the adjoint partner. The two weighted
  norm budgets are at most one half. `Envelope.Adjust.safe` recovers
  both sandwich bounds for each Hermitian cutoff test, and
  `Envelope.Adjust.letter` bounds every individual residual.
* `Axes.reflect` pinches by single-site tests. `Axes.Ball.quasi`
  passes from radius growth of order p to the (p+2)-moment by a finite
  telescope. `Trim.accurate` proves the required small moment of the
  actual cutoff error. `Axes.recover` absorbs that error.
* Apply `Trim.Four.localized` or `Trim.Four.extended` to the final
  field of `FilteredList.uniform` for the sum of four commutator
  norms on any test of finite (d+q+2)-moment. The latter permits
  independent auxiliary registers. Here 2q ≥ d+2. A sufficiently large
  q can be fixed before the cutoff is chosen.

The entropy gradient and comparisons below use these residual bounds.

## Changing logarithmic levels

Page 66 uses the same integral again. Write D = L(YY†) + R(Y†Y)
and E = D + L(G) + R(H). Assume YY† and Y†Y+H positive definite
and both corrections positive semidefinite. For Z = AY − YB,
`Shift.changing` proves the following estimate, even if Y†Y is singular.

    ‖(½ log E − ½ log D) Z‖₂ ≤ (‖A‖+‖B‖) (√tr G + √tr H)

`Shift.residual` bounds the operator norm of the old resolvent
applied to Z by (‖A‖+‖B‖)/(2√t√(1−t)). The paper tests on singular
vectors. Lean completes a square in `Shift.factored` and tests each
eigenvalue of WW†. `Shift.integrated` uses a bounded scalar primitive
to handle both endpoints. `Shift.weighted` sums the row bounds using
G(YY†+G)⁻¹G ≤ G. Applying the same argument after taking adjoints
covers both contributions to the logarithm difference. This replaces
a dyadic decomposition and removes the additive term proportional to
the Hilbert–Schmidt norm of Z.

## One row of the gradient bound

Page 67 reuses the two frequency identities of page 47. Write
S = YY†, T = Y†Y, F(Y) = (½ log S − m)Y and
H = ½ log(L(S+G)+R(T+J)) − L(m).
Here m = −f(D)/2 plus a scalar. The left and right representations
f and g can have arbitrary multiplicities. Let d(A) denote the row
Z ↦ f(A)Z − Z g(θ(A)), with θ(A) = exp(D/2) A exp(−D/2).

`Gradient.corrected` proves

    ‖d(A) F(Y) − H d(A) Y‖₂
      ≤ (Multiplier.constant/2) a
        + (‖f(A)‖+‖g(θ(A))‖)(√tr G+√tr J).

The assumptions are S > 0, T+J > 0, G,J ≥ 0 and
`Gradient.Control` with constant a ≥ 0 for A and θ(A)†.
This last property bounds the row applied to Y after a complex
time shift by a exp(π|t|), for real time t and imaginary shift
of magnitude at most one. `Gradient.partner` and `Gradient.moves`
let the same Y cover both orientations.

`Multiplier.identity` and `Multiplier.estimate` reduce the scalar
error to the two kernels already used for local equilibrium.
`Twins.contraction` normalizes the reverse residual on the support
of the column density. `Twins.Match.modes` treats its kernel separately.
`Twins.estimate` sums all frequencies before taking the norm.
`Gradient.first` gives the uncorrected estimate for the actual
energy decomposition. The corrected estimate uses `Shift.changing`.
## The full first-order estimate on page 67

`MovingList.uniform` proves uniform moment estimates for the shifted
rows of every cell, the compact cutoff and all partners, at all real
times. The proof rescales the row by exp(−|t|) before taking moments.
`LocalError.amplitude` connects the shifted test to the prepared state
for a rectangular amplitude with arbitrary idle registers. For a fixed
moment q, its local error b(x) is a constant times the averaged
square roots of failure probabilities on page 64.

`LocalError.Controls.mass` pays for either logarithmic correction
with this same function b. `LocalError.Levels.first` applies the row
estimate to the entire physical list. A second exponent p absorbs
the comparison of centers in the weighted sums. It suffices that
2p ≥ d+2, where d is the lattice dimension.

Under regularity and qualitative boundary insensitivity,
`FirstOrder.uniform` chooses a setup S before choosing any volume,
preparation, input or memory. S supplies the physical preparation
and failure estimate via `S.controls`. For any of the allowed
preparations, `FirstOrder.Setup.levels` constructs one pair of
logarithmic corrections at a specified site x and noise ε > 0.
The same pair works for every localized annihilator, on data
alone or with the preparation auxiliaries. In Lean the statements
are `FirstOrder.Setup.Valid.physical` and `FirstOrder.Setup.Valid.joint`.
For any such operator A centered at i, the estimate is

    ‖A grad(Y) − Hₓ A Y‖₂ ≤ S.price a (3+dist(x,i))^(2q+p) (b(x)+√ε).

Here Y has unit Hilbert–Schmidt norm and full row rank. The column
density may be singular. The reference field is −D/2. Its scalar
normalization cancels in the difference. The moment a is of order
`FirstOrder.order d p q`. The auxiliary version uses the same pure
density as an additional Hilbert–Schmidt factor on both inputs.
`FirstOrder.Setup.budget` bounds the sum of b(x)² by a uniform
constant times the total failure count when q ≥ d+2. The proof
uses the exact localized expansion on its specified support.
The entropy comparisons and lifted dynamics below use this estimate.

## Exposing a new boundary in the plane

Appendix H uses the diameter of a marginal over arbitrary exterior
conditions. Half the trace distance lies between zero and one.
`Planar.last_change` shows how a small error in the first substitutions
and a final change of Hamiltonian of norm at most K yield a half
distance bounded by 1 minus exp(−8(K+1)). Its proof uses a quadratic
trial observable. The two Gibbs states may have different eigenbases.

`Replica.clean_layer` proves the two-replica estimate on page 34 under
the original family's boundary hypothesis. Near and far Hamiltonians
can couple the replicas. There is a single common exterior potential
and the two choices differ only on the inner set. The proof combines
commuting sets of Pauli terms, allowing the ends to interact. The
recovery then uses one channel for a fair mixture of the two choices.

`Planar.from_shells` chooses the fine length k, coarse length k³, and
ceil(exp(k²)) contractions. It only needs a cofinal sequence of radii.
`Exchange.diameter` proves the needed contraction once a covering
of the interactions crossing the swap is supplied. `Blocks.Chart.ready`
pays for two passes of separated intervals. `Contour.fits` constructs
the covering on a grid shifted to the coordinate of the cut. The
rounding, clipping at the volume boundary, and corner counts are exact
integer inequalities. `Contour.ladder` provides all the nested tests.

`Contour.boundary_strips` allows arbitrary bounded changes confined
to a strip of one interaction range about a coordinate line. Its
application to four successive cuts isolates the desired square.
`Restriction.value` moves the full exterior bath alongside the square
in the tensor product. No bound on the bath is needed. The equivalence
`boundary_planar_iff` is thus proved without assuming a local gap,
commutativity or a uniform MLSI on restrictions.

## Scope of the entropy theorem

`Qualitative.complete` proves complete MLSI on the same family
from regularity and qualitative boundary insensitivity. This theorem
needs no restriction hypothesis. `one_radius` discharges the original
criterion `OneRadius`. `single_radius_stable_complete` chooses a
common perturbation size and complete entropy rate before the family
or memory is specified, once the successful radius is fixed.
The argument for rapid mixing in the reverse direction currently uses
all open restrictions. It gives the local conclusion in every dimension.

See `Gemini-notes.md` for provenance and the comparison with the three
supplied projects. `Gibbs/Reference` contains the adapted library and
its original license.

## Skew directions on page 68

For an operator B with B† = −B that kills the reference,
the first-failure expansion writes B = ∑ Lⱼ† Qⱼ. Both Lⱼ and Qⱼ kill
the reference. Subtract the adjoint expansion. In the real inner
product the two contributions from Hᵢ cancel by self-adjointness.
The identity is `Skew.cancellation`. The terms that survive each
have one amplitude and one first-order error. `Skew.quadratic`
sums their bounds without a second decomposition into shells.

`Skew.uniform` supplies common constants for a first-order setup S.
`Skew.joint` and `Skew.physical` give the estimate for a single
operator on the joint or physical doubled registers.
`Skew.Rates.summed` bounds the sum of absolute real pairings
by a uniform multiple of the total expected failure count.
The moment required is `Skew.demand d p q`. As on page 67, the
amplitude has unit Hilbert–Schmidt norm and full row rank. The
column space can have a kernel of arbitrary dimension. Including
extra tracial layers in the reference is handled by the construction
in `Layer`, `Stack` and `Assembly`.

## Metric and relative entropy on pages 70–74

For positive D and T, `Information.metric D T Z` is
Re tr Z† Φ(D,T,Z), with the integral of page 65.
`Information.charge` evaluates it on ZY† at T = YY†. The scalar
inequality proved in `Information.weight` places t log t/(t−1)
between log(1+t) and 1+log(1+t). This includes t = 0, even when
the column density has a large kernel. `Information.band` lifts
the estimate to the actual left and right matrices.
`Information.upper`, `Information.lower` and `Trial.corrected`
give the comparisons to the squared logarithmic weight.

`Information.divergence` is the unnormalized relative entropy.
For positive definite inputs, `Information.divergence_nonneg`
and `Information.divergence_le` pair the two logarithm tangents
with the first input. The proof only needs self-adjointness of
Φ and the identity Φ(D,D,D) = 1. `Information.le_mass` proves
the trace bound for a semidefinite remainder below D.

`Trial.metric_area` and `Trial.divergence_area` integrate the maximum
of the same quadratic expression. The first uses weight 1 and
the second uses weight 1−t and direction S−D. Both contract by
pulling back tests under Schwarz maps, including maps that are
not unital. The assumptions on the three inputs and their images
are explicit in `Trial.contracts` and `Trial.processes`. In particular
`Trial.discard` proves contractivity for a single filter V with
VV† ≤ 1 provided both outputs are faithful. This removes the need
for a flag or an inverse-filter estimate in the argument on page 74.
The dynamical applications and derivative estimates are separate.

## The product entropy comparison on page 71

`Ensemble.information` gives the bound for arbitrary finite families
of rectangular amplitudes with positive definite row states.
The two corrected matrices can be any upper bounds for YY† and
Y†Y. No inverse of Y†Y occurs. The cost uses the trace of the row
correction and weighted as well as ordinary squared displacements.

`Ensemble.product` telescopes the entropy losses for commuting
resets. Passing through another reset can only reduce the loss,
by data processing. `Ensemble.all` combines this with unitary
averaging and arbitrary partners on the columns.

`Pulse.bound` specializes to any finite set of qubits, an arbitrary
finite row memory and arbitrary additional column labels. Its
left hand side is the relative entropy to the tracial product with
the original memory marginal. The right hand side is

    3 ∑ᵢ tr(Dᵢ − YY†) + 6 ∑ᵢ,ⱼ ‖Nᵢ Bᵢⱼ Y‖₂².

The four displacements are the identity and three Pauli conjugations
minus the input. The coefficient six absorbs the ordinary squared
norms using Nᵢ ≥ 1. `Pulse.factor` verifies Bᵢⱼ pᵢ = Bᵢⱼ on the
doubled lattice and `Pulse.local_bound` proves the radius bound.
The comparison of the weighted displacements to the transformed
CKG jumps on the preparation subspace is supplied by the subsequent estimates.

## The lifted evolution on page 69

`Lift.trajectory` constructs a doubled evolution for the actual
sampler and any finite memory. At every time its physical row
state evolves by the exact amplified sampler, has the same memory
marginal and admits a rectangular purification. The purification
can be chosen anew at each time. `Lift.start` gives the prescribed
square-root amplitude at time zero. `Lift.Doubled.preserved`
shows that the doubled reference with an idle memory is stationary.

The proof uses one product rule, `Lift.rule`. Write v(X) = X√ρ in
matrix coordinates, with ρ the Gibbs state. Since ρ is faithful,
these vectors span. The lifted drift Z is characterized by
Z v(X) = −v(LX). The product rule on X,Y gives `Lift.covariance`.
On X†,Y, stationarity gives `Lift.gram`. This avoids a separate
calculation with reflected frequencies. `Lift.restrict` proves
the row identity and `Lift.Doubled.output` transports it through
the full evolution with spectator memory.

## From the finite representation to the exact frequency integrals

`Synthesis.Frame.polar` uses a factorization of the scalar filter
Gram matrix on all the energy differences. The resulting finite
list Vₖ exactly represents the integral

    ∫ f(Vᵤ)† X g(Vᵤ) du = ∑ₖ f(Vₖ)† X g(Vₖ).

The maps f and g are arbitrary complex linear maps on the input
matrices with values in a common matrix algebra. In particular
this covers the gain, the doubled residuals, the cross term in the
drift and the commutator relation with one physical observable.
The filter range is the entire real line.

`Synthesis.physical` and `Synthesis.formula` give the two generators
as integrals. `Synthesis.gram`, `Synthesis.relation` and `Synthesis.kills`
are the identities on page 69. `Synthesis.trajectory` specifies the
lifted generator as the sum of these exact seeds and obtains a
single time evolution at all nonnegative times. This result is
independent of any spatial mixing or gap assumption. The next section treats the failure count.

## Failure growth with arbitrary memory on page 69

`Reach.uniform` controls the spatial moments of each actual jump
row and drift of the lifted CKG evolution, with an integrable
frequency envelope. `Reach.approximate_integral` integrates a
norm bound in a quotient by the local operators. No measurable
choice of approximants is needed. `DecaySpace.bracket` gives
decay with the separation of the centers. `DecaySpace.uniform`
sums over all sites and axes, with a bound for every desired
moment at the original center.

`Grow.read` identifies the product failure count with one
observable on the doubled spins. `Grow.estimate` bounds its
derivative by a constant times its expectation for every state.
`Grow.memory` integrates the inequality with arbitrary idle
memory. `Grow.initial` and `Grow.amplitude` give the exact
equalities needed for the initial square root and for any
instantaneous purification.

`Grow.uniform` proves the second of the four estimates on page
63, for every nonnegative time and every memory dimension.
The growth bound includes singular input states. Its further
bound by initial entropy production is stated for faithful
inputs and a faithful reference memory. `Transit.uniform` proves the fourth estimate.
The two exchange estimates follow from `Turn.uniform` and
`Scatter.uniform` with the paths constructed in `Assembly`.

## Separating the static and moving corrections on pages 72–75

The matrix called Ξᵢ in Appendix S is the true row state plus
squares of the directions tested at that site. The fixed point
Σᵢ is used only at a fixed time. In particular, its derivative is
no longer needed.

* `ChangeLevel.swap` compares logarithms by the trace of the
  added matrix. It requires no commutation between the matrices.
* `ChangeLevel.compare` and `ChangeLevel.at_source` give the
  forward estimate for the mixed metric. `ChangeLevel.residual`
  gives the reverse estimate for a rectangular residual, with
  a possibly singular column state. `ChangeLevel.surplus` covers
  the change of logarithm for a sum of squared jumps.
* `ChangeLevel.loss` integrates a scalar differential inequality
  after combining the physical loss, the sum of divergences,
  the sum of metrics and the failure count. Its hypotheses
  include the four pointwise derivative bounds. `Transit.Data.rates`
  verifies all four for the lifted trajectory.


## Physical entropy production and weighted squares on page 70

* `Flux.Seed.balance` separates the integral of the jump
  contribution from one skew contribution. `Flux.seed` and
  `Flux.physical` specialize this to the continuous exact CKG
  rows, with auxiliary systems carried along.
* `Flux.total` gives the equality with physical entropy
  production for every rectangular purification of a faithful
  state and every faithful reference memory. The reference
  logarithm on memory drops out of the expression.
* `Flux.identity` explains the two different bounds in
  `Flux.lower` and `Flux.upper`. The row correction in this
  identity has a sign. No inverse of the column state occurs.
  `Flux.Seed.integrated` proves both integral comparisons
  given an integrable majorant of the local error. The
  uniform estimate of the resulting errors is a separate step.


## Physical weighted estimate and the initial metric on pages 70 and 72

* `Weighted.frequency` supplies the error majorant for every
  exact jump at its center. `Weighted.jump_rate` integrates it
  and `Weighted.physical` includes all skew terms, sites and
  Pauli axes. `Weighted.Constants.physical` chooses all the
  logarithmic corrections at once. Its two inequalities are
  the centered physical case of page 70. A product-coordinate
  argument needs separate weights and a different amplitude.
* `Start.squares_le` puts a common matrix weight inside Bessel's
  inequality. `Start.pointwise` removes the column noise and
  gives Q ≤ I + C E for every faithful physical row at any
  time. It holds for every positive correction for which
  the corrected row dominates each cell square.
* `Start.uniform` gives Q₀ ≤ K I(S₀) with a single K over the
  family and all quantum memories. It allows any positive
  enlargement of the sum of the cell squares at each site.
  The actual cells belong to the same setup as the local
  expansion and first-order bound. `Start.initial` is the
  version for a chosen setup and preparation. This closes
  the initial metric estimate. The reverse comparison
  and the evolution of the moving metric are treated below.


## Reversing the weighted estimate on pages 72 and 74

`LogScale.swap` uses the scaled denominator aD to replace
a tr G by tr G + (log a) tr X when X ≤ aD and a ≥ 1.
`LogScale.residual` and `ReverseCell.bound` turn this
logarithm into a small distance factor. `ApplyWeight.direction`
transfers the bound to a general local annihilator.
`ApplyWeight.total_sq` controls the sum of the squared spatial
averages by their two inputs.


`ApplyWeight.family` sums the reverse comparison over local
operators that annihilate the reference. `ApplyWeight.jumps`
handles the integral over the actual CKG jumps.

## Constructing the moving metric on pages 72 to 74

`TraceDual.derivative` differentiates the evolved density
matrix. `TraceDual.test` expresses each cross term through
a linear map of that density matrix. `Deposit.received`
identifies the finite sum of jump squares with the exact
frequency integral. `MovingMetric.covers` proves the three
lower bounds on the specific correction in the proof.
`MovingMetric.read` relates the metric to any purification.
`MovingMetric.two_sided` and `MovingMetric.initial` verify
the fixed-time and initial estimates for this choice.
Estimating the derivative of the metric is a separate step.


## Size of the correction and the drift on pages 72 to 75

`MovingMetric.small_push` obtains a moment bound for the full
drift commutator by summing in its second center.
`MovingMetric.at_site` and `MovingMetric.trace_bound` control
the mass of the actual correction at one site and in total,
including the integral of all jump squares. They require no
faithfulness assumption. `DriftMetric.uniform` sums the metric
of all drift terms with the very same denominator as Q. This
also bounds the correction divergence by the failure count.
`Transit.full` treats the derivative of Q.


## Differentiating the moving metric on page 73

`KernelFlow.hasDeriv` takes one inverse in the Banach algebra
of continuous matrix functions on the unit interval. Integration
is a bounded linear map on this space. This gives the derivatives
of the matrix logarithm, unnormalized divergence and metric.
`KernelFlow.gradient_le` and `KernelFlow.cross_square` prove the
uniform error bounds with arbitrary rectangular amplitudes.

`CommonFlow.Good.schwarz` derives Schwarz from the generator
square by differentiating the product along the flow.
`CommonFlow.sampler` checks its hypotheses for the amplified
exact CKG generator. `CommonFlow.alone` handles the drift with
the same proof. `CommonFlow.moving` is the differential estimate
of page 73 for A = ZY† with ZZ† ≤ D and YY† = S, the case used
on page 74. `CommonFlow.extra` handles the correction divergence.
The local errors are treated in `BlockFlow.uniform`.


## Removing the logarithmic correction on pages 74 and 75

`PairGain.partner` uses stationarity and drift balance to show
that the memory partners and physical jumps have the same
summed square. The square is at most the identity by
`PairGain.gram_le`. These two bounds permit a single estimate
per axis. `PairGain.actual` charges the logarithmic term to twice
the dissipation and 12 times the correction trace. `PairGain.paid`
sums the three axes. `DriftMetric.upper` bounds the actual
amplified physical production by twice the common dissipation
and a constant times Q + E, with no additional logarithmic term.
`Transit.Data.rates` uses this estimate for the loss term.


## Physical entropy loss on pages 73–75

For any fixed dimension, regular family and qualitative boundary
insensitivity, `Transit.uniform` gives C(t) independent of the
sample and memory dimension. For every faithful spin and memory
state S, faithful memory reference η and t ≥ 0, it proves

    D(S || ρ ⊗ η) − D(S_t || ρ ⊗ η) ≤ C(t) I(S || ρ ⊗ η).

Here ρ is the Gibbs state and S_t is any output of the exact
amplified CKG evolution. S can be entangled across the cut.
Taking η to be its marginal and t = 1 gives the fourth estimate
on page 63. The proof does not assume a spectral gap or MLSI.

* `BlockFlow.motion` separates the common evolution from the
  drift and two commutators. `BlockFlow.sums` transports any
  bilinear block test through the finite jump representation.
* `BlockFlow.cross` and `BlockFlow.square` prove the two local
  bounds. The second bound is quadratic in the spatial moment,
  so `BlockFlow.correction_bound` applies to the continuous
  frequency gain as well as the cells and drift squares.
* `Transit.derivatives` controls the moving metric and the
  auxiliary divergence. `Transit.faithful` uses invertibility
  of the finite-time linear map and positivity of the forward
  flow. `Transit.decrease` is the entropy comparison under the
  common Schwarz flow.
* `Transit.Data.rates` establishes all four derivative estimates
  for the same corrections. `Transit.Data.loss` integrates them.
  `Transit.Data.physical` removes the auxiliary trajectory from
  the statement.


## What the endpoint estimates would imply

* `Bridge.combine` gives the explicit rate displayed on page 95.
  `Bridge.pointwise` applies the verified energy growth, initial
  energy and physical loss to the same lifted trajectory.
  `Bridge.complete` derives uniform complete MLSI under
  `Bridge.Compares`. That hypothesis asks for the two one-sided
  changes of coordinates and the product entropy estimate for the
  same two intermediate numbers. The theorem is conditional.
* `Turn.derivative` differentiates the physical row entropy of
  any differentiable evolution on doubled spins with faithful
  row and memory reference. `Turn.rate` evaluates that derivative
  using an arbitrary amplitude at the specified instant.

## Entropy along a unitary exchange

`Turn.uniform` proves the entropy bound for any path satisfying
`Turn.Route`, uniformly over all memory and purification dimensions.
This includes singular inputs. The hypothesis asks for a unitary
path with a localized sum of skew directions annihilating the doubled
reference and an estimate on conjugation of local tests.
`Assembly.route` constructs this path.

* `Turn.work`, `Turn.Directions.speed_bound` and `Turn.rotate_deriv`
  give the exact factor four, the summed local estimate, and the
  derivative along a unitary conjugation.
* `Turn.evolution` pulls each failure observable through the path.
  The test stays Hermitian and annihilates the same reference. The
  estimate uses the spatial summation from the energy-growth proof.
* `Turn.faithful` integrates the derivative for faithful rows.
  `Turn.rotated_mix` and `Turn.energy_mix` work with the same
  mixture. `Turn.all_ranks` takes the limit on both entropy terms.

## The corrected rates on pages 70–71 and 95

* `Scatter.integrated` bounds the actual continuous frequency
  integral at an arbitrary center for a transformed jump.
  `Scatter.compare` includes the drift. `Scatter.nonnegative`
  and `Scatter.total` prove positivity after the site correction
  and compute its sum over the original Pauli seeds.
* `Scatter.prices`, `Scatter.Prices.packet_le` and `Scatter.one`
  give the weighted estimate for the finite packets and then for
  every localized annihilator. The exponents are fixed before the
  choice of the cells.
* `Scatter.reset` and `Scatter.density` permit a selected set of
  idle spins with the complementary marginal already at equilibrium.
  `Scatter.limit` removes the volume times regularization term.
  `Scatter.uniform` gives uniform constants under the displacement,
  locality and reset hypotheses. Establishing the latter hypotheses
  for a specific exchange is separate.

## The conditional rate for an exchange

* `Rotated.total` and `Rotated.differential` compute the derivative
  in exchange coordinates for the actual amplified lifted generator.
  `Rotated.energy` bounds the energy contribution along the path.
* `Rotated.integrate`, `Rotated.faithful` and `Rotated.all_ranks`
  integrate the bound and remove the auxiliary faithfulness
  restriction by mixing with a product memory and the reference.
* `Rotated.pointwise` combines the integrated estimate, both
  endpoint comparisons and the original entropy loss in one
  dimension-independent (in the memory) and volume-independent rate.
  It takes an `Exchange` and a proof of `Observes` on the trajectory.
  It does not construct these data or by itself prove complete MLSI.

## Auxiliary layers, page 95

* `Layer.regular` and `Layer.boundary_at` permit any isometric
  placement of the original cube in a larger cube with idle sites.
  They preserve the original range, incident norm, test aspect,
  buffer radius and error. `Layer.pullback` averages the idle
  part of the test. `Layer.value` absorbs the other idle spins
  into an arbitrary finite bath.
* `Layer.Copy.amplified` intertwines the exact CKG generator on
  the active algebra, including arbitrary memory.
  `Layer.Copy.entropy` and `Layer.Copy.production` prove exact
  equalities for the extended input.
* `Layer.complete` reduces complete MLSI on the original family
  to `Layer.Exchanges` with uniform parameters on the larger
  cubes. `Assembly.gates` and `Idle.exchanges` supply these inputs.

## Why the Bell pairs remain idle

* `Idle.project` identifies the Bell projection with the one-site
  trace average on Gibbs vectors. `Idle.separate` treats every seed
  away from the site. `Idle.positive` treats the seed on it.
* `Idle.start` and `Idle.passes` give perfect Bell tests along
  the exact amplified trajectory for the padded input.
  `Idle.support` turns these into one joint pure marginal.
  `Idle.joint` includes arbitrary correlations with the memory.
* `Idle.applies` deduces all the required reset expectations from
  `Idle.Sends`, a support condition for the final unitary.
  `Idle.complete` needs only `Idle.Gates` in addition to regularity,
  qualitative boundary insensitivity and scalar parameter bounds.
  `Assembly.gates` gives these bounds simultaneously.

## Placing the preparation in a cube

* `Stack.pad` places the active register and two idle registers
  into a cube with one extra coordinate. `Stack.Layers.read`
  identifies the joint marginal of the first two.
* `Stack.Layers.fixes` proves that the embedded first exchange
  preserves the reference. `Stack.Layers.move` transports the
  whole active algebra to the first idle register.
  `Stack.Layers.sends` reduces the final condition to transport
  between the two idle registers.
* `Stack.Placement.placed` and `Stack.Placement.reach` pass from
  one-site support to arbitrary tests. `Cascade.control` bounds
  the resulting unitary in both directions using one cutoff
  chosen independently of the sample or spectator dimension.
* `Pairs.fixes` gives the exact phase for a swap of two identical
  pure marginals. The proof that the concrete middle layer
  satisfies the criterion is in `SwapPath` and `Assembly`.


## Closing the proof of complete MLSI

1. `Pairs.matching` pairs each site of the second register to the
   corresponding site of the third. The pairs are disjoint. The
   gate is identity at every unused index.
2. `SwapPath.path` rotates the negative eigenspace of a swap through
   angle 2t. Its derivative is multiplication by i times identity
   minus i times the swap. `SwapPath.circuit` proves the product rule
   by insertion. `SwapPath.strict` bounds propagation at every time
   and `SwapPath.terminal` proves the support condition at π/2.
3. `Assembly.directions` and `Assembly.evolve_deriv` pass to the path
   conjugated by the first exchange. `Assembly.gate` checks every
   assumption of the entropy argument, including the reverse bound.
4. `Assembly.gates` chooses uniform constants using
   `Qualitative.exact_preparation`. Applying `Idle.complete`
   now proves `Qualitative.complete`. The table results in
   `Core.lean` use the previously proved converse on exactly the
   same family.


## The last step of the planar argument

The input of `Separation.Sublinear.boundary` is ordinary exponential
clustering on the original family and a small entropy cost on an
annulus. It works in any fixed dimension. The annulus extends from
radius 3r to 4r. A state matching the altered marginal there and
costing at most βr − 2 in relative entropy suffices at arbitrarily
large radii for each β > 0. The proof uses a single effect
δ/(1+δ−F) for the shell estimator F. The key inequalities are
`Separation.rare_linear`, `Separation.weighted` and `Separation.shell`.
This argument only uses the gap through ordinary clustering when a
gap is available. The task of building low-cost extensions from
the planar input hypotheses is separate.

## Mean agreement in every dimension

For each fixed patch radius ℓ, `Robust.average` controls the sum of
trace norm discrepancies over centres in I[r/2] by K r^d / √r.
The set I may be disconnected and the changed exterior may contain
an unrestricted bath. The estimate is uniform in the choice of
Hamiltonian, exterior and r, once the aspect and ℓ are fixed.

* `Response.Segment.compare` uses a subdivision and the two second
  moments in the Pinsker proof to bound the change of a test in a
  real tilt. `Response.extensive` sums ordinary covariances.
* `Robust.response` allows a different optimal Hermitian test at
  every site, with a common incident norm bound.
* `Crossing.extension` cuts the Hamiltonian, compares the two
  marginal states and restores the crossings, for total cost at
  most four times their summed norms. `Crossing.select` picks the
  least expensive of several disjoint layers.
* `Robust.fixed_patches` allows any set of centres, with no aspect
  bound. `Robust.average` and `Robust.mean_agreement` apply this
  to the growing neighbourhood of the joint test.

The channel estimates, geometry and shell sweep below turn mean
agreement into the extension cost. See `Robust.planar_boundary` for
the implication assembled without additional hypotheses.

### Exact state conversion on one finite register

The modules from `Feedback.Positive` through `Feedback.Witness` use the real KMS pairing on ordinary matrices. The input of `Feedback.stage` is a unital completely positive map taking one faithful state to another and preserving the second. For each positive integer k it gives a channel pair with the prescribed marginals. For any contraction X, the extra term above the two telescoping differences in `Feedback.Cost` is bounded by 1 + (4k + 8k⁴)√δ, where δ is the unhalved trace distance. It is zero on every test fixed by the starting map. The same channels work for all tests. `Feedback.Cost.chain` adds these bounds, `Feedback.exchange` handles channels with a common terminal state, and `Feedback.spectator` bounds real expectations with a commuting Hermitian contraction on any extension with faithful marginal. This is a general finite-dimensional channel theorem. The application to spatially separated pieces follows below.

### Exchange on any ordered list of disjoint pieces

`Pieces.swap` constructs a single pair of mutually reversed channels that exchange two faithful interior states. The local estimate holds simultaneously for every Hermitian unit-ball test on any subregion of a selected piece. Its right side uses two trace-distance bounds, one for each state against a common replacement marginal, and two deficits from discarding the rest of the interior. The input `Pieces.Plan` requires the product test only on the current piece and all later ones. The construction pays no factor for the length of the list. The conditional-information bound, choice of a cut and summation of crossing energies are proved below.

### A local conditional-information estimate without singular integrals

For faithful states on a finite set of qubits, `Marginals.missed ρ I F Λ` equals I(I : Λ ∖ F | F ∖ I). For every Hermitian contraction G on F supported in I, `Marginals.local_deficit` bounds the increase of the square-root weighted quadratic form when discarding Λ ∖ F by 34ε + 4 I/ε² for 0 < ε ≤ 1/2. In particular the bound is 38ε if I ≤ ε³, including ε arbitrarily small for zero information. This strengthens the small-information exponent in the original draft. The optimizer path uses a rational change of time and elementary arctangent with no singular integral. `Marginals.swap` chooses one tolerance before the lattice, list of pieces and input states, and controls both directions of exchange simultaneously for all tests satisfying the local criteria. The next sections supply the planar geometry and energetic estimates.

### The energy cost of a cut with arbitrary exterior data

`Transport.criterion` gives an extension matching the changed state exactly throughout the cut. Its relative entropy to the original Gibbs state is at most
`2 J (4^((2R+1)^d) δ |V| + 2 |Z|)`.
Here J is the incident bound, R the range, V covers all interior endpoints of crossings and Z contains the exceptional sites. For each δ > 0 a single tolerance ε > 0 suffices in `Transport.Arranged`, independently of register dimensions, the number of pieces or the exterior coupling. This condition calls for two product estimates at ε² on each piece against all later pieces and two conditional information bounds at ε³ around each nonexceptional endpoint.

`Transport.gain` proves the entropy estimate on finite extensions by data processing. `Transport.Ensemble.information` bounds block mutual information by twice the crossing norm even for the physical marginal of the disturbed state. `Transport.expansion` expands a term only over its interior support. `Transport.Prepared.exchange` then cancels the interior energies. The geometric construction below supplies these inputs.

### Ordinary clustering and the geometry of a cut

`Screen.criterion` reduces the cost of exchange to the explicit conditions in `Screen.Layout`. Only ordinary clustering for the unmodified family and the range and incident bounds are used here. For a piece of at most A n sites and diameter A n, a surrounding collar of width b n suffices for all pieces above a fixed scale. The proof uses `Screen.Decays.joint` on the collar, two comparisons on a single patch, and recovery of the exterior. The number of pieces and the bath dimension are unrestricted. `Screen.Separated.plan` handles the ordered list. The sweep below establishes the geometric hypotheses in the plane.

### Choosing a cut by minimization

`Potential.select` replaces the random thinning in the initial manuscript by a deterministic finite minimum. On each block B, the mutual information between the two parts of a retained set U is nondecreasing in U. Sum this quantity over overlapping squares for both states and divide by the number of centers in a ball of radius w. Deleting a radius R neighborhood costs at least its conditional information loss in each state. Minimize this score plus a penalty for each omitted site. The minimizer has few omissions and every allowed neighborhood deletion has small information loss. In the plane `Potential.width` controls the initial score by an arbitrarily small multiple of the area scale. This part uses no statistical independence of sites and no choice of block partition.

### A separated covering without any regularity of the test region

`Density.count` bounds the number of sites of a layer of thickness h in a square of radius n by 4(4n+1)h whenever the inner layer radius is at least 2n. The argument records a direction toward a witness, a diagonal and one residue class. It allows holes, arbitrary physical clipping and disconnected test regions. `Tiling.layer` proves that finitely many scales cover an arbitrarily large fraction of any chosen subset by separated pieces containing fixed-radius neighborhoods. All scales are chosen before the volume. A double count of grid shifts pays for gaps, and the exchange visits smaller pieces first.

### The planar implication and the two tables

`Sweep.shell` uses the retained set from `Sweep.selection` and the covering of `Tiling.layer`. A crossing near an omission is charged to that omission. Every other interior endpoint belongs to the chosen layer and its radius R neighborhood is eligible for deletion. This supplies the two local information bounds. The number of sites with a large patch discrepancy is controlled by the sum on the layer. Choosing the support and discrepancy tolerances in order gives a relative entropy cost below any prescribed positive linear rate, uniformly for all sufficiently large radii and all allowed exterior changes.

`Crossing.MeanAgreement.boundary` therefore needs only regularity, mean agreement on every fixed patch and ordinary clustering on the original family. `Robust.planar_boundary` supplies both inputs from robust clustering. `Verified.planar_robust` covers the three table cells, including inheritance. In particular no gap or mixing assumption on smaller samples enters this argument.

### The static proof from the planar gap

For the original family, `Gap.mean_agreement` proves the extra input to
`Crossing.MeanAgreement.boundary`. The argument has three parts.

1. `Readout.available` converts a discrepancy on a fixed patch to the expectation of a positive contraction with arbitrarily small reference expectation. The gain is fixed before the reference error. `PatchTest.single` and `Watch.guard` show that two averages near a chosen level force a positive local energy. Both conclusions allow clipping by the physical square.
2. `Threshold.choose` constructs a polynomial cutoff whose derivative is concentrated near this level. `Threshold.cost` bounds the noncommutative remainder with a double commutator. `MultiSquare.progression` bounds the squared gradients by a difference of second moments. `MultiSquare.append` cancels the intermediate moments, and `MultiSquare.cheap` produces a single observable with arbitrarily small gradient cost per unit area, plus a fixed multiple of the total energy.
3. `Deflection.gibbs` bounds the energy of the square root of a tilted Gibbs state by those same gradients. The tilt is of order inverse side length. `Deflection.uniform` applies the original gap and the entropy comparison to all extensions of surface order in relative entropy. `MultiSquare.average` applies this result to the exterior data.

The proof is finite in each volume. The choice of scales grows with the desired accuracy and is made before choosing the sample and exterior. There is no assumption of uniform mixing, clustering for perturbations, or a gap for any subregion in `Gap.planar_mlsi`. Inheritance is deduced afterwards.


### Finite expansions for the examples

`Marked.uniform` handles a commuting reference and arbitrary complex perturbations. It gives an exact finite average of relative Gibbs operators over marked sites. For Hermitian perturbations every summand is positive. The weight of a mark can be fixed before choosing the range of the perturbation. The allowed incident norm depends on this range. This statement applies beyond the diagonal examples.

To prove it, `Mask.Dynamics.major` bounds the mixed differences by differentiating the centered interaction picture. `Mask.integrate` inverts the finite differences and averages the result. `Dilute.Reserve.positive` proves positivity by deleting one connected component at a time in the operator order. `Dilute.Budget.rooted` counts connected sets using independent marks. The complex version `Dilute.Reserve.nonzero` and the two-copy bound `Dilute.Tests.correlation` use the same count. The spatial versions are `Polymer.Scale.nonzero` and `Polymer.Record.normalized`.

The applications below verify the spatial factorization hypotheses for the specific examples.


### Binary constraints and two independent activities

* `Gibbs.Bicolor.robust` gives **Robust** for binary constraint Hamiltonians
  satisfying `Strong` and a volume-independent smallness test on the cost
  per defect. It includes weak noncommuting Hermitian perturbations of every
  fixed range and observables on disconnected supports.
* `Gibbs.Bicolor.zeros` gives **ZeroFree** for arbitrary weak complex
  perturbations from the weaker geometric test `SplitAt ... ∅ ∅`.
* The proofs in `Parity` and `Bicolor` pair two configurations by an
  involution, with no choice of a basis in the kernel. In the Hermitian
  case, the auxiliary random subset has activity p/C² while defects have
  activity p. This absorbs the C per mark from conjugation by the Gibbs
  square root. Only the perturbation radius depends on C.

These are sufficient conditions. Counting a counterexample also requires an
actual model and the failure of the claimed conclusion.

### Cubical gauge calculations

* `Gluing.Repair.strong` and `Gluing.Repair.weak` prove the geometric
  conditions used by `Bicolor`. The induction removes a smallest component
  and restores its bit readings with a flat field. It works for test sets
  of arbitrary size.
* `Forms.exactness` and `Forms.compact` implement the two parity
  reductions on a doubled cubical lattice. The same one-coordinate
  primitive is used in both. The proofs include clipped intervals and
  vertices at which a potential must vanish.
* `Gauge.repair` verifies local repair for the plaquette map on cubes.
  `Gauge.strong` includes tests under an additional condition on the
  boundary planes. `Gauge.weak` also allows opposite constrained faces.

The gauge code and the estimates are separate from the thermal
counterexample, which additionally requires a physical interaction table
and a macroscopic observable.

### Physical gauge Hamiltonians

`Gauge.energy` proves the exact energy formula on an arbitrary open-cube
restriction. The specified supports include the extrema of the cells.
`Gauge.regular` supplies uniform range and strength.
`Gauge.all_open` proves robust clustering on **all** restrictions of
the ordinary family at sufficiently large fixed penalty, including arbitrary
weak Hermitian changes. `Gauge.both_plates` proves zero-freeness under
weak complex perturbations on **all** restrictions of the second family.
These verify the hypotheses of the proposed higher-dimensional witnesses.
The conclusions about failed properties require separate measurements.

### Reliable measurements

* `Decode.occupation` and `Decode.reliable` bound the probability of a
  specified defect set and of a large connected component. The proof
  conditions on one additional check at a time and compares to prescribing
  zeros. No independence of plaquette checks is used.
* `Loop.stokes` sums a rectangular strip. `Loop.distinguish` says the
  ordinary wall tube distinguishes configurations from their half-sheet
  translates on the high-probability event. `Loop.column` locates all
  the changed plaquettes.
* `Loop.flip` and `Loop.both_read` give a common bit, toggled by the full
  sheet and recoverable from each of two distant bands in the second model.

These are configuration-level separation statements. Passing to the operator
inequalities and taking the size to infinity are separate steps.

### From a sign test to the two higher-dimensional counterexamples

`Signals.exterior` turns the half-sheet energy shift into an allowed
exterior change. `Loop.responds` bounds the resulting change of a local
expectation below by one. `Loop.correlated` gives a lower bound of 1/2
on the absolute covariance of two contractions on separated bands in
the second family. The proofs hold once the error probability is at
most 1/16. `Loop.Size` chooses such cubes after the proposed decay
constants are given. See `robust_not_boundary`, `zeroFree_not_robust`
and `Verified.gauge` in `Gibbs/Loop/Counterexamples.lean`.

The witness Hamiltonians themselves are diagonal. They are legitimate
examples for the universal implications, and their hypotheses quantify over
the full noncommuting perturbation classes in the tables.

## Nonvanishing from repair at all length scales

Gibbs.Merge.uniform proves a sufficient condition for the planar construction.
For a commuting binary check energy, one must be able to clear a patch of
diameter r inside a collar of width b r, whenever the collar has no other
defects. Clearing sets every observed bit in the patch to zero and preserves
the exterior, including its syndrome. The result allows arbitrary weak
complex matrix perturbations of each fixed range.

Gibbs.Merge.count controls groups formed by joining two smaller groups
at distance at most b times a fixed power of the smaller mass. The proof
uses finite walks and a summable step weight. The resulting nonvanishing
theorem does not require a series for the logarithm. The construction below proves the clearing property for a specific planar array.

## One level of the planar array

Gibbs.Relay describes a four-port gate with binary linear constraints.
Each active port has 64 rows of 64 shares, one parity per row. A majority
of those parities reads the bit. Data and guard inputs have dedicated
tracks. The test of an equation is performed by carrying the running
parity around a closed loop, with a freely chosen starting bit.

The statements in Gibbs.Circuit.Template verify exact transmission in
both directions and show that four arbitrary faulty child cells still
leave a valid decoded label. Gibbs.Circuit.fill hides all the live
readings of a two-by-two patch. The proof chooses each loop offset at
the middle seam of the observed patch. Gibbs.Circuit.Seen.decode
applies when part of the tile is missing and the stated input and guard
visibility assumptions hold. These results cover a single combinatorial
tile. The passage to arbitrary depths, physical qubit squares and their
cuts is proved in the next sections.

## Arbitrary recursion depth

For every depth, Gibbs.Tiles.feasible proves the exact characterization
of admissible boundary tapes. The live inputs must be valid recursive
words for a common label accepted by the gate. Every bit on the unused
ports is free. Gibbs.Tiles.Good.adjust also shows this last fact for any
subset of retained microscopic checks. Gibbs.Words.Word.shift gives the
decoder's response to translation by a valid word even on noisy data.
Gibbs.Words.private_word puts a word for 1 away from any prescribed set
of fewer than 2^n positions in a depth n tape. These facts by themselves
do not establish zero-freeness for the planar array.

## Repair across a clipped array

Each parent contains a square of marked children of side at most two.
A cut may remove an arbitrary rectangle's complement. A guard input is
released when the clipped unary check has a realization for a valid 1.
If a parent is active, the checked inward neighbor forces every
unspoiled guard reading to zero. Pruning.Sound.seen and
Pruning.Sound.repair give the resulting inference and reconstruction
rules. Seams.joint uses the common reading of the original seam to
choose one replacement for both sides. Seams.perimeter keeps all bits
seen by surviving neighbors at a suitably placed outside edge.
Seams.Domain.join combines these operations for a domain satisfying the
stated geometric conditions. Placement of that domain and application
to physical spins are treated next.

## Uniform repair on the raw grid

Gibbs.Placement.enclose chooses a rectangle of parent squares around the
marked patch. The two layouts use disjoint data slots, so one avoids the
only possible transverse partial cut in this window. Two choices of a
line of that parity suffice to avoid the normal cut. All changes are
within eight parent steps. Gibbs.Dilation.uniform puts the scale back
in microscopic units. For any positive integer radius r the formula
40 N² r suffices whenever the stated rectangle and depth bounds hold.
The constants depend on the fixed template alone. `Physical.clear` transfers this result to spins and handles small volumes.

## The planar Hamiltonian and uniform zero-freeness

Gibbs.Physical.all_open proves ZeroFree (localize (Physical.family w g K))
for arbitrary top gate and style under the size-independent coupling
bound Physical.Cold K. It allows weak complex matrix perturbations of
any fixed range, including noncommuting ones. Each equation has a
distinct label and costs K if violated. The assigned support is the
entire closed physical cell, so all checks of a given cell are retained
or removed together. A square cut retains a rectangle of complete cells.
Physical.clear proves simultaneous defect removal and erasure of a local
observation on every such cut. The energy identity and Merge.uniform
then give the complex neighborhood. The following two arguments use this same estimate.

## A common bit at opposite ends

The gate in Gibbs.Terminals.Channel requires equality of the north and
south values. A failed majority decoding forces at least two bad children
and therefore a binary witness with 2^n distinct defects at depth n.
The bound on the weight of every given set of defects follows from
Decode.occupation. No independence assumption on those defects is used.
The total error is at most 1/64 at a fixed finite coupling. Translation by
a valid word for 1 reverses both signs while preserving the entire energy.
The corresponding end observables have covariance at least 1/2 and
operator norm at most 1. This disproves clustering with the allowed
cardinality prefactor. All zero-freeness statements here retain the
complex, possibly noncommuting perturbation quantifier.

## Why the weak zero-free condition can be lost at a planar cut

Each terminal spin is reported with independent error odds exp(−K).
The real weights of the reports are partition functions with a mismatch
penalty K. By `Noisy.loss` the decoded reports disagree with probability
at most 1/32. A fixed flip of the upper terminal exchanges agreement with
disagreement. `Noisy.separation` finds a pair of reports for which the
ratio exceeds two. Yet on fewer than 2^k coordinates this flip is induced
by a symmetry of the bulk Hamiltonian. `Noisy.moments` proves matching
of all the corresponding low orders of the two partition functions.

Suppose all subsets of terminal fields of strength t in [0,K] had a
common complex neighborhood. A single extra field bounds the ratio
for each insertion, by `Continuation.insertion`. A logarithmic change
of variable and Schwarz's lemma propagate the high-order matching.
Each insertion thus has error at most C q^(2^k) for fixed q below one.
The number of sites is at most exponential in k. `Fields.Comparison.ratio`
and `Fields.scales` would bound the ratio by two, a contradiction.

Finally each real onsite field has its negative placed on a pair that
includes one idle site in a padded layer. `Padding.global` transfers the
original complex neighborhood to the padded family by exact cancellation.
After the layer is cut off only the positive penalties remain.
`Padding.partition_value` identifies the partition function and
`Padding.zeros` gives a zero at arbitrarily small incident norm.
Both inheritance counterexamples use the assigned-support convention
in `Gibbs/Tables/Model.lean`.
