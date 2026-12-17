# Four mixing laws for the exact CKG sampler

[The four results](../README.md#four-mixing-laws-checked-in-lean) · [Proof guide](../Four-mixing-laws.pdf) · [Formal targets](Magnets/Targets.lean) · [Eight inequalities](CheckMixing.lean)

These theorems concern qubits on finite open boxes with $N=(n+1)^d$ sites, including isolated spins. Each on-site Pauli has unit proposal rate. Time refers to worst-case trace distance $1/4$. The sampler uses the Gaussian filter with shifted Metropolis acceptance, with $D=\beta H$. All parameters are fixed as the box grows.

| # | Checked theorem | Scope |
| --- | --- | --- |
| 1 | [planar_heisenberg](Magnets/Pressure/Theorem.lean) | 2D, unfrustrated signs, every fixed finite range and coupling bound |
| 2 | [subcritical_easy_axis](Magnets/Dilution/Easy.lean) | Independent bond occupation on the axial lattice in fixed dimension at least two |
| 3 | [columnar_easy_axis](Magnets/Dilution/Easy.lean) | Independent occupation of vertical translation orbits in fixed dimension at least two |
| 4 | [subcritical_heisenberg](Magnets/Wire/Blueprint.lean) | 2D, independent nearest-neighbor retention $0<p<1/2$, retained exchange uniform on $[-1,1]$, sufficiently large fixed inverse temperature |

See [Spin/Model](Magnets/Spin/Model.lean) for the signs and the factor $1/4$ in the Heisenberg interaction. In the two easy-axis models the dimensionless parameters are $K=\beta J$ and $g=\beta u$ or $g=\beta h$. The [dilution law](Magnets/Chance/Retention.lean) uses distinct keys for horizontal and vertical bonds. Its threshold is defined by the probabilities of paths from the origin reaching arbitrarily large finite distances. [Time/Basic](Magnets/Time/Basic.lean) proves the equivalence of the observable and trace-distance tests. [Time/Attainment](Magnets/Time/Attainment.lean) proves that every finite exchange sample has a positive finite mixing time and passes the trace-distance test exactly at times $t \ge T$, including on exceptional disorder realizations.

## Reproduce the checks

Use a checkout of the full repository with elan installed. From `mixing-times/lean` run

```sh
lake exe cache get
lake build Magnets
lake env lean CheckMixing.lean
lake env lean MixAudit.lean
lake env lean --run MixReplay.lean
```

Lean 4.29.1 and mathlib v4.29.1 are pinned. The dependency on [Gibbs](../../equivalences/lean/) is a relative path. Lake builds the required modules from that project. The first build can take considerable time and disk space. Run the checks in order to reduce peak memory.

[CheckMixing.lean](CheckMixing.lean) has eight examples. Each typechecks one inequality about the infimum defining the mixing time. [MixAudit.lean](MixAudit.lean) visits every declaration in the imported Magnets modules and follows dependencies through Gibbs, mathlib and Lean. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. [MixReplay.lean](MixReplay.lean) imports only external dependencies in a second environment and uses the same Lean kernel to replay the new logical declarations.

[Verification.txt](Verification.txt) records the build and audit. [KernelReplay.txt](KernelReplay.txt) records the replay. Both count compiler-generated declarations. The audit covers 601 modules and 6,918 declarations. The replay checks 6,917 declarations including 5,176 theorem constants, skipping one generated partial implementation helper. No additional mathematical assumption was admitted. The scope of the physical result depends on the definitions and hypotheses above. Independent review of the correspondence with the manuscripts is welcome.

To verify the recorded files with GNU coreutils, run

```sh
sha256sum --check --quiet SHA256SUMS
(cd ../../equivalences/lean && sha256sum --check --quiet SHA256SUMS)
```

## Scope and remaining work

The critical random-exchange point $p=1/2$ is outside the checked theorem. Its [upper-bound draft](../proofs/Random-exchange/Random-exchange-upper.pdf) needs a separate formal argument because the subcritical exponential component tail is unavailable there. The larger [mixing table](../README.md#mixing-time-summary-table) also includes different bond laws, denser systems and other models. This project makes no verification claim for those entries.

The formalization and proof guide build on the [unfrustrated-exchange manuscript](../proofs/Earlier-inputs/Mixed-sign-Heisenberg.pdf), [fixed-dimensional dilution manuscript](../dilution/Dilution-in-fixed-dimension.pdf), [mixing inputs](../dilution/Gibbs-mixing-proofs.pdf), [random-exchange manuscript](../proofs/Earlier-inputs/Random-Heisenberg-exchange.pdf) and [Gibbs library](../../equivalences/lean/). Codex assisted with the Lean proofs, checks and exposition. Some intermediate arguments differ from those of the manuscripts.

## Four two-sided theorems

* **Row 1 is proved.** `Magnets.planar_heisenberg` proves PlanarHeisenberg.
  For each finite interaction range, fixed positive β and fixed positive J,
  the worst-case mixing time is between c log N and C log N for all N ≥ 2.
  Only the rate-one sampler specified in the Lean model is used.
* **Rows 2 and 3 are proved.** `Magnets.subcritical_easy_axis` and
  `Magnets.columnar_easy_axis` prove the full propositions with those
  quantifiers. Both cover noncommuting XXZ and transverse-field Ising,
  any fixed d ≥ 2, and the natural threshold of the d-dimensional or
  (d−1)-dimensional base lattice. The times are exp(Θ((log N)^((d−1)/d)))
  and N^Θ(1) respectively. The dimensionless easy-axis coupling K must
  be at least cold(d), and the perturbation g satisfy 0 < g ≤ ratio(d) K.
  The constants cold and ratio are defined in AxisOrder/Barrier.lean.
  The original conclusions use probability tending to one. In
  Dilution/Simultaneous.lean the failure probability for either Hamiltonian
  on a common draw of bonds is at most N^(-A) for each fixed A > 0 and
  all sufficiently large N. The upper constant can depend on A.
* **Row 4 is proved.** `Magnets.subcritical_heisenberg` proves
  SubcriticalHeisenberg for nearest-neighbor exchange sampled uniformly
  in [−1,1] on retained bonds of the open square. A single finite
  inverse-temperature threshold works for every fixed 0 < p < 1/2.
  The time is exp(Θ(√log N)) with failure probability at most N^(-A)
  for every fixed A > 0 and all sufficiently large N. This result
  covers only this subcase of the broader random-exchange table.

## Proof map

* `Magnets.planar_lower` gives a uniform logarithmic lower bound on the
  unfrustrated family. `Magnets.planar_upper` proves the matching upper bound.
* `Magnets.Ward.Stack.annular` proves the multiscale annular estimate with an
  explicit additive error. Its concrete spatial profiles are constructed in
  Magnets/Ward/Construction.lean. `Magnets.Ward.ward_identity` proves exact
  Gibbs integration by parts in finite dimensions. `Magnets.Ward.local_bonds`
  constructs exponentially localized terms transforming as spin vectors for
  the actual two-dimensional isotropic exchange, allowing either bond sign.
  `Magnets.Ward.Layers.spend` and `Magnets.Ward.Layers.error` bound the eighth
  moments of the supports and the truncation error in operator norm.
* `Magnets.Ward.Prepared.improve` proves the annular contraction for one spin
  tested against any distant positive operator. `Magnets.Ward.equal_time`
  then gives faster than any fixed inverse power decay for one spin against
  any remote bounded observable. `Magnets.Ward.imaginary_time` extends this to
  one spin against another spin, uniformly on the closed thermal strip for
  real imaginary-time parameters in [0,1]. In both estimates the distance
  is C·36^m and the exponential factor θ^m can have any fixed 0 < θ < 1.
  These are intermediate correlation results. They apply with arbitrary
  exchange signs, even when the unfrustrated condition fails.
* `Magnets.Lee.Aligned.thermal` proves the closed Lee–Yang property of
  exp(−tD) for every t ≥ 0 in the unfrustrated family. The proof builds the
  noncommuting exponential from signed two-site factors by a first-order
  product formula. `Magnets.Lee.rayleigh` then applies to every pair of
  oriented real nilpotent insertions in a cyclic product, also in the
  presence of an arbitrary finite number of real pulses.
* `Magnets.Lee.exponential` proves uniform exponential decay of the signed
  two-spin function at every imaginary time, with no temperature
  restriction beyond a fixed finite coupling bound. `Magnets.Lee.Circle.bound`
  estimates the connected four-spin response. `Magnets.Lee.comparison` uses
  the exact derivative of a noncommuting matrix exponential. Removing the
  crossing bonds makes the correlation zero by independent sign reversal.
  Restoring them gives a spatial contraction, using the Ward estimate at
  just one sufficiently large length.
* `Magnets.Lee.clusters` proves exponential clustering for arbitrary complex
  observables on two disjoint regions in the unfrustrated family. With
  the two-spin rate α, the covariance of norm-one observables is at most
  296 |S| |T| exp(−α r/4) when the separation is greater than r.
  `Magnets.Lee.regions` first proves a pure-state bound by adaptive
  single-spin measurements. `Magnets.Lee.Replica.transfer` applies it to a
  purification with opposite signs on the second copy.
* `Magnets.Lee.Flow.source` proves a factorization estimate for products of
  small real fields on separated sets. The proof spends part of a weighted
  row sum whenever a site is used. `Magnets.Lee.Flow.allow_swap` puts weak
  swap tests in the positive span of products on two copies. The two
  entropy comparisons in `Magnets.Lee.Flow.sparse_diff` bound the squared
  difference of reduced states without assuming they are real.
* `Magnets.Lee.Flow.average` controls sums of trace discrepancies by global
  relative entropy and an arbitrarily small multiple of the number of tests.
  `Magnets.Lee.Flow.agreement` then uses the entropy bound for changes
  outside the buffer. This and ordinary clustering imply boundary
  insensitivity by the earlier planar theorem. `Magnets.planar_mlsi` and
  `Magnets.planar_rapid` give the dynamical consequences.
* `Magnets.width_gap` bounds the exact gap on any finite bounded-range
  spin graph with bounded couplings and transverse field, including
  noncommuting terms. If b edges cross the widest cut of an ordering,
  the bound is exp(−C(1 + log(2 + N) + b)).
* `Magnets.Islands.Covered.upper` and `Magnets.component_time` combine
  component estimates for arbitrary initial states.
* `Magnets.sparse_upper` gives exp(C(log N)^((d−1)/d)) if every site is in
  a sealed set of at most m log N sites. In two dimensions this gives
  exp(C sqrt(log N)). `Magnets.thin_upper` gives N^C if each labelled
  component meets every horizontal layer in at most m log N sites.
* `Magnets.Percolation.finite_criterion` and `Magnets.Percolation.exponential`
  prove an exponential cluster tail for every 0 ≤ p < pc(d). The threshold
  is defined by the finite radius arm probabilities in Chance/Retention.
* `Magnets.easy_upper` gives the two claimed upper bounds for both XXZ and
  transverse-field Ising when p lies below the threshold for the corresponding
  base lattice. The failure probability is at most N^(−A) for any fixed A>0
  with a suitable constant C. `Magnets.Columns.failure` handles column dependence.
* `Magnets.pc_one` proves pc(1) = 1 by bounding the probability of
  reaching beyond distance r by 2p^r. The numeric specializations in
  Dilution/Dimensions.lean give the ranges 0 < p < 1 for 2D columns and
  0 < p < 1/2 for independent 2D bonds and 3D columns.
* `Magnets.Planar.half_le_pc` proves 1/2 ≤ pc(2) from finite-arm probabilities.
  The proof uses eight half-side events, a parity coloring, and an injective
  assignment of disjoint branching squares to outer boundary sites.
  `Magnets.planar_uniform` and `Magnets.planar_random_upper` give the stretched
  exponential upper bound for every 0 ≤ p < 1/2, with the first uniform in
  every choice of retained exchange values in [−1,1].
* `Magnets.Chiral.of_patterns` reduces
  the full random-exchange result to Pattern, a family of explicit
  finite-square bond prescriptions with a common positive tolerance.
  `Magnets.Rare.joint_misses` treats the continuous intervals and retained
  subsets together. `Magnets.Rare.square_lower` gives the failure bound.
* `Magnets.Chiral.Normal.barrier` bounds the central probability for an
  encoded square of side L by exp(−L/8). It assumes an Ising leading
  term, nonnegative auxiliary penalties with a common ground state,
  residual interactions small in a local quadratic form, and simultaneous
  sign reversal of the Gibbs diagonal. `Magnets.Chiral.Tilt.cost` and
  `Magnets.Chiral.Normal.local_energy` control noncommutation and the
  penalty cost. `Magnets.Contour.CutSmall.barrier` only uses entire cuts.
  `Magnets.Chiral.island_slow` applies to the actual sampler after a
  unitary with bounded support growth. No invariance of its generator
  under such a change of basis is assumed.
* `Magnets.Chiral.Step.trans` proves that successive local real changes of
  basis compose with additive errors and additive propagation radii.
  `Magnets.Chiral.Step.ordered` supplies the island bound for a simulation of
  the imaginary Pauli interaction on spare spins. `Magnets.Chiral.Dress.estimate`
  proves a uniform relative error bound through cubic order. The proof uses
  the approximate vacuum P−δLP. Because the leading residual kills this
  approximate vacuum to second order, a first-order dressing suffices to
  evaluate the energy up to an error of fourth order.
* `Magnets.Chiral.Tiny.splitting` evaluates the two-cell cubic coefficient.
  All arithmetic certificates are verified by the Lean kernel. The sparse
  integer calculation uses the exact valence-bond Gram matrix. The real
  decoder in Tiny/Decode.lean transfers the chiral orientation to a spare
  qubit. `Magnets.Chiral.ArrayModel.System.step` proves that only repeated
  links contribute through order three on the square. The circuit uses
  two matching layers per direction.
* `Magnets.Chiral.Core.Physical.step` realizes the YY model on the full
  logical square, with four exchange spins and a spare qubit per cell.
  The separation of scales can be chosen independently of the volume by
  `Magnets.Chiral.Core.tune`. The input here includes six exchanges within
  a cell and sixteen between neighboring cells. `Magnets.Chiral.initial`
  supplies the corresponding exchange cost.
* `Magnets.Chiral.Tiny.Spur.extract` calculates the exact gain on each of
  the three spins in a chain. `Magnets.Chiral.sprout_step` implements
  parallel disjoint chains with relative error at most 60b/a for input
  cost b per cell and penalty scale a². `Magnets.Chiral.route` iterates
  these replacements to route a graph along disjoint connected sets of
  odd cardinality. The bound on the size of each set is independent of
  the size of the logical lattice.
* `Magnets.Chiral.of_synthesis` completes the passage from a uniform
  deterministic grid simulation to the full random-exchange conclusion.
  `Magnets.Chiral.Step.choose_edges` collects repeated and reversed bonds
  and proves stability under independent errors in the resulting edge
  weights.
* `Magnets.Chiral.Tile.crossing` proves the reduction from crossing wires
  to a planar contact graph. It uses two triplets of sites and a singlet
  pair. Exact singlet correlations and the signs of the second-order
  coupling are proved in PairVac/Correlation.lean and Cross/Signs.lean.
  Second/Background.lean proves a uniform local error estimate including
  exchange bonds between tiles. `Magnets.Chiral.Tile.conclusion` reduces
  the result to a finite lattice layout, specified by Blueprint in
  Tile/Plan.lean. `Magnets.Chiral.Tile.Chart.blueprint` supplies it for
  every logical square of side n+1 in a physical square of width at least
  200(n+1). Wire/Blueprint.lean applies this to complete the proof.
* `Magnets.AxisOrder.spin_walls` bounds joint probabilities of prescribed
  disagreements in the Z basis by (2q)^k for k bonds. It uses an ODE
  comparison in two bases and covers both EasyAxis Hamiltonians.
  `Magnets.AxisOrder.barrier` bounds the probability of minority volume
  at least 1/4 in a fully retained cube of side L by exp(−L^(d−1)/8).
  The cube can remain coupled to the exterior. The dimension-dependent
  low-temperature and weak-perturbation constants are cold and ratio.
* `Magnets.Barrier.slow` gives a general dynamical criterion for a slow
  mode from local static commutator bounds. `Magnets.AxisOrder.cube_slow`
  then gives exp(c L^(d−1)) for every sufficiently large fully retained
  test cube of side L. Its exterior need not be disconnected.
* `Magnets.Rare.found` proves occurrence of such cubes on the required
  scales. `Magnets.Rare.rare_lower` gives the lower bounds with failure
  at most N^(−A) for every A. `Magnets.EasyLower.regime` combines both
  bounds. `Magnets.SquareLower.regime` combines the corresponding estimates
  for the uniform signed Heisenberg model.

The implied asymptotic constants are uniform over the volumes. See the
Lean signatures for their exact parameter dependencies. The dependency
audit checks theorems and their proofs. Physical scope is determined by
their hypotheses and definitions.
