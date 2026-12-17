# Open 3 in Lean

For each natural number $d\ge3$, a single regular family of qubit Hamiltonians witnesses both failures in Table 1, row 11. The stronger theorem gives an intrinsically noncommuting example with a purely imaginary onsite perturbation on every original cube.

[Statement checks](CheckOpen3.lean) · [Verification log](LeanVerification.txt) · [Lean entry point](../lean/Gibbs/Open3.lean) · [Analytical manuscript](open3.pdf)

## What Lean proves

The exact table result is [`Gibbs.robust_not_zeroFree`](../lean/Gibbs/Open3/Counterexamples.lean). Its only hypothesis on the dimension is `3 ≤ d`.

```lean
import Gibbs.Open3

open Gibbs

example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ (Robust F ∧ ¬ZeroFree F) ∧
      Robust (localize F) ∧ ¬ZeroFree (localize F) :=
  robust_not_zeroFree hd
```

[`Gibbs.Verified.open_three`](../lean/Gibbs/Open3.lean) proves both failures for one family with three additional properties.

- [`Intrinsic`](../lean/Gibbs/Open3/Intrinsic.lean) says every sample has noncommuting interaction terms. No alternative presentation of its total Hamiltonians as finite sums of pairwise commuting operators can have a common finite support diameter throughout the family.
- [`LogImaginaryZeros`](../lean/Gibbs/Open3/Cubes.lean) gives arbitrarily large original cubes. For every original sample of side $2L+1$ in this family there is a nonempty set $P$ and a common coefficient $w$ with $\operatorname{Re} w=0$ and $c/\log L\le |w|\le C/\log L$, with positive uniform constants.
- [`ImaginaryZeros`](../lean/Gibbs/Open3/Witness.lean) gives such a witness within every positive incident radius. With $W=w\sum_{x\in P} Z_x$, it satisfies $\operatorname{Tr}\exp(-(H+W))=0$ and $[H,W]\ne0$. `Witness.size` identifies the incident norm exactly with $|w|$. [`Witness.skew` and `Witness.term_noncommuting`](../lean/Gibbs/Open3/Skew.lean) give $W^\dagger=-W$ and $[H,w Z_x]\ne0$ for every $x\in P$.

### Matching the two cells

The extension imports the existing [model](../lean/Gibbs/Tables/Model.lean) and [spatial predicates](../lean/Gibbs/Tables/Spatial.lean) directly. See also the [incident norm](../lean/Gibbs/Geometry/Interactions.lean) and [matrix partition function](../lean/Gibbs/Quantum/Gibbs.lean).

| Cell | Hypothesis established | Conclusion refuted |
| --- | --- | --- |
| 1.11.2 | `Robust F` | `ZeroFree F` |
| 1.11.3 | `Robust (localize F)` | `ZeroFree (localize F)` |

`Regular` gives uniform range and incident bounds. The construction has range at most two. A cut keeps the same interaction table and sums the terms supported inside the new cube. The real estimate chooses a positive radius **for each** finite perturbation range and covers every Hermitian perturbation in that ball. The covariance estimate allows arbitrary local operators on both separated nonempty supports, with the factors $|X||Y|\|A\|\|B\|$. The definitions use `Apart r X Y` for distance strictly greater than $r$ in the maximum metric.

A range-zero complex witness suffices to violate the universal range quantifier in `ZeroFree`. No additional boundary condition is imposed. The original samples belong to `localize F`. Thus each witness already lies in that enlarged family. The assertion is a failure of a uniform zero-free radius on the family of cuts. It does not assert zeros for every individual cut.

## Three choices of real centers

Names in this section have prefix `Gibbs.Open3`. The same [`Construction`](../lean/Gibbs/Open3/Sequence.lean) supplies the parameters. The height is the cofinal sequence $m=1000(n+1)$. In coarse coordinates $L=\lceil e^{(\alpha+3)m}\rceil$. The vertical paths use a square mesh of step $D m$ with $D$ fixed, leaving at least one step on all four sides. [`Construction.geometry`](../lean/Gibbs/Open3/Cubes.lean) proves the width, the count $(\lfloor L/(D m)\rfloor-1)^2$ and the margins. Doubling coordinates puts edge midpoints on qubits in the integer cube. The transverse term is $-\varepsilon X$ at every grid edge with one fixed $\varepsilon>0$.

| Version | Lean results | Scope |
| --- | --- | --- |
| Original fixed couplings | [`Construction.original_rate`](../lean/Gibbs/Open3/Imaginary.lean), [`Construction.zeros`](../lean/Gibbs/Open3/LogScale.lean) | On every sufficiently large sample a real side change of size at most $1/m$ and a common complex path change give a zero. The incident norm lies between positive constants times $1/\log L$. |
| Purely imaginary path change | [`Construction.imaginary_rate`](../lean/Gibbs/Open3/Imaginary.lean), [`Construction.imaginary_sizes`](../lean/Gibbs/Open3/Cubes.lean) | The side change and the real part of the path change enter the real center. Its couplings vary by $O(1/m)$. Only the imaginary part is used to reach the zero. |
| Fixed real side coefficient | [`generic_counterexamples` and `Construction.positive_fixed`](../lean/Gibbs/Open3/Fixed.lean) | For Lebesgue-almost every $b$ in one interval $[-\rho,\rho]$ with $\rho>0$, the same $b$ works for every sufficiently large cube. A positive such choice exists. The complex perturbation is a common field on the paths alone. |

[`Construction.uniform`](../lean/Gibbs/Open3.lean) gives a single family of range at most two containing every one of these choices of real centers. For each perturbation range, the radius and the clustering constants work simultaneously for the entire family and all its open cuts. Every sample in the family has noncommuting terms.

The scale refers to the exhibited zeros. It gives no lower bound on the distance to the nearest zero in all interaction directions.

### Multiplicities

[`multiplicities` and `Construction.Counted.physical`](../lean/Gibbs/Open3/Multiplicity.lean) prove the additional count for the shrinking and the fixed side parameters. On the open disk $|z|<9/2$, let $N$ count zeros with multiplicity, and let $A_m$ be the sum of the positive reference tube weights. Lean proves $cA_m\le N\le CA_m$ with a lower bound tending to infinity. The code uses `tubeSum` for $A_m$ and `gain` for $A_m/4$.

[`Records`](../lean/Gibbs/Open3/Orders.lean) compares the count of each point in a finite multiset with mathlib's `analyticOrderAt` at **every** point in the disk. [`FieldOrders`](../lean/Gibbs/Open3/FieldOrders.lean) removes the nonvanishing normalization and transfers the count to the actual partition function in the image of the disk under $w=-(h(z/m)-h(0))$. [`Univalent`](../lean/Gibbs/Open3/Univalent.lean) proves injectivity and nonzero derivative on this disk for large $m$.

## Reading the proof

The table theorem and the more quantitative sequence results share the same finite-volume proofs. Start with [`Counterexamples`](../lean/Gibbs/Open3/Counterexamples.lean) and [`Criteria`](../lean/Gibbs/Open3/Criteria.lean) to see where all parameters and witnesses are supplied.

| Step | Main files | What to inspect |
| --- | --- | --- |
| Interaction and cuts | [Hardware](../lean/Gibbs/Open3/Hardware.lean), [CheckEnergy](../lean/Gibbs/Open3/CheckEnergy.lean), [Physical](../lean/Gibbs/Open3/Physical.lean), [CutTracks](../lean/Gibbs/Open3/CutTracks.lean) | A subtraction has the plaquette's support. A cut through the plaquette removes that subtraction. This implements the one-sided pin on arbitrary open cuts. |
| Quantum perturbations | [Quantum](../lean/Gibbs/Open3/Quantum.lean), [Steady](../lean/Gibbs/Open3/Steady.lean), [RegionalProbe](../lean/Gibbs/Open3/RegionalProbe.lean), [Watch](../lean/Gibbs/Open3/Watch.lean) | `Steady.pos` fixes the transverse strength before `Steady.vary` selects the new radius for each perturbation range. Operator insertions retain off-diagonal matrix entries. |
| Local comparisons | [Bath](../lean/Gibbs/Open3/Bath.lean), [Completions](../lean/Gibbs/Open3/Completions.lean), [SheetCancellation](../lean/Gibbs/Open3/SheetCancellation.lean), [Disk](../lean/Gibbs/Open3/Disk.lean) | The two completions of a character account for the two path orientations. Sheet cancellation controls reciprocal weights. The analytic comparison includes the quantum operator factors. |
| Real covariance | [Accounting](../lean/Gibbs/Open3/Accounting.lean), [CutLaw](../lean/Gibbs/Open3/CutLaw.lean), [Observed](../lean/Gibbs/Open3/Observed.lean), [Centers](../lean/Gibbs/Open3/Centers.lean) | The defect and conditional estimates give a covariance bound for every open restriction. `Slab.centers_robust` applies it to the original table predicate. |
| Complex zeros | [Implement](../lean/Gibbs/Open3/Implement.lean), [Compare](../lean/Gibbs/Open3/Compare.lean), [Obstruction](../lean/Gibbs/Open3/Obstruction.lean), [Strip](../lean/Gibbs/Open3/Strip.lean) | Exact matrix identities supply the comparison hypotheses. The first interpolation brings the side field back to a small real value. The second forces a zero. The strip bound yields $|\operatorname{Im} z|>1$. |
| Intrinsic noncommutativity | [Commuting](../lean/Gibbs/Open3/Commuting.lean), [Propagation](../lean/Gibbs/Open3/Propagation.lean), [Horizontal](../lean/Gibbs/Open3/Horizontal.lean) | A commuting decomposition of range $R$ confines iterated commutators. `Propagation.spread` detects a nonzero commutator across $R+1$ successive plaquettes when the cube is wide enough. This argument allows both real center adjustments. |

Two analytic arguments take a different route from the manuscript.

1. [Divided differences](../lean/Gibbs/Open3/Divided.lean) and [a packing estimate](../lean/Gibbs/Open3/Packing.lean) bound the measure of side parameters with too little growth at $i\pi$. The [summable estimate](../lean/Gibbs/Open3/Generic.lean) gives the almost-everywhere result by Borel–Cantelli.
2. [Blaschke division](../lean/Gibbs/Open3/Blaschke.lean) uses an outer radius $19/4$. Each step increases the log modulus at zero by at least $1/19$ and preserves the outer bound. [Exhaustion](../lean/Gibbs/Open3/Exhaust.lean) gives the upper count and applies the logarithm estimate to the remaining zero-free function for the lower count. Zeros on the circle of radius $9/2$ are allowed.

## Reproduce the checks

From the repository root, use Lean 4.29.1 and the project's pinned mathlib v4.29.1. With elan installed, the toolchain file selects Lean. On a fresh machine `lake exe cache get` can download mathlib build products if available. Lake can also build the required dependencies from source.

For the two new cells, including the physical and multiplicity statements, run

```sh
cd equivalences/lean
lake build Gibbs.Open3
lake env lean ../open-3/CheckOpen3.lean
lake env lean --run ../open-3/VerifyOpen3.lean
```

[CheckOpen3](CheckOpen3.lean) typechecks the two table examples and the explicit skew-adjoint witness, then prints the axioms of the main results. [VerifyOpen3](VerifyOpen3.lean) traverses all imported Gibbs declarations using Lean's `CollectAxioms`, checks that selected results are theorem constants from this extension, and replays the declarations in a fresh environment containing only external imports. Its rules follow the project's [audit](../lean/Audit.lean) and [kernel replay](../lean/Replay.lean).

From the same Lean directory, check the entire combined library with the repository's original tools.

```sh
lake build Gibbs
lake env lean Audit.lean
lake env lean CheckTables.lean
lake env lean --run Replay.lean
```

The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Replay uses the Lean kernel a second time and excludes only the generated `._unsafe_rec` implementation helpers under Lean's replay rule. The source changes add no axioms or incomplete proofs.

### Verification records

- [CheckTables.lean](../lean/CheckTables.lean) checks 45 of 48 cells, including 1.11.2 and 1.11.3. The remaining open cells are 1.5.2, 1.6.2 and 1.6.3.
- The [full audit and replay](../lean/Verification.txt) covered all 2,497 Gibbs modules and all 16,629 theorem constants. [LeanVerification.txt](LeanVerification.txt) records the separate check of the Open 3 import and its dependencies, including the stronger results above.
- The [current checksums](../lean/SHA256SUMS) cover the Lean project and its verification record. The [43-cell version](https://github.com/xiaotai-yang/open-math-physics/tree/980c4b7b84ed402d15df52b2657cbb8206d5e81c/equivalences/lean) remains available in Git history.
- Machine checking covers the Lean statements and proofs. The [manuscript](open3.tex) is a research draft for independent review.

From the Lean directory, verify the current project files with

```sh
sha256sum --check --quiet SHA256SUMS
```
