# Thermal separability with a boundary prefactor

[Two-page proof guide](output/pdf/proof-guide.pdf) · [Revised manuscript](output/pdf/thermal-separability.pdf) · [LaTeX source](thermal-separability.tex) · [Main Lean theorems](lean/ThermalSeparability/Theorems.lean) · [Build record](checks/Verification.txt) · [Theorem audit](checks/Audit.txt)

The proof covers the two principal estimates of the supplied draft. For a local Gibbs state it gives a separable approximation on the specified ends with **both marginals fixed exactly**. For a partition $A,B,G$ it compares the canonical purifications before and after removing $G$. The comparison retains the physical $A$ and the **entire mirror of $AB$**. All five numbered results in the revision have Lean proofs.

For a short reading route, see the guide first. In the full paper, Section 2 followed by Sections 7–9 gives the reduction. Sections 3–6 establish the information and recovery estimates used there.

## Check the statements

For $b=\beta J$, $a=\min\{|\partial A|,|\partial C|\}$ and $r=\operatorname{dist}(A,C)$, the main conclusion is

$$
\min_{\substack{\gamma\in\mathrm{SEP}(A:C)\\ \gamma_A=\rho_A,\ \gamma_C=\rho_C}}
\|\rho_{AC}-\gamma\|_1
\le \min\left\{2,\ K\sqrt a\,\left(\frac{b}{1+b}\right)^{cr}\right\}.
$$

The norm is the full trace norm. The constants are chosen before the temperature, Hamiltonian, finite box, regions and distance. The proof establishes existence. It gives an explicit sufficient cutoff for exact separability at high temperature. The uniform constants $K,c$ are existential.

| Revised manuscript | Lean result in `ThermalSeparability` | What to inspect |
|---|---|---|
| Theorem 1 | [`separation`](lean/ThermalSeparability/Theorems.lean) | Physical variables, including $b=0$, and the minimum over exact marginals |
| Theorem 2 | [`canonical`](lean/ThermalSeparability/Theorems.lean) | Joint and scalar KMS comparisons for $b\ge1$ |
| Lemma 3 | [`geometry`](lean/ThermalSeparability/Geometry.lean) | Lipschitz levels or a small end, with the width polynomial |
| Lemma 4 | [`information_distance`](lean/ThermalSeparability/Separable/PPTDistance.lean) | Arbitrary finite-dimensional extensions, including singular states, with constant $1+\mathrm e+2\sqrt{160}$ |
| Theorem 5 | [`Interaction.fully_separable`](lean/ThermalSeparability/Model.lean) | Full separability under $4k(4d)^k b\le1$ with no range hypothesis |

The [physical model](lean/ThermalSeparability/Model.lean) takes a Hermitian identity extension on each support and the sum of incident operator norms at each site. `Interaction.matrix` proves the normalized matrix exponential formula. The internal `Box.Local` model uses the dimensionless energy $\beta H$. The sites may have different dimensions. Diameters and distances are integral in the graph metric. `Box.Gap` includes a minimizing pair, so both ends are nonempty. The [boundary](lean/ThermalSeparability/Basic.lean) counts inner sites. Bounds in terms of crossing edges from the area-law library are converted using [`edges_le_inner`](lean/ThermalSeparability/Geometry/Levels.lean).

The [minimum proof](lean/ThermalSeparability/Separable/Minimum.lean) shows attainment and equivalence to the explicit witness formulation `Approx`. The witness lies in the ordinary finite convex hull of product density matrices. Both marginal equalities and the trace bound appear in [`Basic.lean`](lean/ThermalSeparability/Basic.lean). [`Statements.lean`](lean/ThermalSeparability/Statements.lean) defines the dimensionless propositions. Their proofs include [`thermal_separation`](lean/ThermalSeparability/Separation.lean) and [`canonical_comparison`](lean/ThermalSeparability/Canonical.lean).

## Replay

Lean and Mathlib are pinned to **4.29.1**. Run from the directory containing this README with the Lean toolchain manager available.

```sh
cd lean
lake build
lake env lean Verify.lean
```

In a fresh installation with no Mathlib artifacts, run `lake exe cache get` from `lean/` before `lake build` to fetch the Mathlib cache. The workspace uses the existing local `JointAreaLaws` and `Gibbs` packages. The portable archive contains the 87 imported `JointAreaLaws` modules and 34 imported `Gibbs` modules under `support/`, with local package paths adjusted. The two support packages have small root import files. The imported proof sources match the workspace byte for byte. The external Mathlib packages and compiled objects are excluded. After extracting the archive, the file `SHA256SUMS` can be checked with `shasum -a 256 -c SHA256SUMS` from its top directory.

[`Verify.lean`](lean/Verify.lean) checks the principal laws and collects the transitive axiom dependencies of every local declaration. It fails if an axiom outside `propext`, `Classical.choice` and `Quot.sound` appears. The clean build and dependency audit checked 4,232 declarations, including compiler-generated auxiliaries, in 271 modules. The root [`ThermalSeparability.lean`](lean/ThermalSeparability.lean) imports all 270 source modules.

For a detailed signature audit and kernel replay, run these additional commands from `lean/`.

```sh
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh ThermalSeparability
```

[`Audit.lean`](lean/Audit.lean) prints the two physical theorems first, followed by definitions, intermediate results and 142 individual axiom reports. The fresh checker replays the imported declarations into an empty Lean environment. Both checks use the Lean kernel. Mathematical review of the match between the statements and the manuscript remains a separate task.

## Changes to the proof

| Draft step | Revision | Formal entry points |
|---|---|---|
| Information increase and indexed receivers, (2)–(5) | A common rotation bounds the sum of squared advantages by $80I$. One analytic map reuses both memories. This removes the pinching estimate and the second copy limit. | [Prediction](lean/ThermalSeparability/Analysis/Forecast.lean), [monogamy](lean/ThermalSeparability/Receivers/Monogamy.lean), [indexed pairs](lean/ThermalSeparability/Receivers/Average.lean), [local processing](lean/ThermalSeparability/Receivers/Channels.lean), [weak tests](lean/ThermalSeparability/Repetition/Pressure.lean), [information increase](lean/ThermalSeparability/Information.lean) |
| Joint KMS comparison, (6)–(11) | A Hilbert–Schmidt induction treats both boundary estimates. A single time-window optimization gives the fourth-root inequality. | [Nested rotations](lean/ThermalSeparability/Rotation/Nested.lean), [time zero](lean/ThermalSeparability/TimeZero.lean), [Gibbs inputs](lean/ThermalSeparability/Lattice/Input.lean), [full purification and channel converse](lean/ThermalSeparability/Recovery/Full.lean) |
| Conditional information on the strip, (14)–(17) | A joint minimum in the time and factor variables replaces differentiation of an infimum. A full-rank dominating input handles rank-deficient matrices. | [Stationarity](lean/ThermalSeparability/Powers/Stationary.lean), [integration](lean/ThermalSeparability/Powers/Integrate.lean), [typical projections](lean/ThermalSeparability/Typical/Reading.lean), [recursion](lean/ThermalSeparability/Strip/Recursion.lean), [strip estimate](lean/ThermalSeparability/StripInformation.lean) |
| Exponential recovery, (18)–(25) | One angle, two finite rectangles and a Gaussian contour shift replace the frequency-indexed operations. | [Gluing](lean/ThermalSeparability/Analysis/Gluing.lean), [time average](lean/ThermalSeparability/Columns/Integrated.lean), [readout](lean/ThermalSeparability/Rotation/Erase.lean), [spatial recovery](lean/ThermalSeparability/Recovery/Spatial.lean) |
| Two gaps, (26)–(27) | Discard each emitted pair. Its information cost telescopes. Scalar tests and convex separation produce one signed comparison. The separable witness comes from ordinary restriction. | [Repeated emissions](lean/ThermalSeparability/Recovery/Center.lean), [strip marginals](lean/ThermalSeparability/Signals/Marginal.lean), [signed conversion](lean/ThermalSeparability/Signed/Convert.lean), [strip conclusion](lean/ThermalSeparability/StripSeparation.lean) |
| Small end, (12)–(13) | One half-strip suffices. Testing positive matrices with a dominated marginal handles the two signs separately, using a reference of dimension $\dim A$. Strict separation covers singular marginals. | [Duality](lean/ThermalSeparability/Small/Duality.lean), [edge test](lean/ThermalSeparability/Small/Path.lean), [small-reference trace norm](lean/ThermalSeparability/Small/Reference.lean), [small end](lean/ThermalSeparability/SmallSeparation.lean) |
| High temperature, (28) | Four phases and a one-site deletion recurrence give $1/[4k(4d)^k]$. The draft cutoff $1/[2\mathrm e k(4d)^k]$ follows. | [Polarization](lean/ThermalSeparability/Hot/Polarization.lean), [induction](lean/ThermalSeparability/Hot/Induction.lean), [both cutoffs](lean/ThermalSeparability/HighTemperature.lean), [Bell example](lean/ThermalSeparability/Bell.lean) |

The revision presents general rotation weights for clarity. The formal proof uses the singleton and equal-weight rotations needed by the spatial estimates. The table identifies replacements for draft arguments. Superseded formulas and the lower-bound constructions cited from other manuscripts are outside the formalization. The two-qubit example in the supplied note is included. The Bell overlap gives an explicit lower bound on the fixed-marginal distance when $2b>\log 3$.

## Rebuild the documents and run the numerical checks

From the directory containing this README, use a TeX installation with pdfLaTeX, Palatino, TikZ, `microtype`, `fancyhdr` and `booktabs`.

```sh
mkdir -p tmp/build output/pdf
for name in thermal-separability proof-guide
do
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
      -file-line-error -output-directory=tmp/build "$name.tex" || exit 1
  done
  cp "tmp/build/$name.pdf" output/pdf/
done
python3 checks/identities.py
```

The [NumPy checks](checks/identities.py) use deterministic complex matrices to test the ordering of factors, signs of shifts, transposes, derivatives, label reductions and polarization. They are useful when editing these formulas. Formal verification is independent of these numerical examples.

The input PDF is preserved in its original location. Its SHA-256 is `98b28473b7e0d9529c46e232097803024a5d6e1c41cf5e39e829bf325dab70f3`.

