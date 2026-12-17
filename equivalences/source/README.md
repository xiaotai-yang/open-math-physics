# Gibbs sampling and thermalization on open cubes

These are proposed mathematical arguments for independent review. The guide and proof edition share six opening pages. The marks distinguish proofs and counterexamples checked in Lean from open conjectures. Both directions are required for an equivalence. The first page has the two tables. Every mark links to the corresponding argument or conjecture. The last page of the longer edition links to all 27 appendices.

* `tables.tex` builds the six-page guide.
* `status.tex` builds the two-page verification report.
* `full.tex` builds the guide plus the technical proofs. Select this file as the main document in an online LaTeX editor.
* `core.tex` is the shared guide. Edit it once to change both editions.
* `style.tex` defines the notation, page layout and navigation.
* `map.tex` contains the proof index. Files ending in `-fig.tex` contain the diagrams in TikZ.
* `flatten.py` makes a single-file copy of either edition without any external figure or source files.

## Mathematical scope

The reference is the [exact CKG sampler](https://arxiv.org/abs/2311.09207) at fixed positive temperature, with a complete set of on-site Pauli inputs at unit rate per input. Page 2 gives the hypotheses and Appendix I discusses bounded site dimensions. The interactions may be inhomogeneous, many-body and noncommuting.

Global constants are uniform over the given cubes. The local family also contains all their open-cube restrictions, with crossing terms deleted and the Gibbs state and generator recomputed. Rapid mixing includes the accuracy term for every accuracy. The boundary test concerns a joint marginal. The exterior can include arbitrary interactions with a finite bath. Robust clustering tests arbitrary supports after weak Hermitian changes of each prescribed finite range. Zero-freeness tests weak complex changes of each prescribed finite range.

Lean verifies 45 of 48 cells for qubits, comprising 31 proofs and 14 refutations. Three cells remain open, covered by Conjectures 1 and 2. For Table 1, row 11, [`Gibbs.Verified.open_three`](../lean/Gibbs/Open3.lean) gives a noncommuting family in every dimension $d\ge3$. It has robust clustering on all restrictions and admits arbitrarily weak imaginary onsite fields with exact zeros on the original cubes. Both higher-dimensional implications fail. The [companion proof](../open-3/open3.pdf) and [Lean guide](../open-3/LEAN.md) give the construction.

The research manuscripts [B] and [P] are credited on pages 2 and 105. The needed derivations are included in this edition. No copy of a private manuscript, external figure, bibliography database or generated data is needed for a build. The finite checks below cannot establish any claim uniform in system size.

Pages 60–62 use one fresh register and one positive resolvent. The new three-lines bound `Gibbs.GramLine.operator` passes from the parent to the actual jumps. The uniform splitting theorem `Gibbs.JumpPatch.uniform` includes smallness in each prescribed spatial moment. `Gibbs.FinitePatch.uniform` verifies the replacement by a finite list on page 62 and `Gibbs.Binning.complete` controls the total cost with memory. `Gibbs.Nearest.resolve`, `Gibbs.Feedback.inverse` and `Gibbs.Expansion.uniform` eliminate the remainder with a finite inverse. The lists are chosen for any prescribed finite moment orders. On page 64, `Gibbs.Direction.uniform` gives the data operator identity. `Gibbs.Smear.uniform` controls the unweighted cost of arbitrary local directions with the indicated moment bound. Pages 65–66 and 70 share the compact resolvent integral for the logarithm and metric. The filtered commutator bounds are `Gibbs.LogBound.on_row` and `Gibbs.LogBound.on_col`. The positive corrections are constructed by maximizing the trace in `Gibbs.Envelope.fixed`. The theorem `Gibbs.FilteredList.uniform` works with the actual lists of filtered Pauli operators and their partners. It yields the commutator estimates for general local tests through `Gibbs.Trim.Four.localized` and `Gibbs.Trim.Four.extended`. The same integral gives a stronger estimate for the change of levels in `Gibbs.Shift.changing`. The first-order bound for localized directions is in `Gibbs.FirstOrder.uniform` and the cancellation for skew operators is in `Gibbs.Skew.cancellation`. These estimates allow arbitrary column kernels with faithful rows. Their use on the enlarged system is checked by `Gibbs.Turn.uniform` and `Gibbs.Assembly.gates`.

Pages 70–74 now use compact integrals and one quadratic maximization. `Gibbs.Information.band` bounds the difference between the metric and the logarithmic weight. `Gibbs.Information.divergence_le` obtains the divergence bound directly from the upper tangent. `Gibbs.Trial.contracts` and `Gibbs.Trial.processes` prove contractivity by pulling back a test. `Gibbs.Trial.discard` allows a contraction with faithful outputs, removing the inverse filter on page 74. None of these results assumes that the matrices commute.

The doubled evolution on page 69 is checked by `Gibbs.Synthesis.trajectory` for the original, untruncated frequency integral. The generator identities follow from a common product rule. The Gram factorization `Gibbs.Synthesis.Frame.polar` works for two different linear transformations of each jump and any test matrix.

The entropy bound for finite ensembles on page 71 is `Gibbs.Ensemble.information`. The reset argument uses data processing at each step. `Gibbs.Pulse.bound` gives the inequality with coefficients 3 and 6 on the full qubit register, with arbitrary idle memory and column labels. It assumes a faithful row state, as ensured by the regularization on page 65. `Gibbs.Scatter.uniform` incorporates the filtered CKG jump expansion, including the corrected seed rates.

Pages 73–75 now give two dimension-independent differential estimates. `Gibbs.BlockFlow.uniform` controls both local error sums for the exact frequency integral. `Gibbs.Transit.derivatives` proves both bounds on the moving corrections. `Gibbs.Transit.Data.rates` joins these with the derivatives of the physical entropy and the failure count. `Gibbs.Transit.uniform` proves the entropy-loss estimate for every finite time and arbitrary memory with faithful input and reference. `Gibbs.Rotated.pointwise` combines these bounds with the two exchange comparisons.

Appendix Y derives the explicit MLSI rate and supplies the details for the change of coordinates, smoothing and summation. The shifted per-seed rates on page 70 are nonnegative even when individual entropy derivatives change sign. `Gibbs.Turn.uniform` integrates the skew estimate for paths satisfying the required hypotheses and covers singular inputs. `Gibbs.Bridge.complete` is a conditional reduction with the two remaining comparisons in its hypothesis. `Gibbs.Turn.derivative` and `Gibbs.Turn.rate` handle the row derivative with a fixed memory reference. Appendix Z supplies elementary matrix calculus, the two Fourier estimates and the analytic bounds used elsewhere. The prerequisites are stated on page 101. Pages 96–100 give the full three-register construction. `Gibbs.Assembly.gates` proves the path hypotheses and `Gibbs.Qualitative.complete` rules out any dependency on a local restriction hypothesis in this implication. The two table equivalences are in `Gibbs/Tables/Core.lean`.

Appendix B, page 10, derives mean agreement by a finite-difference bound on pressure. The proof of `Gibbs.Robust.average` in Lean covers every fixed dimension. The cost estimate in `Gibbs.Crossing.extension` is also used on page 50.

Appendix B, page 13, uses a single bounded function of the score to handle events with small probability in the unaltered state. In Lean, `Gibbs.Separation.Sublinear.boundary` assumes ordinary clustering and extensions matching each altered shell, at sublinear relative entropy cost. It only needs arbitrarily large radii at a fixed aspect. Pages 11–12 give a deterministic minimization and covering proof for this cost under mean agreement and ordinary clustering. `Gibbs.Sweep.shell` and `Gibbs.Crossing.MeanAgreement.boundary` verify this reduction. `Gibbs.Robust.planar_boundary` and `Gibbs.Verified.planar_robust` give the conclusions for robust clustering. Pages 39, 49–52 and 102 use a static change of field and finitely many block sizes to derive mean agreement directly from a spectral gap. The entry points are `Gibbs.Gap.mean_agreement`, `Gibbs.Verified.planar_four` and `Gibbs.Verified.planar_full`.

The two variants in Appendix F give four higher-dimensional counterexample cells. Appendix AA supplies a self-contained proof of the two perturbation estimates, including the finite expansion and the treatment of arbitrary quantum tests. The model-specific Lean declarations are `Gibbs.Gauge.all_open`, `Gibbs.Gauge.both_plates`, `Gibbs.Loop.no_boundary`, `Gibbs.Loop.no_clusters` and `Gibbs.Verified.gauge`.

Appendix G treats the two planar counterexamples. `Gibbs.Verified.planar_zero_robust` refutes the implication from zero-freeness to robust clustering and `Gibbs.Verified.planar_zero_local` refutes inheritance of zero-freeness.

Appendix H gives a separate proof of planar inheritance for boundary insensitivity. The Lean theorem `Gibbs.Contour.boundary_strips` proves stability under one bounded strip change. Four applications and an exact bath extension give `Gibbs.Boundary.planar`. Global and local boundary insensitivity are consequently equivalent on a regular planar family. This proof uses boundary insensitivity as its only spatial input. In the plane `Gibbs.Gap.planar_boundary` supplies that input from a gap on the given family.

On page 38, the generator proof of the entropy-production inequality gives the constant π with arbitrary idle memory. The Lean entry points are `Gibbs.Production.physical`, `Gibbs.Production.complete` and `Gibbs.Production.complete_rows`. They concern faithful states at a fixed time. The integrated estimate for all input ranks is `Gibbs.Decay.integrated`. The pointwise-to-flow reduction on page 63 is `Gibbs.Decay.complete`, with its rate inequality as an explicit hypothesis.

Appendix W proves a uniform spectral gap from the one-radius test. It uses the energy comparison of Appendix O and stops before the row expansion. The companion Lean project verifies this argument for qubits in every fixed dimension. The main declarations are `Gibbs.single_radius_gap`, `Gibbs.Qualitative.stable_gap` and `Gibbs.Boundary.robust`. The stronger comparison for arbitrary amplitudes and its memory version are `Gibbs.Expense.uniform`, `Gibbs.Expense.Controls.complete` and `Gibbs.Expense.Controls.integrated`. Its README distinguishes the verified table entries from the proposed proofs.

Appendix X shows that qualitative boundary insensitivity gives exponential decay on the same family. Its proof works by iterated Hamiltonian averaging on the doubled lattice and does not require MLSI. See `Gibbs.boundary_iff_qualitative`, `Gibbs.boundary_iff_isolation` and `Gibbs.single_radius_stable_boundary`.

## Where the arguments live

| Files | Purpose |
| --- | --- |
| `exchange.tex`, `planar.tex` | Two channels and the planar implication from robust clustering |
| `complex.tex` | Weak complex zero-freeness from boundary insensitivity |
| `tools.tex`, `sheet.tex`, `gauge.tex`, `gaugeproof.tex`, `wire.tex` | Shared estimates and the diagonal counterexamples |
| `inherit.tex` | Conditioning, contraction and the planar change of boundary |
| `sampler.tex`, `recovery.tex`, `equilibrium.tex` | Exact sampler estimates, recovery and local equilibrium |
| `planargap.tex` | The planar gap argument |
| `grid.tex`, `correct.tex`, `factor.tex` | One radius, preparation and expansion in the sampler constraints |
| `entropy.tex`, `gradient.tex`, `lift.tex`, `transport.tex` | Entropy comparison with an arbitrary idle memory |
| `foundational.tex` | Trace norm, relative entropy, purification and recovery estimates |
| `propagation.tex` | Finite propagation with arbitrary boundary interactions and a bath |
| [`open3.tex`](../open-3/open3.tex) | Separate proof for the noncommuting counterexample in row 11 |
| `explicit.tex` | A restriction counterexample using assigned supports and a zero total Hamiltonian |

## Build the PDFs

Build in this directory. The current editions use XeLaTeX and the packages in `style.tex`. Retain the log files for `verify.py`. TeX engines can leave both vertical font metrics unset for some math symbols. The PDF preparation step copies these metrics from the companion Latin Modern font to avoid reader warnings.

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error tables.tex full.tex status.tex
python3 -m pip install 'pymupdf>=1.24' openpyxl
python3 pdf_metrics.py tables.pdf full.pdf status.pdf
python3 verify.py
```

Tectonic with `--keep-logs` is also supported. A different engine or font bundle may change line or page breaks. The printed page ranges in `map.tex` refer to the distributed edition.

The published copies in the parent directory are `gibbs-two-tables.pdf`, `gibbs-two-tables-proofs.pdf` and `gibbs-verification-status.pdf`, respectively. To check the distributed copies, spreadsheet formulas and cached results, Markdown table and numbered Lean statement forms together, run `python3 -B verify_status.py`. The [Lean build, audit and kernel replay](../lean/README.md#reproduce-the-checks) check the proofs.

To create a portable single-file edition use Python 3.10 or newer.

```sh
python3 flatten.py full gibbs-two-tables-proofs.tex
python3 flatten.py tables guide.tex
```

## Optional checks

These separate finite checks require NumPy and SciPy. They are independent of the Lean proofs and the PDF checks.

```sh
python3 -m pip install numpy scipy
python3 check_exchange.py
python3 check_identities.py
python3 check_examples.py
python3 check_correction.py
python3 check_equilibrium.py
```

* `check_exchange.py` tests the recursive channel on 25 finite state pairs at five recursion depths, including Choi positivity, its exact image and the loss estimate.
* `check_identities.py` checks the two Gaussian averages, frequency shift, drift coefficients, current, stationary state, parent, lifted evolution, conditioning, ordered frequencies, recovery strip, gradient and logarithmic metric on small noncommuting matrices. The gradient test compares the matrix expression with the two-kernel formula on 30 amplitudes, including repeated singular values and exact kernel columns. Five mixed three-layer examples test the literal swap, preservation of the memory and the entropy derivative at two regularization weights and three interior times.
* `check_examples.py` checks cubical parity equations, auxiliary cancellation, the CKG parent and magnetization on a transverse-field square, quantum corrections to parity weights, terminal fields, merging, parity tests and small clipped seam graphs.
* `check_correction.py` tests the first-failure projections, the Cayley gates, both overlap identities and the error in the first-order cancellation on six qubits. It covers 72 tests across six gate orders.
* `check_equilibrium.py` tests the regularized state, both frequency identities, the two compression errors and the exterior correction on 18 three-qubit systems with 54 shifts. The input amplitudes include ranks 1, 3 and 8.
* `verify.py` checks table marks and destinations, the guide text shared by both editions, bookmarks, reference errors, text placement and the index. Its fixed page ranges and expected marks are for this version. If the tables or page layout change, update the expectations too.

