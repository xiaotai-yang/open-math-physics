# Supporting manuscripts

[Return to the unified model table](../README.md) · [Community notes](../notes/)

## Independent and columnar dilution

The [fixed-dimension proof](../dilution/Dilution-in-fixed-dimension.pdf) ([TeX](../dilution/Dilution-in-fixed-dimension.tex)) extends the XXZ and transverse-field Ising estimates. The [proof volume](../dilution/Gibbs-mixing-proofs.pdf) ([TeX](../dilution/source/regimes.tex)) gives the earlier 2D and 3D estimates and the conditional isotropic Heisenberg bounds. See [the hypotheses](../dilution/source/live/premises.tex) and [earlier inputs](../dilution/inputs/).

For Shastry–Sutherland see [parts VIII, XIII and XXIII](Earlier-inputs/Orthogonal-dimers-and-disorder-I-XL.pdf). The [chiral threshold](Earlier-inputs/Chiral-Ising-threshold.pdf) and [continuous exchange lower bound](Earlier-inputs/Random-Heisenberg-exchange.pdf) are also PDF-only. The [unfrustrated-sign proof](Earlier-inputs/Mixed-sign-Heisenberg.pdf) has [Typst source](Earlier-inputs/Mixed-sign-Heisenberg.typ).

## Reading order

Start with the [three-page table](Statements/Six-mixing-bounds.pdf). The [full statements](Statements/Six-mixing-questions.pdf) specify the Hamiltonians, the two static definitions of criticality and the estimates for individual random laws. These are analytical research drafts for independent checking. Several proofs use earlier unpublished project manuscripts. Their inclusion here does not constitute independent validation.

Throughout, the time is for the physical per-site Chen–Kastoryano–Gilyén sampler and a worst-case trace-distance tolerance of one quarter. All random samples are fixed before taking the supremum over initial states. Constants can depend on the fixed model and inverse temperature.

| Question | Coverage | Proofs to read |
| --- | --- | --- |
| 1. Shastry–Sutherland at field J+J′ | Polynomial bounds in the specified weak-coupling window. The exact dynamical exponent is undetermined. | The first five files in Critical mixing give the dynamical result. The two dimer temperature files treat the unique transition and the thermal singularity. |
| 2. Tuned four-spin chiral tiles | Polynomial bounds in the specified weak-coupling window. The exact dynamical exponent is undetermined. | The same first five files, followed by Chiral-critical-temperature. |
| 3. Axial critical bond dilution | Matching order for the retained uniform signed law at low temperature. | Random-exchange-upper and the lower bound in the earlier Random-Heisenberg-exchange. |
| 4. Full uniform signed axial exchange | A polynomial upper bound is open. Some other fully occupied laws satisfy matching bounds. | Random-exchange-upper, Uniform-spin-gap and the conditional tests. |
| 5. Full fair unit exchange | The lower bound has a draft. Its matching upper bound is open. | Unit-exchange I–IV, including the earlier unfrustrated-sign estimate in part IV. |
| 6. Four continuous exchange laws | Matching bounds through a temperature-dependent interval above each threshold. The upper bounds at larger occupation are open. | Random-exchange-upper and the earlier Random-Heisenberg-exchange. See Sampling-conventions for boundary choices. |

The upper-bound tests are implications with hypotheses. No test in this collection establishes that the low-temperature, fully occupied fair binary or uniform signed law passes it. The continuous axial law at full occupation in question 6 would give a stronger upper bound than the one requested in question 4. Question 5 has a different bond distribution.

For the strongest interval criterion read Local-response followed by Unmodified-gap. These remove the extra weak-field test of Testing-random-gaps. At a single fixed temperature the extra separation condition on the doubled state remains in the proof.

## Earlier inputs

The Earlier-inputs directory includes the previous dimer, chirality and disorder drafts. The continuous-law lower bound uses the local barrier argument in Part XXXIV of Orthogonal-dimers-and-disorder-I-XL. The binary lower bound uses entropy contraction for unfrustrated signs in a surrounding region. The planar sampling papers give background for the proofs of local estimates.


## Statements

* [Six-mixing-bounds](Statements/Six-mixing-bounds.pdf) · [TeX](Source/ftable.tex) (3 pp.) Three pages with the table, quantifiers, model parameters and pressure definitions.
* [Six-mixing-questions](Statements/Six-mixing-questions.pdf) · [TeX](Source/six.tex) (14 pp.) Full statements. The open inequalities are on page 12.
* [Six-question-table](Statements/Six-question-table.pdf) · [TeX](Source/table.tex) (1 pp.) One-page overview.

## Critical mixing

* [Fixed-coupling-comparisons](Critical-mixing/Fixed-coupling-comparisons.pdf) · [TeX](Source/comparison.tex) (23 pp.) Reduction to two classical sign measures at a fixed positive coupling.
* [First-gap-loss](Critical-mixing/First-gap-loss.pdf) · [TeX](Source/threshold.tex) (11 pp.) Characterization of the first loss of a size-independent gap.
* [Gap-boundary-crossings](Critical-mixing/Gap-boundary-crossings.pdf) · [TeX](Source/crossing.tex) (12 pp.) Rectangle crossings at the boundary of the uniform-gap region.
* [Critical-mixing-by-squares](Critical-mixing/Critical-mixing-by-squares.pdf) · [TeX](Source/squares.tex) (7 pp.) Polynomial upper bound using square updates.
* [Static-critical-point](Critical-mixing/Static-critical-point.pdf) · [TeX](Source/static.tex) (10 pp.) Identification by field response and the quadratic lower bound.
* [Chiral-critical-temperature](Critical-mixing/Chiral-critical-temperature.pdf) · [TeX](Source/chiralpoint.tex) (18 pp.) Identification of the chiral transition and its temperature singularity.
* [Dimer-temperature-I](Critical-mixing/Dimer-temperature-I.pdf) · [TeX](Source/dimerA.tex) (15 pp.) A conditional expectation estimate for the pure Ising annulus.
* [Dimer-temperature-II](Critical-mixing/Dimer-temperature-II.pdf) · [TeX](Source/dimerB.tex) (12 pp.) Identification of the dimer transition and its temperature singularity.

## Random exchange

* [Random-exchange-upper](Random-exchange/Random-exchange-upper.pdf) · [TeX](Source/randomupper.tex) (34 pp.) Questions 3 and 6. High-probability upper bound for dilution through an interval above the threshold.
* [Unit-exchange-I](Random-exchange/Unit-exchange-I.pdf) · [TeX](Source/binaryA.tex) (12 pp.) Question 5. Energy estimates for a line of reversed unit bonds.
* [Unit-exchange-II](Random-exchange/Unit-exchange-II.pdf) · [TeX](Source/binaryB.tex) (6 pp.) A scalar ordering variable from three cuts.
* [Unit-exchange-III](Random-exchange/Unit-exchange-III.pdf) · [TeX](Source/binaryC.tex) (8 pp.) The spin limit and local order.
* [Unit-exchange-IV](Random-exchange/Unit-exchange-IV.pdf) · [TeX](Source/binaryD.tex) (8 pp.) The rare-region bound for the physical sampler under binary exchange.
* [Uniform-spin-gap](Random-exchange/Uniform-spin-gap.pdf) · [TeX](Source/uniformspin.tex) (17 pp.) Questions 4–6. The rates for nonzero total spin under the rotation action on observables.
* [Sampling-conventions](Random-exchange/Sampling-conventions.pdf) · [TeX](Source/rates.tex) (4 pp.) Comparison between the shifted Metropolis and Gaussian rates and between open and periodic squares.

## Upper bound tests

* [One-random-square](Upper-bound-tests/One-random-square.pdf) · [TeX](Source/criterion.tex) (12 pp.) A sufficient finite-size test on a temperature interval and the biased-sign application.
* [One-temperature-test](Upper-bound-tests/One-temperature-test.pdf) · [TeX](Source/onebeta.tex) (25 pp.) Testing one temperature. Also treats singlet states and two copies.
* [One-bond-cut](Upper-bound-tests/One-bond-cut.pdf) · [TeX](Source/oneslit.tex) (6 pp.) A criterion using the scalar change at the end of a cut.
* [Bulk-exchange-test](Upper-bound-tests/Bulk-exchange-test.pdf) · [TeX](Source/bulk.tex) (10 pp.) A criterion using one straight segment and two identical copies.
* [Polynomial-random-test](Upper-bound-tests/Polynomial-random-test.pdf) · [TeX](Source/hierarchy.tex) (15 pp.) A sufficient condition for a polynomial bound from transmission across square rings.
* [Polynomial-interior-exchange](Upper-bound-tests/Polynomial-interior-exchange.pdf) · [TeX](Source/polyswap.tex) (10 pp.) A sufficient condition for a polynomial bound using only the interior segment experiment.
* [Gap-and-local-response](Upper-bound-tests/Gap-and-local-response.pdf) · [TeX](Source/gapmean.tex) (14 pp.) An equivalent criterion using a gap, correlations in the purified state and the response to local fields.
* [Testing-random-gaps](Upper-bound-tests/Testing-random-gaps.pdf) · [TeX](Source/fieldtest.tex) (8 pp.) Spectral flow and stability under local fields. The extra probe assumption is removed in Unmodified-gap.
* [Local-response](Upper-bound-tests/Local-response.pdf) · [TeX](Source/localentropy.tex) (12 pp.) Local estimates from the ordinary gap at one temperature via a weighted norm and local relative entropy.
* [Unmodified-gap](Upper-bound-tests/Unmodified-gap.pdf) · [TeX](Source/barepath.tex) (4 pp.) Sharp high-probability mixing on a temperature interval from just the ordinary gap along that interval.

## Source files

The Source directory contains the TeX for the statements and new proofs. The tab-separated file Roots.tsv lists the source stem, PDF path and page count for each. Use a TeX distribution with pdfLaTeX, Latin Modern, TikZ, booktabs and tabularx. From Source, run **bash make.sh ftable six** for the two principal statements. To build all new files, run **bash make.sh $(cut -f1 ../Roots.tsv)**. The script runs each root three times to resolve references. The [unified table source](../table-source/model-table.tex) is part of [byModel.tex](../table-source/byModel.tex). Build byModel.tex twice with pdfLaTeX from table-source and export page 1 for the one-page edition.
