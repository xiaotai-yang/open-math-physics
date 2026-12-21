# Local circuit depth of two-dimensional Gibbs states

**Research paused · 19 December 2026 · Drafts for independent review**

Start with the [linked reading copy](output/pdf/gibbs-review.pdf). Its three-page guide distinguishes the temperature question, the fixed-temperature obstruction and the precision range of the upper bound. Each letter in the bookmarks identifies a manuscript. Printed page numbers restart within each manuscript.

| Section | Standalone manuscript | Editable source |
| --- | --- | --- |
| T | [Temperature, entanglement and depth](output/pdf/temperature.pdf) | [TeX](tex/temperature.tex) |
| L | [The fixed-temperature lower bound](output/pdf/lower.pdf) | [TeX](tex/lower.tex) and [figure](tex/layout.tex) |
| U | [The logarithmic upper-bound argument](output/pdf/logarithmic.pdf) | [TeX](tex/logarithmic.tex) |

## Model

The side length is $L$, the incident interaction strength is bounded by $J$, and $b=\beta J$. The local dimension and interaction range are fixed. Put $E=\log(2L/\varepsilon)$ for global trace-distance error $\varepsilon$. A branch starts from a product input and uses only one-site and nearest-neighbor two-site unitaries on the original spins. The trace distance is measured after averaging. The cost is the maximum depth of a branch. There is no efficient sampling claim.

## Status of the results

- **Temperature.** T, Theorem 1 proposes a noncommuting qubit family requiring depth at least $c\min\{L,e^{\alpha b}\}$ at fixed small error. Any fixed $0<\alpha<1$ is allowed with a suitable fixed interaction range. Diameter two gives any exponent below $1/4$. This rules out a polynomial temperature prefactor in a bound uniform over sizes if the proof holds. A matching upper bound is open.
- **Entanglement across a cut.** T, Theorem 3 uses the supplied area-law manuscript. Its proposed real-power estimate implies a bound of order $\sqrt b$ per boundary edge on the entanglement of a common ensemble. The low-entropy sector in its Appendix G gives a lower bound within logarithmic factors. This cost permits free processing within each side of the cut.
- **Increasing size at fixed temperature.** L, Theorem 1 proposes a worst-case lower bound of order $\log L/\log\log L$. The example uses qubits at one fixed positive temperature and allows a size-dependent weak coupling. It does not imply a lower bound for every Hamiltonian.
- **Upper bound.** U, Theorem 1 gives a proposed depth $C E$ for general noncommuting interactions when $E\le L^2/[1+\log(2+L)]^p$ for some fixed $p$. This includes fixed and inverse-polynomial accuracy. Section 2 states the earlier branch and comparison inputs. Their proof is an additional dependency. The constants can depend on $b$. The statement for arbitrary precision, including $E$ of order $L^2$, remains open.

The [technical notes](output/pdf/notes/README.md) contain the development stages, including a separate result at volume-order precision for an intermediate vector. The archive includes the relevant earlier dependency manuscripts and TeX inputs under **dependencies**. The two user-supplied manuscripts are cited in the papers and remain in their original locations. They are not redistributed with the archive.

## Verification and reproduction

The scripts in [checks](checks) are small equality and consistency tests. They do not verify the general estimates. Some use exact integers and rational arithmetic and others use NumPy and SciPy in floating point.

| Test | What it checks |
| --- | --- |
| [Temperature](checks/temperature.txt) | Pauli strings, backward cones, defect estimates, entropy and cut norms. |
| [Lower-bound spin calculation](checks/lower.txt) and [rational certificate](checks/certificate.txt) | Bridge parity, coefficients, invariant subspaces and the finite patch witness. |
| [Thermal words](checks/thermal_programs.txt) | Duhamel paths, residual Taylor coefficients, stable-sort multiplicities and time weights. |
| [Projections](checks/projections.txt) | Ordered contraction blocks, a common total degree cutoff, rotations and the Gaussian derivative. |
| [Connected collection](checks/collected.txt) | Exact integer coefficients on noncommuting Pauli words, including new intersections caused by the common marks. |
| [Conditional lifting](checks/lifting.txt) and [parallel test](checks/parallel.txt) | Sublist projections, selection angles, register reuse, the three-way choice and simultaneous patches. |
| [Two regions](checks/banks.txt) | Reversible controls with occupied temporary sites, guard transfers and word splitting. |
| [Counting](checks/count_codes.txt) | Histogram permutations, diagonal bands and the time reservation rule. |

The finite checks and document build do not constitute independent mathematical review. For the main verification priorities see [U, Section 26](output/pdf/logarithmic.pdf#page=64).

Use TeX Live with pdfLaTeX, Latin Modern, the AMS packages, TikZ, microtype and hyperref. The checks use Python 3, NumPy and SciPy with assertions enabled. The reading copy uses ReportLab 4 and pypdf 6.

~~~sh
bash reproduce.sh ./rebuild
~~~

The rebuild writes to a separate folder. PYTHON selects the numerical Python executable, and PDF_PYTHON can select a different one for the reading copy. Set CHECKS_ONLY=1 to run just the checks, PDF_ONLY=1 to build just the documents, PAPERS_ONLY=1 to skip the earlier notes, or SKIP_GUIDE=1 to omit the combined reading copy. The source archive includes a revision identifier and SHA-256 checksums.

OpenAI Codex assisted with the mathematical arguments, writing, code and checks.
