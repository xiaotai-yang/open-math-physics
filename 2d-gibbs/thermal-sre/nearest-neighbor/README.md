# Nearest-neighbor preparation of two-dimensional Gibbs states

Research draft, 21 December 2026. Read the [manuscript](output/pdf/nearest-neighbor-gibbs.pdf) or start with [main.tex](main.tex).

## Scope

The final circuits use only one-site and nearest-neighbor two-site unitaries on the original spins. The classical mixture may be chosen nonuniformly. The width of the executable gates is one lattice spacing, including when the temperature varies.

**Theorem 1 is conditional.** Under the [two thermal inputs](input.tex), the proposed depth at fixed temperature and fixed error is $O(\log L / \log\log L)$. See the [exact precision restriction](statement.tex) and the [final scale argument](optimal-scale.tex). Establishing the two inputs and independently checking the construction remain open review tasks.

This version combines the physical scale argument, the local projector calculation and the two workspace regimes. It does not assume the earlier simultaneous scheduling argument for a tower of growing inverse layers. The smaller-budget branch uses direct local synthesis and a slower serial execution. The two thermal inputs still include the discrete record and coefficient requirements of the earlier thermal expansion.

## Build

With TeX Live and pdfLaTeX, run the following in this folder.

~~~sh
bash build.sh
~~~

The script writes the log and auxiliary files under tmp/pdfs and copies the PDF to output/pdf. You can also compile main.tex directly with three passes of pdfLaTeX. There are no external TeX inputs, images, fonts outside the standard TeX distribution, shell escapes or network calls in the build.

## Checks

With Python 3 and NumPy, run

~~~sh
python3 -B checks/identities.py
python3 -B checks/scale_identities.py
~~~

The fixed examples check the relative-product identity, the two projector functions, exact kernel acceptance under arbitrary failure-space changes, both phase angles, a joint polar extension with a reference, single-site transport, the guard permutation and the conditional redraw law. Results are in checks/results.txt. These tests do not prove locality, asymptotic resource bounds or the two thermal inputs.

## Supporting notes

The table lists the supporting notes by bibliography number. See the [temperature collection](../temperature/) and [logarithmic-depth collection](../logarithmic-depth/) for manuscripts and checks. Each retains its own assumptions and review status.

| Entry | Files | Use |
| --- | --- | --- |
| 5 | 05a-cubic-temperature, 05b-reduced-temperature, 05c-separated-arcs | Initial positive resolution and the accuracy of the normalized column. |
| 6 | 06-mixed-slots | Independent mixed inputs retained before the return unitaries. |
| 7 | 07-thermal-comparison | Original geometric product of ratio gates and its norm estimates. |
| 8 | 08-logarithmic | Sections 3 and 5–8 for the word and record descriptions. Sections 18–19 and 22–23 give the earlier workspace arguments. |
| 9 | 09-linear-reduction | Temperature dependence in the original thermal expansion. |
| 10 | 10-lower | Fixed-temperature patch witness. |
| 11 | 11-qubit-obstruction | Obstruction when the temperature varies. |
| 12 | 12-two-inputs | Finite synthesis problems for the remaining uniform bound. |

The supporting sources are in [temperature/tex](../temperature/tex/) and [logarithmic-depth/tex](../logarithmic-depth/tex/). The main manuscript builds independently.

OpenAI Codex assisted with the derivations, writing and finite checks. The manuscript is a research draft for independent verification.
