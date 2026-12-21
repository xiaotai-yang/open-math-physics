# Classical sampling from two-dimensional quantum Gibbs states

[Research note](output/pdf/planar-sampling.pdf) · [Editable LaTeX](planar-sampling.tex) · [Finite checks](checks/check.py) · [Saved run](checks/output.txt)

The question is whether a uniform quantum preparation at fixed temperature on a bounded-range, bounded-strength square lattice always allows a polynomial-time classical sampler for the full outcome string of a specified nonadaptive product measurement. The smaller conjecture adds a uniform gap for the exact onsite CKG sampler. Both questions remain open in this note.

| Pages | Argument |
| --- | --- |
| 1–2 | Comparison of output distributions, limits of the preparation result, and a test using a circuit conjugate of independent fields. |
| 3–5 | A proposed classical algorithm with cost exponential in side length at fixed temperature. Logarithmic windows then give polynomial time for fixed local observables under exponential boundary insensitivity. For the whole string, Eq. (2) supplies an additional sufficient condition. |
| 6 | A noisy parity example violates Eq. (2) for one order and has an elementary classical sampler. |
| 7–8 | Proposed fixed-temperature reduction from gap Max-Cut to unrestricted sampling. The terms are diagonal nearest-neighbor and onsite on dimension-four sites. The two layers share a square. Couplings can vary by location and size. |

The proofs are research arguments for independent review. The two project inputs referenced on page 1 are the December 20 temperature draft CB, Theorem 1, and the planar Gibbs sampling draft, Theorem 1. The finite-square calculation does not require either input. The implication from a uniform CKG gap to boundary insensitivity would use the latter. The note contains its external references as links. OpenAI Codex assisted with derivations, writing and checks.

## Reproduction

With TeX Live, Python 3.10 or newer and NumPy, run from this directory.

~~~sh
python3 checks/check.py
mkdir -p tmp/pdfs output/pdf
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=tmp/pdfs planar-sampling.tex || exit 1
done
cp tmp/pdfs/planar-sampling.pdf output/pdf/
~~~

Three pdfLaTeX passes gave eight pages with resolved references. The finite tests passed in Python 3.12 with NumPy 2.3.5. They check a dense four-qubit recursion against a direct exponential, scalar induction bounds, an exact enumeration of the possible parity observations on a 3 by 3 grid evaluated in floating point, the cut characterization on small rectangles, and the column maximization. They do not test the general runtime, settle the conjectures or certify the proofs.

## What to check next

Independently audit the history count and bit complexity in Proposition 1. The simplest test of Conjecture A is a 2D cluster with site-dependent equatorial readout and fixed independent phase faults. A negative result would need hardness at additive total variation error with constant local strength, no adaptive choices and no conditioning on exponentially rare successes. A positive route could replace Eq. (2) with an efficiently generated hidden record that restores conditional locality. The parity example shows what the record would have to retain.
