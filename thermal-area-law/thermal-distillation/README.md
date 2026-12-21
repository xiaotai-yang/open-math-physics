# Entanglement after discarding a thermal buffer

These two analytical drafts give a partial match for formation, logarithmic negativity and one-way distillation. Both need independent review. Neither is formally verified. The original research files are unchanged.

## Main statements

Let $b=\beta J\ge 1$, $r=\operatorname{dist}(A,C)$ and $a=\min(|\partial A|,|\partial C|)$ with crossing edges counted in the box. Logarithms are natural.

* [Upper bounds](output/pdf/upper.pdf) and [LaTeX](upper.tex). Equations (1) and (2) bound formation by $K a\sqrt b\min(1,\sqrt a\exp(-c r/b))$ and logarithmic negativity by $K a\sqrt b\exp(-c(r-K_0a^2)_+/b)$. The last page states the improvement with a specified middle cut and the length implication of the lower example.
* [Distillation](output/pdf/distillable.pdf) and [LaTeX](distillable.tex). In a nearest-neighbor two-dimensional example $a\asymp\sqrt b$. For all integers $1\le r\le c_0 b$ the one-way rate from the distant end to the square is at least $c a\sqrt b/\log^p(2+b)$. The constants are existential. The small fixed fraction $c_0$ is made explicit in terms of the construction's incident bound on page 4. The family changes with $b$.

A common upper bound with no delays for all boundary sizes, and an exponentially varying lower bound when $r/b$ diverges, remain unresolved. The lower result constrains a proposed uniform length to be at least of order $b/\log\log(2+b)$ for the prefactor $a\sqrt b$ times fixed logarithmic powers. Since the proof uses $r\asymp b$, that implication alone does not establish a matching lower bound at arbitrarily large separations.

## Proof audit

1. The formation argument assumes the thermal separation and canonical recovery estimates and the order-1/2 reflected entropy bound. The negativity argument uses the real-power area estimate. These inputs come from the supplied *Optimal Scaling of Thermal Area Laws and Global Markov Property for Quantum Gibbs States* and *Thermal separability with a boundary prefactor*. See the [integrated source](../joint/join-area-laws-revised-lean.tex).
2. In the negativity proof, check the two orientations in (5), the four-weight inequality (7), and the two decompositions of the same error in (10). The history expansion is used on one side of a real-time expectation. It is separate from the ordered expansion that controls the other error. The exponential real-time error has to absorb the logarithm of the thermal projective cost. The treatment of sparse sites also incurs a dimension cost. This is the source of the geometric restriction.
3. The lower construction adapts the original quantum-register variant of *Thermal area laws with excess free energy* and the modified weak lead of [the earlier note](../thermal-prefactor/prefactor.tex). The first four pages of the distillation draft give the new argument. The remaining pages include the adapted implementation for checking. In particular, check the weighted clock comparison, localization of the long interactions and the entropy charged to the extra spins. The proof needs coherent transport of the qubit at each address. A classical bit readout in a conditional mutual information example would not suffice.
4. Hashing uses the physical coherent information with the remote qubits as the sender. The analytical decoder is charged for each operation crossing the cut. The protocol has access only to the two end regions.

## Reproduction

Run from this directory with pdfLaTeX, Python 3.10 or later, NumPy and ReportLab. The diagram is optional. The LaTeX sources are complete without it.

~~~sh
mkdir -p tmp/pdfs output/pdf
python3 layout.py
for name in upper distillable
do
  for pass in 1 2
  do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory=tmp/pdfs "$name.tex" || exit 1
  done
  cp "tmp/pdfs/$name.pdf" output/pdf/
done
python3 checks/verify.py
~~~

[Code](checks/verify.py) and [recorded results](checks/results.txt) cover complex trace identities and inequalities, entropy estimates, finite geometries, end spins, signed permutations and correlated Bell errors. They do not simulate the full asymptotic Hamiltonian or verify the uniform bounds. Both PDFs were rebuilt with resolved references and inspected visually.
