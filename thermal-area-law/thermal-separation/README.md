# Trace-norm separation of thermal states

The [proof draft](output/pdf/thermal-separation.pdf) states the main estimate in Theorem 1, equation (2). It preserves both physical marginals. The corresponding length has order $\beta J$ at low temperature. Theorem 2 treats two end spins. Theorem 10 and Corollary 11 give the sharper lower bounds with a growing boundary. The square-root prefactor is sufficient. Equation (3) explains why no fixed positive power is necessary if the decay constant may change.

The proof is analytical and has not undergone external review or formal verification. A useful independent check is to follow the physical $F$ input from equation (10) through the rotated Choi comparison (11), Lemma 6 and the strip estimate (16). The second part of Theorem 10 uses signed partition functions, with all fluxes included in the Gibbs trace.

## Reproduce

From this directory, build the [LaTeX source](output/pdf/thermal-separation.tex) and run the consistency checks with Python 3.12 and NumPy.

~~~sh
mkdir -p build
for pass in 1 2 3
do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=build output/pdf/thermal-separation.tex || exit 1
done
python3 checks/verify.py
python3 checks/plaquette.py
~~~

The three pdfLaTeX passes produced 18 pages with no unresolved references or box warnings. Both scripts passed. Their [observed output](checks/results.txt) records complex-matrix, finite-chain and plaquette checks. The tests address identities and example normalizations. They cannot validate a uniform asymptotic estimate. The source cites the supplied manuscript and explains which ingredients it uses.
