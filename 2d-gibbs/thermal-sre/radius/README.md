# Smaller gate radii for two-dimensional Gibbs states

[Extended draft, 165 pages](radius.pdf) · [Source](main.tex) · [Original preparation bound](../README.md) · [Quantum history estimates](../history/)

**The full preparation bound in this version is $O(L^{1-\delta})$ in gate diameter.** For fixed site dimension, interaction range, local strength and finite positive inverse temperature on the square torus, the draft gives a classical mixture of constant-layer circuits on the physical spins with global trace distance $O(L^{-c})$. The constants $\delta,c>0$ are uniform over the Hamiltonians. Each gate may be an arbitrary unitary on its support. The gates in a layer have disjoint supports.

The short paper's [Corollary 20](../thermal-sre.pdf#page=25) is [Corollary 61](radius.pdf#page=97) in this longer draft. Both use the [noncommuting manuscript](../../noncommuting/). The links below use the numbering of the longer draft.

**Subsequent work.** The [qubit note](../punctures/quantum-history-obstruction.pdf) gives a counterexample to Conjecture 102. The [puncture argument](../punctures/) proposes a three-layer polylogarithmic diameter bound by working on full physical bands on a modified system. It leaves the erased-face estimate of this earlier proof separate. Both new arguments await independent review.

## Smaller scales

| Estimate | Scope | Reference |
| --- | --- | --- |
| Approximate product marginals | One ensemble of mixed states gives small average product defects at polylogarithmic separations for the families specified in the theorem. The average approximates the Gibbs state in global trace distance. | [Theorem 75, p. 114](radius.pdf#page=114) · [Proof](marks.tex) |
| Conditional information across a full band | At width $\exp[O(\log L/\log\log L)]$, all physical spins of the band remain available. Operations on the auxiliary copy respect the tile boundaries and protected strips. The estimate applies to the specified filtered reference and to arbitrary inputs on its paired support. | [Theorem 80 and Corollary 81, pp. 126–127](radius.pdf#page=126) · [Proof](recordbelts.tex) |
| Recovery after local operations | The parallel-strip estimate permits independent operations on the cells of thin, separated parallel strips. The reconstruction through incomplete cross sections needs the retained marginal as input. | [Theorem 48](tubes.tex) · [Proposition 52](sections.tex) |
| Binary tests with an old quantum record | With local qubit information at most $u$, the testing advantage after $n$ steps is bounded by an exponentially decreasing term plus $O(u/n)$. | [Companion Theorem 28, pp. 27–28](../history/history.pdf#page=27) · [Proof](../history/binarylift.tex) |

The proofs of the full-band estimate use [Lemma 44](longbelt.tex) to turn a comparison of completely positive maps into a multiplicative bound, then [Theorem 79](filteredbelt.tex) to handle separated filters left by unsuccessful trials. The single-tile estimate keeps the far paired end in the conditioning system when adding the middle records.

## Where the original preparation proof stops

For each grid edge, let $Y_e$ be its middle, $B_e$ its two ends and $C_e$ the other retained grid sites. Write $\xi_x$ for the normalized branch given the classical records. The [grid argument](gates.tex) needs the following estimate on the same ensemble used to prepare the vertices, with primes indicating its deformed grid.

$$
\mathbb E_x I(Y'_e:C'_e\mid B'_e)_{\xi_x}\le L^{-M}.
$$

This is [equation (*) on page 152](radius.pdf#page=152). Ordinary product defects do not control conditioning on the edge ends. The full-band estimate keeps additional spins in the faces, and discarding a part of the conditioning system can increase conditional mutual information.

[Conjecture 102, p. 149](radius.pdf#page=149) would suffice. It is the same question as [Conjecture 1 in the companion note](../history/composition.tex). The previous proposed proof used an invalid matrix reordering, documented in [the conjecture statement](openquestion.tex). [Theorem 103](gates.tex) and [Theorem 104](secondmesh.tex) are conditional. In particular the diameter $O((\log L)^3(\log\log L)^{C'})$ on [page 153](radius.pdf#page=153) requires that conjecture. A different [sufficient condition for subpolynomial diameter](ports.tex) requires an unresolved separability estimate for isolated strips.

## Review and reproduction

This is an unreviewed analytical continuation of [contribution 24](https://github.com/xiaotai-yang/open-math-physics/pull/24). OpenAI Codex assisted in deriving, writing and checking the estimates. The mathematical arguments and their inputs await independent review. They have no Lean verification.

Run these commands here with pdfLaTeX, Latin Modern and microtype.

~~~
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
cp main.pdf radius.pdf
~~~
