# Nearest-neighbor unitary depth for thermal states in two dimensions

**Research drafts for independent review · 18 December 2026**

The new [entropy comparison](output/pdf/entropy.pdf) gives a **candidate proof of the weak conjecture for arbitrary interactions** under the fixed bounds below. Theorem 1 concerns elementary gates. Theorem 12 is a separate geometric result with constant layers of logarithmic-diameter block unitaries. **Logarithmic elementary depth remains open.** The six manuscripts are research drafts. They are not independently reviewed or formally verified. OpenAI Codex assisted with the arguments, writing, tests and illustrations.

## The claim being pursued

Set $K=\beta H=\sum_X k_X$ on the periodic $L\times L$ square with fixed site dimension $q$, fixed interaction range $R$ and fixed bound $\sup_i\sum_{X\ni i}\|k_X\|\le\theta$. Set $E=\log(2L/\varepsilon)$ with $0<\varepsilon<1/2$.

The weak target asks for constants $C,k$ depending only on the fixed physical bounds and a finite convex combination satisfying

$$
\frac12\left\|\frac{e^{-K}}{\operatorname{Tr}e^{-K}}-
  \sum_z p_z U_z|0\rangle\langle 0|^{\otimes L^2}U_z^\dagger\right\|_1
\le \varepsilon,\qquad \max_z \operatorname{depth}(U_z)\le C E^k.
$$

The strong target sets $k=1$. Each branch uses only the original spins with one-site and nearest-neighbor two-site unitaries. The labels and real gate parameters can be selected nonuniformly. No efficient classical sampling claim is made. Any temporary work is on physical spins that appear in the final state. Auxiliary copies, measurements and nonunitary filters in the proofs define the ensemble or the analysis of a unitary circuit.

The diameter argument in the earlier project permits arbitrary gates on large regions. A generic unitary on a square of side $s$ has exponentially many parameters in $s^2$. A bound on gate diameter alone does not settle elementary depth.

## What changed

The new proof works on the actual outer matrix of one corridor, including the first records from the opening construction. In a binary test, the difference of two positive operators has nonnegative expectation on all product inputs. The local result asks whether it can have a substantially negative relative expectation on the true matrix. The proposed comparison is $w_+\ge\exp(-C e^{-c b})w_-$ at a large fixed base length $b$. It allows entangled tests and arbitrarily small test probabilities.

* A first measurement is made on copies while a physical buffer on the other side is retained. It bounds the mean conditional mutual information under the minus probability law.
* A second record is used to construct a trial state for the free energy. Its left marginal includes enough of a purification to force agreement on the joint overlap. The entropy cost of discarding the extra registers is bounded by the first estimate.
* The pressure comparison keeps the full outer amplitude intact and joins it to an exact inward thermal root. This is important because a small change of the logarithm alone need not preserve positivity on product tests after a weighted insertion. The final step uses the relaxed free energy estimate of [Nishikawa and Kuwahara, Proposition S23](https://arxiv.org/pdf/2612.29166).
* The geometric result uses a separate choice of length scales. It replaces insertions on the known normalized branch by unitaries on larger neighborhoods. The elementary implementation of those particular block unitaries in linear depth is unresolved.

## Reading order

[Open all six papers with a linked guide](output/pdf/gibbs-depth-review.pdf). The integrated copy has distinct page labels for each paper and preserves the original internal references.

Start with [the candidate proof](output/pdf/entropy.pdf). The main results are on pages 1, 2 and 21. Read the variational transfer on page 4, the diagram on page 7 and the pressure argument on pages 13–20. The following five earlier manuscripts give dependencies, independent special cases and alternative tests. Their statements about open questions refer to the scope of those drafts.

1. [The single-corridor reduction](output/pdf/corridor.pdf) gives the underlying comparison on the square. Begin with the figure on page 3, Theorem 7 on page 14 and the two positive tests on page 26. Theorems 14, 15 and 18 give alternative estimates to pursue.
2. [The main arguments](output/pdf/elementary-depth.pdf) give the common circuit construction, strip bounds and reductions. Appendices D and F are the main dependencies of the other notes. The final appendix proves a uniform bound for weak grid boundaries.
3. [The honeycomb model](output/pdf/honeycomb.pdf) gives a direct construction for bounded flux-dependent quadratic hopping, including nonuniform Kitaev bonds and chiral hopping along paths. [The stability argument](output/pdf/stability.pdf) treats sufficiently small local perturbations of this family, including interactions that break its conservation laws. Its Section 8 extends the method to local Pauli lists with a line graph of anticommutations.
4. [Larger openings](output/pdf/openings.pdf) allows a separation cost that grows with the corridor length. Its test concerns conditioned matrices, so it has different hypotheses from the simpler, unconditioned test. Section 5 explains how to return a region used for a temporary mixed-state description. Section 7 replaces its bound on positive operators by an event probability test. Section 8 gives a factorization condition for that test.

The paper sources are in [output/pdf](output/pdf). All theorem numbers below are local to the indicated manuscript.

## Results with no unproved corridor or gap condition

The listed proofs still need independent review. The terms “fixed” and “uniform” in this table refer to asymptotic dependence on $L,\varepsilon$. Constants may be very large.

| Family | Proposed upper bound and restrictions | Where |
| --- | --- | --- |
| Arbitrary noncommuting strip of length $l$, width $w$ | $C e^{Cw}[\log(2lw/\varepsilon)]^C$, with open or periodic axes. This is polylogarithmic for $w=O(\log\log(2l/\varepsilon))$. | Main Theorem 1 and Appendices A–C |
| Grid of unrestricted strongly interacting squares, lengths $w$ to $2w$ | $C e^{Cw} E^C$ when the sum at each site of the norms of terms crossing the grid is sufficiently small. The threshold depends on $q,R,\theta$ and is independent of $w$. All crossing bonds can be present. | Main Theorem 50, p. 64 |
| Strong corridors of fixed width with bounded junctions | Exact constant-depth preparation if the corridors are sufficiently long, also with a sufficiently weak background throughout. | Main Theorem 13, p. 13 |
| Arbitrarily placed sparse transverse contacts in each column | Polynomial in $E+e^g$ under the interval count stated in the theorem. | Main Theorem 38, p. 49 |
| Strong square interiors with windows of strong contact on their sides | Polynomial in $E$ for each sufficiently large fixed pitch $M$. Contact radii can be $c_0\log M$ with separation at least $C\log M$ and clearance from corners. A weak additional background is allowed with threshold depending on $M$. | Corridor Theorem 9, p. 20 |
| Honeycomb family at any fixed finite temperature | Polynomial in $E$, with two original qubits per cell and nearest-neighbor honeycomb gates. No physical gap is assumed. | Honeycomb Theorem 1 |
| Perturbations of this family | Polynomial in $E$ for $\sup_a\sum_{X\ni a}\|V_X\|\le\eta$ in $K=K_*+V$. The threshold can depend on all fixed input bounds including the temperature. | Stability Theorem 1 |
| Local Pauli interactions whose anticommutation graph is the line graph of a simple graph | Polynomial in $E$ for any such reference interaction and sufficiently small generic local perturbations. No planarity or perfect matching assumption. | Stability Theorem 10, p. 16 |

A further bound for any finite region uses the sum of cut strengths along a root-to-leaf path in a binary partition tree. On an unrestricted square this gives exponential cost in the side length. The more efficient bounds in the table use additional structure.

## Earlier sufficient estimates

The entropy argument bypasses the earlier assumption on the narrower matrix. Several alternative tests below remain open. The original reduction considers two exposed strips on opposite sides of an isolated tapered corridor. Its positive matrix $W$ is obtained by contracting the local comparison gates with the isolated thermal density. One useful quantity is

$$
 p(W)=\max\{t:\ tW\preceq S\preceq W,\quad
               S=\sum_i A_i\otimes B_i,\quad A_i,B_i\succeq0\}.
$$

Here $\preceq$ is positive operator order. The normalization of $S$ is free. The arclength, aperture, ordering, and allowed local data for each version are specified in the papers.

* A uniform $p(W)\ge p_*>0$ on the inner family in [the fixed-loss test](output/pdf/loss.tex) would imply the weak bound. The geometric constants are chosen after the proposed $p_*$. Positivity on each fixed finite instance alone does not give that quantifier order.
* For [the version with larger openings](output/pdf/openings.tex), it suffices that $-\log p(W)\le m^\nu$ with a particular $\nu>0$ on the indicated family at pitch $m$. Earlier measurement records have to be included in this test. The elementary condition-number bound can cost $O(m)$.
* The [record test](output/pdf/records.tex), Theorem 5 of the larger-opening paper, would also suffice. If a set of later measurement records occurs with at least a small fixed probability, one wants some product input to give it probability at least $\exp(-c_* n)$, where $n=\lceil e^b\rceil$. This is for every allowed joint terminal test, including very unlikely tests. A different product input is allowed for each event.
* [Theorem 7 and Proposition 8](output/pdf/routing.tex) give a way to verify this through a matrix factorization. Let $D$ be the positive operator on the inside giving the likelihood of the joint terminal test and $Q$ the true inside matrix. It suffices to factor identity as $\sum_j U_j V_j$ with product matrices such that $\sum_j\|\sqrt{D}U_j\|\,\|V_j\sqrt Q\|_2/\sqrt{\operatorname{Tr}D Q}=\exp(o(n))$. Very different weights in classical sectors are allowed. The proof permits resolving previous classical outcomes without charging their number.
* [The checkerboard variant](output/pdf/transpose.tex) allows comparison against positive-partial-transpose tests if the actual edge weights are themselves PPT. The neighboring edges enter this hypothesis. A two-link countercheck in the script detects the problem with dropping it.
* The [local energy test](output/pdf/mixing.tex) gives another route. Vary the central crossing interactions and estimate each central energy's response to arbitrary joint exterior Hamiltonians. Summable decay in the distance would suffice, including any fixed power strictly larger than one. A sufficient covariance decay power is strictly larger than two, with the uniformity in Corollary 20. The diagonal example on page 38 of the corridor paper shows why the local energy test cannot hold universally.

The single-corridor proof first allowed a separate resolution of the original density on each link. The average criterion no longer asks for a lift of its separable expansion to that density. A balanced transfer through the neighboring plaquette amplitudes and a two-copy comparison handle this change. Arbitrary local unitaries are used only at a scale fixed before taking $L$ large. Weak corrections at growing scales have explicit polynomial-cost implementations.

Other independent routes remain available. [Theorem 18](output/pdf/square.tex) reduces the problem to one final layer of disjoint thermal filters on $O(\log E)$ spins per cell, with physical circuits of depth polynomial in $E$ before and after that layer. Normalizing all filters at once remains open. [The Ising example](output/pdf/example.tex) explains why preserving every preselected pure label is too strong. [The fixed-scale angle test](output/pdf/fixedscale.tex), [its mixed version](output/pdf/mixedangle.tex) and [the exact repair of rare failures](output/pdf/repair.tex) are separate sufficient conditions.

## Proof checks to prioritize

* In the entropy draft, check the quantum history in Lemma 5 and the purifying system in Lemma 6. In Section 6, check the weighted inward comparison in Lemma 10 and the commutator with the large field in Lemma 11. These estimates must be uniform in all prior probabilities. In Section 8, the subsets are ordered by the original gates, even when inserted in a different order.
* In the main draft, check the crop of both sides of a thermal comparison by tracing whole cells in Appendix I. The identities there use a tensor product of cell roots in the middle. The absolute-cost estimates for free time evolution use the weak seam strength.
* In the corridor draft, the two normalized estimates of Lemma 8 go in opposite directions. The extension from separate edges to a grouped star in Section 10 uses transposition of an entire white vertex.
* In the larger-opening argument, trace out the old disk only after the joint state has been resolved with the extra pocket registers. The coefficient attached to a first record must not depend on the exterior test input.
* In the stability draft, the similarity acts after adjoints in the primitive formulas. Lemma 7 bounds whole coefficients in operator norm and uses connected paths only for their possible supports. Summing norms of all individual paths would be a stronger estimate. In Section 8, Lemma 11 keeps a full propagator for the unpaired modes. Lemma 12 uses an average over sign flips on a local operator support before fixing the auxiliary lengths.

## Reproduction

Use TeX Live with pdfLaTeX, Latin Modern, microtype, the standard AMS packages and hyperref. The numerical checks use Python 3, NumPy and SciPy. From this folder run

~~~sh
bash reproduce.sh ./rebuild
~~~

The script compiles the six manuscripts three times with shell escape disabled. It writes to a separate folder. Set the PYTHON variable in the environment to choose the Python executable. Set PDF_ONLY=1 for just the drafts, CHECKS_ONLY=1 for just the calculations, or FAST=1 to omit the longer integer and randomized checks. The full run takes several minutes. Different numerical library versions may produce different final decimals or different optimizer iterates.

To create the optional integrated reading copy after a rebuild, use Python with ReportLab 4 and pypdf 6, then run the following command. The link targets include the page numbers of the supplied sources.

~~~sh
python3 -B assemble.py ./rebuild ./rebuild/gibbs-depth-review.pdf
~~~

[The finite verifier](checks/ladder_exact.py) only requires Python's standard library and the [rounded data](checks/ladder_data.json). Use the following command independently of any floating point search.

~~~sh
python3 -B checks/ladder_exact.py
~~~

It constructs the two-row Hamiltonians from integers, bounds the exponential series tail, encloses the normalized marginal in rational intervals, and checks a product decomposition with a Pauli residual or a negative partial transpose witness. To regenerate candidate data in a separate location use

~~~sh
python3 -B checks/ladder.py --save ./search
python3 -B checks/ladder_exact.py --prepare ./search --data ./search/candidates.json
python3 -B checks/ladder_exact.py --data ./search/candidates.json
~~~

The second command converts the search output into rational candidates. The bundled candidates avoid dependence of verification on a numerical optimizer.

| Check | Record |
| --- | --- |
| 616 entropy and matrix checks, including 256 insertions into ordered subsets and two negative controls | [Entropy and insertions](checks/entropy.txt) |
| 128 seeds with 2,304 vector comparisons and 51,584 matrix comparisons, including negative controls | [Randomized sweep](checks/sweep.txt) |
| Independent vector addition, both root gauges, port contractions, balanced filters, prefix parent bound, work release | [Vectors](checks/phases.txt), [thermal](checks/thermal.txt), [ports](checks/ports.txt), [balance](checks/balance.txt), [prefix](checks/prefix.txt), [windows](checks/windows.txt) |
| Exact local repair, cone counts and the weak-grid formulas | [Fixed scale](checks/fixedscale.txt), [grid](checks/grid.txt) |
| Local orientation change, relative comparison, two replicas, PPT tests, conditional reweighting and disk transfer | [Corridors](checks/corridor.txt), [average](checks/average.txt), [transpose](checks/transpose.txt), [loss](checks/loss.txt), [openings](checks/openings.txt) |
| Eight-spin torus with loop and dimer compatibility and an independent two-dimer perturbation | [Majoranas](checks/majorana.txt), [stability](checks/stability.txt) |
| Partial pairs, free modes, odd components, joint exterior response and Gibbs derivatives | [Line graphs](checks/linegraph.txt), [energy](checks/mixing.txt) |
| Minimax on finite lists of laws, status of rare records, Choi contractions, sector bounds and congruences | [Record calculations](checks/records.txt) |
| Two-row ladders with $n=2,3,4,5$ columns, two models, three temperatures, 16 separable and eight NPT cases | [Numerical search](checks/ladder.txt), [integer checks](checks/ladder_exact.txt) |

These calculations test finite identities and selected instances. They do not certify any of the asymptotic locality, gap or uniformity claims.

## Earlier arguments and references

Sections 7–10 of the corridor note and the larger-opening argument rely on the earlier project's estimates of local polar motion, receiver measurements and conditional comparisons. The archive includes the earlier diameter manuscript and its source in a separate folder. On the local research branch those files are in the sibling punctures directory.

Relevant external inputs include [Fawzi and Renner on approximate recovery](https://arxiv.org/abs/1410.0664), [Granha Jeronimo, Wu and Xu on quantum de Finetti estimates](https://arxiv.org/abs/2612.22902), [Pilatowsky-Cameo, Styliaris, Bakshi and Malz on spin chains](https://arxiv.org/abs/2609.35973), [the linear combination of Hamiltonian simulations](https://arxiv.org/abs/2312.03916), [analytic product formulas](https://arxiv.org/abs/2611.37887), [Kitaev's honeycomb solution](https://arxiv.org/abs/cond-mat/0506438), [Chapman and Flammia on Pauli line graphs](https://arxiv.org/abs/2003.05465) and [Capel et al. on Gibbs response](https://arxiv.org/abs/2310.09182). Additional sources and internal dependencies are listed in the manuscripts.
