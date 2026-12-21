# CKG spectral gap and entropy decay

**Paused on 20 December 2026.** The main question remains open for general noncommuting, bounded, finite-range Hamiltonians on qubit cubes in fixed spatial dimension $d\ge3$. The drafts below give reductions, conditional results and a separation outside the lattice setting. They have not been independently reviewed or formally verified.

[Research volume, 191 pages](output/pdf/ckg-gap-and-entropy.pdf) · [Six-page guide](output/reader.pdf) · [Index of notes and checks](output/README.md) · [Verification log](output/CHECKS.txt)

## Conclusions to carry forward

| Assumption | Status in the drafts |
|---|---|
| Uniform KMS gap on the original cubes | Both a constant MLSI rate and an inverse-polylogarithmic rate remain open. There is no lattice counterexample here. |
| Polylogarithmic worst-case trace mixing time | Equivalent to inverse-polylogarithmic ordinary MLSI on the same samples. In particular $T=O(\log N)$ gives $\alpha\ge c/\log^{d+3}(2+N)$. See [pp. 10–14](output/mixing.pdf). |
| Stable CKG gap at the endpoint | The implication to constant MLSI is open in general. The drafts reduce it to a local preparation question at one common scale. |
| Stable endpoint gap and a uniformly gapped path from zero | The draft obtains **constant complete MLSI**. The path has uniformly bounded range, incident strengths and first two derivatives. Straight temperature paths are included. |
| A gap along such a path, with no stability assumption | Within this class the two *universal* conjectures stand or fall together. A failure of the constant bound would give some family with $\alpha\le C N^{-\eta}$ for a fixed $\eta>0$. See [size reduction](output/size-flow.pdf). |
| Bounded-degree graphs with no fixed-dimensional geometry | The [transverse-field example](output/transverse-network.pdf) has a uniform gap and $\alpha\le C\log(2+N)/N$. Expansion prevents the required bounded-range lattice placement. |

**Convention.** $D=\beta H$, $\rho=e^{-D}/\operatorname{Tr}e^{-D}$, $N=L^d$. Use the exact Gaussian Chen–Kastoryano–Gilyén sampler with width one in these units, shifted Metropolis acceptance and each onsite Pauli at unit rate. The ordinary MLSI rate is the exponent in relative entropy decay with prefactor one. The complete rate permits an arbitrary untouched quantum memory. $T$ is the time to full trace norm error $1/4$, rounded up to at least one.

## Recommended question for the next study

Keep the original conjecture. Study the stable version separately since it rules out a nearby loss of gap and is already a consequence of uniform MLSI by the [earlier equivalence manuscript](../gibbs-two-tables-proofs.pdf).

For every fixed range $R$, require constants $\epsilon_R,g_R>0$, uniform in volume, such that

$$
g(D+V)\ge g_R
\quad\text{whenever}\quad
V=\sum_Z V_Z,\quad V_Z=V_Z^\dagger,\quad
\operatorname{diam}(Z)\le R,\quad
\sup_i\sum_{Z\ni i}\|V_Z\|\le\epsilon_R .
$$

Recompute the CKG generator at $D+V$. The hypothesis makes no assumption about cut systems, arbitrary exterior baths or general perturbations of the doubled parent.

**The unresolved step** is whether this stability supplies the following preparation. At one common large integer $s$, every ball of radius $Ms$ should admit its own circuit from a product input. Its output on that ball should approximate the reduced state of the vector $|\sqrt\rho\rangle$ on doubled spins to a fixed small trace norm error. The sum over layers of the maximum gate diameter is at most $s$. Auxiliary registers are allowed. The constants and order of quantifiers matter. Different balls may use different circuits.

### Short reading order

1. [One scale, pp. 153–158](output/one-scale.pdf) states the test and gives the proposed passage from separate approximate circuits to a uniformly local exact preparation. Check the patch reset, amplification and auxiliary update first.
2. [Fixed fields, pp. 143–152](output/fixed-fields.pdf) combines the preparation with stability at one finite range. The pressure expansion uses the original gap. Control of the Taylor remainder uses nearby correlations. Review the uniformity in the ambient volume and the fixed-radius detection estimate.
3. [Shell reset, pp. 119–125](output/shell-reset.pdf) gives the free-energy estimate with arbitrary exterior baths. [Two gapped references, pp. 76–79](output/two-gaps.pdf) supplies joint-error amplification. The second gap comes from an exchanged pair of copies in this application.
4. [Local count, pp. 111–118](output/local-count.pdf) tracks the quantitative comparison. Its excitation coefficient $\kappa$ charges for every local failure. The spectral gap by itself charges only for having at least one failure.

Page numbers here refer to the combined volume. Links open the corresponding standalone notes.

## Parallel route for the original gap

For a projection $P$ with $0<p=\operatorname{Tr}\rho P<1$, let $q(P)$ be the probability of observing $P$ after evolving $\sqrt\rho P\sqrt\rho/p$ for time one. At a uniform gap the [one-time criterion](output/one-time.pdf) reduces the relaxed question to finding common $c,k>0$ such that

$$
q(P)\le p^{\,c/\log^k(2+N)}
$$

for all such projections. A constant exponent corresponds to uniform MLSI. The gap estimate $q(P)\le p+e^{-g}(1-p)$ loses the needed power for rare events. The [joint witness](output/joint-witness.pdf) gives a second way to test a proposed separation using narrow spectral intervals and weak transitions to lower energies.

For a negative result, a family must retain a uniform gap on the original cubes. For the stable version it must also retain the gap throughout the indicated perturbation neighborhoods. An expander example falls outside the geometry. A family whose gap closes under the allowed small perturbations falls outside the stable hypothesis. A radius $r$ with anomalous boundary response can also be much smaller than the sample side. An inverse power of $r$ need not contradict an inverse polylogarithm of $N$.

## Files and reproducibility

The [source index](output/README.md) links to the 48 individual notes, including earlier model-specific work. Each note has a matching TeX source. The combined volume focuses on the noncommuting question. See the [earlier equivalence manuscript](../gibbs-two-tables-proofs.pdf) for the background implications. The earlier Open 1 notes are separate work.

From `output/`, run `bash reproduce.sh` to build the individual notes in a fresh directory and run the numerical checks. Use `python3 assemble.py` to assemble the volume from the PDFs beside it. Finite examples test identities and normalizations. They do not certify the asymptotic estimates.
