# Three layers of polylogarithmic diameter for 2D Gibbs states

[Main manuscript](gibbs-polylog-width.pdf) · [LaTeX source](width-proof/main.tex) · [Qubit counterexample](quantum-history-obstruction.pdf) · [Supplement on thin erasures](polylog-bands.pdf)

**Unreviewed analytical draft, 18 December 2026.** This is a proposed solution of the gate-diameter question in the 2D Gibbs project. It has not undergone independent review or formal verification. OpenAI Codex assisted with the derivation, writing and numerical checks. The project’s earlier estimates are attributed in Section 8. Appendices A–G include their proofs in the forms used here. Appendices H–J give a second contraction argument and track the temperature and local dimensions.

## Statement

Fix the on-site dimension, interaction range, local strength and finite inverse temperature on the square torus. For every side length $L\ge 2$ and $0<\varepsilon<1/2$, the proposed bound is

$$
\inf_{\sigma\in\mathsf U_{3,\,C[\log(L/\varepsilon)]^D}}
\frac12\|\rho_{\beta,L}-\sigma\|_1\le\varepsilon.
$$

Here $C,D$ depend only on the fixed physical parameters. At fixed or inverse-polynomial error this is polylogarithmic and therefore $L^{o(1)}$. The construction uses three layers of arbitrary unitaries on disjoint supports per layer, on the original spins starting from one product state. Even the partitions into gates can be fixed across the classical mixture. The approximation is in global trace distance after averaging. There are no ancillary spins, branchwise discards or postselection in the final circuits. Shared classical randomness is unrestricted.

Writing $E=\log(L/\varepsilon)$, the more detailed diameter estimate is $O(E^{1+D_0 A_0}(1+\log E)^8)$. Here $D_0$ bounds the logarithmic cost of a local trial per unit width and $A_0$ is the width coefficient needed for a single arc. A failed list removes only its incident contours. The patch size bounds the information at the entrance of a block, so only $O(\log E)$ contours are needed per block. [The error table](gibbs-polylog-width.pdf#page=28) shows how the local estimates enter the global bound.

For the dependence on physical parameters see [the quadratic criterion](width-proof/appendix-quadratic.tex) and [its application](width-proof/appendix-polynomial.tex). These propose $D\le C_R(1+\beta J)^2$, allowing the outer constant and the onset of the asymptotic estimates to depend on all fixed physical parameters. Only the alternative derivation uses this parameter selection.

[Theorem 20 and Corollary 21](width-proof/appendix-uniform.tex) give a uniform extension with $2\le q_i\le q$ and $\Delta=1+\beta J$. The proposed diameter bound is

$$
\max\{\log(qL/\varepsilon),\exp(\exp(C_R\Delta))\}^{C_R\Delta^2}.
$$

The constant $C_R$ only depends on the range. The crossover is very large. At fixed $q,R$ and inverse-polynomial accuracy this also gives $L^{o(1)}$ for $\beta J\le c_R\log\log L$ with sufficiently small $c_R$. The fixed-temperature proof in the main text is independent of this extension.

The exponent is large. This is an existence argument. Corollary 7 gives a uniform random index using at most $\lceil L^2\log_2 q+2\log_2(1/\varepsilon)\rceil$ fair bits. Efficient construction of the circuit list and the depth using elementary nearest-neighbor gates remain open.

## Reading order

For a first pass, read Theorem 1, [Figure 1](gibbs-polylog-width.pdf#page=19) and [Section 7](gibbs-polylog-width.pdf#page=23). [Equation (37)](gibbs-polylog-width.pdf#page=25) writes the whole preparation as one nested average before the three-layer conversion. The geometry uses three lengths. Microscopic vacant squares let two families of contours cross. A larger core is disconnected after measuring its surroundings. At the end a much larger disk is restored on the original state. Only its exterior marginal has to survive the disconnection.

| Main step | Proof | Point to check |
| --- | --- | --- |
| Two boundary weights | [Section 3](width-proof/comparison.tex) | Match log Gram matrices by a single fixed polar unitary at zero coupling. The potentially unbounded logarithm of the postselection cancels exactly there. |
| A physical belt after conditioning | [Section 4](width-proof/transport.tex) | Positive order controls the column trace effect. A separate operator supported entirely on the discarded copies controls the reference. This gives a multiplicative information bound. |
| Disjoint measurements | [Section 5](width-proof/detection.tex) | A classical history suffices for the coin and reset-channel iteration. This iteration is used only for ordinary product defects. |
| Crossing contours | [Section 6](width-proof/geometry.tex) | Each first measurement is on one open segment. Its entire operator lies on one side of every later contour, including at the displaced crossings. |
| Opening and closing cores | [Section 7](width-proof/construction.tex) | Keep the old record law after changing the core. Prove corridor recovery at each fixed record. Average the additional plaquette labels before using this recovery. |
| Accuracy and dimensions | [Section 8](width-proof/checks.tex) | The total exterior error pays one local condition number at a time. The local errors of order $e^{-cs}$ appear only before amplification. |
| Three layers | [Appendix G](width-proof/appendix-unitary.tex) | A triangular tiling has three vertex colors. The stars of one color partition the tiles. Compress the dilated circuit across each tile and absorb the final random tile isometries into the last star gates. |

The other technical proofs are [A, root estimates](width-proof/appendix-roots.tex), [B, polar locality](width-proof/appendix-polar.tex), [C, spatial estimates](width-proof/appendix-spatial.tex), [D, rotated transfer](width-proof/appendix-rotation.tex), [E, receiver tests](width-proof/appendix-receivers.tex) and [F, measurement construction](width-proof/appendix-measurement.tex).

The [receiver bound](width-proof/appendix-receivers.tex) uses the forging channel of [Granha Jeronimo, Wu and Xu](https://arxiv.org/abs/2612.22902). We give a first-variation argument for the single-output estimate and then control the centered score of an arbitrary list by its total mutual information and a classical measurement on the list. This permits the shorter two-scale measurement proof in Appendix F. An earlier route through spectral amplification and nested measurements is preserved at private commit `e7b473f`.

## Why the previous route stopped

The [counterexample](quantum-history-obstruction.tex) disproves Conjecture 102 of the extended radius manuscript and the identical Conjecture 1 of the quantum-history note. A homogeneous qubit channel has one-step conditional information $O(p)$ on every input, yet the maximum after $n$ steps, including all initial quantum histories, is $\Theta(p/n^2)$. For fixed $0<p<1$, even a fixed qubit reference with empty initial history achieves asymptotic coefficient $7p\zeta(3)/16$. This is a channel obstruction. It imposes no lower bound on the gate diameter of Gibbs states.

The new argument bypasses the conditional information estimate on the grid with erased faces. It uses a full physical conditioning region on the punctured system, then a second full region on the unmodified Gibbs state. The [thin-erasure supplement](polylog-bands.tex) records a different intermediate result. Its closely spaced strip argument uses additional tube estimates of the earlier private manuscript. The main proof does not rely on that supplement.

## Reproduction

Use a TeX Live installation with pdfLaTeX, Latin Modern, microtype, TikZ, hyperref, etoolbox and the standard AMS packages. The numerical checks require Python 3 and NumPy. From this directory run

```sh
bash reproduce.sh ./rebuild
```

The script builds each PDF in three passes with shell escape disabled, checks the last logs for unresolved references and overfull boxes, then runs the finite calculations. It writes to a separate directory. Set `PYTHON` to a Python executable if needed, `PDF_ONLY=1` for just the manuscripts, or `BRIEF=1` to also compile the main argument without its appendices. The short version uses those appendices as inputs.

| Independent finite test | Saved output | Observed result |
| --- | --- | --- |
| [Matrix identities](check_algebra.py) | [Algebra](checks/algebra.txt) | 43 checks, including derivatives, a six-spin recovery with singular filters, the shifted time kernel, the two modular losses, receiver moments and the positive mark expansion. |
| [Geometry](check_geometry.py) | [Geometry](checks/geometry.txt) | Eight periodic tilings, including seams and ties. The finite checks include angular clearances, the uniform scale comparisons and range-one blocking. |
| [Quadratic response](check_response.py) | [Response](checks/response.txt) | 33 checks, including the auxiliary-square derivative, the stationary pair on the actual matrix, an eight-spin separated example, and the compressed recovery isometry. A four-spin negative control deliberately violates the separation requirement. |
| [Receiver estimates](check_receivers.py) | [Receivers](checks/receivers.txt) | 12 checks, including the Choi matrix of the forging channel, its marginals, the first variation, and a list extension. |
| [Qubit process](check_obstruction.py) | [Obstruction](checks/obstruction.txt) | 250 endpoint comparisons. The direct spin and determinant calculations agree with the covariance calculation to within $10^{-12}$. |

For a longer check, run `python3 -B stress_checks.py --runs 64` or set `STRESS=1` when rebuilding. This reruns the 88 matrix, response and receiver checks on seeds 41601 through 41664. [The recorded sweep](checks/sweep.txt) passed all 5,632 comparisons. The largest absolute numerical discrepancy was below $2.7\times10^{-11}$. The deliberately overlapping four-spin example is a negative control. Its two-site truncation is required to have a visible error. In the separated eight-spin test the exterior operator is supported on the five sites reached by the circuit cone.

The calculations are consistency checks. They cannot establish the uniform asymptotic estimates. For independent review, start with the uniformity in the filter in Proposition 3 and the relative comparison of the two transported operators in Theorem 4. Next check the two accuracies in Appendix C and the chronological use of the earlier outcomes in Appendix F. For the uniform extension, start with the compression of the two row supports in H.4, the four logarithms in I.3 and the controlled variation in J.2.
