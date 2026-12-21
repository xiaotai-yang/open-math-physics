# Constant layers of sublinear-diameter unitaries for two-dimensional Gibbs states

[Read the draft](thermal-sre.pdf) · [Main source](main.tex) · [Earlier noncommuting manuscript](../noncommuting.pdf) · [2D Gibbs questions](../README.md)

**Unreviewed analytical draft.** This argument uses estimates in the earlier [noncommuting manuscript](../noncommuting/). Neither the inputs nor this deduction have been independently verified or checked in Lean. OpenAI Codex assisted in developing and writing the argument.

**December 18, 2026 continuation.** The [new draft](punctures/) proposes three layers of gate diameter $C[\log(L/\varepsilon)]^D$ at global trace error $\varepsilon$ on the original spins. It uses a punctured grid and an estimate uniform in the earlier measurement outcomes. The [qubit calculation](punctures/quantum-history-obstruction.pdf) refutes the general quantum-history conjecture. The three-layer proof bypasses that conjecture. These new arguments are unreviewed.

## From gate diameter to nearest-neighbor depth

The [punctured-grid argument](punctures/) studies three layers of arbitrary block unitaries. [Elementary depth](elementary-depth/) and [logarithmic depth](logarithmic-depth/) address the cost of realizing circuits on the original spins. The [temperature study](temperature/) separates the fixed-temperature and uniform estimates.

The [December 21 circuit paper](nearest-neighbor/output/pdf/nearest-neighbor-gibbs.pdf) and [thermal companion](nearest-neighbor/output/pdf/starting-decomposition.pdf) propose an **unconditional** $O(\log L/\log\log L)$ nearest-neighbor depth bound at fixed positive temperature and fixed error. The [proof guide](nearest-neighbor/) traces both former assumptions to their derivations. The [earlier lower-bound draft](logarithmic-depth/output/pdf/lower.pdf) treats a worst-case family. These arguments await independent review.

## Claim of the original draft

Fix the site dimension, interaction range, local strength bound and positive finite inverse temperature on the square torus. The Hamiltonian can vary with the side length $L$. No commutation, spectral gap, correlation decay or mixing assumption is imposed.

[Corollary 20](channel.tex) gives constants $d_*,C,\delta,c>0$, uniform over these Hamiltonians, such that a classical mixture of circuits from the all-zero state approximates the Gibbs state to global trace distance $C L^{-c}$. Each circuit acts only on the original spins. It has at most $d_*$ layers of arbitrary unitary gates, disjoint within each layer, with support diameter at most $C L^{1-\delta}$. The error exponent is some positive constant. There is no efficiency requirement on classical sampling.

## How the argument fits together

1. [Receiver tests](key.tex), [selection across scales](multiscale.tex) and [measurements on a fixed memory](fixedmemory.tex) isolate the cost of the short part of a long boundary. [An information bound](rates.tex) and [Theorem 8](release.tex) handle an opposite boundary of macroscopic length.
2. [Theorem 9](average.tex) averages the rotation of a recovery map. [Theorems 11 and 12](joint.tex) use a common rotation to produce **one** separable ensemble for all black tiles.
3. [Local polar comparison](polar.tex) and [estimates after filtering](tilted.tex) control the conditional information on a successful branch. [Lemma 18](holes.tex) compares the entire measurement tree with branches containing independent squares at the junctions.
4. [Theorem 19](channel.tex) prepares the resulting marginal, recovers the white tiles and applies the corrections. Before routing, the three channel layers use just one spin per site between layers. [Theorem 125 of the earlier manuscript](../noncommuting/channelconvert.tex) then removes the internal discards.

## Quantitative limit of this argument

For an even number $k$ of tiles per side, $8\le k\le L^{1/4}$, the proof bounds the diameter by $O(L/k)$ and the global error by $O(L^{-5}+k^2 L^{-c_0})$. Taking $k$ of order $L^\delta$ for $0<\delta<\min(1/4,c_0/4)$ gives the claim. At clearance $w$, the construction trades a success probability at least $\exp(-Cw)$ against local errors at most $C\exp(-cw)$. A polylogarithmic radius would require stronger control across the many junctions. The [later nearest-neighbor construction](nearest-neighbor/) addresses elementary gates separately.

## Work toward smaller radii

The [extended draft](radius/) gives ordinary product estimates for a common mixed ensemble at polylogarithmic separation and conditional information estimates across a full physical band of subpolynomial width. The [companion note](history/) bounds binary tests along a sequence of channels with quantum records. The original Corollary 20 above is unchanged.

The missing step in that earlier route is [equation (*) for an edge of the retained grid](radius/radius.pdf#page=152). It must hold after tracing out face spins. [Conjecture 102](radius/openquestion.tex) would imply this step. The smaller gate radii in [Theorem 103](radius/gates.tex) and [Theorem 104](radius/secondmesh.tex) are conditional on that conjecture.

## Rebuilding

Run these commands here with a TeX installation including Latin Modern and microtype.

~~~
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
cp main.pdf thermal-sre.pdf
~~~
