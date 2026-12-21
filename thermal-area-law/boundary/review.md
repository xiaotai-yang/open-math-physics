# Review notes for the shorter proof

**20 December 2026.** The [14-page proof](output/pdf/volume.pdf) gives the proposed all-temperature estimate (1). The last inequality on page 13 completes the low-temperature case, and page 14 supplies the exact separability threshold used on page 1. The [reading guide](proof.md) gives the dependency order. The results are research claims with internal analytical checks. See the later [formal statements](../thermal-separability/) for the scope of the Lean results. This shorter argument awaits independent review.

## Highest-value checks

1. **Repeated tests, pp. 2–3.** A product input means a product of the two entire laboratories. Correlations inside a laboratory are arbitrary. Conditional on earlier successes of probability $p_h$, the remaining state is dominated by the original product marginal divided by $p_h$. This bounds its mutual information by $-\log p_h$. The next index is uniform among unused pairs. Eq. (4) then holds on arbitrary separable inputs by linearity.
2. **Reuse of the memories, p. 3.** Expand $m\Delta+D(\mu\Vert\lambda)$ before applying the variational principle. The auxiliary state $\lambda$ and the test $T$ are the two outer entries of the multivariate trace inequality. The interior factors split into a product of local channels for each common rotation parameter. At fixed copy number $m$, each iterate is invariant under permutations of copies. Pinching therefore costs at most $\dim(EF)^2\log(m+1)$ each round. The initial cost $m\log\dim(EF)$ occurs once. Divide by $mn$, send rounds $n$ to infinity first, then copies $m$.
3. **Time zero, p. 4.** The right edge compares two purifications with a common rotation parameter. In the left-edge estimate take the prefix to equal the erased end. When $I(A:BG)$ is smaller, the common surviving rotation is on $A$ for both purifications. When $I(G:AB)$ is smaller, use the mirror and the common rotation on $\bar N$. Averaging on $[-h,h]$ gives the two terms $\sqrt{\delta/h}$ and $\sqrt{hH_*}$. The optimization gives (9).
4. **Small reference, pp. 5–6.** The dual test uses $A\oplus A\oplus\mathbb C$. The two signs ensure an operator bound on the partial transpose after filtering and the scalar sector enforces $W\ge I$. Approximate dual optimizers suffice if the target marginal is singular. The contour derivative is unnecessary because the commutator itself is bounded by $\epsilon|t|$ at the join.
5. **Moving powers, pp. 6–8.** Differentiate from the largest support inward. At a moving cut the two density matrices in (17) are consistent, including the barrier. The entropy contribution minus energy is $-D-I$. The range removals on independent copies must be ordered. At stage $j$ the removed subspace is the image under the previously retained product times $M_j$, extended inside the current support. No commutation of typical projections is used.
6. **Two-cut recovery, pp. 8–11.** The shifted generator is $L=[-\log\rho,\cdot]-y$. The second identity in (23) has the factor $e^y$. This is what controls the second weighted norm in the locality estimate. In (24) the high-pass filter is applied to the inner column and paired with the outer column. Eq. (22) then controls the dual vector. The scalar Fourier coefficient is singular only at time zero, where the difference of physical evolutions vanishes linearly.
7. **Comparing the vertical edges, p. 10.** Restricted physical dynamics use $\beta H_{N'}$ on the intermediate prefix $N'$. Modular compression uses the actual marginal $\rho_N$. The two isometries are $J_N$ and $D^{1/2}J_ND_N^{-1/2}$. Both map their corresponding edge inputs close to $e^{itL}X_*$. Only the smoothed full vector needs short-time continuity.
8. **Trace conversion, pp. 11–13.** In the two lists the increase in information accounts for the retained central blocks. In the signed comparison replace operations last first, so that each error is measured on a stationary input. Keep the first left mirror, second left old physical register and single right old physical register. Average the contour before estimating its principal value. Only the two norms of the signed operator are bounded. Use the true restriction on the repaired separable state. No error in ordinary trace norm is partially transposed.
9. **Exact high-temperature endpoint, p. 14.** Each occurrence in an ordered word is a vertex, so repeated supports pose no problem. The unique component meeting the selected site has a rooted spanning tree. The sum over child labels costs at most $kb$ by the incident norm bound. The tree sum and $m!\ge(m/e)^m$ give the displayed sufficient cutoff.

## File provenance and reproduction

[Connections](connections.md) identifies the original uses of the borrowed arguments and the steps that have changed. The earlier [XX note](tex/thermal-length.tex) is separate and unchanged.

The [December 18 separation PDF](../thermal-separation/output/pdf/thermal-separation.pdf) is identical to the supplied **thermal-separation.pdf**, SHA-256 **ca5b6bbc665c487f9017378925132c497881962c68af34a2ab8748bc51fdb41f**. The supplied *Thermal area laws with excess free energy* is **joint-area-laws-revised.pdf**, SHA-256 **16832a67ee257a88584a7832ba84b814f5bfd739f9c5428018a6fa455d53b7da**.

The saved [TeX source](tex/volume.tex) compiled with the Codex desktop LaTeX compiler. To reproduce the PDF locally, run from this notebook directory.

~~~sh
mkdir -p build
for pass in 1 2 3
do
  pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode -output-directory=build tex/volume.tex || exit 1
done
~~~

PDF rendering and cross-reference checks concern the document. The mathematical argument is analytical. No numerical testing of the conjecture was used.
