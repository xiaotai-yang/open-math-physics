# Why the prefactor can depend on the boundary alone

This guide follows the proof in the [14-page manuscript](output/pdf/volume.pdf). The full statement and assumptions are on [page 1](output/pdf/volume.pdf#page=1). Constants may change from line to line.

## Start at the conclusion

Write $b=\beta J\ge1$, $a=\min(|\partial A|,|\partial C|)$ and $s=r/b$. Once we have a separable state with the prescribed marginals and error $K a^m e^{-cs}$ for a fixed $m\ge1/2$, the square root follows from

$$
\min(2,x)\le 2^{1-\theta}x^\theta,\qquad \theta=1/(2m).
$$

So the issue is removing all dependence on temperature outside the exponential. The following three facts suffice on an ordered strip, where each intermediate level contains at most $p$ sites.

1. Across any buffer of length comparable to $r$, a channel on the buffer appends the far end together with its mirror in the canonical purification, at trace error $\xi\le K(1+p)e^{-cs}$.
2. For the same buffers the physical conditional mutual information is at most $Kp$.
3. Across a second gap there is a Hermitian comparison to the appropriate Choi state, within $\xi$ in ordinary trace norm, with trace norm at most one both before and after partial transpose.

The proof of fact 1 uses fact 2, and fact 3 uses both. Each use can reduce $c$ by a fixed factor.

## Why a strip suffices

Use [Section 3](output/pdf/volume.pdf#page=5). For $r\le K_0a^2$, distance from the end of smaller boundary gives levels of size at most $Ka(1+r)^D$. For larger $r$ let $w$ be the transverse volume perpendicular to the longest axis. If $w\le a$, distance to the projection of the smaller-boundary end has levels of size $O(a^2)$. In both cases $p$ is a fixed polynomial in $a$.

If $w>a$, color the box by membership in the smaller-boundary end. At most $a$ long fibers are mixed. Two monochromatic fibers of different colors would make every transverse slice mixed, forcing the long side to be at most $a$, contrary to large $r$. The minority color occupies at most $a$ fibers and at most $a$ slices. Hence one of the original ends has $n\le a^2$ sites.

For this last case, Eqs. (9)–(10) give recovery directly because the input information costs are bounded by $Kn$ and $Kn e^{-cs}$. Repeated emissions and the indexed receiver argument with that one end as reference give the PPT estimate. A filter for each joint test then suffices. In Eq. (13), the logarithm of the reference dimension is $O(n)$ and $r$ exceeds a large multiple of $n$. The scalar multiplier $\exp[-B\cos z]$ on two half-rectangles absorbs the dimension cost on the horizontal edges. The central jump is integrable by real-time locality.

## Fact 2 via real powers

In [Section 4](output/pdf/volume.pdf#page=6) let $P_i=AB_i$ be a growing prefix and let $d_i=I(A:P_i^c\mid B_i)$. Transfer a total exponent $1/2$ from prefixes with the mirror of $A$ to physical prefixes as the thermal power increases from zero to $1/2$. Use a second, later list of total weight one that stays fixed.

At an optimizer, all active densities are regularized marginals of a common state. The entropy derivative minus the undistorted energy is a negative relative entropy minus a conditional mutual information. Each interaction can cross only one of the spaced cuts. Its linear real variation vanishes, so the energy error at a cut of weight $u$ is $O(bp u^2)$. Equal weights on a number of cuts of order $l$ therefore cost $O(bp/l)$.

Testing on independent copies with ordered typical projections turns this estimate into

$$
d_l\le \tfrac12(d_{\lfloor l/2\rfloor}-d_l)+Kbp/l.
$$

The factor $1/3$ after rearrangement is strictly smaller than $1/2$. Induction gives $d_l\le Kbp/(1+l)$, hence fact 2 for $l\gtrsim b$. The proof uses bounds on the intermediate levels throughout the gap. The original end boundary alone would not justify this step.

## Fact 1 via two cuts

For $A,B,G$ let $N=AB$, $\tau=|\sqrt\rho\rangle\langle\sqrt\rho|$ and $\tau^0=|\sqrt{\rho_N}\rangle\langle\sqrt{\rho_N}|$. Define $\mathcal K=\|\tau_{A\bar N}-\tau^0_{A\bar N}\|_1$. By Uhlmann's theorem, $\mathcal K$ controls recovery on $B$ with vector error at most $\sqrt{\mathcal K}$. Equation (9) gives the general bound

$$
\mathcal K\le K\big[I(A:G\mid B)\min\{I(A:BG),I(G:AB)\}\big]^{1/4}.
$$

The proof compares rotated purifications and averages over a short interval around zero. A rotation on the smaller-information end cancels from the comparison. The earlier global information bound now settles $s\ge L_0\log(2+b)$, since the extra power of $b$ is absorbed.

For the remaining range, use [Section 5](output/pdf/volume.pdf#page=8). Put $q=e^{\kappa s}$ with $\kappa$ small enough that $q^{10}\le b$. The information drops across $q$ consecutive bands in the middle third telescope to at most $Kp$. Some pair of bounding cuts $P\subset Q$ has separation at least $cl/q$ and information drop at most $Kp/q$.

Eqs. (7) and (8) compare the operations that erase and reinsert the left end using the respective prefixes. After a Gaussian Fourier transform their columns $X_P,X_Q$ differ by at most $Kp/q$ in squared thermal norm. The key simplification is to use **the second cut as a test of the frequencies of the first**.

* Apply a smooth positive-frequency cutoff $f(L)$ to $X_P$. The transition is centered at $q^3$ with width $q^2$. Real-time locality allows restriction to $Q$ with exponentially small error in both weighted norms.
* Compression of $D=e^{-L}$ to $Q$ permits pairing the result with $X_Q$ at a cost controlled by $\|D^{1/2} f(L) X_P\|$. This is small by construction. Replace $X_Q$ by $X_P$ and use $f^2\le f$. Negative frequencies are controlled by the original $D$ moment. This gives Eq. (24).
* A Gaussian cutoff and interpolation on a rectangle show that applying the first operation before or after the canonical isometry appending $G\bar G$ gives nearly the same vector. Both vertical edges describe the same vector after isometric embedding. The central norm bound makes the boundary variance small, giving Eq. (25).

Finally, a product of small rotations on earlier cuts moves to the mirror at quadratic energy cost. What remains acts on $B$ alone. Apply it, append $G\bar G$, and undo the temporary operation on its range. This proves Eq. (18).

## How the information difference gives a separable state

In [Section 6](output/pdf/volume.pdf#page=11) use consecutive pieces $A,L,E,F,T,C$. Repeated recovery on $L,T$ gives two lists of doubled ends $U_i,V_j$. All pairs have trace error $O(k\xi)$ after $k$ rounds. The central $E,F$ are untouched. By data processing and fact 2,

$$
 I(U^kE:FV^k)-I(E:F)
 \le I(LE:FT)-I(E:F)
 =I(L:FT\mid E)+I(E:T\mid F)\le Kp .
$$

Adding one matched pair at a time gives an extension of some nearby pair with information increase $\Delta\le Kp/k$. [Section 1](output/pdf/volume.pdf#page=2) proves

$$
 \operatorname{dist}_{\rm PPT}(\omega,\operatorname{SEP})\le K\Delta^{1/3}.
$$

The proof uses a single repeated test $G=I+tM$ where $M$ is a PPT effect. On product inputs of two laboratories, conditioning on successes on $j$ earlier pairs leaves mutual information at most $jt$. The indexed receiver estimate bounds the score on a random unused pair. Multiplication gives a log score per pair at most $t(h+K\sqrt t)$, where $h$ is the separable score of $M$.

Conversely, a multivariate trace inequality with $m$ copies of the extension allows the two central memories to be reused. Pinching costs $O(\log m)$ per round at fixed dimension. The initial memory costs $O(m)$ once. Dividing by rounds times copies, then taking these limits in order, gives $\operatorname{Tr}M\omega-h\le\Delta/t+K\sqrt t$. Optimize $t$ and use minimax. No theorem on additivity of entanglement is required.

Taking $k$ exponential in $s$ with a small exponent gives the desired error for PPT measurements. These measurements include marginal tests, so local filters repair the marginals at a square-root cost.

## Fact 3 and the full trace norm

Choose a cut $P:G$ so that $A:G$ and $P:C$ are both well separated. The previous step gives a separable approximation to $\tau_{A,G\bar G}$. The weighted Choi state of the true restriction $G\bar G\to C$ is $\tau_{P\bar P,C}$ in Schmidt coordinates.

Use [pp. 12–13](output/pdf/volume.pdf#page=12). A stationary reset reads an old end and inserts its replacement with a new mirror. Two resets at $P$ retain the first mirror and second old physical register. One at $C$ reads just the physical end. By fact 1 the resets have local approximations. Interchanging their order and shifting the analytic matrix by half a thermal unit bounds its transposed trace norm. Averaging the singular integral before taking its norm gives the signed approximation in Eq. (26).

Normalize the signed comparison and its partial transpose using a common dominating marginal. The resulting signed map agrees with restriction on every extension of the fixed input marginal, and its adjoint takes arbitrary contractions to PPT contractions. Apply it to estimate the error. The actual separable state is obtained by the true partial trace. This proves the full trace bound with exact marginals.

## Extending to $b<1$

The [appendix](output/pdf/volume.pdf#page=14) gives zero distance for $0\le b\le b_0=[2e\,k(4d)^k]^{-1}$ where $k$ is the largest support size. For $b_0\le b\le1$ use the incident strength upper bound $1/\beta$ to invoke the estimate at $b=1$. Reduce the exponent constant by the fixed factor $\max\{1,\log(1+1/b_0)\}$. This gives the single ratio $(b/(1+b))^{cr}$ throughout. The high-temperature cutoff is sufficient and was not optimized.
