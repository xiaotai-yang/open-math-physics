# P01 · Can rare islands control quantum thermalization?

**Open in this repository** · [All problems](../../README.md) · [Contribute](../../CONTRIBUTING.md)

Imagine a large square magnet with most of its bonds removed. A rare square with all its internal bonds intact may remember its orientation for a long time. Is that the right scale for relaxation of the entire sample, even when the other connected pieces have irregular shapes?

## Model and clock

Use an $L\times L$ square with free boundaries, $n=L^2$ spins and Pauli matrices $X,Y,Z$. Retain each nearest-neighbor bond independently with fixed probability $0<p<1/2$. Freeze these indicators $\eta_{ij}$ for the entire evolution.

$$
H=-J\sum_{\langle i,j\rangle}\eta_{ij}Z_iZ_j-h\sum_i X_i .
$$

Take fixed $J,h,\beta>0$, $b=\beta J\ge 1$ and $0<g=h/J<e^{-5b}$. Use the **Metropolis** generator $\mathcal L$ of [Chen, Kastoryano and Gilyén, Eqs. (1.8) and Theorem I.1](https://arxiv.org/pdf/2311.09207v1), including its corresponding coherent correction. Set the Gaussian energy width to $1/\beta$, use $\gamma(\omega)=\exp[-\max(0,\beta\omega+1/2)]$, and supply $X_i/\sqrt{2},Y_i/\sqrt{2},Z_i/\sqrt{2}$ at every site. Keep these strengths fixed as the system grows. Normalizing the total proposal strength to one would change the time scale.

Let $\sigma_\beta=e^{-\beta H}/\operatorname{Tr}(e^{-\beta H})$. Define the worst-case mixing time over density matrices on the full spin system by

$$
T_n=\inf\left\{t\ge0:\sup_\rho \tfrac12\left\|e^{t\mathcal L}(\rho)-\sigma_\beta\right\|_1\le\tfrac14\right\}.
$$

## Conjecture G

Do there exist $0<c<C<\infty$, allowed to depend on the fixed model parameters, such that the following holds over the bond samples?

$$
\Pr\left(e^{c\sqrt{\log n}}\le T_n\le e^{C\sqrt{\log n}}\right)\longrightarrow 1
\qquad (L\to\infty).
$$

All logs are natural. This asks about typical samples. A bound on the average alone would leave the question unresolved.

## Three ways in

1. **Geometry.** For an interior square of side $\ell$ sites, check the candidate isolation probability $p^{2\ell(\ell-1)}(1-p)^{4\ell}$. Place disjoint trials with a buffer and test whether $\ell=\lfloor a\sqrt{\log n}\rfloor$ works for $0<a<(2\log(1/p))^{-1/2}$. Explain what changes if two squares share an outgoing bond.
2. **Slow mode.** On an isolated clean square, seek a relaxation time at least $e^{c'\ell}$ for some $c'>0$. Explain how the chosen observable yields a global trace-distance obstruction under this exact generator.
3. **Upper bound.** For every finite connected nearest-neighbor subgraph $F$ of the square lattice with free boundaries, try to show

$$
\operatorname{gap}(-\mathcal L_F)\ge e^{-K\sqrt{|V(F)|}}
$$

with one $K$ for all shapes and bond patterns at the fixed parameters. Here the gap is the smallest nonzero decay rate on the full operator space. A route via this bound also needs control of the largest random component and of the conversion from component relaxation to global mixing. Show those steps explicitly if claiming the full upper bound.

A calculation for rectangles, a comparison with a different sampler or a finite-size study can be useful. State exactly which part of the argument it covers.
