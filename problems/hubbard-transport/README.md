# P03 · Linear DC resistivity in the disordered Hubbard model

**Open in this repository** · [All problems](../../README.md) · [Contribute](../../CONTRIBUTING.md)

Can one fixed two-dimensional electronic Hamiltonian produce a resistivity that rises linearly from its residual value at arbitrarily low positive temperature? A finite temperature interval can look linear even when the low-temperature limit is different.

## Model

Set the nearest-neighbor hopping scale, $\hbar,k_B,|e|$ and the lattice spacing to one. Use one spinful orbital per site on the square torus $\Lambda_L=(\mathbb Z/L\mathbb Z)^2$. Count each undirected bond once, using

$$
\mathcal D_1=\{(1,0),(0,1)\},\quad
\mathcal D_2=\{(1,1),(1,-1)\},\quad
\mathcal D=\mathcal D_1\cup\mathcal D_2.
$$

Draw independent symmetric random signs $\xi_{r,d}$ on axial bonds and $\zeta_r$ on sites, once on the infinite lattice. Restrict these labels to each box and periodize. Use $t_{r,d}=1+W_t\xi_{r,d}$ on $\mathcal D_1$, $t_{r,d}=t'$ on $\mathcal D_2$ and $U_r=U+W_U\zeta_r$. Fix

$$
t'\in\mathbb R,\quad U>0,\quad 0\le W_t<1,\quad 0\le W_U<U,\quad W_t+W_U>0,\quad 0<n<2.
$$

Let $B_{rds}=c^\dagger_{r+d,s}c_{r,s}$, where $s$ runs over both spin species. With a uniform phase $A$ per unit displacement in the $x$ direction, use

$$
H_L(A)=-\sum_{r,d,s}t_{r,d}
\left(e^{iAd_x}B_{rds}+e^{-iAd_x}B_{rds}^\dagger\right)
+\sum_r U_r n_{r,\uparrow}n_{r,\downarrow}.
$$

Here $d$ ranges over $\mathcal D$. Use the signed displacement $d_x$ even across a periodic seam. Both diagonals carry the phase. Use the canonical Gibbs state of $H=H_L(0)$ at temperature $T$ with $N_\uparrow=N_\downarrow=\lfloor nL^2/2\rfloor$. There is no external bath or projection onto a normal phase.

## Response and order of limits

Define $J=-\partial_A H_L(0)$ and $K=\partial_A^2H_L(0)$, with derivatives evaluated at zero. Set $J(s)=e^{iHs}Je^{-iHs}$. For $\eta>0$ use the Abel-regularized response

$$
\sigma_L(i\eta,T)=\frac{1}{\eta L^2}\left(
\langle K\rangle-i\int_0^\infty e^{-\eta s}\langle[J(s),J]\rangle\,ds\right).
$$

$$
\sigma_{\rm dc}(T)=\lim_{\eta\downarrow0}\lim_{L\to\infty}\sigma_L(i\eta,T),
\qquad \rho_{\rm dc}(T)=1/\sigma_{\rm dc}(T).
$$

Retain the full zero-frequency response including any Drude weight. Take $T\downarrow0$ last with the same density, couplings and disorder law.

## What counts as a solution?

Find **one fixed tuple** $(t',U,n,W_t,W_U)$ and deterministic $T_0>0$ such that on a single event of probability one, for every $0<T<T_0$, the thermodynamic response exists for every $\eta>0$ and the DC limit exists, is nonrandom, finite and strictly positive. Require a finite residual value $\rho_0=\lim_{T\downarrow0}\rho_{\rm dc}(T)\ge0$.

| Level | Additional target |
| --- | --- |
| I · Up to logarithms | With $\ell_T=1+\log(T_0/T)$, prove $cT\ell_T^{-p}\le\rho_{\rm dc}(T)-\rho_0\le CT\ell_T^p$ for fixed $0<c\le C<\infty$ and $0\le p<\infty$. |
| II · Linear bounds | Establish Level I with $p=0$. |
| III · Limiting slope | Prove $\rho_{\rm dc}(T)=\rho_0+A_*T+o(T)$ with a deterministic $0<A_*<\infty$. |

Level III is the physical target. Level I is a useful first milestone. Excluding a single tuple only eliminates that candidate.

## Starting points

1. Differentiate both hopping terms to recover $J$ and $K$. In the clean band check the velocity $v_x(k)=2\sin k_x+4t'\sin k_x\cos k_y$. Try setting $t'=0$ as a control.
2. Start with random repulsion alone, $W_t=0$ and $0<W_U<U$. Explain which parts of a fixed positive-frequency estimate survive as $\eta$ shrinks.
3. For a proposed witness, identify how the calculation handles a zero-frequency atom or insulating behavior. State every exchange of limits and the bound that justifies it.

A joint weak-coupling limit, a single-particle lifetime or a fit on a finite temperature window can motivate a candidate. Each leaves the fixed-parameter DC question to be checked separately.
