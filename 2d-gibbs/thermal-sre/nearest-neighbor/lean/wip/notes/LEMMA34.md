# Lemma 34 (an invertible approximation with exact forward and inverse blocks): notes for later

Statement (paper line 5591): D = 1 + B on n spins, B at block scale delta, C_q (n+1)^2 delta <= 1/100. For every N
there is an invertible D' with ||D' - D|| + ||D'^{-1} - D^{-1}|| <= e^{-N}, and both D' and D'^{-1} have exact finite
blocks of bounded scale, with costs polynomial in n, N and the input block cost.

## Why an iteration is only quasi-polynomial

Exact inverses need D' to be a product of factors 1 + N_j with N_j nilpotent of bounded order (inverse a finite
series), scalars, and exact system circuits. In the block calculus a sum of k blocks costs the sum of the k costs,
and every linear piece P_j(F) of a residual F costs one call of the block of F. A splitting of the traceless
matrices into square-zero linear pieces with one-call blocks (pinchings, partial traces, single-site matrix units)
needs Theta(n) pieces: about q^2 n in the paper's splitting (492)-(494); Pauli- or parity-type splittings also need
about 2n pieces (each split only covers the anticommuting half of the remaining space). One quadratic correction
step D_{k+1} = D_k prod_j (1 + P_j(F_k)), F_k = D_k^{-1} M - 1, therefore multiplies the cost by about q^2 n, and
log_2 N steps give (C q^2 n)^(log_2 N) T = N^(O(log n)): quasi-polynomial. Steps of higher order are worse
(the fixed point of the cross terms to order p needs about (q^2 n)^p calls).

## Polynomial routes

(P) The paper's route: the substitution tree Z_b with b ~ N leaves, D' = prod_j (1 + P_j(Z_b)). The sum over the
exponentially many trees has polynomial cost only through a programmable circuit: coherent selection over tree
descriptions (uniform bit strings and edge labels, invalid trees get weight zero), a depth-first traversal that
calls the block of B once per leaf and applies the input/output operations of each linear map P_j around the call
of its child. Each P_j replaces the sites before its own site by halves of maximally entangled pairs, so the
traversal needs a stack of fresh ancillas, one set per depth. Nothing in Blocks.lean / BlockRegisters.lean
supports such programmable circuits yet (HasBlock.choice costs the sum over all register words).

(L) An alternative one-shot route: the exact lexicographic LDU of M = 1 + B, M = Lw D Up (lex order of words,
site 1 most significant).
* Level factorization: Lw = prod_{i=1..n} (1 + N_i), where N_i is block diagonal in the prefix x of length i-1 and
  strictly lowers the letter of site i. So N_i^q = 0 and (1 + N_i)^(-1) = sum_{k<q} (-N_i)^k exactly. Same for Up.
  Proof: block LU at the granularity of prefixes of length i, uniqueness of block LU, and
  Lw^[i] = Lw^[i-1] (1 + N_i) with 1 + N_i = blockdiag_x (block LU factor of the Schur complement S_x).
* Closed form without compounding: (N_i)_{I_{xa}, I_{xb}} = Pi_{xa} B G_Q Pi_{xb} (a > b), where
  Q = Q_{x,b} = {y : y_{<=i} <=_lex (x, b)} and G_Q = (Pi_Q M Pi_Q)^(-1) = Pi_Q sum_k (-B Pi_Q)^k (Neumann series,
  K terms, about K^2 calls of B). The identity part of M drops out because I_{xa} lies outside Q, so the scale is
  O(delta). There are about n q^2 such pieces, each of cost about K^2 (T + n): polynomial.
* Circuits: Q depends on x, and the factor keeps the prefix x, so copy x into a register (adder), apply the
  controlled operation, and uncopy (the final blank projection enforces equal prefixes). The controlled projection
  Pi_{Q_{x,b}} is a sum of orthogonal cylinders [y_{<j} = x_{<j}][y_j < x_j]; its reflection is the product of the
  cylinder reflections, each an adder-conjugated product of at most q^2 word phases (HasBlock.of_phase), so
  Pi_Q = (1 - reflection)/2 has a block at scale 1.
* The diagonal factor D = diag(d(y)), d(y)^(-1) = (G_{Q_y})_{yy} (full-word comparison, scale O(delta)). Write
  log D = c + sum_i h_i with h_i = E_{<i} log D - E_{<=i} log D (normalized partial traces, one call each); exp(h_i)
  is, for fixed later sites, a det-1 diagonal on site i, a product of q-1 factors diag_{(a,a+1)}(t, 1/t), and
  diag(t, 1/t) = (1 + (eps/u) E_{a,a+1}) (1 + u E_{a+1,a}) (1 - (eps/(u t)) E_{a,a+1}) (1 - u t E_{a+1,a}) with
  eps = t - 1 and u = sqrt(sigma): four square-zero factors of scale about sqrt(delta). The total scale is
  O_q(n sqrt(delta)); this is where C_q (n+1)^2 delta <= 1/100 enters.
* Error: D' = (prod (1 + N~_i)) D~ (prod (1 + N~'_i)) with truncated series; the exact LDU identity is needed for the
  perturbation bound.
Estimated size of (P) or (L): 3000 to 5000 lines of Lean. The quasi-polynomial iteration: about 1000 lines, with the
cost changed to C (n + N + T + 1)^(K log(n+2)).
