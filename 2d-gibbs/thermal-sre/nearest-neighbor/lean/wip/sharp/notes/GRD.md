# GRD: graded blocks and graded transport (C1b). Notes, 23 Dec

Files (mine): GibbsDepth/GradedBlocks.lean, GibbsDepth/GradedTransport.lean, GibbsDepth/GradedTransportAux.lean (to come).
STATUS 13:15 UTC: GradedBlocks.lean PROVED (0 sorry). GradedTransport.lean: `GradedTransportStatement` is a def (Prop, 0 sorry), with CHG's
  changes (depth F*T / work T, (c') real coefficients, (c'') few labels, c0 Hermitian). GradedTransportAux.lean (0 sorry): P1, P2, P4, P5 core.

## Design (agreed with CHG and COD, 12:30)
* Grading (CHG's final version): gates g_e(t) = 1 + t^(d_e) (g_e - 1), d_e = 1 short (length < X^(1/8)), = length long.
  Non-storage site with pure letter P = |v_x><v_x|: OLD basis P + t^2 (c0 - P + sigma H_w), NEW density P + t^2 (tau' - P) + t^3 sigma' H_z.
  Storage sites U: 1/q, no t, no labels. Then corr_x = sigma' coord_w(H_z)/labelLaw is t-independent and the product part of the coordinates
  is prod_x (1 + t corr_x) (COD's fix A: one more power of t for the new spread).
* Transport, LEFT version: Psi(A) = Tr_I(F A xi), E'_x A = Tr_x(A xi_x), K'_x = 1 - F^-1 F_xbar (gates not meeting x), step
  A -> E'_x A + K'_x (A - E'_x A) keeps Psi. A_0 = F^-1 F_- - 1. (The new factor stands on the LEFT, i.e. acts after A, so a counter projection
  placed after the circuit of A tests the degree of A only.) Omega := hermPart((1 + B) xi), and Tr_I(Omega F) = Tr_I(F Omega) since Omega is on I.
* Clearing of the depths < r modulo t^n0: n0 sweeps over these sites (one sweep raises the order of triviality by one), or the CLOSED FORM
  Cl_r(A) = P(F)^-1 P(F A), P = Tr_{depth<r}( . xi): it is the unique cleared A' with A' - A in span{D_x(C)}, because P(A' F) = A' P(F) for cleared A'.
* Stopping by degree (CHG): levels r_j = X/4 + j w, w = 2C X^(1/8); A_j = Cl_{r_j}(cont_{j-1} A_{j-1}); kept part = degrees <= theta_j = kappa' j,
  kappa' = a X^(1/8); B = sum_j kept_j. Everything of degree < n0 = a X is kept somewhere.
* Proof of the small supports WITHOUT histories in the circuit: per coefficient, K'_x of gate degree d lives within C max(X^(1/8), d) of x, centres in
  Q_r => kept coefficients of level j live in the shell [r_j, r_j + w); the sweep terms, localized to that shell by a partial expectation (sum
  unchanged, contraction), contain < kappa' short balls => |S| <= kappa' C X^(1/4) = a C X^(3/8). Nonempty kept terms have degree >= c X^(7/8)
  (travel), which pays e^(X^(1/8)|S|) and the poles t^(-2|S|) of the graded old dual functionals (so C_t is a polynomial).
* Circuits: column picture (counter starts at 0); degree projections = projections of the counter (scale one); dual weighting at each site
  = c_x E + R_x, the uses of R_x counted by a second counter with a small weight mu (the poles t^(-2) are shifts DOWN of the degree counter, they never
  underflow on nonzero terms); evaluation at t = vector element on the counters; the low part (degree < c X^(7/8)) of B is a scalar.

## GradedBlocks.lean (PROVED, 0 sorry; namespace GibbsDepth.Graded, block rules in GibbsDepth.HasBlock for dot notation)
Rules: hasBlock_shift_pow, freeDepth_rev, HasBlock.gr_C, gr_mul (Cauchy product: scale a a', depth d1+d2, work w1+w2), gr_add, gr_sub,
gr_pow, gr_adj (gr (star tau) k (adj phi) = R (gr tau k phi)^H R: depth 2 synthDepth q k + d), gr_X_pow_mul (t^n: scale |tau|^n a),
gr_monomial, gr_powerSum (|c_i| <= r^-i, a <= r/2 => scale 2), gr_powerSum_poly (polynomial cost, constants depend on q only),
coeff_pow_eq_zero, coeff_powerSum_stable (no constant term: coefficients below n0 do not depend on the number n >= n0 of terms),
one_add_mul_geom / coeff_one_add_mul_geom (Neumann series exact below n), evalTail, evalT, evalT_sub, sum_roots_pow, hasBlock_of_vanishing.
NOT done: the exact identity of the inverse-square-root coefficients (only the general series lemma with |c_i| <= 1).
gr tau k phi = sum_{n < q^k} tau^n coeff_n(phi) (x) S^n on V (+) Fin k (S truncated shift, S^(q^k) = 0), phi : (Op V q)[[X]].
gr_mul / grHom (ring hom), gr_C, gr_X, gr_congr, adj + gr_adj (reversal of the counter), low_mul_gr (degree projection in the column of 0),
HasBlock.gr_C, HasBlock.gr_monomial, HasBlock.evalT (|t| <= |tau|/2: value at t at scale 2a),
HasBlock.evalT_sub (MAIN PRINCIPLE: phi, psi agree below n0 => difference of values at scale 2(a+a')(|t|/|tau|)^n0),
hasBlock_of_vanishing (pointwise version by roots of unity: values at rho*omega^j with blocks at scale s => P(1) at scale 2 s rho^(-n0)).

## GradedTransport.lean: `graded_transport` (statement compiles)
For the data of `transport` + exact blocks HasBlock T T (gateBound c X (len e)) (restrict supp (g_e - 1)), storage sites U off the rim, old basis /
new densities as above (tau' = nextCenter, |c0 - P|, |tau' - P| <= X^(-20), sigma' <= X^(-20) sigma, X^3 <= q^m <= X^5, log(1/sigma) <= X^(1/10)):
 exists N, Omegac z n (coefficients), Cc z w n (coordinates), and S alpha, b alpha, W alpha z with
 (a) Omegac z n Hermitian, on I; Tr_I(Omega_t(z) F_t) - Tr_I(xi_t(z) F_-,t) = evalP N' R t with R n = 0 for n < floor(a X);
 (b) S alpha in I, disjoint from U, |S| <= X^(1/2), sum e^(X^(1/8)|S|) b <= X^(-10), Omega_1(z) = xi_1(z) + sum W alpha z * prodDens (I \ S alpha) xi_1(z);
 (c) sum_w plaw(w) C_t(z,w) gdens(oldOne, w, t) = Omega_t(z) for all complex t, C_t = evalP N (Cc z w);
 (d) for all complex |t| <= X^lam: HasBlock (K (X+T+1)^K) (K (X+T+1)^K) (1/100) (diagonal over the label registers of C_t - 1),
     registers Word ((I x Fin 2) (+) (I x Fin 2)) q, `lab` reads two spins per site.

## Proof plan of (a) and state (13:15 UTC)
P1 (done, Aux): cmap, pt Z (coefficientwise ptrace), SSupp, pt_mul_left/right (bimodule), pt_erase_pt.
P2 (done, Aux): avg x xi A = pt {x} (A * xi), step = avg + (1 - Fi*Fx)*(A - avg); psi I F Xi A = pt I (F * A * Xi);
   psi_step (exact), SiteData (F*Fi = 1, Fx trivial at x, const coeff of K = 0, pt {x} xi = 1, xi on {x}, Xi = xi_x * Xi'),
   sweep/sweeps, psi_sweeps, sweeps_trivBelow (n sweeps: coefficients below n trivial on Q).
P4 (done, Aux): ball dep r, DepBound dep A b, depBound_step/sweep/sweeps (b dominates r + R(n - m)), zeroBelow_sweeps.
P5 core (done, Aux): lev (levels: lev (j+1) = trunc n0 (sweeps (L (j+1)) n0 (hi (theta j) (lev j)))), kept N = sum_{j<=N} lo (theta j) (lev j),
   psi_kept: n0 <= theta N + 1 -> EqBelow n0 (psi A0) (psi (kept N)).
TODO for (a): P3 graded gates (1 + X^deg C(b)), power-series inverses (two-sided, supports), F = adj G * G, Fi = Gi * adj Gi, Fx;
   graded cone lemma (SSupp of the ratio in the cone), degree truncation (coefficient d only sees gates of degree <= d) + WeakList.cone_subset;
   level supports (shells), dep = min dist from D; assembly: Omega = hermPart((1 + kept) Xi), cyclicity, evaluation at t of polynomials.
TODO after (a): (b) history decomposition at t = 1 (|S| <= X^(1/2), weights), (c)/(c')/(c'') coordinates in the graded old basis, (d) blocks.
