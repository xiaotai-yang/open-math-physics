# GRD: graded blocks and graded transport (C1b). Notes, 23 Dec

Files (mine): GibbsDepth/GradedBlocks.lean, GibbsDepth/GradedTransport.lean, GibbsDepth/GradedTransportAux.lean (to come).
STATUS 14:50 UTC (report sent to the coordinator). GradedBlocks.lean PROVED (0 sorry, 882 lines). GradedTransport.lean
  (170 lines, 0 sorry, STABLE: definitions + `GradedTransportStatement` only; imported by PatchVisit*.lean). GradedTransportAux.lean
  (1485 lines, 0 sorry): exact power-series algebra of the transport and `graded_identity` (part (a) in power-series form, with
  the level parameters as hypotheses). NOT PROVED: GradedTransportStatement (see 'Remaining' R1-R4).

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

## GradedTransport.lean: `GradedTransportStatement (q) [NeZero q] : Prop` (def, compiles, 0 sorry; FINAL FORM 14:00)
2 <= q -> forall C c, 1 <= C -> 0 < c -> exists X0 a lam K, 0 < a /\ 0 < lam /\ forall {V ... a0}, hypotheses -> exists N Omegac Cc A _ S b W, ...
Hypotheses: those of `transport` + 1 <= F, gate blocks HasBlock (F*T) T (gateBound c X (len e)) (restrict supp (g_e - 1)), storage sites U
 (near D (X/8) or outside near D X), |c0 - P|, |tau' - P| <= X^(-20) off U, tau' = nextCenter m c0 sigma a0, c0 Hermitian with trace 1,
 0 < sigma <= 1, log(1/sigma) <= X^(1/10), 0 < sigma' <= X^(-20) sigma, X^3 <= q^m <= X^5.
Conclusions (in this order):
 (a) Omegac z n Hermitian, on I; Tr_I(Omega_t(z) F_t) - Tr_I(xi_t(z) F_-,t) = evalP N' R t with R n = 0 for n < floor(a X);
 (b) S alpha in I, disjoint from U, |S| <= X^(1/2), b >= 0, sum e^(X^(1/8)|S|) b <= X^(-10),
     W alpha z Hermitian on S alpha with norm <= b alpha, Omega_1(z) = xi_1(z) + sum W alpha z * prodDens (I \ S alpha) xi_1(z);
 (c) sum_w plaw(w) C_t(z,w) gdens(oldOne, w, t) = Omega_t(z) for all complex t, C_t = evalP N (Cc z w);
 (c') star (Cc z w n) = Cc z w n;
 (c'') coeff n of C(z, .) = sum_i f_i with f_i depending on w only on Tl i, |Tl i| <= n + X^(3/4), Tl i off U;
 (e) Cc z w 0 = 1;
 (d) for all complex |t| <= X^lam: HasBlock (F * (K (X+T+1)^K)) (K (X+T+1)^K) (1/100) (diagonal of C_t - 1 on the label registers
     Word ((I x Fin 2) (+) (I x Fin 2)) q, `lab` reads two spins per site).
Users: CHG/PV (CircuitVisits.PatchVisitStatement), PAR (exact average), VIS (cost format).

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

## State at 14:05 UTC (all in GradedTransportAux.lean, 0 sorry, axioms propext/choice/Quot.sound)
Power series S = (Op V q)[[X]]. Main names (namespace GibbsDepth.GradedTransport):
* pt, SSupp, pt_mul_left/right, pt_erase_pt; avg, step, psi; psi_step (exact); SiteData (structure of hypotheses);
  sweep, sweeps, psi_sweeps, sweeps_trivBelow (n sweeps clear Q mod t^n).
* ZeroBelow, EqBelow (+ psi, mul, adj), trunc/lo/hi, ball dep r, DepBound dep A b;
  depBound_step/sweep/sweeps (centre bound: b n >= r + R(n - m)), depBound_step_travel/.../depBound_lev_travel
  (travel bound: b i + R d <= b (i + d) -> kept everywhere; used to show that terms of low degree are SCALARS),
  supportedOn_coeff_lev (lev (j+1) is supported on (Q (j+1))^c), Reach (K_x within dep x + R d in degree d).
* lev, kept, psi_kept, bnd, depBound_lev, supportedOn_coeff_kept (support of kept in ball(max(b0 n, r N + R n))),
  coeff_kept_eq_zero (kept is a polynomial of degree < n0 if theta 0 < n0),
  transport_identity: EqBelow n0 (pt I (Fm * Xi)) (pt I (F * (1 + kept ... (Fi * Fm - 1) N) * Xi)).
* Graded gates: gS (1 + monomial (dg e) (g_e - 1)), gpS, giS, sinv (two-sided inverse, SSupp.sinv), rS (ratio F' F^-1),
  sSupp_step/inner/outer/rS (graded cone lemma), eqBelow_rS_filter (coefficient d sees only gates of degree <= d),
  gramS, gramInvS, gramS_mul_gramInvS, gramInvS_mul_gramS (= adj rS), sSupp_gramS_miss,
  supportedOn_coeff_one_sub / _sub_one, WeakList.supportedOn_coeff_ratio (reach 2 C max(X^(1/8), w d) via WeakList.cone_subset).

## Remaining (exact list; nothing of GradedTransportStatement is discharged yet)
R1 (a) for the concrete objects (technical, ~500 lines): dg = deg X len (>= 1 by len_pos), F = gramS l, Fi = gramInvS l,
   Fx x = gramS (l.filter (x not in supp)), Fm = gramS (l.filter (not mark)); one-site series xi x with coefficients
   prodDens {x} (coefficient of newOne / 1/q), Xi = list product over I.toList (factors commute: SSupp.comm),
   SiteData.split by List.Perm.prod_eq'; tr needs ptrace {x} (prodDens {x} c) = trace (c x) * 1 (trace tau' = 1 from
   nextCenter, trace simplex = 0); depth dep y = min_{d in D} dist d y (D empty: X + 1); Reach from
   WeakList.supportedOn_coeff_ratio with w d = max (ceil X^(1/8)) d; A0 = Fi Fm - 1 has DepBound 3 C max(X^(1/8), w d)
   (Sourced with Z = near D (C w d)); levels r j = X/4 + j w, w = 4C(ceil X^(1/8) + 1), theta j = j * ceil X^(1/8),
   N = ceil(n0 / ceil X^(1/8)), Q j = I.filter (dep < r j), n0 = floor(a X), a = 1/(22 C): supports of kept below n0 in
   ball X subset near D X subset I; Omega = (Omega' + adj Omega')/2, Omega' = (1 + kept) Xi; cyclicity (ptrace_mul_comm);
   evaluation at t of polynomials (eval multiplicative: Polynomial.eval2_mul_noncomm with the scalar t).
R2 (b) history decomposition at t = 1 (~1000 lines): kept terms of level j, localized to the shell [r_j, r_j + w)
   by expect over its complement (sum unchanged since the coefficient is supported there: supportedOn_coeff_lev and
   the centre bound; contraction), contain only K-pieces of level j (total degree <= kappa' < X^(1/8): short gates
   only), so |S| <= kappa' * C (1 + 2C X^(1/8))^2 <= X^(1/2). Pieces of earlier levels never reach shell j
   (2 C l <= (j - j'') w for a <= 1/2). Travel lemma: non-scalar kept terms have degree >= c X^(7/8), so their weight
   X^(-c' n) beats e^(X^(1/8) |S|) and the number of histories. Needs NORM bounds of the coefficients of the graded
   ratios (Cauchy-type estimates from the gate sizes) and of the sweep terms.
R3 (c), (c'), (c''), (e) coordinates (~600 lines): one-site graded duals D_w(M, t) = d_w((M - (1 - t^2) Tr(M) P)/t^2)
   from the ungraded duals d_w of LocalReplacementAux (sum_w law(w) d_w(N) = Tr N); tensor products over the sites
   off U; poles t^(-2|S|) are cancelled because non-scalar terms on S have degree >= c X^(7/8) >= 2|S| + 1;
   real parts for (c'); (c'') from the decomposition of R2 at every degree (each term depends on w only on S plus
   at most n sites of the product part); (e) from B = O(t).
R4 (d) blocks of C_t - 1 for |t| <= X^lam (~1000 lines): circuits along the sweep histories with the counter of
   GradedBlocks (column picture, degree projections low_mul_gr, evaluation evalT/evalT_sub), dual weightings with a
   second counter, depth F * poly and work poly (CHG's format).
Dependencies: R1 independent; R3 needs the decomposition of R2 at every degree (can be developed against an interface:
   coeff n B = sum of terms W supported on S with |S| <= X^(1/2), scalars below degree c X^(7/8)); R4 needs R2, R3.

## 14:45 UTC: R1 in power-series form DONE; FILE LAYOUT (requested by PV)
GradedTransport.lean = definitions + GradedTransportStatement ONLY (stable; imported by PatchVisit*.lean). All proofs are in
GradedTransportAux.lean, which imports GradedTransport.lean.
`GradedTransport.graded_identity` (Aux, 0 sorry, standard axioms): for a WeakList, degrees dg >= 1, length bound
w d >= 1 monotone (len e <= w d when dg e <= d), marked gates near D, near D X subset I, one-site coefficient matrices oc x n
(Hermitian, traces 1, 0, 0, ...), levels theta (theta 0 = 0), r monotone, N with n0 <= theta N + 1, and
hbig: for n < n0, C w n + 2C max(X^(1/8), w n) <= X and r N + 2C max(X^(1/8), w n) <= X:
  exists Omega, SSupp I Omega, all coefficients Hermitian, EqBelow n0 (pt I (Omega * gramS l)) (pt I (Xi * gramS (l.filter (not mark)))),
  Xi = prodS (siteS x (oc x)) over I.toList. (Omega = (1/2)(Omega' + adj Omega'), Omega' = (1 + kept ...) * Xi.)
Still missing for conjunct (a) of the statement: the numeric choice (w d = max(ceil X^(1/8), d), theta j = j ceil X^(1/8),
r j = X/4 + j 4C(ceil X^(1/8) + 1), N = n0 / ceil X^(1/8) + 1, n0 = floor(X/(40C)), X >= X0) and the evaluation at complex t
(polynomials: gramT = value of gramS, gdens = value of prodS, evalP of the coefficients).

## For the coordinator (14:10 UTC)
GradedTransportStatement is NOT proved; the remaining work is R1-R4 above (estimate ~3000 lines). GRD now works on R1 (concrete (a)),
then R2. R3 (coordinates in the graded old basis, against the interface "coeff n B = sum of terms on small S, scalars below degree
c X^(7/8)") is independent and could go to another helper (COD knows the frames/duals); R4 (blocks) needs R2 and R3.
