# XW (ITR): critical check of XWORDS.md, and a simpler design for the serial consumer T3 (23 Dec). PAPER ONLY where nothing else is said.

## A. RESULT OF THE CHECK (the questions of the coordinator)
A1 CANCELLATIONS: exact. Best definition of ELIGIBLE: through the cones of LegWords, not through distances. In APPLICATION ORDER (partial interval, then the full
   intervals; inside an interval the LATEST event first, as in `ivBound`): root eligible for e iff cone(supp y_e) meets reach^(i_e+1) Z; a residual event e' < e iff cone(supp y_e)
   meets reach^(i_e - i_e' + 1)(supp y_e'). `grow`, hence `reach`, commutes with unions, so `legBound != none` IFF every residual event has an eligible parent. Insertions need
   no parent and are never parents. Distances <= F r0 (i_e - i_e' + c0) are only a consequence (`reach_subset`). The conditions do not see the sides, so whole side fibres are kept.
   CANONICAL PARENT = first eligible one: exactly one per residual event of a linked leg. Better than a bijection: put the ABSOLUTE label y_e AND par_e into the key; then
   sum over all par of prod_e [par_e = can_e(y)] = prod_e [e is linked], for every fixed y. The identity is one line.
   PATH = canonical ancestors of the first far event e*. Unique for every leg that has a far event; legs without one give A_new = A_old (`legOp_old_eq_new`). Exact.
A2 WEIGHTS: right, with changes. (a) The factor of the atoms is e^(C b r), not e^(C Delta^2 r): with B = C(1+b) bins the weight of ONE step is <= e^(C |P|), C absolute (insertions
   have rate <= 1 per unit time, the kernel e^(-(2/5) e^t) absorbs them). (b) So "log l >= K0 (1+b)^2" and "K0 (1+b)^3 <= Lam" are NOT needed: log s >= K0 (1+b) is enough, also for
   C b a << 1, since a = (log L)^-2 and b <= (log L)/K0. (c) n0! against e^(C b r): fine, n0 >= c r, log r >= log s >= K0 (1+b). (d) The geometric law of the displacements of PATH
   events is NOT needed: a uniform label in the J-ball costs J = polylog per event, and eps1 = Lam^(-C1) pays for it. (e) Without PATH marks the block has only the scale
   Lam^(-C1 c r): the marks are really needed (for log L < e^(C b)). (f) binomials: harmless, <= 2^n. (g) condition used: r >= C (log L)^C (else no n0 >= c r).
A3 LAW OF THE KEY: true but unpleasant as written. The pointers of section 4 can point to LATER tokens (labels are not sorted), "previous PATH event in time order" needs a sort, and
   N^n/n!, prod n_s! kappa_s/n_A! must be written as products of table numbers <= 1. All of this comes from Lemma A (unsorted labels). It is avoidable:
   events directly behind their atom, sorted by interval; pointers only inside the atom (cost n! / prod n_i! <= (k+1)^n, paid by eps1); atoms listed bin by bin with NEXT tokens
   (a gate has <= C b r B bins, affordable). Then Lemma A is not needed at all. This is my proposal for T2x too.
A4 REUSE: `hasSum_stepGen_legs`, `legOp_eq_zero`, `legOp_congr`, `legOp_old_eq_new`, `legBound_subset_thicken`, `prop_one_eq_bins`, `binFamily`, `stepGen_shift`, `hasSum_rightDyson`
   (plain Dyson series over all legs, no main legs), `prod_range_sub_prod_range`, `corr_op_sub_one`, `sum_cone_le`. Not needed: main legs, G-letters, records.

## B. SIMPLER DESIGN FOR T3: NESTED REGISTER PROGRAMS INSTEAD OF ONE GLOBAL KEY
Reason: in T3 time is free (poly(L)), so gates, bins and atoms can be LOOPS, and registers can be tested and used again. Only one leg at a time needs a key. No gate addresses, no
absolute records, no sorting, no circuits for a classical map Phi (X-2 disappears), no program law in the executor (X-3 becomes one hosting theorem).
B1 WORD ALGEBRA. Token = local operator on a region of the torus. Words = MonoidAlgebra C (FreeMonoid Token). eval : Words -> operators. mass_th x = sum |x_l| th^(length l).
B2 REGISTER PROGRAM over registers R: a list of steps, each a matrix over Words indexed by the words of R: (few) a contraction on <= s letters; (test) blank test of a set, under
   a condition that reads <= s letters; (tok) diagonal: a token if a condition on <= s letters holds, else 1. PROGRAM BLOCK of x at the scale al: the (0,0) entry of the product is
   al^-1 x. Rules: products reuse the registers (a test between the factors, scales multiply); LCU with a key (prepare, controlled blocks, unprepare); preparation of the law
   of any finite chain of weights, exactly normalized (scale = total weight). No circuits occur in these rules, only small matrices.
B3 HOSTING (once and for all): a program block of the th-boosted words of X at a scale <= 9/8, with |R| <= kappa L^2 and <= poly(L) steps, applied to a branch vector psi:
   CircuitState D (eval (X cut at c_max tokens) psi), EXACTLY. A counter register counts the tokens (start 0, final functional ~ th^-n, loss (1 - th^-2)^(-1/2)); after c tokens
   every slice of the state is O psi with O on <= S0 c sites, so Lemma 41 (exact, prefix = the branch) keeps one of two boxes compressible. Generalizes SER's Frame / Impl / reuseTree.
B4 LEG: the only place with a key. Cells (i, rho), i <= Kmax, rho <= c_max: kind (residual, PATH, insertion), par, y (absolute), m, side. Weights: 1/rho, par free. Total weight:
   ordinary legs <= C |P|; marked legs (>= n0 PATH events) <= C |P| (C Kmax J eps1)^n0 / n0! .
B5 BIN = chain LCU over the running sum of the simplex weight; marked bin: chain with a flag before/after. STEP, N, N^-1: products. GATE: LCU over the marked bin.
   Scale of b_g <= e^(C b r) (1/n0!) <= e^(-c r log r). All gates: prod (1 + scale) <= 1 + 1/L.
B6 RESULT, free of E and of the temperature (except log s >= K0 (1+b)):
   T_x = product of all corrections with r >= x, x >= C (log L)^C, psi = gprod ls |w> a branch with the conditions of WeakGroups. Then there is phi with
   CircuitState (C^((r+1)^2) L^C) phi  and  |phi - T_x psi| <= exp(-L^2/(1 + log L)^p) |psi| .
   With `circuitSum_of_branchSum` (or per branch) this is all of T3, for every E <= L^2/(1+log L)^p', E >= L^c0.
Registers: (Kmax+1) c_max cells of C log L letters; sites: c_max S0, S0 = polylog; both <= kappa L^2 for c_max = L^2/(log L)^p. Checked: loops poly(L), few-letter gates cost L^C.

## C. PLAN (files Program*.lean)
W1 Program.lean: words, steps, program blocks, the rules (product, LCU, chain law).            [ITR]
W2 ProgramLegs.lean: legs as sums over cells with parents and PATH marks, exact identity.       [ITR]
W3 ProgramWeights.lean: total weights of ordinary and marked legs.                              [ITR]
W4 ProgramThermal.lean: programs of legs, bins, gates, the product; the words X, scale <= 9/8, error.  [ITR; bins/gates could go to SUZ]
H  ProgramHosting.lean: B3.  Independent of everything else; SER has all tools (Frame, Impl, switch, reuseTree, exists_step).  [suggestion: SER]
T2x (parallel) needs a global stream; it can reuse W2, W3 and the grammar of A3.
