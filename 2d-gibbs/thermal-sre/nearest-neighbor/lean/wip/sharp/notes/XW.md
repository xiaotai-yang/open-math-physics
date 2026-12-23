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

## STATE AT THE PAUSE (23 Dec 13:45, pause asked for by the user)
**IN SHORT: for this task NOTHING is written or proved in Lean. There is no file Program*.lean. All of A, B, C above and all of this section is PAPER ONLY.** The short summary for
the coordinator with the split among helpers was NOT sent, and no helper was asked for anything. Files of my two earlier tasks are finished (table at the end).

### D. The design decided on (refines B; where it differs from B, this section counts)
D1 NO WORD ALGEBRA (replaces B1). A formal parameter t : C counts the tokens: everything is a function A : C -> Word R M -> 𝒜, 𝒜 a C-algebra (later Op (Site L) q). A token step is
   diag (if P κ then t • X else 1). The physical operator is A at t = 1/8, tokens get the weight 8. The coefficients of A in t need no mass bound: for |t| <= 1 all steps are
   contractions, so |A_n| <= alpha (Cauchy), and the part with more than n tokens is <= 2 alpha 8^-n.
D2 CALCULUS. R = cells (Fintype), letters Fin M, M = q^m. Step = reg (g : Op R M) | tok (P : Word R M -> Prop) (X : 𝒜); Ok: reads and writes <= s cells, |g| <= 1, X in a class of tokens.
     Prog s 𝒳 W N A := exists l : List Step, length <= N, all Ok, all steps write only in W, and for all t and all κ, κ' blank on W:  (product of l at t) κ κ' = if κ = κ' then A t κ else 0.
   The value A t κ may depend on the cells outside W (context), so controlled blocks need no extra notion. Rules (each a few lines on paper): one; mono in s, N, W; factor f κ, |f| <= 1;
   token; product with reuse (blank tests on the cells of W between the factors); fill (c not in W, ϖ >= 0, sum_k ϖ κ k <= 1, gives sum_k ϖ κ k • A t (κ[c := k]), +2 steps); guarded fill
   (weights that read a cell found by a loop: label of the parent); control by P; finite sums over compile-time indices (fill + control + product); adjoint.
   CHAIN RULE: cells c_1..c_n, symbols, states, transition weights depending on the position; value functions = exact sums over all continuations; scale = exact total weight of all chains.
D3 COMPILE-TIME DATA. In T3 a time exp(polylog L) is allowed (log L <= m^a0 / c0), so tokens may be dense contractions on balls of radius polylog L, and for a leg the data
   (sign, k, ord, S_0..S_k, number of insertions μ) are compile-time: S_i = sum of (1 + order) over the events of the interval i, S_i <= Smax ~ L^2/(log L)^p. This removes headers, bars and guesses.
   At run time interval i has S_i cells: an event as long as the remaining sum is > 0, then idle cells. Consequence: the depth in B6 becomes C^((r+1)^2) exp((1 + log L)^C) instead of L^C.
D4 LEGS WITHOUT LISTS. D_S(X) = sum over the words c of one interval with S(c) = S of simplexWeight c • driftWord c X satisfies D_0 = id, D_S(X) = (1/S) sum_{e, 1+m_e <= S} D_{S-1-m_e}([e, X]) (the event
   applied first is the last in time). A truncated leg is D_{S_k} F ... D_{S_1} F D_{S_0} (core), F = fconj. The cells of D3 follow this recursion one by one.
   Tail: |legCoef| is homogeneous in the step a of degree ord + sum S_i, so the part with degree > Smax is <= e^-Smax times the bound at the step e a; k > Kmax: `stepLeg_weight_le` with k₀.
D5 PARENTS AND MARKS. Pointer = ordinal among the residual events (0 = root); label of the event by a guarded fill from the parent (factor J). Test: canonical = first eligible ordinal. Kinds R, P, P*
   (P* = last mark = first far event). For fixed events and labels let a_e := can(e*) at e = e*, and downwards a_e := can(e) if a_{e+1} = e, else a_{e+1}. Then
   sum over the marks from e on with last mark j = [a_e = j] by a one-line induction, so the marks contribute exactly [all linked] [a far event exists]. No sets, no uniqueness proof.
D6 WEIGHTS. For a skeleton with n residual events: sum over marks (>= n0) and pointers <= 2^n n!/n0!. Skeletons with n residual events weigh ((k+1) x)^n/n! e^((k+1) i) (x, i = weight of a residual
   event, of an insertion; `hasSum_words_majorant`, `hasSum_pi_prod`). Together (1/n0!) sum_{n >= n0} (2 (k+1) x)^n e^((k+1) i). No Chernoff bound. Choose B ~ (1+b)(1+log L), so that Kmax i <= 1/8.
D7 PARAMETERS: p about 8, then kS >= p or so (one needs L^2 x log L <= Smax/4 for the tail with all labels), a = (log L)^-2, Kmax a = log (C L^3). Constants depend on kS. No circularity seen.

### E. Not checked, or only plausible
E1 `reach` commutes with unions: read off from the definition of `grow`, not proved. E2 the exact names in IntervalDyson.lean for the Dyson series of `prop` with (l.map A).prod (I did not find
`hasSum_rightDyson`). E3 the hosting statement below was never compiled or tested on small cases. E4 the constants of D7. E5 whether SER's Frame/Impl generalizes from low weight to
"both compressions are blank on their places" (from reading the statements it should: `switch` and `implB` seem to use low weight only for this).

### F. OPEN, in this order. NEXT CONCRETE STEP = F1
F1 GibbsDepth/Program.lean: definitions Step, Step.mat, Ok, Prog of D2 and the rules; first the definitions and these three statements with sorry, compile, then prove the rules.
   (H) HOSTING: Prog on W = all cells for α⁻¹ • A t, α <= 9/8, |A(1/8) - 1| <= 1/8, tokens in balls of radius ρ, n (2ρ+1)^2 <= c L^2, n < q^m, m (#R + C) + C log N <= c L^2, ψ = gprod ls.flatten |w> a branch
       with the conditions of `circuitState_of_branch`  ==>  exists χ, vnorm (χ - A(1/8) ψ) <= 4 * 8^-n vnorm ψ and CircuitState (C^((r+1)^2) (N+1)^C C^((ρ+1)^2 + m) L^C) χ.
   (T) THERMAL PROGRAM: for log G.s >= K0 (1+βJ), G.s <= x, C (1+log L)^C <= x there is such a Prog with |A(1/8) - T_x| <= exp(-L^2/(1+log L)^p), ρ, m, log N <= polylog L, #R <= L^2/polylog L.
   (F) FINAL = B6 with the depth of D3, from (H) and (T).
F2 chain rule and guarded fill. F3 legs (D4, D5, geometry with `legInv_event`, `legInv_fconj`, `legOp_congr`). F4 weights (D6). F5 program of a leg. F6 bins, steps, gates, product, errors.
Suggested split (not agreed with anybody): (H) to SER; bins, steps and gates of F6 to SUZ once the interface of a leg block is fixed; the rest ITR.

### G. FILES I OWN
GibbsDepth/ScaleIterationAux.lean (395 lines), GibbsDepth/ScaleIteration.lean (366), GibbsDepth/WeakGroups.lean (529): finished, 0 sorry, imported in GibbsDepth.lean, standard axioms (checked when finished).
GibbsDepth/Program*.lean: do not exist. sharp/ITR.md: final notes of tasks 1 and 2. sharp/XW.md: this file. sharp/itr/check.lean, check2.lean, sigs.py: axiom checks and a script that prints statements.
