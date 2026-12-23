# Sharp Theorem 1, second design (23 Dec, from 08:00). Supersedes SHARP.md where they differ.

## Facts established (on paper)
F1. Pure branches of the ensemble at length l0 = (log E)^(1/8) have correlations ~ e^(-d log l0). A circuit of depth D has
    none beyond 2D. So for L >> R the ensemble MUST be changed (codes + circuits up to l2 = E^gamma). Needed only in T1.
F2. For L <= C R (T2, T3) no change of scale is needed: polylog_ensemble at constant precision gives circuits U_z of depth
    <= E^(1/2) with |U_z 0> close to the exact branch; then ONE global update. But the update operator must be near 1 with an
    explicit small expansion.
F3. STAGES.md (exact circuit sums) is impossible for more than one colour (see F1). KnownWord "Limits".
F4. In-place execution of words cannot reach E/log E (SHARP_ALT, O2). Words must be executed in parallel pieces.

## New idea for the executor (replaces Bell-pair routing, Lemma 39)
E1. SPACE CUT BY LABELS. Expand every letter that crosses the boundary of a cell (side Dc = polylog E) in Weyl operators:
    frame gates e^(i a h) cost only e^(2ab) each. Then a word is a TENSOR PRODUCT over cells of cell words. No order between cells.
E2. TIME CUT BY LABELS. A long cell word W = Wk...W1 (each Wi of B letters) = sum over Weyl labels P_i of prod c(i,P_i) * P_k...P_1,
    c(i,P) = tr(P^* Wi)/dim = <Phi| (P^* Wi x 1) |Phi>. So each piece is a SCALAR amplitude on private spins, and the data only
    sees the net Weyl operator, which is computed classically. Cost q^(2 Dc^2) per piece, absorbed if B >> Dc^2/eta.
    => no quantum data is ever moved.
E3. Real numbers: frames for a Hamiltonian rounded to O(log E) bits (rotations by universal angles controlled by digital bits);
    rounding error = rare events with real scalars, applied at the table with multiplicity.

## Executor, refined (23 Dec 09:00)
E4. HEAVY/LIGHT. A cell with few letters (< Btot) runs its word in place. A cell with many letters is cut in time (E2): all its pieces are
    scalars evaluated at separate "stations" (= private copies of a cell); the data cell only applies the net Weyl operator.
E5. NO ROUTING. The classical key is copied to regions of area ~ C|key| (geometric doubling, O(N) depth) and circulates in each region on a
    closed path of width Dc. Every cell and every station reads the whole key as it passes. Time |key|/Dc^0.4 <= eta R for Dc = polylog.
E6. GUESS AND VERIFY. Anything that belongs to a full piece (station assignment, prefix products of labels, digital hardware data of the
    cell) is guessed in the key and checked locally; it costs e^(polylog) per piece, paid by the degree >= B of the piece.
E7. Local rejection = a mark left in an ancilla, so projecting on blank ancillas selects the valid keys.
Unifies T1 / T2 / T3: same executor, parameters S = polylog E (T2, T3) or E^(O(gamma)) (T1).

## Alternative for the words: main blocks + rare events
W1. e^(-iA) = T + sum_(j>m) c_j A^j exactly, T = finite contraction (Lemma 36) of order m: main term dense, scale 1, polylog cost; the rest has
    weight e^(-j log j) and cost j. Same for restoration steps. Then the key contains only rare events (degree >= log^2 E).
W2. Regime T3 needs only blocks with work <= kappa L^2 (nearly linear in E) and any polynomial depth, except for the O(1) corrections with
    r > nu L, whose support is the whole torus.

## Decisions (23 Dec 10:00)
D1. T1 (L >= E^C, the headline regime) = [C1 twice: l0 -> l1 = polylog E -> l2 = E^gamma] + [local updates on tiles of side C R with FAST blocks of M
    and of the kernel phase]. T2 = [C1 once] + one global update. T3 = [exact synthesis at x = poly m] + one global update.
D2. C1 = change of scale with circuits AND with explicit small blocks for the weak gates B* - 1. Trick: GRADING. Put a formal parameter t into all
    small perturbations (g_e = 1 + t^(d_e) b_e, sigma' -> t sigma'). With codes that hide EXACTLY on <= k sites, L_t^* L_t = M_t^* M_t mod t^(a X) as
    power series. If two graded families of blocks agree below degree n0, their difference has a block at the scale e^(-lambda n0) (alpha_A + alpha_B)
    (counter register). So the small block of the Gram difference comes for free.
    Exact hiding: keep the storage sites U maximally mixed, never perturb them, and let the transport always contract sites of U.
D3. Unitaries of C1: ideal W from Lemma 33 with blocks; exact circuits on the lattice by undoing the circuit in a neighbouring patch (blank sites);
    the difference to the ideal gate is a weak LOCAL operator D = 1 + (U_phys W^* - 1) Pi~, and data_repair absorbs it (error e^(-X^p), numerical only).
D4. P1: Suzuki frame, residual events, W0 (expand w P perturbatively: allowed since log x >= C Delta^3), no bins.
D5. Real numbers: frame with H rounded to O(log E) bits; rounding error = rare events.

## Architecture for T1 (23 Dec 11:00)
A1. `two_phases`: an update needs only phases about the OLD and the NEW local kernel projection (PhaseCircuits in LocalUpdates.lean).
    So T1 <= (FP): PhaseCircuits with X1, X2 = O(R), depth O(R), error e^(-aE), for tile-grouped lists. No block of M needed.
A2. Pi = U (1+f) P (1 + P h P)^(-1) P (1+f^*) U^*,  P = |w_I><w_I|, h = f + f^* + f^* f, U exact circuit, f = small words.
A3. EXEC input = "transducer program": n slots of records; registers updated by per-register maps (add c / set c) that depend on the record only;
    each record emits at most one op (position i, data d); op(i,d) = <0| P_i(d) |0> for a small nonuniform circuit P_i ("processor", <= S0 two-wire
    gates, diagonal in d, arbitrary REAL gates allowed); universal scalars |sigma| <= 1 at the slots; every op carries e^(-eta).
A4. Real gates at stations: g = g~ + delta sum_l a_l P_l with g~ in a finite net of U(q^2); real scalars a_l applied at the data cell with multiplicity.
    So no digital requirement on C1 and P1.
A5. PRAM tools (free circuits, polylog depth): scan, bitonic sort, random access read. Region side n_r with n_r^2 >= C |key|; copies by fixed permutations.
A6. Crossing ops: best of m = D/(16 rho) diagonal translates of the mesh, computed from the key; a crossing op is one scalar piece with labels on its ball.
A7. P1 words: ordered products of conjugated letters CL(y, l, s) = (S^s)^* l S^s on a ball of radius rho: word of an atom =
    [left events, times decreasing] P [right events, times increasing]; rule: event j lies in ball(Z, F r0 (K + 2 j)); all others cancel in pairs.
    V_new - V_old = only words with an atom of >= n0 events (locality of words).
A8. C1: no extension lemma. W_phys = Enc_B Enc_A^* with a private message register; Enc = amplification of the column block.
    Exact hiding codes: storage in the CORE of every tile (never perturbed), supports of the transport stay in the rims.

## SIMPLIFICATION (23 Dec 11:40): SPARSE EXPANSIONS (replaces A3, parts of A5 and D4). For T1 (power slack).
S1. Choose the Suzuki order p large (depends on kappa'), so EVERY random event weighs <= E^(-C1). Then every record of a word can carry its full
    context in absolute form (C2 log E digits: factor index, gate (j,Z), part, step, interval, running sums, position). No state machine, no scans,
    no pointers: a key is a list of <= n = Ca E/(C1 log E) = O(R) self-contained records, strictly increasing in a fixed linear order, with
    factors that depend on one record or on two adjacent records. Key size O(E) digits.
S2. Cheap structure is DENSE: a restoration step V_k = V_k^main (one op of scale e^(C Delta), cost polylog, on a ball of radius rho) + rare words.
    A gate g = corr(j,Z) present in the word emits its O(r) main ops through a STATIC relation (records -> ops), found by a join in PRAM.
    Bursts (Dyson order > n0) are cut into records of C log E/loglog E atoms each; each such record weighs E^(-C).
S3. EXEC works region by region: regions of side nr = E^(1/2+kappa); the raw key is broadcast to all regions (O(N) depth: copies at the centre +
    fixed permutations). Inside a region: FREE circuits, budget E^(0.4) layers. Each region executes its own cells only:
    join, sort by (cell, order), light cells (<= B ops) run in place reading op t at step t; heavy cells are cut by Weyl labels into pieces run on
    private registers in the same region. No other communication.
S4. EXEC theorem = (geometry: free circuits on regions + broadcast => mesh depth C N + C nr d_free) + (region executor, pure free circuits).
S5. Groups: G1 top (fast phases => LargeAbove => Theorem 1 for E <= L^c0), G2 C1, G3 P1 (thermal gates as sparse expansions), G4 EXEC,
    G5 the kernel projection as a sparse expansion => PhaseCircuits.

## Status 23 Dec 11:35
Interfaces fixed by FMT (SparseExpansion.lean, ExecStatement.lean, SparseInputs.lean) and TOP (FastInputs.lean). One record = one operation of weight
zeta = E^(-C3); dense operations borrow weight from rare ones (Suzuki order large).
IDEA for T2/T3 (polylog slack) in the SAME format: group ~log E consecutive main steps into one record, and ~log E / loglog E neighbouring residual
events into one record (relative displacements cost O(loglog E) digits each). Then every record has degree >= C log E although the step a = 1/polylog E.
Incomplete groups are paid by the base weight e^(-c r log r), r >= polylog E.

## Design for the small tori (23 Dec 12:20)
POWER SLACK FIRST: E <= L^(2-kappa). Regimes: T1' (C0 R <= L, log E >= m^a0): TOP. T2a (L < C0 R, E <= L^(2-kappa), log E >= m^a0): parallel global
update, depth O(R), R >= cL. T3a (log E < m^a0, L^c0 < E <= L^(2-kappa), L >= m^k0): serial global update, depth poly(E, L) e^(poly m).
Both start from CHG's resolution at l = E^gamma (T3a: start x = poly m, factor F = e^(O(x^2))), M = thermal * weak, Mt = (U X)^* M U X on the word 0.
GLOBAL UPDATE (new, simple): target for `exists_update_approx` (KnownWord.lean) with C := C1 (U X)^*, C1 = Lemma 40 (`blank_sites`) on a box B1, Y = Y1:
  letterProj Y1 0 (W |0>) = alpha^-1 C1 Mt |0>.
  Parallel (T2a): key prepared in the box B2 (all of the torus is blank at the start). Stage A: regions that avoid B2, blanks in B2. Then C1 (for every
  key few wrong letters), swap key + used blanks from B2 to Y1. Stage B: regions that touch B2, blanks from Y1. Unprepare the key in Y1. Failed blanks stay
  nonzero until the end, so they are killed by letterProj Y1 0. Needs from EXEC: Z = whole torus, blanks <= kappa' L^2, touched sites <= m poly(S).
  Serial (T3a): Exec = prod over record VALUES r in increasing order, over slots i: controlled (slot i = r, i < n) op_r; r is known at compile time, so its
  ball is known: mode A (key in Y2, B1 raw) if the ball avoids B2, else mode B (key in Y1, B2 raw), with compressions C1, C2 at the switches.
  Needs PathSum.Small with separate depth T and work S, blanks reused with a counter.
EXTREME PRECISION L^(2-kappa) <= E <= L^2/(log L)^p: needs words that touch only E polylog E sites: Prop. 6 of the paper with the exact path formula (96)
(LiebRobinson: commutator_evo_eq_sum, library `LiebRobinsonWords.lean`, `EvolutionWords.lean`), factorial tail in the LCU weight, relative addresses.
T2-extreme: CUT's region theorem in the sharp form (blanks kappa #data + m polylog + poly(S)(1+m/B)), region = torus. T3-extreme: serial, weak gates applied
exactly in O(1) groups with Lemma 41.
