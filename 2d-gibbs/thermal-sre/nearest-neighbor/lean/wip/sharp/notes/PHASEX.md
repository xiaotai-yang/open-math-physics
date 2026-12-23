# Phase X: extreme precision, L^(2-kappa) <= E <= L^2/(log L)^p  (design of the coordinator, 23 Dec 12:30, paper only)
Lam := log E ~ log L. T2x: Lam >= m^a0, depth C E/Lam (time slack L^(1-kappa) per pass over the torus). T3x: Lam < m^a0, L >= m^k0, any time poly(E) e^(poly m).
Space: registers <= kappa' L^2, and few wrong letters: every word touches <= kappa' L^2 sites. So per unit of degree only polylog(E) sites and digits.
X1 RESOLUTION. T2x: CircuitScalesStatement with l = Lam^p1 (radii, blanks polylog; depth E^o(1)). T3x: BranchSum at x = poly(m), exact synthesis; its weak gates
   (range x >> polylog L) are applied exactly in O(1) groups with Lemma 41 (`short_preparation_workspace`), as in Section 26 of the paper; the thermal words act on
   the resulting exact circuit state; work boxes by Lemma 41 (exact prefix) for the thermal update.
X2 WORDS. LEG's exact expansion (LegWords, linked legs) with a = Lam^(-kappa'), order p large: an event has mass Lam^(-C1). Two new points:
   (a) relative addresses: an event is given by (interval, pointer to an earlier event, displacement); N^n/n! <= e^N; absolute records are computed (pointer jumping).
   (b) factorial for the marked atom (needed only if Lam^C1 < e^(C Delta^2), T3x with L < exp(m^c)): PATH FIRST encoding. A linked configuration that reaches distance d
       contains a path of n0 >= c d events with monotone times; encode the path first (positions C^n0, times a multinomial over the K intervals: (rate T)^n0/n0!), then the
       other events with pointers; a configuration is accepted only with its canonical path. Mass (C rate T)^n0/n0! e^n0 <= e^(-c d log d).
   No exact path formula (96) of the paper is needed. Main operators of the steps: static, fired by the gate (T3x: compile-time loops; T2x: grouped in blocks).
X3 PROGRAM FORMAT. key kappa with a KeyLaw -> (classical circuit, garbage allowed) -> list of absolute records -> X.word of the sorted list, times a product of numbers.
   This is `KeyLaw.compute` in front of the region operators; only the law of the slots changes, the region circuits stay.
X4 T2x: regions of side L/16 (O(1) of them), free depth <= L^(1-2 kappa). S = polylog E in space, T = E^o(1) in time. The net choices of the interpreter must be rare
   (delta = E^(-C3), digital gates = Euler angles with binary digits, depth O(log 1/delta)), so that the choices are O(E) digits in total.
X5 T3x: SerialUpdate with the program format.
Order: after T1, T2a, T3a.

## Refinement (23 Dec 13:00)
* Reuse LegWords unchanged (linked legs, locality). New ENCODING of a set of events: n slots, all digits independent: (interval label, pointer to any slot or to an atom,
  displacement, order m, side). Time of an event = (interval label, slot index). A configuration comes from n!/prod n_i! keys; coefficient of a key = coefficient of the
  leg * prod n_i! / n!. Mass <= ((n_A + n) * Lam^(-C1'))^n / n! <= e^(n_A Lam^(-C)) 2^(-n): the pointer choices are paid by 1/n!.
* Eligible parent := earlier event of the same atom within the FIXED distance J0 = C F r0 K_max; configurations with an event without eligible parent cancel (not linked).
  Canonical parent := the earliest eligible one (else coefficient 0). Check in circuits: every event registers at all sites of its J0-ball, then lookup by site (CLS).
* All atoms explicit, no main/rare split, no grouping: per gate O(Delta r) atoms, laws matched up to a constant per atom (uniform step labels, geometric k, ord).
  Total e^(C Delta^2 r), paid by the marked atom (T2x: Lam^(-C1 c r / F); T3x: factorial with the path-first encoding).
* T3x: path events point to the previous path event, displacement law geometric with ratio 1/2 per F r0 (product over the path <= C^n0 2^K), counts (n, n0) by a table.
* T2x numbers (1/j, 1/x, moments) at table sites, distributed over the torus.

## Structure of phase X (23 Dec 13:15)
X-1 WORDS as a PROGRAM. key = M slots x D independent uniform digits + independent flags (one layer of preparation). Stream of tokens: GATE (absolute address), ATOM (step
    label, sign, k, orders), EVENT (interval label, pointer, displacement, order, side); type of the next token by flags (geometric numbers); the gate of a token = last GATE
    token before it (scan). A uniform number below a computed n: read the first ceil(log_q n) digits of the slot, reject if >= n; unused digits are junk (no loss).
    Poisson weights x^n / n! by a number table (n, level) <= e^x. Coefficient = product of numbers of modulus <= 1.
    Phi(key) = (valid, list of absolute op-records, list of numbers). Identity: sum_key p(key) c(key) word(Phi key) = truncated product of the gates.
X-2 circuits for Phi: scans, sort, pointer jumping, lookup by site (CLS), polylog depth.
X-3 executors with a program law in front: law of the slots = image of the key law (garbage allowed): KeyLaw.compute. ParallelUpdate (T2x, O(1) regions), SerialUpdate (T3x).
X-4 WEAK GATES IN GROUPS: psi_s = F_w U |w>: O(1) global updates, one per (layer, box of side nu L); in a group the gates are disjoint, each has an exact block; run them in
    place in polylog(E) batches, blanks reused with counters; work square = box far away. T2x: l1 = polylog E, depth E^o(1) L <= R. T3x: range x = poly m, Lemma 41 for the
    square. So the processors of the thermal words never contain U or F_w: all have T, S = polylog E, and CUT's region circuits can be used as they are.
    The thermal words act on the lattice state itself; work boxes: undo U locally, then Lemma 40 (T2x, approximate, weight concentration) or Lemma 41 (T3x, exact).
X-5 assembly, X-6 path-first encoding (T3x, small Lam).

## Correction (23 Dec 13:40)
X-4 is needed only in T3x (weak gates of the geometric resolution at x = poly m: exact finite blocks by synthesis, no repair gates). In T2x the repair gates are series
y (1 + r)^(-1) and need ~ E / (rho^2) terms of depth F = e^(O(l0^2)) each: too slow one after the other. So in T2x the weak gates stay in the words (as in T1),
and the region circuits must have blanks (h^2 + m + 1) (S log T)^K, i.e. only logarithmic in the depth T = E^o(1) of the processors. Change of CUT's interpreter for this:
digital gates g' (Euler angles with O(log 1/delta) binary digits) with delta = E^(-C3), and the corrections (g - g')/delta as a sparse global list of rare records
(item, gate index, label) in the key, looked up at every step; the real numbers are applied with multiplicities as now.
