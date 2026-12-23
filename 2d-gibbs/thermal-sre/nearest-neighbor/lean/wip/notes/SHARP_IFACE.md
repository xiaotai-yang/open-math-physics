# Interface P1 → executors (P3 parallel, T3 serial): proposal of P1, 23 Dec 01:50

Status: a proposal for agreement, not final. P1 = expansion of the tile product (SHARP_P1.md), written with the
parameter x (shortest expanded length) and step a = 2^−⌈κ′ log₂ x⌉ (coordinator, 01:32). The order p is a
constant chosen large, so that every rare event below has weight ≤ x^−12, including its position count.

## A. Letters and tables

Library at a site y. Each library operator acts on ≤ s₀ = (2r₀+1)² sites of one term support Y anchored at y,
and has norm ≤ 1.
- frame gate e^{± i c a h_Y}, with c in a finite set C_p of Suzuki coefficients (|C_p| = O(1));
- slope bit gate e^{± i c a 2^−l h_Y}, with l < s_w (only for Y = Z, the slope; s_w = 0 allowed);
- normalised term h_Y/b. It is Hermitian; dilation [[A, √(1−A²)], [√(1−A²), −A]] with one fresh ancilla;
- identity (padding).

Scalar tables. Each entry is a fixed complex number of modulus ≤ 1, applied as one controlled one-qubit rotation.
- 1/S for 1 ≤ S ≤ S_max = C E (simplex weights, factorials);
- 2^−k for powers of a and σ; ratios of Suzuki/Taylor coefficients (finite list);
- normalised kernel moments M̂^±_{k,n}: the ONLY two-index table, k ≤ T_max/a, n ≤ n_max. It does not depend on
  the Hamiltonian;
- ratios ‖h_Y‖/b, one index (the site).

## B. Program: a list of records (flat)

Every record has O(log E) bits. Kinds, in the order of the word:

1. `CORR` — the next nonempty correction. Field: gap g ≥ 0 to the previous nonempty correction in the canonical
   order (level, anchor) of the tile. This is a Bernoulli process encoded by geometric gaps. prob(set) =
   Π q(1−q)^g is EXACTLY the product measure, so there is no n! issue and no sorting.
2. `ATOM` — the atoms of the O(r) restoration steps of the correction:
   - placement: the old suffix N⁻¹, V_old⁻¹, V before or after the mark, the marked atom, N;
   - the slot (step, w-bin), encoded by a gap over (step, bin) slots: again a Bernoulli process;
   - fields: sign σ, time label k ≤ T_max/a, power m_w of w′ (w′ = offset inside the bin), and a "new/old" bit for
     the marked atom (the difference E_new − E_old as two words with signs ±).
3. `PART` — exactly n_c(p, r₀) records per atom, one per gate of the partial frame on the cone of P (innermost
   partial interval of length v < a). Field: Taylor order m ≥ 0. Fixed number, so there is no ordering issue.
4. `EV` — the events of the atom, in time order. Fields:
   - interval i ≤ k;
   - position y;
   - kind (residual / slope insertion);
   - Taylor order m (≥ p for residual, ≥ 0 for insertion);
   - side bit (left or right of the commutator);
   - and two GUESSED auxiliary fields, verified by neighbours:
     - the list index j within the atom, and
     - the running simplex sum S = (rank in the interval) + Σ(m + 1).

   Rare: weight ≤ x^−12 each, including the ranges of the position and the guessed fields.

Validity (local only):
- (V1) record-local: an event lies in the ball B(Z, R(i, j)) with R(i, j) = r₀ + F r₀(i + 2) + 2F r₀ j. Exact:
  events outside do not touch the current support, so their two sides cancel. Also the marked atom has its last
  event index j ≥ n₀ (reach), m_w consistent, etc.
- (V2) neighbours, within an atom:
  - interval labels non-decreasing;
  - j increases by 1;
  - S = (same interval ? S_prev : 0) + 1 + m;
  - the slot of a gap is (slot of the previous record) + g + 1.

Probability: a product of independent factors, one per record and field:
- geometric gaps, geometric Taylor orders, uniform position in its ball, uniform sides, uniform guessed fields;
- the number of EV records per atom is geometric with ratio x^−12.

Scalar: a product of table factors, one per record and per pair of neighbours. Every factor has modulus ≤ 1.
- **Why the n! is harmless:** events are counted without time-ordering (each costs ≤ x^−12 with all its choices).
  For this, p must be large enough that the per-event factor x^−12 also absorbs Π_j (range of j) ≤ E^n, i.e.
  E ≤ x^{O(1)}. True in T1 (x = E^γ). **NOT true in T3** (E can be ≫ poly(x)); there the serial PREP must sort,
  see E.2.
- Non-rare ordered choices (atoms, nonempty corrections) are gap-encoded Bernoulli processes. Their 1/n! comes
  from the product measure, so they need no sorting and no guessed prefix sums.

## C. Evaluation: the word as an ordered list of letters

Whole word: the product over nonempty corrections in canonical order. A correction is a product of its atoms in
the order of item 2. Atom with records (PART, EV_1..EV_n):

  W_atom = [L_k] ⋯ [L_1] · [L_part] · P · [R_part] · [R_1] ⋯ [R_k]   (letter 0 = rightmost)

where [L_i] / [R_i] are the letters of interval i on the left / right:
- the frame gates of interval i on the DECLARED SUPPORT D_i, stage by stage. The left side uses the gates, the
  right side their adjoints, in mirror order. D_i := B(Z, ρ_det(i)) ∪ ⋃_{events e with i_e ≤ i}
  B(y_e, F r₀(i − i_e + 2)). Each gate is applied once (union, deduplicated). Exact for every single word,
  because gates not meeting the word's support cancel.
- the letters of the events of interval i (residual Taylor coefficients R_Y^[m] expanded into ≤ m+1 normalised
  terms, or P^[m]), placed left or right by the side bit, in time order.

Counts per atom:
- explicit letters ≤ C(1 + n + Σ m);
- frame letters ≤ C (1+n)(T/a)³ = C (1+n) x^{3κ′} polylog.

**Point to agree (C.1):** the deduplicated union D_i is a deterministic but non-local function of the event
positions (a sort by site, or a scan). Alternative: replace D_i by the single ball B(Z, R(i, j_i)). That is
flat, but gives frame letters C(T/a)(T/a + n)², quadratic in the number of events of an atom. A word of degree
d then has up to C K d² frame letters (K = T/a), instead of C K³ d.

## D. Identity and bounds (P1 delivers)

- g_T,trunc = sc · Σ_ω prob(ω) · scalar(ω) · W(ω), exact, with ‖g_T − g_T,trunc‖ ≤ e^{−aE};
- sc ≤ 1 + x^{−1} (tile), resp. ≤ 1 + E^{−20} for the whole torus above x (T3);
- records ≤ C(d+1); explicit letters ≤ C(d+1) log E; frame letters ≤ C(d+1) x^{3κ′} polylog E.
  Total over a word of degree ≤ C_a E: ≤ E x^{4κ′}.
- key bits ≤ C E log E (records × O(log E) bits).

## E. Open points

1. (C.1) above: the deduplicated union or the ball.
2. T3: the n! (E ≫ poly(x)). With sorted sampling of the event list (serial sort in PREP, poly(E) time),
   prob(event list) gets the multinomial factor and the scalars stay ≤ 1. Positions are then counted with a
   predecessor pointer (as in the paper, eq. 107) instead of the ball of (V1).
3. T3 space (coordinator 01:32 vs SHARP_T3 §2.3). With a = x^−κ′ and x = M^{k₂}, an atom's frame cone has area
   ≈ x^{2κ′} polylog E. Lemma 41 needs the active sites ≤ c ν² E (log L)^p. On small tori (L ≈ M^{k₀}) this
   fails, since x^{2κ′} = M^{2κ′k₂} ≫ (log L)^p. Either the T3 executor does not need the frame letters to be
   active sites, or T3 keeps a polylog step together with the factorial chain count.
