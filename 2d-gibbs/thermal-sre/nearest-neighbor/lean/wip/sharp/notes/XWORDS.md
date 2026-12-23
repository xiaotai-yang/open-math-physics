# X-1: the thermal product as a PROGRAM with fine steps (blueprint of the coordinator, 23 Dec 14:00, paper only)

Read first: PHASEX.md (why), LEG.md (sections 0-3 and 6.1, 6.2: conventions, bins), the Lean files LegWords.lean, LegWeights.lean, IntervalDyson.lean,
DriftDyson.lean, ResidualGenerator.lean, FrameSteps.lean, ThermalList.lean, LengthSteps(Aux).lean (`Facts`), FMT.md (PathSum: only `X.word`, `X.op` are used here).

## 1. Purpose
J = product of the thermal corrections corr j Z of all lengths r_j >= l on the whole torus (inherited order), l >= Lam^p1, Lam = log E. We need
  || J - sum_key p(key) c(key) W(key) ||  <= e^(-a E),
where p is the law of M = C E slots of D = C log E independent digits (one layer of preparation), |c| <= 1, and W(key) is the product, in the order of absolute
records, of at most C M local operations, each on a ball of radius polylog(E) with a circuit of cost polylog(E). The scale is 1 + E^(-10) (the empty word has weight ~ 1).
All constants must be independent of the temperature; allowed: K0 (1 + b)^3 <= Lam (so powers of Delta = 1 + b are polylog(E)), log s >= K0 (1+b), l >= Lam^p1 and l >= s.
In contrast to LEG's expansion (T1) an event weighs only Lam^(-C1), so records cannot carry freely chosen absolute addresses. New: slots with POINTERS, and the 1/n! of the
time order pays for the choice of the pointers.

## 2. Parameters
step a = Lam^(-kappa'), Suzuki order 2 kS + 2 large, F = number of stages; bins B ~ polylog(E), tau = 1/B; legs up to K = log(10 a1 E)/a full steps (polylog), longer legs dropped.
Rate of one residual event, all choices of the order m included, for a fixed label Y: eps1 <= Delta (C Delta a)^(2 kS+2) a =: Lam^(-C1), C1 as large as we like.

## 3. One gate g = (j, Z), r = G.len j
b_g = op - 1 = ginv(N) V_old^-1 (V_new - V_old) gprod(N); every step is a product over B bins, every bin a Dyson series of legs (atoms) with insertions |w'| <= tau.
The static list of the bins of g, in operator order: inverse bins of N, inverse bins of the slope Z (old), the telescoped bins of Z (new before, old after the marked
bin beta*), forward bins of N; in the marked bin V_new,beta - V_old,beta = sum over words with one marked atom A_new - A_old (atoms before it old, after it new).
Number of bins S_g <= C r B (`nearStrength`, `sum_cone_le`: total strength <= C r b).
A CONFIGURATION of g: beta*, the bit new/old and the leg data of the marked atom; a finite sequence of atoms, each with a bin label (bin beta* has two labels: before, after)
and leg data (sign sigma, number k of full steps, Taylor order ord of the partial frame); a finite sequence of EVENTS (residual events and insertions) of all atoms.
Sequence order = time order inside a bin (atoms) and inside an interval of an atom (events).
  Lemma A (labelled sequences). A sum over families of lists (l_s), s in a finite label set, equals the sum over n and over sequences (s_i, x_i), i < n, with the factor
  prod_s n_s! / n!  (the family is recovered by l_s = subsequence with label s).
Hence the factor of a sequence of n_A atoms is tau^(..) prod_s n_s! kappa_s / n_A! <= tau^n_A / n_A!, and similarly for the events.

## 4. Events: parents, eligibility, path
An event e = (atom or parent pointer, interval label i in {0 (partial), 1..k}, kind residual/insertion, label Y (site of an anchor + shape), order m, side).
ELIGIBLE PARENT of a residual event e at Y with interval i: the root (slope Z' of the atom) or an earlier event e' of the same atom at Y' with interval i' <= i and
dist(Y, Y') <= F r0 (i - i' + c0) (c0 an absolute constant, chosen such that linked => every event has an eligible parent). Configurations with an event without eligible parent
cancel (sum over the sides of a non-linked leg is 0, `Terms.legOp_eq_zero`), so they may be dropped.
CANONICAL PARENT := the first eligible one (root first, then time order = (interval, sequence index)).
MARKED ATOM: legs that stay within distance d of Z give A_new = A_old (`Terms.legOp_congr`), d = c r. So only configurations count in which some event of the marked atom has
distance >= d' from Z. Let e* be the first such event in time order. Its chain of canonical parents e* -> ... -> root is THE PATH; its events are marked PATH.
Along the path the distances add up: d' <= sum F r0 (gap + c0), sum of gaps <= K, so the path has n0 >= c d'/(F r0) events (d' >= C F r0 K because r >= Lam^p1).
In the key: a PATH event has no pointer (its parent is the previous PATH event in time order), and its displacement has the law ~ 2^(-|x|/(F r0)) in each coordinate:
the inverse probability is <= C 2^(gap + c0), product over the path <= C^n0 2^K. An ordinary event has a pointer and a uniform displacement in the ball of radius J0 = F r0 (K + c0).
A key is accepted (coefficient not 0) only if every pointer is the canonical parent, and the PATH marks are exactly the path of e*.

## 5. Weights of one gate
Let n_A = number of atoms, n_E = ordinary events, n0 = PATH events, n = n_E + n0, N = n_A + n_E + n0 + 1 (possible parents).
total <= [positions of beta* etc.] * (C Delta^2 r)^n_A / n_A! * sum (a K C eps1/a)^(n0) C^n0 2^K (N J0^2 K eps1)^(n_E) / (n0! n_E!)      (binomial of the interleaving <= n!/(n0! n_E!))
      <= e^(C Delta^2 r) * (K C eps1)^n0 / n0! * e^(N Lam^(-C1/2)) .
With n0 >= c r: <= e^(C' Delta^2 r) min(Lam^(-C1/2), C/(c r))^(c r) <= e^(-c'' r log r) for r >= l: if Lam >= e^(C Delta^2) by the first factor, always by the second one,
since log r >= log s >= K0 Delta ... CHECK: the second one needs log r >= C' Delta^2 / c, which holds for r >= x = m^k2 (k2 large) in the regime T3x; in T2x use the first.
Exponential moments: the same with a factor e^(theta (n_A + n)) (theta small) => words with more than M tokens weigh <= e^(-aE).

## 6. The key and its law (M slots of D digits, all digits independent)
Stream of TOKENS, one per slot: type flag (independent digits with given probabilities): STOP / GATE / ATOM / EVENT / PATH. Grammar: word = gate*, gate = GATE ATOM* (EVENT|PATH)*;
slots behind STOP are junk. Tokens of a gate: from its GATE token to the next GATE token.
GATE: absolute address (level j, anchor and shape of Z: digits), beta*, bit, leg data of the marked atom.  ATOM: bin label (uniform below S_g), leg data.  EVENT: pointer (uniform
below N of its gate), displacement, interval, kind, m, side.  PATH: displacement (geometric law), interval, kind, m, side.
"uniform below a computed number n": use the first ceil(log_q n) digits of a field, reject if >= n; the other digits of the field are junk. Loss <= q.
geometric laws for k (ratio e^(-a)), ord, m: independent digits (KeyLaw.geometric).
Flags: P(GATE) ~ E^(-C), P(ATOM) = 1/2, P(EVENT) = P(PATH) = Lam^(-C1/2).
Coefficient of a key = coefficient of the configuration * (factors n_s!/n_A! etc.) / (probability of its fields). It is a product of numbers of modulus <= 1:
Poisson weights e^(-x) x^n / n!, x = C Delta^2 r (number table: level, n), kernel moments (sigma, k, N), factors i/(i + t) written with one-index numbers and powers of two
(paper, Eq. (113)), powers of two whose total exponent is computed and is >= 0.
## 7. The word
Absolute records (sorted in lexicographic order = operator order): (gate position in the list, bin in operator order, atom index (or its complement for inverse bins), phase left/core/right,
time or its complement, kind, site, data). core = CL(frameCoeff P ord, k) at the slope; residual event = CL(R_Y^[m], k - i) at Y; insertion = CL((S* w'P S)^[m], k - i) at the slope.
The site of an event = site of its parent + displacement: computed along the pointers.
## 8. Deliverables (Lean), in this order
W1 Lemma A and the finite/absolute summability tools.  W2 configurations of one gate, the exact identity b_g = sum of configurations, eligibility, canonical parents, the path, n0 >= c r.
W3 the weight bound of section 5 with exponential moments.  W4 the program (stream, law, coefficient, records) and the identity of section 1 for the product of all gates.
Circuits for the classical map key -> (records, numbers) are a separate task (X-2).
Everything that already exists for LEG's expansion (bins, Dyson series of a bin in legs, telescoping, GW1 `corr_sub_one_hasSum`) should be reused: look into StepWords.lean and
GateWords.lean, but here NO main propagator U, no G-letters: all atoms are explicit.

## 9. Where it is used (23 Dec 13:00)
T3 = everything below the temperature threshold with E > L^c0 (both E <= L^(2-kappa) and E up to L^2/(log L)^p): start = `circuitSum_of_branchSum` (WeakGroups.lean, proved): the
resolution at x = m^k2 is a positive sum of exact circuit states V_z |0>. Then ONE serial global update with the program of this file for the thermal corrections with r >= x,
acting on V_z |0> (no conjugation by circuits; work boxes by Lemma 41 for the prefix list of the branch). No change of scale is needed in T3.
T2x (log E >= m^a0, E >= L^(2-kappa)): start = CircuitScalesStatement at l = Lam^p1, the weak gates of the resolution stay in the words, parallel executor.
So the program must work for r >= l where l is either Lam^p1 or m^k2, under the only temperature condition K0 (1+b)^3 <= Lam and log s >= K0 (1+b), s <= l, and log l >= K0 (1+b)^2.
