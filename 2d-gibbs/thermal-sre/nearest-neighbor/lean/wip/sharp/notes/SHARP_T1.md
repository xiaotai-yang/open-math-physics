# T1: the sharp depth on large tori — master document (23 Dec, 12:00)

Goal of this phase (new Lean theorem, no open hypotheses):

> **Theorem (sharp depth, large tori).** For fixed q, r0 there are C, c0 > 0 such that for all H, beta >= 0, 0 < eps < 1/2 with
> E := log(2L/eps) <= L^c0:  D_eps(rho_beta) <= exp(exp(C (1+beta J)^3)) + C E / log(2+E).

For log E < m^a0 it follows from `polylog_ensemble` (PolylogTheorem.lean). So we need `LargeAbove`: if log E >= m(1+beta J)^a0 and E <= L^c0
(a0 as large as we like), there is an `ExactEnsemble D (e^(-2E))` with D <= C R, R := E / log(2+E), C uniform in the temperature.
Paper: Sections 18.7, 18.8, 19-25. We deviate from the paper in many places, see below. Read HELPERS.md first (working rules).

## 0. Notation and parameters
E budget, R = E/log(2+E), Delta = 1 + b, b = beta J. Because log E >= m^a0 and m >= exp(c Delta^3), every temperature constant
exp(C Delta^3) is <= (log E)^(small), if a0 is large.
Lengths: l0 = (log E)^(1/8) (exact synthesis costs e^(O(l0^2)) = E^(o(1))), l1 = polylog E, l2 = E^gamma, tiles of side N = Ct R.
gamma, kappa... are small constants fixed at the end; "S" stands for overheads E^(O(gamma)). There is POWER SLACK everywhere: N^2 >> E^(1+kappa).
"block" = HasBlock (Blocks.lean): <0|U|0> = A / alpha with a free circuit U.

## 1. The chain of reductions
(TOP)  updates by two phases about local kernel projections (`exists_two_local_phases`, LocalUpdates.lean). Lists = sublists of the framed list in
       the inherited order (sorted by length); one round = all gates anchored in the boxes (side ~ R) of one colour. O(1) rounds, each round needs
       circuits of depth O(R) for the phases `phase (rowProj (gateRow l w) (nbhd {x} X1)) z` with error e^(-aE) (FAST PHASES), and work space.
(C1)   an exact resolution of V V^* at the length l2 whose unitary part is an exact circuit of depth E^(O(gamma)), and whose weak gates have
       explicit blocks at the scale e^(-c l2 log l2).
(P1)   every thermal gate g of length r in (l2, C R]: g.op - 1 is a sum of words of local operations with total weight e^(-c r log r).
(PROJ) the kernel projection as a sum of words, from (C1) and (P1).
(EXEC) sums of words are blocks of depth O(R).

## 2. (PROJ) the formula
l = weak gates ++ unitary gates, gprod l = F U, F = prod (1 + b_e) (thermal gates and weak gates of C1, inherited order), U an exact circuit.
I = the sites in the ball of radius X1 about x. P = projection on the letters w_x, x in I. Then ran Pi = ran (F U P) (only gates in the cone of
I matter), and with f := U^* F_loc U - 1, h := f + f^* + f^* f:
   Pi = U (1 + f) P  Sum_j (-1)^j (P h P)^j  P (1 + f^*) U^* .
Only f and f^* are needed, NO inverses of gates. Word structure: epochs a = 0, 1, ..., j+1. Epoch 0: gates of F; epoch a in [1, j]: gates of F^*,
then gates of F, at least one gate in total; epoch j+1: gates of F^*. Between different epochs stands P. P is a product over sites, so in every
cell P is needed only between consecutive operations of different epochs (P^2 = P, and P commutes with operations elsewhere).
Total weight of the nonempty words <= E^(-10). Truncation at total degree Ca E costs e^(-aE).

## 3. SPARSE EXPANSIONS (the common format of C1-output, P1, PROJ, input of EXEC)
* A RECORD is a string of b = C2 log E digits that carries its full context in absolute form. A word is given by a finite list of records which is
  strictly increasing in the lexicographic order; the coefficient is a product of factors of one record and of two adjacent records
  (|factor| <= 1 after normalization; a factor may be 0, this is how validity is checked). Every record has weight |z| <= E^(-C1) and degree
  >= C1 log E. So a word of degree <= Ca E has at most n = Ca E / (C1 log E) = O(R) records and the key has O(E) digits.
* OPERATIONS. A static finite family of templates. A template t has: a region (a ball of radius rho <= S), an address (digits), an order tag, and a
  small circuit ("processor", <= S two-spin gates with arbitrary real parameters, on the region, on digits of the record, and on <= S blanks), whose
  blank matrix element is the operation op_t(record), a contraction. A record fires all templates with its address. A template can have a second
  address and is switched off if some record of the word has that second address (this is used to replace a main operation by a rare one).
  The word operator is the product of all fired operations in the order (epoch/gate digits of the record, tag of the template, minor digits of the
  record). The number of fired operations is <= S * degree.
* Cheap structure (weights of order one) must be inside processors, not in records.

## 4. (EXEC)
Theorem: a sparse expansion with total weight <= 1, supported in a box of side N, has a block at a scale <= 1 + small, up to e^(-aE), by a
nearest-neighbour circuit of depth C N on the box and on a work box of side C N, with <= kappa N^2 blanks (kappa as small as we like, by constants).
Proof in five steps.
E1 GEOMETRY. The raw key (O(E) digits) is prepared at the centre, copied and sent to all regions of side nr = E^(1/2+kappa) (copies at the centre by
   doubling, then O(1) fixed permutations of the whole box, `depthOn_permOp_box`). Then every region runs a FREE circuit of depth d <= E^(0.4) on its
   own data, its key copy and blanks; this costs d (8 nr + 2) << R (`FreeDepthOn.depthOn_box_along`). Then everything is undone.
   For a fixed key the operator is the tensor product of the operators of the regions.
E2 CLASSICAL TOOLS in free circuits: out-of-place computation of a classical function with clean blanks; digit automata (comparison, addition,
   equality) in depth O(#digits); sorting network; segmented scans; lookup/join. All in polylog depth.
E3 LABEL CUT. For an operator W on a set of k spins, W = sum over Weyl labels P (q^(2k) of them) of c_P P, c_P = tr(P^* W)/q^k = <Phi|(P^* W x 1)|Phi>.
   If W = Wm ... W1, then W = sum over labels prod_i c_(i,P_i) (Pm ... P1). So every factor is evaluated as a scalar on private spins, all in
   parallel, and the data sees one Weyl operator, computed classically. The cost q^(2k) per factor is absorbed by the degree.
E4 CELLS. The region is cut into cells of side D (a power S). An operation inside a cell is executed there. An operation that crosses the cell walls is
   replaced by its label cut (one private evaluation + one Weyl operation in each cell). Of m = D/(16 rho) diagonal translates of the mesh take the
   first one for which at most a fraction 32/m of the operations of the word crosses; it is computed from the key. Now the word is a tensor product
   over the cells, without any order between different cells.
E5 LIGHT AND HEAVY CELLS. A cell with <= B operations executes them one after the other (step t: look up operation t of this cell, execute, undo
   the lookup). A cell with more operations is label-cut into pieces of B..2B operations, which run on private copies of the cell; for this the
   circuits of the cell are run by an interpreter: every two-spin gate g is replaced by g' + delta sum_l a_l P_l with g' in a finite delta'-net of
   U(q^2); the net index is digital data; the real numbers a_l are applied as scalars at the cell, with multiplicity (powers a_l^(2^i)).
   B ~ E^(0.3): time B * S free layers; q^(2 D^2) <= e^(eta B).
(If E5 can be simplified, do it. Idea: heavy cells are at most E^(1+kappa)/B; private copies of the hardware of the cell are needed only in the
region of the cell.)

## 5. (P1) thermal gates
g = corr j Z (ThermalList.lean): op = N^-1 Vold^-1 Vnew N, N = the old steps in the cone, O(r) of them. A step V = prop A 1 (ordered exponential on
[0,1] in w) with A(w) = -i int g(t) e^(itK(w)) P e^(-itK(w)) dt, K(w) = K + w P.
P1a FRAME. Suzuki formula S(a) of a constant even order p (triple jump), a = l2^(-kappa'), over finitely many colours. e^(iaK) = S(a) W(a),
    W' = i R W, R(s) = sum_Y R_Y(s), power series in s starting at s^p, coefficients = explicit polynomials in the local terms near Y,
    ||coefficient m|| <= C Delta (C Delta)^m / m!. p is chosen so large that every residual event weighs <= E^(-C1), including all its choices.
    Partial Lean files: wip/ProductFormula.lean (formal order conditions).
P1b INTERVAL. Ad(W(a)) X = sum over n, Y_i, m_i of i^n a^(n+|m|) kappa(m) [R_(Y_n), [..., [R_(Y_1), X]]], kappa(m) = prod_j 1/(j + m_1 + ... + m_j).
    Partial Lean files: wip/IntervalDyson.
P1c LEG. t = k a + v. Word = (left events, times decreasing) P (right events, times increasing), every event conjugated by the remaining frame steps:
    CL(y, letter, s) = (S^s)^* letter S^s on a ball of radius rho = F r0 (K+2). Rule: event number j lies in ball(Z, F r0 (K + 2j)); all other
    configurations cancel in pairs (flip the side of the first violating event). The partial interval and the insertions of w P are near Z.
    int over v: kernel moments (KernelMoments.lean). MAIN part of an atom: no residual event, k <= K0, bounded powers; it is one local operator.
P1d STEP. V = V_main + rare words. V_main: the finite sum of all Dyson words of length <= n0 = C log E / loglog E with main atoms only: one operation
    (its processor is an LCU with private blanks) of scale e^(C Delta^2). Rare: words with a residual event, a long leg, a high power, or more than
    n0 atoms; such a word is a list of records with >= C1 log E degree each (blocks of atoms of size n0/2 for long words; running sums are stored in
    the records and checked between neighbours).
P1e GATE. Vnew - Vold: only words with an atom of >= n1 = c r residual events contribute (locality of words: an atom whose events stay in the
    region where the two Hamiltonians agree is literally the same). So the weight is e^(C Delta^2 r) E^(-C1 c r) <= e^(-c' r log r). The O(r) main
    operations of N, N^-1, Vold^-1 are fired by the first record of the gate.
Output: sparse expansion of corr j Z - 1 with weight e^(-c r log r) and degree >= c r log r.

## 6. (C1) change of scale with circuits
Existing: `weakFormChange` (ChangeOfScale.lean) gives branches W_z U_z P_z with arbitrary unitaries on blocks of diameter C X, and weak gates which are
only small in norm. Needed: the same with (i) exact circuits for the unitaries, cost poly(X) * (cost of the input), (ii) for every weak gate g a block of
g - 1 at the scale e^(-c X log X) (exact, or for every accuracy with cost poly(X, log 1/delta)). It is applied twice: l0 -> l1 -> l2.
Plan.
C1a EXACT CODES. Storage sites U = maximally mixed sites in the CORE of every tile (distance >= X from the walls); they are never perturbed.
    Then `HidingCode.hides_code` gives codes that hide the labelled densities EXACTLY on <= k sites (error 0). The supports S_alpha of the
    transport lie in rims (distance between X/4 and X from the removed tile), so labels are needed only off U. Encoders are circuits: linear map mod q,
    one-site matrices, uniform superpositions.
C1b GRADING. Put a formal parameter t into all small quantities: g_e = 1 + t^(deg e) b_e, new spread sigma' -> t sigma', transport (Lemma 26:
    a use of the second alternative with a piece of cost v has degree v). For exact codes one has, as formal power series,
    L_t^* L_t = M_t^* M_t mod t^(c X), where L = G_-(new code), M = G(superposition of the old code with amplitudes sqrt(C_w)).
    GBlock: a family (A_n) has a graded block at t = tau if sum tau^n A_n x shift^n has a block; closed under products, sums, adjoints, series.
    Two graded families that agree below n0: the difference of their values at t = 1 has a block at the scale tau^(-n0) (a + a').
    tau = X^lambda gives the scale e^(-c X log X) for the Gram difference, hence for B* - 1 = (1 + D (L^*L - M^*M) D^*)^(-1/2) - 1, D = M (M^*M)^-1.
C1c UNITARIES. No extension lemma: W_phys = Enc_M Enc_L^* where Enc maps (message register, blank tile) to (blank register, column); Enc is obtained from
    the block of the normalized columns by amplification (Prop. 4, `amplification`). Only the action on ran L matters.
C1d CONVERSION of the product input into codes and the FINAL stage (code -> one maximally mixed spin) in the same way.
C1e PHYSICAL CIRCUITS. Blanks: undo the known circuit in a neighbouring patch (pure letters are blank there), use them, redo. The difference between
    the ideal gate and the physical circuit on the relevant subspace is a weak local operator D = 1 + (U_phys W^* - 1) Pi~ with norm e^(-N), N any power
    of X (numerical accuracy only). `data_repair` (DataRepair.lean, Lemma 35) then restores the exact sum. Its extra gates H = V C V^-1 need
    blocks of H - 1 (V = the common amplitude; the inverse of a thermal gate by a Neumann series).
C1f ITERATE: l0 (exact synthesis) -> l1 -> l2, and resolve the mixed spins into letters.

## 7. Existing files to know
Blocks.lean, BlocksAux.lean, BlockRegisters.lean, FreeCircuits.lean, WordPhase.lean, Routing.lean, Synthesis.lean, BlankSites.lean,
LocalUpdates(.Ensemble).lean, KernelPhase.lean, SlowBlocks.lean, GateBlocks.lean, ThermalBlocks.lean, LocalProjection.lean, WeightConcentration.lean,
ThermalList.lean, Restoration.lean, FlowKernel.lean, KernelMoments.lean, Propagator.lean, HidingCode.lean, QuantumCode.lean, ClassicalLabels.lean,
Transport.lean, ProductLaws.lean, LocalReplacement(Aux).lean, TileCodes.lean, Visits.lean, ChangeOfScale.lean, MakingRoom(Aux).lean, LengthSteps(Aux).lean,
DataRepair.lean, InverseBlocks.lean, KnownWord.lean, TileProducts.lean, Absorption.lean, PolylogDepth.lean.
Paper text: scratchpad/paper/paper.txt (section line numbers: `grep -n "^ *[0-9][0-9.]* *[A-Z]" paper.txt`).
