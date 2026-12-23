# ITR: from one change of scale to CircuitScalesStatement (iteration x -> l1 -> l)

STATUS: DONE (23 Dec, 12:40). No sorry, no warnings, axioms propext, Classical.choice, Quot.sound.
  GibbsDepth/ScaleIterationAux.lean (395 lines)  start, end, q = 1.      GibbsDepth/ScaleIteration.lean (366 lines)  numbers, iteration, main theorem.
Not yet imported in GibbsDepth.lean (coordinator).

    theorem circuitScales_of_step (hstep : CircuitStepStatement q r₀) : CircuitScalesStatement q r₀
    theorem circuitScales_of_step_of_two_le (hstep : 2 ≤ q → CircuitStepStatement q r₀) : CircuitScalesStatement q r₀

The second form is the convenient one for CHG: `CircuitStepStatement` is only needed for q ≥ 2. The consumer FastAmplitudes.lean uses `CircuitScalesStatement` in the
form proved here (K' as an output constant, `G.s ≤ x` from `exists_amplitudes`, circuits of the single frame gates).

## 1. Changes of `CircuitScalesStatement` / `CircuitResolutionF` (made by CHG in CircuitResolution.lean)
* F = startFactor q (K' x) with an OUTPUT constant K' instead of startFactor q (Kx x). Reason: F enters the step through
  `synthDepth q ((2 (C1 s) + 1)^2 + 1) <= F` (exact synthesis of the initial gates, G.s <= x). Kx and C1 are independent inputs. For C1 > Kx this hypothesis was not
  available, and the ratio of the two depths is e^(O(x^2)), which no power of l covers (l can be as small as x^p2). For the consumers F = e^(O(x^2)) as before.
* TOP's request: every single frame gate has its own circuit, `DepthOn g.supp (F * l^p) g.op`. It is the second half of `FrameGates`.

## 2. Order of the constants (no circle)
1. start: 3 k0 + 3 layers, all diameters and the radius of the mixed spins at most Ks x, Ks = 24 (1 + (k0 + 1) Kx).     (k0, Kx)
2. step (k := 3 k0 + 3):  k1 K1 P1 p1 Y1 c2 C01.         3. step (k := k1):  k2 K2 P2 p2' Y2 c3 C02.   (each depends on the number of layers, C1, c1 only)
4. l1 = max (ceil(log l)^2) ((Ks x)^(p1 + 1)).
5. K' = C1 + Ks, p = k2 + 3 P2, p2 = p3 + p1 + p2' (p3 for the powers of l1), X0, C2, C0 = max C01 C02, c = c3.

## 3. The hypotheses of the two applications
first (y = rho = Ks x, X = l1, D = T = 1, eta = 2 (12 R)^2 e^(-c0 x log x), R = 1 + (k0 + 1) Kx x):
  rho^p1 <= l1: definition of l1.  l1^p1 <= L: l1 <= l, l^p2 <= L.  s = first new length, or x if there is none; so s >= x.
  e^(-c2 s log s), eta <= l1^(-110): log l1 <= 2 log(ceil(log l)) + (p1 + 1) log(Ks x), and C2 log log l <= x.
second (y = (P1 + 1) l1, rho = (2 P1 + 1) (l1 + 1)^(P1 + 1), X = l, D = T = P1 (l1 + 1)^P1, eta = e^(-c2 l1 log l1)):
  rho^(p2' + 1) <= l (so rho^p2', D, T <= l): (log l)^m <= l for l >= const, (Ks x)^m <= x^p2.
  s >= l1 >= (log l)^2: c l1 log l1 >= 110 log l for c = c2 (eta) and c = c3 (thermal gates).
Nothing about L besides l^p2 <= L. No condition relates l to the temperature or to E.

## 4. The start (exists_start)
Scalar gates go into the weight. Weak gates are pushed to the left of the unitary ones (`gprod_eq_marked_layers_mul`). The frame becomes 3 layers of boxes (Lemma 2,
`box_grouping`). The pushed weak gates of one layer commute but overlap up to poly(x) times, so they are multiplied into one gate per box of a cover with three colors
(`exists_groups`): 3 layers for each old layer, size times 2 (12 R)^2. Exact synthesis on boxes of side 12 R: depth F, work 1, r = 0 in `ExactData`.

## 5. The end (circuitResolutionF_of_scale)
inputDens w R = average of |w'><w'| over the words w' = w off R. Branches (z, w'), weights a_z q^(-#R_z). The ideal data of `ScaleResolutionI` are given for exactly
these w'. Diameters P (l+1)^P <= l^p, depth of the frame k P (l+1)^P F <= F l^p.

## 6. q = 1
Exact blocks at a given scale do not exist for q = 1 (all operators are scalars, a block fixes the modulus). Then no gates are used at all, and the step is not needed.

---------------------------------------------------------------------------------------------------------------------------------------------------------
# WEAK GATES IN GROUPS (second task): Section 26, "A bounded number of groups"
STATUS: DONE (23 Dec). GibbsDepth/WeakGroups.lean, no sorry, no warnings, axioms propext, Classical.choice, Quot.sound. Not yet imported in GibbsDepth.lean.
For q >= 2 and k there is C (depending on q and k only) such that for all L, r, η with C (r+1) <= L and C L² η <= 1:
  circuitState_of_branch      IsBranch k r η ls  ⟹  CircuitState (C ^ (r+1)² * L ^ C) (gprod ls.flatten |w⟩).    Unitary and weak gates may be mixed in a layer.
  circuitState_weak_unitary   the target of the brief: weak layers ws after unitary layers us (from the first with 2k layers).
  circuitSum_of_branchSum     BranchSum k r η A  ⟹  CircuitSum (C ^ (r+1)² * L ^ C) A.                           For the start of T3x.
PROOF. Induction over the layers (last layer first). Prefix = list of all gates applied so far, total diameter <= (k+2) r, applied to |w⟩.
  unitary gates of the layer: exact synthesis, depth 3 (144 q²)^(144 (1+r)²).
  weak gates of the layer: TWO groups (the paper: boxes of a fixed side fraction), by the half of the torus (first coordinate < L/2 or not) that contains the anchor. The
  gates of one half do not meet a certain square of side L/4 in the other half (8 r + 8 <= L). Lemma 41 for the prefix: a circuit in the square makes at least 2 L + 2 sites blank.
  Block of M = product of the group: exact blocks of the gates on (2r+1)² sites with one blank, scale 1 + η, product with a counter (`HasBlock.list_prod_log`):
  work 1 + clog(L²) <= 2 L + 1, scale (1+η)^(L²) <= 5/4, and ‖M - 1‖ <= 1/4 <= 1 - α/2. Then `CircuitState.update`.
  Cost of a layer: d -> 9 d + 13 T, so 23^k T in total, T = c(q, k)^((r+1)²) L^5.
REMARKS. Scalar gates (empty support) may occur in any number, they go into the factor of `CircuitState`. η < 0 is allowed (then there are no weak gates).
