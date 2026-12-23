# SUZ: product formula and residual generator (P1a) — DONE

PROVED, no sorry, importable: GibbsDepth/ProductFormula.lean, GibbsDepth/ResidualGenerator.lean, GibbsDepth/ResidualBlocks.lean,
GibbsDepth/FrameSteps.lean, GibbsDepth/DriftDyson.lean, GibbsDepth/FrameBlocks.lean, GibbsDepth/TableRecords.lean, GibbsDepth/LegWeights.lean
(requests of LEG), GibbsDepth/DysonRadius.lean, GibbsDepth/StepWords.lean (P1d, items 20-26).
Names below live in `GibbsDepth.TermLabels` (theorems about a family hh : G.Terms h b are in `TermLabels.Terms`, so `hh.xxx`).

## Objects
- `Stages Λ := List (Fin Λ × ℝ)`; `suzuki Λ k` = Suzuki formula of order 2k+2, `ProductFormula.length_suzuki`: F = 2Λ 3^k, `reverse_suzuki`:
  palindrome, `l.total = ∑ |c_f|`.
- `TermLabels V ι Λ`: labels ι with `supp`, `color`, and `disjoint` (same colour, different label => disjoint supports). No Hamiltonian inside.
- `G.Terms h b`: h : ι → Op V q Hermitian, h i on G.supp i, ∑_{i ∋ x} ‖h i‖ ≤ b. The old and the new Hamiltonian are two families h, h' on the
  SAME G (missing terms are 0).
- `G.reach l Z`: the cone of Z.   `reach_mono`, `subset_reach`, `reach_append`, `card_reach_le`.
- `G.frame h l s = S(s)` = product of exp(i s c_f K_f); `G.drift h l K s = W(s) = S(s)† exp(i s K)`.
- `G.resid h k i m = R_i^[m]` (0 for m < 2k+2: `resid_of_lt`), `G.residual h k s = R(s) = ∑' (i,m) s^m R_i^[m]`.
  `G.residCoeff h l i m`: the same without the deletion of the low orders (`resid_of_le`: equal for m ≥ 2k+2).
- `G.frameCoeff h l Z A m`: m-th Taylor coefficient of S(s)† A S(s), A on Z.
- `hh.frameGates l s : List (Gate V q)`: S(s) as a list of local unitary gates.

## Theorems (l = suzuki Λ k, hh : G.Terms h b, hb : 0 ≤ b)
1. `hh.exp_eq_frame_mul_drift l K s : exp ((I * s) • K) = G.frame h l s * G.drift h l K s`   (any K)
   `hh.frame_mem_unitary`, `hh.drift_mem_unitary`, `hh.drift_zero : G.drift h l K 0 = 1`
   `hh.hasDerivAt_drift hb k s : HasDerivAt (G.drift h l (∑ i, h i)) (I • (G.residual h k s * G.drift h l (∑ i, h i) s)) s`
   `hh.hasDerivAt_drift_add hb k P w s`: the same for K = ∑ h_i + w • P with the generator `G.residual h k s + w • (S(s)ᴴ * P * S(s))`.
   `hh.isHermitian_residual`, `hh.continuous_residual`.
2. `hh.hasSum_residual hb k s : HasSum (fun e : ι × ℕ => (s:ℂ)^e.2 • G.resid h k e.1 e.2) (G.residual h k s)`, `hh.summable_resid` (norms)
   `hh.hasSum_frameCoeff l hP s : HasSum (fun m => (s:ℂ)^m • G.frameCoeff h l Z P m) (S(s)ᴴ * P * S(s))`   (P on Z)
3. `hh.supportedOn_resid`, `hh.isHermitian_resid`, `hh.supportedOn_frameCoeff`, `hh.isHermitian_frameCoeff`: on `G.reach l (G.supp i)`, `G.reach l Z`.
   `hh.norm_resid_le hb hN m : ‖R_i^[m]‖ ≤ ‖h i‖ * (1 + l.total) * ((2 * l.total * N * b)^m / m!)`   if #(reach l (supp i)) ≤ N;
   `hh.norm_resid_le_strength`: the same with b for ‖h i‖, for all labels.
   `hh.norm_frameCoeff_le hb hN A m : ‖..‖ ≤ ‖A‖ * ((2 * l.total * N * b)^m / m!)`; `hh.norm_le : (supp i).Nonempty → ‖h i‖ ≤ b`
   `resid_of_supp_empty`: labels with empty support give 0.
4. LOCALITY `resid_congr`, `frameCoeff_congr`: if h j = h' j for all j with supp j ⊆ reach l (supp i) then the coefficients are equal.
5. GATES `hh.gprod_frameGates l s : gprod (hh.frameGates l s) = G.frame h l s`; every gate is unitary (`isUnitary_of_mem_frameGates`), every stage is a
   DisjointLayer, `hh.cone_frameGates`: cone (frameGates) Z ⊆ reach l Z and cone (frameGates).reverse Z ⊆ reach l.reverse Z (= reach l Z for suzuki).
6. TORUS `torusLabels L r₀ : TermLabels (Site L) (Finset (Site L)) (numColors r₀)`, supp Z = Z if DiamLE Z r₀, else ∅.
   `torusLabels.terms H p`: the family `fun Z => if p Z then H.term Z else 0` of an Interaction; `torusLabels.terms_of` in general.
   `torusLabels.reach_subset l Z : reach l Z ⊆ thicken Z (l.length * r₀)`, `torusLabels.card_reach_le`, `torusLabels.card_reach_supp_le`,
   `torusLabels.supportedOn_resid`, `torusLabels.resid_congr`.

## Explicit form and blocks (ResidualBlocks.lean)
7. `hh.exists_expSum_residCoeff hb hq l i hN`: R_i^[m] = (1/m!) ∑_{j < n} z_j^m A_j for all m, n ≤ (F+1) q^(2NF), |z_j| ≤ 2 σ N b, ‖A_j‖ ≤ ‖h_i‖ (1+σ),
   A_j on reach l (supp i); A_j does NOT depend on m. `hh.exists_expSum_frameCoeff`: the same for frameCoeff.
   So one may use letters (i, j, m) with one fixed operator A_j and the scalar z_j^m / m!.
   `ExpSum S n c M F`: this property of a power series, closed under mul, add, sub, smul.
8. `hasBlock_restrict`: an operator on ≤ N spins has an exact block of depth synthDepth q (N+1) with one blank at the scale of its norm.
9. UNIFORM `exists_block_residCoeff q hq Λ k N : ∃ C, …` : for all labels i, all S ⊇ reach l (supp i), all α, ρ ≥ C (1+b), all D and v : Fin D → Fin q → ℕ,
   `HasBlock (C (D+1)^2) (C (D+1)) 1 (choice fun a : Word (Fin D) q => (m! / (α ρ^m)) • restrict S (G.residCoeff h l i m))`, m = ∑ t, v t (a t).
   No bound on m. With ρ = 1/(a E^c) the powers of the step a and a gain E^(cm) are inside. The factor 1/m! is not inside.
   `exists_block_frameCoeff`: the same for frameCoeff, α ≥ C ‖A‖.
   `hasBlock_power`: powers z^m of a number |z| ≤ 1 with m in digits. `ExpSum.hasBlock`: the general statement.
   `hasBlock_table hq e hf`: any scalar f(digits e) with |f| ≤ 1 is a block of depth synthDepth q (#e + 1) with one blank (register of any size).

## Steps of the frame (FrameSteps.lean)
10. `hh.evo_neg_eq l hK u Y : evo K (-u) Y = (W u)ᴴ * ((S u)ᴴ * Y * S u) * W u`, W u = G.drift h l K u, S u = G.frame h l u, K Hermitian;
    `hh.evo_neg_eq_add l hP w u Y`: for K = ∑ i, h i + (w:ℂ) • P. `hh.drift_star_mul_self`, `drift_mul_star_self`, `frame_star_mul_self`, `frame_mul_star_self`.
11. `hh.supportedOn_conj l hX s : SupportedOn (G.reach l Z) ((S s)ᴴ * X * S s)`; `hh.conj_congr hh' H hX s` (locality of the conjugate);
    `hh.norm_conj_le`, `isHermitian_conj`. `reach_union`, `reach_reach`, `iterate_reach_mono`, `torusLabels.iterate_reach_subset` (n steps: radius n F r₀).
12. EVENTS e : (ι × ℕ) ⊕ ℕ, `eventDeg e`, `G.eventOp h k Z P w e` (inl (i,m) ↦ resid h k i m, inr m ↦ (w:ℂ) • frameCoeff h l Z P m),
    `G.eventGen h k Z P w s = ∑' e, (s:ℂ)^eventDeg e • eventOp e`; `hh.isHermitian_eventOp`, `hh.summable_eventOp` (all ρ), `hh.hasSum_eventOp`,
    `hh.hasDerivAt_drift_eventGen : HasDerivAt (W for K + wP) (I • (eventGen s * W s)) s`.

## Remark for P1: exact scalars from tables distributed over the box
In the format of FMT a processor may depend on its site in any way. So a scalar F(N, j) of a number N < q^(2a) (box of side q^a) and of an index j
with ≤ E^κ values is exact: use a record whose position digits ARE the digits of N, and op = F(N, j) • 1 (`hasBlock_table` for the index j).
This covers the kernel moments M(σ, k, N), 1/x, 1/m!, and all factors of κ(m). It costs one more record per factor.

## The drift as a sum over words of events (DriftDyson.lean; coef, gen, mass, nestedComm are those of IntervalDyson.lean)
13. `DriftDyson.hasSum_conj_backward deg G hG hH hW0 hW t Y`: W' = i G(s) W, W 0 = 1, G a Hermitian ⇒
    W(t)ᴴ Y W(t) = ∑_l ((-I)^|l| coef deg t l) • nestedComm (l.map G).reverse Y (earliest letter outermost).
    `DriftDyson.hasSum_conj_forward`: W Y Wᴴ = ∑_l (I^|l| coef) • nestedComm (l.map G) Y. `DriftDyson.norm_conj_words`: ∑ of the norms ≤ exp(2 mass) ‖Y‖.
    Without stars, in any real Banach algebra: `DriftDyson.hasSum_conj`, `hasSum_conj'`, `hasSum_mul_right` (X' = X D(s)).
14. `hh.hasSum_drift_conj hb k hP hP' w t Y`: 13 for W = drift, letters = events. `hh.hasSum_evo_neg`: one step, evo K (-t) Y with S(t)ᴴ Y S(t) inside.
    `hh.norm_drift_words`. `hh.mass_events_le hb k w hN hZ hθ hη ha hx`: the mass of the events in a step of length a with weights θ (residual) and
    η (insertion) is ≤ a e^x (θ (∑ ‖h_i‖)(1+σ) x^(2k+2) + η |w| ‖P‖), x = 2 σ N b a.

## Blocks of frame-conjugated letters (FrameBlocks.lean), LEG B1
15. n ≥ #supp of all labels (torus: `torusLabels.card_supp_le`: (2 r₀+1)^2), `frameStepDepth q n F = F * synthDepth q n`.
    `hh.hasBlock_conj_pow hn l u s hB` (all spins); `hh.hasBlock_conj_restrict hn l u s hS hX hB`: from a block of `choice fun x => restrict A (X x)` to
    `choice fun x => restrict S ((S(u)^s)ᴴ * X x * S(u)^s)` for S ⊇ (reach l)^[s] A, depth d + 2 s F synthDepth q n, the same work and scale.
    `hh.hasBlock_conj_family`: s = σ(digits e) ≤ s₀ is read from the register, extra depth 2 * controlDepth q n F s₀ c #S.
    General: `freeDepthOn_layers`, `HasBlock.choice_conj`, `FreeDepthOn.freeDepth_restrict`.

## Scalars at table sites (TableRecords.lean), LEG B3
16. `exists_table_processor`, `exists_number_processor hq hL o px py e hf hS Q x`: literally the field `op` of `PathSum.Small` for the operations
    f (pairNum (digits at px) (digits at py)) (digits at e) • 1. `pairNum u v = digitNum u * q^a + digitNum v`, `pairNum_injective`,
    `exists_pairNum : x < q^(2a) → ∃ u v, pairNum u v = x`, `digitSite_injective`.

## Weights of legs and the kernel integral (LegWeights.lean), LEG B2 (c), (d), W0
17. `G.eventMass h kS Z P w θ η t`; `hh.weight_legs_le hb kS hPZ w hZ hθ hη u u' k`: (c) for all legs with k full steps (hN is not needed).
    `hh.two_mul_eventMass_le hb kS w hN hZ hθ hη ha hx : 2 * eventMass a ≤ β * a`, β = 2 e^x (θ (∑‖h_i‖)(1+σ) x^(2kS+2) + η |w| ‖P‖), x = 2 σ N b a.
18. `hh.hasSum_flowGen_legs hb kS hPZ hP hν ha w`: (d), exactly the statement of LEG.
    `hh.flowWeight_le … hm k₀`: ∑ over legs with k ≥ k₀ of momentWeight · ‖legCoef'‖ ‖legOp‖ θ^legRes η^legIns
      ≤ 2 (a+5) ‖P‖ exp(x + β a + β log(5β+1)) exp(-e^(k₀ a)/5), if 2 eventMass a ≤ β a.
19. W0: `legOp_eq_pow : legOp … w u ω = (w:ℂ)^legIns ω • legOp … 1 u ω`; `G.stepLeg h kS Z P ν a p` (p : Bool × Σ k, LegData ι k) contains the moment, the
    coefficient and the factor -i; `hh.hasSum_stepGen_legs : HasSum (fun p => (w:ℂ)^legIns p.2.2 • stepLeg p) (stepGen ν (∑ h) P w)`;
    `hh.stepGen_eq_gen : stepGen ν (∑ h) P w = IntervalDyson.gen (legIns) stepLeg w`; `hh.summable_stepLeg` (every radius): the inputs for
    `DriftDyson.hasSum_mul_right` (the Dyson series of prop); `hh.stepLeg_weight_le`: ∑_{k ≥ k₀} ‖stepLeg‖ θ^legRes η^legIns ≤ tailConst * (bound of 18, w = 1).

## Steps over legs (StepWords.lean, P1d for LEG; DysonRadius.lean). Uses CHN's MainPropagator/MainLegs. 0 sorry.
20. Dyson at a FINITE radius (DysonRadius.lean, namespace IntervalDyson): `hasSum_words_le hL hX ht` (X' = gen(s) X only for |s| ≤ T,
    letters summable at T); `hasSum_mul_right_le` (X' = X G(s), earliest letter first), `hasSum_neg_mul_left_le` (X' = -G(s) X:
    ((-1)^|l| coef) • ((l.map D).reverse.prod * X 0)); `tsum_words_le hℓ h : Summable (|coef| ∏ ℓ) ∧ ∑' ≤ exp (∑' ℓ a |t|^(deg a+1))`.
21. Bins: `prop_add`, `propInv_add`, `prop_one_eq_bins hA hB : prop A 1 = ∏_{β<B} prop (fun r => A (β/B + r)) (1/B)`,
    `propInv_one_eq_bins` (reversed product). `TermLabels.binFamily h z₀ w₀ P` (DecidableEq ι), `sum_binFamily`,
    `hh.binFamily hP hPz w₀ : G.Terms (binFamily h z₀ w₀ P) (b + |w₀| ‖P‖)`, `stepGen_shift ν K P w₀ w`.
22. `structure Cuts (K₀ N₀ m₀ nw N)`, `G.Dmain h kS Z P ν a c = mainCoeff … c.K₀ c.N₀ c.m₀ c.nw` (abbrev); U_i = propPart Dmain i,
    Ũ_l = invPart, U(τ) = truncProp Dmain c.N τ, Ũ(τ) = truncInv (CHN); `genSum D M s`, `remSum D N M s`, `defectSum D N s` (= Q(s)).
    Letters `Leg.GLetter ι = StepWords.Letter (Atom ι) = (ℕ × Atom ι × ℕ × List ℕ) ⊕ (ℕ × ℕ × List ℕ)`, `Leg.glDeg`
    (i + legIns p + l + ∑ks, resp. i + l + ∑ks), `G.glOp h kS Z P ν a c` (= `StepWords.letterOp`: U_i stepLeg p Ũ_l ∏Q_ks if i, l ≤ N
    and p ∉ mainLegs; R_i Ũ_l ∏Q_ks if i ≤ N + nw, l ≤ N; else 0), `Leg.glWeight ω ωR ωQ`.
23. `hh.hasSum_bin c hb kS hPZ hP hν ha hτ`, hτ : ∑_{i ≤ 2N} |τ|^i ‖Q_i‖ ≤ 1/2:
    HasSum (fun w => (coef glDeg τ w • (w.map glOp).prod) * truncProp Dmain N τ) (prop (fun r => stepGen ν (∑ h) P r) τ).
    `hh.hasSum_binInv …`: HasSum over ℕ × List of Ũ(τ) * Q(τ)^m * (((-1)^|w| * coef) • (w.map glOp).reverse.prod) (propInv … τ).
    Generic: `StepWords.hasSum_bin_of`, `hasSum_binInv_of` (Banach algebra, ‖1‖ ≤ 1, right inverses are inverses).
    `hh.hasSum_rest c …`: the non-main legs sum to stepGen - genSum Dmain nw.
24. `hh.weight_bin c … hω hωR hωQ hq hE` (hq : ωQ ∑ |τ|^i ‖Q_i‖ ≤ 1/2, hE : Summable ‖stepLeg p‖ ω p |τ|^ins): Summable and
    ∑_w |coef| ∏ (‖glOp x‖ glWeight x) ≤ exp (2|τ| ((‖U‖_τ · ∑'_{p ∉ main} ‖stepLeg p‖ ω p |τ|^ins + ωR ‖R‖_τ) ‖Ũ‖_τ)),
    ‖U‖_τ = ∑_{i ≤ N} |τ|^i ‖U_i‖, ‖R‖_τ = ∑_{i ≤ N+nw} |τ|^i ‖R_i‖, ‖Ũ‖_τ = ∑_{l ≤ N} |τ|^l ‖Ũ_l‖.
25. Locality: `legBound_of_isRight` (insertion-only legs: legBound = some (reach^[k+1] Z)), `iterate_reach_subset`,
    `hh.Dmain_congr hh' hPZ c H` (H: h = h' on labels inside (reach)^[K₀+1] Z) — then U, Ũ, R, Q, U(τ), Ũ(τ), Q(τ) agree by rw;
    `hh.glOp_congr_inl hh' hPZ c H hp HB` (leg bound some B, h = h' inside B), `hh.glOp_inl_eq_zero hPZ c hp` (bound none),
    `hh.glOp_inr_congr hh' hPZ c H x`.
26. R1 (LEG: stepLeg skew-adjoint) is FALSE for ν = nuF (complex kernel; K = 0 gives flowGen nuF 0 P = -P/2, Hermitian). Holds for real ν only.

## STATE AT THE PAUSE (13:45)
PROVED and building (chk.sh OK, 0 sorry, only the three standard axioms):
* StepWords.lean, DysonRadius.lean: items 20-26 above.
* LegPieces.lean (LEG's layer 2a): LEG's definitions unchanged (Leg.GPiece, legEvents, glEvents, sidedEvents, glPieces; TermLabels.pieceOp,
  glCoefS) plus `Terms.glOp_eq_sum_sides (hh : G.Terms h b) kS Z P ν a c x` (a letter = sum over the sides of its events of products of
  local pieces), `Terms.stepLeg_eq_sum_sides`, `Terms.legOp_eq_nestedComm`, `Terms.fconj_mul`, `Terms.fconj_nestedComm`, `fconj_sub`,
  `nestedComm_map_eq_sum_sides`. The statement in GateWords.lean without `hh` is FALSE (fconj is multiplicative only for a unitary frame).
  GateWords.lean still has its own copy of these definitions: LEG imports LegPieces and deletes the copy (names clash otherwise).
OPEN: FarLetters.lean. It compiles, but it holds STATEMENTS ONLY (11 sorry): DO NOT integrate it yet.
* Statements: norm_list_prod_le_exp, norm_truncProp_le_exp, norm_truncInv_mul_tsum_le_exp (norms of U(τ), U(τ)⁻¹ from ‖genSum‖ ≤ m);
  NearFar.near_weight_le, far_weight_le (words, dressing exp(Λ rad) per far letter), nearSum_mul_nearInvSum, norm_nearSum_le;
  events_of_far; TermLabels.Terms.norm_genSum_Dmain_le, stepLeg_weight_long_le, far_legs_le. Brute force found no counterexample to
  events_of_far (532316 cases) and far_weight_le (200 random alphabets, worst ratio 0.989); the others are checked on paper only.
* CHANGE against my message to LEG (LEG does not know it yet): the Hermitian-part Grönwall is not needed. norm_flowGen_le_const already
  gives ‖stepGen ν K P w‖ ≤ flowConst ‖P‖ for every Hermitian K, so norm_prop_le / norm_propInv_le bound every step.
* The header of the file also names far_letters_le, norm_nearSum_mul_truncProp_le, norm_truncInv_mul_nearInvSum_le: NOT stated yet.
* NEXT STEP: sharp/suz/trunc_proofs_draft.lean has proofs of the first three statements (by variation of constants). One try did not
  compile: ContinuousSMul / NormSMulClass ℝ (Matrix n n ℂ) are not found for the generic genSum, remSum, and one linarith fails (I only
  saw the first 40 lines of the output). Prove continuous_genSum, continuous_remSum, norm_remSum_le for an abstract normed algebra and
  specialize. Then: near words (prop of the clamped generator + hasSum_mul_right_le / hasSum_neg_mul_left_le), far words (length by
  length, S^k - S_near^k), events_of_far (omega), the long legs (flowWeight_le with mul_le_add_exp for 2β), far_legs_le, the letters.
FILES: all other files of mine have 0 sorry. MainPropagator.lean changed at 13:40 (CHN), after my last chk.sh of StepWords and LegPieces.
