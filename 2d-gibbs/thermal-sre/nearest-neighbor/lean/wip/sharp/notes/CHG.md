# CHG: change of scale with circuits (group C1). Design, 23 Dec

STATUS 16:50. CHAIN OF C1 (all statements in my files; "PROVED" = 0 sorry, standard axioms):
  CircuitScalesStatement ⇐ CircuitStepStatement                         PROVED (ITR, ScaleIteration.lean `circuitScales_of_step`)
  CircuitStepStatement ⇐ Room + Visits + PhysicalFrames + ExactRepair   PROVED (VIS, CircuitStep.lean `circuitStep_of`, needs 2 ≤ q)
  ExactRepairStatement                                                    PROVED (ROOM, ExactRepair.lean `exact_repair`)
  RoomStatement (ROOM), PhysicalFramesStatement (PHY)                     in progress
  VisitsStatement ⇐ PatchVisitStatement                                 PROVED (TV, CircuitVisitsTorus.lean `visits_of_patch`, 2 ≤ q)
  PatchVisitStatement ⇐ GramBlocksStatement + GradedTransportStatement  in progress (PV, with PAR: average, COD: column blocks)
  GramBlocksStatement                                                     PROVED (GMB, GramBlocks.lean `gramBlocks`, needs 2 ≤ q)
  GradedTransportStatement                                                OPEN (GRD reported; parts R1-R4 in sharp/GRD.md)
  CircuitAmplitudes ⇐ CircuitScalesStatement                              TOP
STATUS 15:00. Lean files of CHG (all compile, no sorry, standard axioms; lines ≤ 110 characters):
  GibbsDepth/ScaleCircuits.lean   vocabulary + target statements: `ExactData`, `FrameGates`, `ScaleResolution`, `ScaleResolutionI`,
     `PhysicalFramesStatement` (PHY; sparse set Rm of unknown sites), `RoomStatement` (ROOM; rate with output c; data at sizeBound/8),
     `StagesStatement` (VIS: PROVED), `ExactRepairStatement` (ROOM: PROVED, ExactRepair.lean), `CircuitStepStatement` (VIS assembles it,
     CircuitStep.lean), `VisitWeak`, `VisitUnitary`, `visitPB`, `visitPW`, `VisitsStatement` (agreed with VIS), `ResolvedBy`, `VisitOKBy`.
  GibbsDepth/ColumnEncoders.lean  PROVED: Lemma 33 (`extU_mul`, `extU_mem_unitary`, `isUnit_extK`), `HasBlock.of_order` and its tools.
     STATEMENT `GramBlocksStatement` (GMB proves it; B, W fixed first, then blocks for every N).
  GibbsDepth/CircuitResolution.lean  `CircuitScalesStatement` (start x, end l; output constant K' in F), `CircuitResolutionF` (with the
     per-gate depth conjunct for TOP). ITR proves CircuitStep → CircuitScales; TOP proves the corollary for `CircuitAmplitudes`.
  GibbsDepth/CircuitVisits.lean   codes of the visits (`noisyLetter`, `relDev`, `labelFrame`, `firstCenter`, `seedOf`, `labelVecs`),
     PROVED `sum_char_vecMulVec`, `average_columns_char` (exact average with characters, D7), STATEMENT `PatchVisitStatement` (one visit
     on a patch). Open: TV (`VisitsStatement` from `PatchVisitStatement`) and PV (`PatchVisitStatement` from GMB + GRD), section 5.
Helpers for C1: COD (codes, GradedGram, CodeBlocks, FinalCode/FinalVisit = final stage PROVED; now: D5 first codes `first_codes`),
  GRD (`GradedTransportStatement` with (a)-(d), (c'), (c''); proofs in progress), PHY, ROOM (exact_repair PROVED; room in progress),
  VIS (stages PROVED; assembly CircuitStep.lean), GMB (GramBlocks.lean), ITR (ScaleIteration*.lean).

GRADING (agreed with COD; GRD's `graded_transport` uses it: `oldOne`, `newOne`): gates g_e(t) = 1 + t^(d_e) b_e (d_e = 1 short, = length long);
  at non-storage sites with letter w: old basis ξ_old(w', t) = |w⟩⟨w| + t²(c₀ − |w⟩⟨w| + σ H_w'), new densities ξ_new(z, t) = |w⟩⟨w| + t²(τ' − |w⟩⟨w|)
  + t³ σ' H_z; storage 1/q. Reason: long gates (supports ~ a²X² non-storage sites) must see < n₀ deviating sites at order < n₀ (COD's good sets),
  and corr_x = O(t) (COD: the old labels are only k-wise independent).

The design below was written at 11:00 as a PAPER design; the Lean statements named above now replace its informal statements.

## 0. What is different from the master document (section 6), and why
D1 RANGE OF THE CIRCUITS (checked). An ideal unitary W of the change of scale acts on a patch of diameter K X. A circuit for it needs S₀ = poly(X)
   blank sites, hence sites at distance ρ ≥ S₀^(1/2) >> X. So "exact circuit" and "layers of diameter K X" cannot hold for the same list. The branch
   has to carry both lists, `us` (exact circuits, range ρ = X^p') and `vs` (ideal, range K X), and a relation (`range` in section 1).
D2 ACCURACY e^(-aE) (checked). "For every accuracy with cost poly(X, log 1/δ)" is not enough for the consumers: δ = e^(-aE) would cost poly(E). All gates
   of the final list must be EXACT finite objects of cost poly(X). Exactness comes from `data_repair`.
D3 REPAIR OF DEFECTS ON BLANK SITES (checked, this is the dangerous point). `data_repair` needs errors ≤ exp(-X'^(2a+6)) where X' bounds the DIAMETER of the
   defects. A defect of a circuit lives also on its S₀ blank sites, so X' ≥ S₀^(1/2). If S₀ grew like a power of log(1/δ) (as in `NearBlock T δ a`, one
   number T for depth and work), this would be circular. Way out: TWO levels of accuracy.
   Level 1: round all input gates once (accuracy N₁ = poly(X), supports unchanged, repaired at scale X). After that all data are exact and finite, S₀ = S₀(X) fixed.
   Level 2: W and B are convergent series in these exact data. More accuracy N₂ costs depth poly(N₂) but only O(log N₂) more blanks (powers with reuse of
   the work, `HasBlock.powerSum`, `sum`). So N₂ := S₀^40 is allowed. Consequence: WORK and DEPTH must be counted separately in all our blocks.
D4 LONG THERMAL GATES (checked). Gates of length up to C X must be included (if lengths between X^(1-ε) and X were left to the consumer, the ideal unitaries of range X
   would destroy the rate). Their supports have up to C X^2 sites, so codes that hide only k = X^(3/2) sites are not enough, and few-site expansions with blocks
   would be a second copy of P1. Instead: the code hides every set that contains at most a FRACTION ρ_q of the storage sites (linear distance); words of
   total length < a X lie in discs of total radius C a X. Off the storage sites the noise is graded: only few sites deviate from the pure letter.
D5 NO CONVERSION STAGE (checked against the statements, not in Lean). The product input is an exact average of codes over the members of the ensemble; the first
   visit may start from any member. The conversion visit of `ChangeOfScale.lean` is not needed.
D6 UNITARIES ON THE WHOLE PATCH (checked). W must be right on ALL states of its patch with blank work, not only on ran L: the consumers use sublists of the weak gates.
   So Lemma 33 (explicit extension) is needed after all; W_phys = Enc_M Enc_L^† alone is not enough. With a flag site it is short: A, B, C isometries, ranges of A, B
   nearly orthogonal to that of C, U = 1 - D K⁻¹ D†.
D7 SIGNS. The random signs of `amp` (arbitrary functions on seeds) are not efficient. Use characters of (Z/q)^S instead: they kill the same cross terms.
D8 COMMON FACTOR (checked). One cost number T is enough for the first step: T(l0) = e^(O(l0^2)) = E^(o(1)), and l2 = E^γ is larger than any power of it.
   What matters separately is the frame radius ρ_y, with ρ_y^p₁ ≤ X, and the sizes ≤ X^(-110).

## 1. Output (accepted by FMT and TOP; TOP's FastInputs.lean v3 uses it)
Vector gprod (hs ++ ws ++ us) |w⟩.  hs: diameter ≤ ρ, size ≤ exp(-ρ^2).  ws: diameter ≤ K X, size ≤ exp(-c X log X).  us: unitary, diameter ≤ ρ, exact circuit.
Gates of ws: exact block of g.op - 1, cost ≤ X^p, scale exp(-c X log X). Gates of hs: `SeriesBlock` y (1 + r)^-1 with
  y, r exact (see O4), NOT an exact block of g.op - 1. Blocks of g.inv - 1 are not needed by anybody (FMT, 11:50).  Ideal list: vs unitary of diameter ≤ K X, ds of diameter ≤ ρ and size ≤ exp(-ρ^2),
  range: v = w on J ⟹ gprod us v = gprod ds (gprod vs v') with v' = w on {y | nbhd {y} ρ ⊆ J}.

## 2. One step y -> X
A ROOM (from `noisy_resolution`, `exists_frame`, `data_repair`): exact resolution of V_X V_X† into branches  us_z · wprod l_z · (noisy input) · …, where every gate of
  l_z has an exact finite block, us_z is an exact circuit of range ρ_y, and l_z is in `PreWeakForm` with a larger constant (the repair gates of level 1 enter as gates of
  length ~ C X and size exp(-X^2)). `making_room` does not say where its short gates come from, so its proof has to be repeated with this information.
B VISITS: for one branch the exact resolution with ideal unitaries: ∏ B_j W_j |in⟩, 9 stages, 4 rounds each, and the final stage (COD's exact encoder).
  Per visit: L = G₋ (U ⊗ 1), M = G (V ⊗ 1), Δ = L†L - M†M, B = (1 + DΔD†)^(-1/2), W = unitary extension of L ↦ B⁻¹ M.
  Small block of Δ by analyticity: Δ_t is analytic for |t| ≤ 2τ, τ = X^λ, has blocks of bounded scale there, and vanishes at t = 0 to order n₀ = a X. Then
  Δ_1 = Σ_j γ_j Δ_(t_j) over roots of unity with Σ |γ_j| ≤ 2 τ^(-n₀) = exp(-λ a X log X), an ordinary `HasBlock.sum`. No counter register is needed on my side.
  Order of vanishing as `=O[𝓝 0] t^n₀`: expansions, exact hiding, k-wise independent labels, GRD's trace identity.
  Then conjugate the B_j by the ideal W's: G_id · U_id |in⟩.
C PHYSICAL CIRCUITS: only for U_id |in⟩ (no weak gates in between, so undoing a known exact circuit makes the letters exactly blank). Induction over sparse sublayers
  with big blocks: undo, use blanks, redo. The range grows by a constant factor per sublayer; the number of sublayers is an absolute constant.
D REPAIR at scale X' = ρ with accuracy N₂, `data_repair` a second time. This gives hs.
Iterate: l0 (exact synthesis) -> l1 = (log E)^p -> l2 = E^γ. Condition for the second step: exp(-c l1 log l1) ≤ l2^(-110), so p ≥ 2, and ρ(l1)^p₁ ≤ l2.

## 3. Parts given to helpers (all with Lean statements)
 PHY = part C (`PhysicalFramesStatement`), ROOM = part A (`RoomStatement`) and the repair (`ExactRepairStatement`), VIS = stages (`StagesStatement`, done),
 GMB = Lemma 23/33 with blocks (`GramBlocksStatement`), ITR = iteration (`CircuitStepStatement → CircuitScalesStatement`). TOP did T1, T2.
 CHG keeps: one visit and `CircuitStepStatement`.

## 4. Open points (honest list)
 O1 GRD adopted stopping by degree (left version, closed form); in progress in GradedTransport.lean.
 O2 COD has accepted linear distance, k₁ sites off U, and frames f = |w⟩ + O(η), η = √δ (COD's statement, proofs in progress there).
 O3 closed: TOP accepted section 1 and proved the consumers (`sharp_large_of_inputs`, FastUpdates.lean).
 O4 CORRECTED. The first version of this note said that exact blocks for the INVERSES of the approximate amplitude come from InverseBlocks.lean (Lemma 34). That was
    WRONG: the header of that file states that Lemma 34 is not formalized. So the hypothesis `ExactBlocks` of `data_repair` (g' AND g'^-1 exact) cannot be met at
    present for the thermal gates. Way around it (paper argument, not in Lean): for g' = 1 + b, b exact, put E0 = product of the truncated Neumann sums. Then
    V' E0 = 1 + r with r exact and tiny, so V'^-1 = E0 (1 + r)^-1, and a repair gate is H - 1 = V' (K - 1) V'^-1 = y (1 + r)^-1 with y, r exact finite blocks of tiny
    scale. This is a `SeriesBlock` of FMT, and for our own use a convergent series in exact data (D3 still holds). It needs a version of `data_repair` whose conclusion
    exposes the structure of the gates (`IsRepairGate`), from the existing `exists_weights` and `exists_repairLayers`. The gates of the initial amplitude are
    synthesized exactly together with their inverses.
 O5 Repair gates of level 1 have diameter 6·768·C₁·X. The tile constant must be chosen after that. No circularity seen, not yet written out.
 O6 Order of the constants in `CircuitAmplitudes`: p must be independent of γ. The number of sublayers and the powers are absolute, so this should hold.

## 5. One visit: contract and proof plan (13:50). Lean: GibbsDepth/CircuitVisits.lean (compiles)
CONTRACT: `CircuitVisits.PatchVisitStatement q` (patch of ≤ C X⁴ spins; circuit version of `ChangeOfScale.T1Body`). Consumers:
  TV: `VisitsStatement q` (ScaleCircuits.lean, agreed with VIS) from `PatchVisitStatement q` + COD's `exists_final_unitary` (FinalCode.lean).
  PV: `PatchVisitStatement q` from `GramBlocksStatement q` (GMB) and `GradedTransport.GradedTransportStatement q` (GRD) as hypotheses.
TV plan (adapt `ChangeOfScale.visitOK_main`, `TileCodes.exists_setup`, `glue_old`, `glue_codes`):
  tiles: side in [K X, 2 K X], 6 ∣ n; noise δ = e^(-X^(1/20)); resolve the noise with N = Uᶜ (`StorageSites.resolve_noise`): U on the mixed
  spins (`exists_storage`, y₀ = 16 y), every other site a noisy letter with rate δ and a random pure letter w'. Codes per tile
  (`exists_tile_codes`, κ = ⌊ρ u⌋, k₁ = K₁ X) for the message types Y_j = S ⊕ Y_(j-1), Y_0 = S ⊕ Unit; seed S of size ≥ (m+2) K₁ X with
  SmallUniform (K₁ X) generators (as in exists_setup). Spreads σ_j = X^(-20 (9-j)) σ₉, σ₉ ≤ δ/(640 q²), log(1/σ₀) ≤ X^(1/10).
  good j b ρ := ∃ (labels a s, center c with ‖c − noisyLetter δ w‖ ≤ (10 − j) σ₉ off U, member p r), ρ = codeDensity (labelVecs c_j p r Mg a s (labelFrame U w δ c σ_j)).
  FIRST CODES (D5, exact): with c₉ := noisyLetter δ w − σ₉ (1−θ) H_a we have nextCenter m c₉ σ₉ a = noisyLetter; for a FIXED seed l and
  uniform independent shifts s the labels shortLabel Mg a l s are independent with law labelLaw (a x) (`pickLabel` + uniform shift), so
  avg_s Π_x labelled(c₉, σ₉, ·) = Π_x noisyLetter, and `Code.average` (members p, r) gives product input = avg_(s,p,r) codeDensity(...) EXACTLY.
  Visit: block code = glued tile codes (`StorageSites.blockCode`), messages reindexed to S_A ⊕ (S_A ⊕ Y'_A); split of the list
  (`exists_block_split`), patch identity embedded into the torus, `CircuitStages.resolvedBy_of_replacement` (VIS). Final visits: COD.
PV plan (all on V ⊕ Reg with Reg = new message digits S ⊕ Y'; GMB with Sin = I, Sout = Reg):
  L_t = G₋(t) · T₂(t) (T₂ = COD's transferOp of the new code with graded new frames, extended by 1 on V \ I);
  M_t = G(t) · T₁(t) · Amp_t · Prep_k, where Prep_k puts Σ_l χ_k(l) Nd^(-1/2) |l⟩ on an old-seed register (WORK of the block, blank at the
  end because T₁ consumes the whole old message), Amp_t = diagonal √C_t(z'(λ), z(l)) (labels computed into work registers, GRD (d) block of
  C_t − 1, binomial series for √), χ_k a character of (Z/q)^S (D7). At t = 0: C_0 = 1, G(0) = G₋(0) = 1, so L₀ = T₂(0), M₀ = T₁(0) Prep_k
  are exact partial isometries (exact hiding at t = 0: pure letters); EL, EM small (COD `hasBlock_cols_sub`; C_1 − 1 has a block at scale
  2·(1/100)·(X^λ/2)^(-1) by `HasBlock.of_order` with n₀ = 1, since C_t − 1 = O(t)); flag Cf: COD `h.flag` (Cf†T(0) = 0 for both codes).
  Δ_t = M_(t̄)† M_t − L_(t̄)† L_t = O(t^n₀): COD `isBigO_gram_graded` for both codes (hgood from the sparsity of U: storage in the support of a
  word of degree < n₀ ≤ C²a²X²/y₀² + O(X^(5/4)/y₀² + X) ≤ K₁ (X/y₀)² when y₀⁴ ≤ X), the character average kills l ≠ l'' at order < n₀,
  GRD (c) and (c'') (coefficients of C_t are sums of juntas on ≤ n + X^(3/4) labels) make the average over the old seed exact mod t^n₀
  (SmallUniform (K₁ X)), GRD (a) turns Tr(Ω_t F) into Tr(ξ_new F₋) mod t^n₀; real coefficients (c') give conj √C_(t̄) = √C_t.
  Blocks of L_t, M_t for |t| ≤ X^λ/2: COD `hasBlock_cols`, GRD (d), gate blocks (graded gates 1 + t^d (g − 1)). Coefficient bounds of Δ_t on
  |t| ≤ X^λ/2 from `LetterFrames.exists_coeffs` (holomorphy: COD `differentiableAt_cols`, `differentiableAt_conj`); vanishing below n₀
  from `coeff_eq_zero_of_isBigO`; then `HasBlock.of_order` at τ = X^λ/4: block of Δ_1 at scale ~ e^(-λ a X log X / 2).
  GMB → B, W (fixed), blocks of B − 1 and circuits of W for every N; compress the register (work + #Reg).
  Weights: GRD (b) at t = 1 + `ProductLaws.product_laws` → g(a') with Σ_z (Σ_a' g plaw) Ω_1(z) = Π τ', hence Σ_a' g Σ_z plaw(a',z) C_1(z,w) = 1
  (as `coords_average`); C_1 ∈ [99/100, 101/100] from (d) at t = 1. Exact average over (a', s', k): character version of
  `average_columns` / `codeDensity_eq_average` / `conj_term` (signs ε replaced by χ_k: avg_k χ_k(l) conj χ_k(l'') = [l = l'']).
