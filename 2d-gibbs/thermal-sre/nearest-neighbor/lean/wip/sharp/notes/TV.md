# TV: the visits on the torus. `PatchVisitStatement q → VisitsStatement q`. Notes, 23 Dec

Files (mine): GibbsDepth/CircuitVisitsTorusAux.lean (tools), GibbsDepth/CircuitVisitsTorus.lean (setup, visits, main theorem).
Target: `theorem visits_of_patch (q) [NeZero q] (hq : 2 ≤ q) (h : CircuitVisits.PatchVisitStatement q) : VisitsStatement q`.
STATUS 13:30: PROVED (0 sorry, axioms propext, Classical.choice, Quot.sound), against CircuitVisits.lean of 12:58 and ScaleCircuits.lean of 12:59.
  `VisitsTorus.visits_of_patch`. Checked that it composes with VIS's `circuitStep_of`: for q ≥ 2, Room + PatchVisit + PhysicalFrames + ExactRepair
  give `CircuitStepStatement q r₀`. OPEN for this part: `PatchVisitStatement q` itself (PV). Neither file is imported by GibbsDepth.lean yet.
Lemmas that may be useful elsewhere (Aux): `patchGate` (gates inside a set of sites as gates on its subtype; products, sizes, blocks, cones),
  `patch_to_torus` (an identity on a patch holds on all sites), `reindexCode`, `codeDensity_glueCode`.

## 1. Parameters, in the order in which they are chosen (no circle)
q → c₀, ρ, dd (`exists_tile_codes q hq 5`) → κ₀ := ρ/4.
(C, c, P) → K := 8⌈C⌉² → C' := 100 K² → `PatchVisitStatement` at (C', c, κ₀, P) → X₁, K₁, P₁, c' → cost bound of the final stage → P' → X₀. p₁ := 8.
Given y^8 ≤ X, X^8 ≤ L, X ≥ X₀:
 tiles      6 | n, K X ≤ s, s + 1 ≤ 2 K X, s = L/n (`exists_arc_number_dvd` with 6 K X ≤ L).
 noise      δ = exp(-X^(1/20)) ≤ X^(-20), 2 q³ δ ≤ 1.
 storage    `exists_storage` with y (1024 y ≤ X, 8X ≤ s): U ⊆ R ∩ cores, u sites in every tile, s² ≤ 8192 y² u, hence u ≥ X²/(128 y²).
 y₀ := 8 y  (NOT 16 y: the ball bound is (2⌊r/16y⌋ + 3)² ≤ (⌊r/8y⌋ + 3)²). y₀⁴ = 4096 y⁴ ≤ X.
 κ := ⌊ρ u⌋ ≥ ρX²/(128y²) - 1 ≥ (ρ/4) X²/(64 y²) = κ₀ (X/y₀)².   k₁ := K₁ X + 1.
 labels     m = clog_q(X³): X³ ≤ q^m ≤ q X³ ≤ X⁵. Seed S = Fin n₀, n₀ = O(X log X), SmallUniform (K₁ X) on every tile (`exists_smallUniform`).
 messages   code j (j visits left): Fin n₀ ⊕ Rest j, Rest j = (Fin j × Fin n₀) ⊕ Unit, at most 10 n₀ + 1 digits; one D for all j.
            rate: k₁ log((s+1)²+1) + (10 n₀ + 1) log q = O(X log X) ≤ c₀ u, since u ≥ X^(7/4)/128.
 spreads    σ₉ = δ/(640 q²), σ_j = X^(-20(9-j)) σ₉, so log(1/σ_j) ≤ X^(1/20) + 180 log X + log(640 q²) ≤ X^(1/10).

## 2. The hypotheses of `PatchVisitStatement` for the visit j+1 → j of the tile b₀ (all checked)
 V = ↥(patchOf hn 2 b₀) (5×5 tiles, ≤ 100 K² X² spins), I = the 3×3 tiles around b₀ (≤ 36 K² X²), D = tile b₀ (≤ 4 K² X²), dist = Site.dist.
 list       ln = gates reached from I (`exists_cone_split`). Inside the patch: the cone has radius C·max(X^(1/8), C X) ≤ K X ≤ s.
            Length ≤ X⁴ by `PreWeakForm.count`: diameter of the patch ≤ 10(s+1) ≤ 20 K X = 160⌈C⌉² X ≤ 1000⌈C⌉² X. (This is why K may not be large.)
 marked     centers in tile b₀, supports within C len of the center.  Blocks: reindexing of the spins of a gate.
 storage    x ∈ U: in tile b₀ (distance 0 from D), or in the core of another tile (distance > X from D).
 good sets  block code = glued tile codes, good = few sites in every tile: κ and k₁ for the block imply them for every tile.
 centers    |c - noisy letter| ≤ (9 - j) σ₉ before and ≤ (10 - j) σ₉ after the visit; 10 σ₉ = δ/(64 q²).
 classes    good j b ρ := ∃ labels a, shifts s, centers c, member (p, r): ρ = codeDensity(labelVecs (code j b) p r Mg a s (labelFrame U w δ c σ_j)).
 first      good 9: COD's `exists_first_codes` (letters w' e, so the classes depend on the branch e).
 final      good 0 → pointDens: COD's `visitOK_final_code`; x₀ b = a site of the tile outside U.
 extension  the patch identity is for ω on V \ I. On the torus ω acts on everything off I: ω = Σ (operator on V \ I) ⊗ (operator off V)
            (Weyl expansion), both sides are linear in ω, and the second factor commutes with the patch.

## 3. Mismatch found (13:00, repaired in CircuitVisits.lean by CHG)
 `K₁ (X/y₀)² ≤ κ` with K₁ = K₁(C) was circular: #D ≤ C X² forces C ≥ K², and κ ~ ρ K² X²/y₀². Now a fraction κ₀ > 0 is given first
 (`κ₀ (X/y₀)² ≤ κ`), and PV chooses the order n₀ = a X with a = a(C, κ₀) small. Also added by others and satisfied here: #I ≤ C X²,
 log(1/σ') ≤ X^(1/10), and a site of I outside U.

## STATE AT THE PAUSE (13:50)
PROVED (accepted by CHG): `VisitsTorus.visits_of_patch` in GibbsDepth/CircuitVisitsTorus.lean + CircuitVisitsTorusAux.lean (0 sorry, standard axioms).
NEW TASK, TAKEN FROM GRD (agreed): R4a of `GradedTransportStatement`. NOTHING OF IT IS IN LEAN YET: HistoryBlocks.lean and
GradedTransportCircuits.lean do not exist; no scratch file was saved (the first draft of the calculus was never written to disk).
TARGET (GRD's exact statement, 13:45; objects `keptS`, `PatchHyp`, `lab` in GibbsDepth/GradedTransportHist.lean, `gr`, `inC`, `low` in GradedBlocks.lean):
  for every q ≥ 2, C ≥ 1, c > 0 ∃ X₀, K : ℕ, λ₁ > 0, ∀ data with `PatchHyp C c dist X gate len l mark D U I v τ' σ'`, X₀ ≤ X, 1 ≤ F,
  gate blocks `HasBlock (F*T) T (gateBound c X (len e)) (restrict (gate e).supp ((gate e).op − 1))`, n₀ ≤ X, X ≤ q^k ≤ q·X,
  τ : ℂ with 1 ≤ ‖τ‖ ≤ X^λ₁:
    HasFamily (F * (K*(X+T+1)^K)) (K*(X+T+1)^K) (X^(−60 : ℝ)) 0 (fun r : Word (I × Fin 2) q =>
      Graded.gr τ k (keptS C dist X gate len l mark D U I v τ' σ' n₀ (lab r)) * extendOp (Graded.inC V k) (Graded.low k 0))
  (I would add 1 ≤ n₀, to write trunc n₀ = lo (n₀ - 1); tell GRD.)
PLAN (on paper, checked; ~2000 lines). Notation: G φ = gr τ k φ, P₀ = extendOp inC (low k 0), all operators on Ŵ = (V ⊕ Fin k) ⊕ (I × Fin 2).
 1. HistoryBlocks.lean: TWO-SIDED BLOCKS of maps T on operators: `TwoSided d w α T := 0 < α ∧ ∃ P Q circuits of depth d on W ⊕ Fin w,
    ∀ A, (blankIn w)ᴴ (P (A ⊗ 1) Q) blankIn w = α⁻¹ T A`. Rules: of_embedding, mono, apply (one use of the block of A), id, left_mul,
    right_mul (by blocks), comp (scales multiply, depth/work add), sum (index register, select circuits as in `sum_of_select`, scale Σ|c_i| α_i),
    pme x a b Y := 1_x ⊗ ⟨a|_x Y |b⟩_x (scale 1, depth 2, one work spin x': shift |0⟩→|b⟩ on x', SWAP(x,x'), A, SWAP, shift back).
 2. Identities (single label): ptrace_x(Y·(c at x)) = Σ_ab c(a,b) pme x b a Y; G is a ring hom (`gr_mul`);
    G(avg x ξ A) P₀ = Σ_{m<4} τ^m S^m Σ_ab c_m(a,b) pme (inV x) b a (G(A) P₀)  (S^m commutes with G(A); coefficients of newCoef vanish for m ≥ 4);
    G(lo θ φ) P₀ = Low_θ G(φ) P₀ (`low_mul_gr`), hi = 1 - lo, trunc n₀ = lo (n₀-1). Then sweep/sweeps/lev/kept by induction:
    G(kept) P₀ = Σ_{j ≤ N} Lo_{θ j} Λ_j ⋯ Λ_1 (G(A₀) P₀), Λ = Trunc ∘ (sweep map)^{n₀} ∘ Hi, sweep map = composition of step maps
    T_x(Y) = Avg_x(Y) + Ĝ(K_x)(Y - Avg_x(Y)), K_x = 1 - Fi·Fx x.
 3. Labels: lift with `choice` (choice linear, multiplicative, pme at a V-spin commutes with choice); the label weights become right
    multiplications by register-diagonal operators D_{m,ab} = choice(r ↦ c_{m,r}(a,b) • 1) on 2 register spins (`HasBlock.of_norm_le`).
 4. Blocks of G(K_x), G(A₀): products of ≤ 4|l| factors 1 + a_i (gates: `HasBlock.gr_monomial`; inverses: G(sinv(gS e)) = Σ_{i<q^k} (-N)^i,
    N nilpotent; adjoints: `gr_adj`), telescoping Π(1+a_i) - 1; scale ≤ 9 X^(-95) for λ₁ ≤ min(c/2, 1)/2.
 5. Scales: step ≤ 1 + X^(-15) (Avg ≤ 1 + q²(η + 2X^(3λ₁-20)), η = X^(-30) for the zero entries), ≤ 2C X⁶ steps per level path,
    N + 1 ≤ X + 2 levels: total ≤ (X+2)·2·9X^(-95) ≤ X^(-60). Costs: bounded nesting (≤ 5 sums), so depth F·poly(X,T), work poly(X,T).
NEXT CONCRETE STEP: write HistoryBlocks.lean (part 1) and compile it; then part 2 in GradedTransportCircuits.lean.
