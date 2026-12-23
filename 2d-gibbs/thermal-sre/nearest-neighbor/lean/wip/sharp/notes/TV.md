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
