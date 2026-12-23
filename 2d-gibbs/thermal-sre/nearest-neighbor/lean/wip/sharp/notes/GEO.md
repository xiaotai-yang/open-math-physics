# GEO: geometry of the executor and preparation of the key

STATUS: EVERYTHING BELOW IS PROVED, no sorry, axioms propext / Classical.choice / Quot.sound.
Files: GibbsDepth/KeyPreparation.lean (laws of keys), GibbsDepth/ExecGeometryAux.lean (tools), GibbsDepth/ExecGeometry.lean (programs, main theorems).
Import `GibbsDepth.ExecGeometry`.

## 1. What CUT and FMT deliver: a `RegionProgram`
```lean
structure RegionProgram (L q : ℕ) [NeZero L] [NeZero q] (Z : Finset (Site L)) (c R s d T : ℕ) where
  K : Type                      -- digits of the key
  ι : Type                      -- regions
  [fintypeK : Fintype K] [decK : DecidableEq K]
  w : ℕ                         -- private blanks of one region
  w' : ℕ                        -- further spins for the preparation of the key
  p : Word K q → ℝ              -- law of the key
  Q : ι → Finset (Site L)       -- data of a region
  G : ∀ ρ, Word K q → Op (Q ρ) q
  rounds : List (List ι)
  law : KeyLaw d w' p
  block : ∀ ρ, HasBlock d w 1 (choice (G ρ))
  nodup : rounds.flatten.Nodup
  length_le : rounds.length ≤ c
  disjoint : ∀ l ∈ rounds, l.length ≤ R ∧ l.Pairwise fun ρ ρ' => Disjoint (Q ρ) (Q ρ')
  data : ∀ ρ, Q ρ ⊆ Z
  area : ∀ ρ, #(Q ρ) + Fintype.card K + w ≤ s ^ 2
  area_key : Fintype.card K + w' ≤ s ^ 2
  work : (4 * rounds.flatten.length + 1) * Fintype.card K + rounds.flatten.length * w + w' ≤ T

def RegionProgram.op P := ∑ κ, (P.p κ : ℂ) • (P.rounds.flatten.map fun ρ => embed (P.Q ρ) (P.G ρ κ)).prod
```
* `choice G` (Blocks.lean) acts as `G κ` on the data if the key register has the word κ. So a region gives ONE free circuit of
  depth d on (data ⊕ key ⊕ Fin w) whose blank matrix element is `choice G`. The circuit itself need not be diagonal in the key.
  The region sees the WHOLE key and need not return its blanks. The rules in BlockRegisters.lean (`HasFamily`) are for `choice`.
* REGIONS MAY OVERLAP between different rounds (translated meshes: Q ρ = base box + margin, 4 colours = 4 rounds).
* The regions can be any sets of sites, no shape is needed: only #Q + |K| + w ≤ s^2 counts. Unit scale: put other scales into G.
* Errors are handled outside: only `‖α • P.op - U₀‖ ≤ δ` enters.

## 2. Rules for programs (namespace RegionProgram)
* `work_le P`: the left side of `work` is ≤ (5 (c R) + 2) s^2, always. So T never matters up to constants.
* `mono P (hZ : Z ⊆ Z') (hc) (hR) (hs) (hd) (hT) : ∃ P' : RegionProgram L q Z' c' R' s' d' T', P'.op = P.op`
* `mul P₁ P₂ : ∃ P : RegionProgram L q Z (c₁ + c₂) R (2 * s) d ((5 * ((c₁ + c₂) * R) + 2) * (2 * s) ^ 2), P.op = P₁.op * P₂.op`
* `affine (hq : 2 ≤ q) P (hR : 1 ≤ R) (hs : 1 ≤ s) (huv : ‖u‖ + ‖v‖ ≤ 1) :
    ∃ P' : RegionProgram L q Z (c + 1) R (2 * s) (controlDepth q s d) ((5 * ((c + 1) * R) + 2) * (2 * s) ^ 2), P'.op = u • 1 + v • P.op`
  with controlDepth q s d = d * synthDepth q 3 + 2 * (synthDepth q 2 + (2 * Nat.log 2 s + 2)) + 1.
* `supportedOn_op P : SupportedOn Z P.op`

## 3. What TOP gets
```lean
theorem phaseCircuits_of_programs (q) (hq : 2 ≤ q) : ∃ C : ℕ, ∀ {L w l X₁ Xd Xw X₂ c R s d T D α δ},
    0 < α → α ≤ 4 → δ ≤ 1 / 4 → Xd ≤ Xw → 2 * Xw ≤ X₂ → 2 * Xw + 1 ≤ L → 0 < s → s ≤ 2 * Xw + 1 →
    R ≤ ((2 * Xw + 1) / s) ^ 2 →
    (∀ x, SupportedOn (nbhd {x} Xd) (rowProj (gateRow l w) (nbhd {x} X₁))) →
    (∀ x z, ‖z‖ = 1 → ∃ P : RegionProgram L q (nbhd {x} Xd) c R s d T,
      ‖(α : ℂ) • P.op - phase (rowProj (gateRow l w) (nbhd {x} X₁)) z‖ ≤ δ) →
    C * ((c + 1) * (Xw + 1 + d * s)) ≤ D → PhaseCircuits w X₁ Xd Xw X₂ (T + 2) D (11 * δ) l
```
C = 1100 + 16 ctlConst q depends only on q. T is the number of blank sites (2 more are used by the amplification). In between:
* `RegionProgram.boxBlock P (hn : n ≤ L) (hs : 0 < s) (hsn : s ≤ n) (hR : R ≤ (n / s) ^ 2) (hZ : Z ⊆ box a b n n) (hA : A ⊆ box a b n n)
  (hZA : Disjoint Z A) (hT : T ≤ #A) : BoxBlock a b n (execDepth c n s d d) 1 (Z ∪ A) A P.op`: the lattice block (`BoxBlock`, KnownWord.lean),
  depth `execDepth c n s d d = (12 c + 48) n + (c d + 2 d)(8 s + 2)`, blanks = any set A of T sites of the box. Works for n = L too.
* `BoxBlock.amplify`: Proposition 4 in a box, for any BoxBlock close to a unitary: 2⌈α⌉+1 uses and 2⌈α⌉ reflections of depth C n.
* `BoxBlock.smul_pos`.
Which amplification: `HasBlock.amplify` is for free circuits (its reflections would cost a factor log or N^2 on the lattice), `exists_borrowed_circuit`
turns a finished free circuit into a lattice circuit and costs the factor 16 Xw per free layer. Neither is good enough here, so the lattice version
uses the abstract `amplification` with the exact phases `exists_box_phase` as reflections.

## 4. Laws of the key: `KeyLaw d w p`
```lean
def KeyLaw (d w : ℕ) (p : Word K q → ℝ) : Prop :=
  ∃ P : Op (K ⊕ Fin w) q, FreeDepth d P ∧ ∀ κ, p κ = ∑ g : Word (Fin w) q, ‖P (Sum.elim κ g) 0‖ ^ 2
```
The w further spins may end in any state (garbage is allowed, since the preparation is undone).
Rules: `mono`, `of_embedding` (digits and garbage in any place), `of_synthesis` (few digits), `product` (independent digits, ONE layer), `uniform`,
`geometric` (digits of m < q^l with weights lam^m, ONE layer), `prod`, `pi` (many groups in parallel), `reindex`, `marginal`,
`compute` (append digits computed by a circuit, garbage allowed), `flagged` (string prepared if its flag is 1, else blank).
`HasBlock.key_average`: the free version (LCU with private randomness, for processors): choice A at (d, w, α) and KeyLaw d' w' p give
∑ κ, p κ • A κ at (d + 2 d', |K| + w' + w, α).

## 5. Keys with slots (used by FMT and CUT)
n slots, each with a flag digit (`none`) and a record of digits B (`some b`), all independent; unused slots hold random junk:
```lean
slotLaw lam p (κ : Word (Fin n × Option B) q) = ∏ i, flagLaw lam (κ (i, none)) * p (record i)      -- flag 1 with probability lam / (1 + lam)
UsesFirst m κ : the used slots are the first m ones;   slotRecord κ i : the record in slot i
keyLaw_slotLaw (hq) (0 ≤ lam) (h : KeyLaw d w p) (1 ≤ d) : KeyLaw d (n * w) (slotLaw lam p)
sum_slotLaw (hq) lam (hp : ∑ r, p r = 1)
  (h1 : ∀ m ≤ n, ∀ κ, UsesFirst m κ → W κ = F ((List.ofFn (slotRecord κ)).take m))
  (h2 : ∀ κ, (∀ i, κ (i, none) = 0 ∨ κ (i, none) = 1) → (∀ m ≤ n, ¬ UsesFirst m κ) → W κ = 0) :
  ∑ κ, slotLaw lam p κ • W κ = ((1 + lam) ^ n)⁻¹ • ∑ m ∈ range (n + 1), lam ^ m • ∑ r : Fin m → Word B q, (∏ j, p (r j)) • F (List.ofFn r)
```
DEVIATION FROM THE MASTER DOCUMENT: the law "ν(m) ∏_{i<m} p_rec(κ_i), last n - m slots blank" is not used. The independent slots give the same sums
with the scale (1 + lam)^n ≤ e^(n lam) instead of 1/(1 - lam), and the preparation is one layer.

## 6. How the geometry is done (for the write-up)
Every permutation of a box of side n costs 4 n layers, whatever the distances. So: (a) the key is prepared in one small square; (b) it is copied to
(m+1)^2 places, m = √(number of regions), by two passes along lines: the m+1 places of a digit are made neighbours by one permutation, and
the letter is passed on in m layers (m ≤ c n), so no doubling and no nested boxes are needed; (c) for every round one permutation brings the data, the key copy and
the blanks of each region to its own square of side s, where the free circuit runs at the cost 8 s + 2 per layer, all regions in parallel;
(d) everything is undone. Total (12 c + 48) n + (c + 2) d (8 s + 2).

## 7. EXEC assembly (second task, with CUT): the region operators and the identity

Files (mine): ExecCells.lean (shared definitions, the interface `Exec.RegionCircuitsPoly q`), ExecMesh.lean
(arithmetic of cells on a cycle), ExecSupport.lean (windows, supports, positions in cells, used cells),
ExecCount.lean (crossings, chunks, exact padding), ExecAlgebra.lean (products with separators, factorization over
cells, multilinearity, Weyl expansion on a part), ExecIdentity.lean (the identity for one path), ExecRegions.lean
(rounds, disjointness, size and diameter of the data of a region), ExecAssembly.lean (ExecTheorem; in progress).

Interface for CUT (ExecCells.lean): `RegionCircuitsPoly q := ∃ C K, ∀ L a b e m T S 𝒟 h, 1 ≤ h →
shifts S * stride S ≤ 𝒟.D → 𝒟.J ⊆ digitBox q a 𝒟.o → 𝒟.X.Small T S (digitBox q a 𝒟.o) (readSite 𝒟.o 𝒟.px 𝒟.py) →
∃ θ ∈ [1/2, 1], ∀ ρ, ∃ G : Word (KeyDigits m b S) q → Op (𝒟.base h ρ) q,
HasBlock (C * (𝒟.D + 𝒟.costBase m T) ^ K) (C * (h ^ 2 + m + 1) * 𝒟.costBase m T ^ K) 1 (choice G) ∧
∀ κ with flags 0/1, embed _ (G κ) = if ρ = (0,0) ∧ ¬ UsesFirst (nUsed κ) κ then 0 else 𝒟.regionOp θ h ρ (usedSlots κ)`,
`costBase = T + S + a + b + Nat.log 2 (m + 1) + Nat.log 2 D + 2`.

Main proved statements (0 sorry):
- `Setup.supportedOn_regionOp (hX : Small T S box readSite) (hD : shifts S * stride S ≤ 𝒟.D) θ h ρ s :
  SupportedOn (𝒟.base h ρ) (𝒟.regionOp θ h ρ s)` (ExecSupport).
- `Setup.relCoord_lt`, `Setup.cellPos_injOn`, `Setup.nbhd_subset_cellSites`, `Setup.home_winSite_mem_touched`
  (for CUT's tables).
- `Setup.padExp_add (hD) s : padExp (tr s) s + 2 winCard S nCross (tr s) s + cutExp D nCutAll (tr s) s = 2 n`.
- `Setup.sum_labels_prod_regionOp (hX) (hD) (hJ) (hL : 2 S + 1 ≤ L) (hR : 𝒟.Covers h Rs) θ (r : Fin n → Word (Fin b) q) :
  ∑ l, (Rs.map fun ρ => 𝒟.regionOp θ h ρ fun i => mkSlot (r i) (l i)).prod =
    (θ ^ n * q ^ (2 winCard S n - 2 n)) • (X.coef (records) • X.sepWord ep (q ^ e) (letterProj J w) (records))`.
- `Setup.covers_rounds`, `Setup.pairwise_round`, `Setup.card_base_le : #(base h ρ) ≤ ((h + 2) D) ^ 2`,
  `Setup.diam_base_le : DiamLE (base h ρ) (2 (h + 2) D)` (ExecRegions).

## STATE AT THE PAUSE (GEO, EXEC assembly)

All my files compile, 0 sorry each (checked with chk.sh at the pause); none is imported by GibbsDepth.lean yet:
ExecCells.lean 279 lines (shared definitions + interface `Exec.RegionCircuitsPoly q`, agreed with CUT/CLS),
ExecMesh.lean 191, ExecSupport.lean 443, ExecCount.lean 183, ExecAlgebra.lean 451, ExecIdentity.lean 668,
ExecRegions.lean 259, ExecProgram.lean 195. Import chain: ExecCells → ExecMesh(Mathlib only) → ExecSupport →
ExecCount → ExecIdentity (+ ExecAlgebra, ClassicalDigits) → ExecRegions → ExecProgram.

Proved (main names, namespace GibbsDepth.Exec, mostly Exec.Setup):
- Mesh: `Mesh.walls_far` (two walls ≥ D apart), `Mesh.window`, `Mesh.near`, `Mesh.exists_wall`, `Mesh.wall_cases`.
- Supports (for CUT): `Setup.supportedOn_regionOp`, `supportedOn_regionOp_cells`, `supportedOn_cellSeq`,
  `supportedOn_itemOp`, `touched_of_not_crosses`, `nbhd_subset_cellSites`, `relCoord_lt`, `cellPos_injOn`,
  `home_winSite_mem_touched`, `used_of_mem_touched`, `used_of_mem_cellSites`, `tr_lt`.
- Counting: `card_crosses_le`, `sum_nCross_le`, `shifts_mul_nCross_tr_le`, `chunk_mul_nCutAll_le`, `padExp_add`
  (padding exact: padExp + 2 winCard nCross + cutExp D nCutAll = 2 n).
- Algebra: `rangeForm_eq_sepTail`, `rangeForm_parts`, `sepTail_ofFn`, `sum_ofFn_prod_perm` (multilinearity),
  `extendOp_weylAll`, `labelCoeff_weylAll`, `labelCoeff_eq_zero`, `sum_labelCoeff_extend`, `labelCoeff_extend`.
- Identity for one path: `Setup.sum_labels_prod_regionOp` (sum over the labels of ∏_ρ regionOp =
  (θ^n q^(2 winCard n - 2n)) • (coef • sepWord)), via `sepWord_eq_rangeForm`, `prod_cellSeq`, `prod_regionOp`,
  `sum_labels_of_crosses`, `sum_labels_of_not_crosses`.
- Regions: `covers_rounds` (9 color rounds cover all used cells), `pairwise_round` (disjoint data in a round),
  `card_base_le : #(base h ρ) ≤ ((h+2) D)^2`, `diam_base_le : DiamLE (base h ρ) (2 (h+2) D)`, `length_rounds`.
- Program: `Setup.sum_key_prod` — for circuits G as in RegionCircuitsPoly, ∑_κ slotLaw(lam, uniform)(κ) •
  ∏_{ρ ∈ rounds} embed (G ρ κ) = ((1+lam)^m)⁻¹ • X.run ep (q^e) (letterProj J w) (lam θ / q^(b+2)) m (exact).
  Also `sum_slots`, `sum_slots_prod`, `usedList_eq`, `ofFn_usedSlots`, `nUsed_eq`.

Open, next concrete steps:
1. `Setup.exists_program` in ExecProgram.lean (draft text in scratchpad geo2/NEXT_exists_program.md and in the
   transcript): build the RegionProgram (K = KeyDigits m b S, p = slotLaw lam uniform, Q = base h, rounds = 𝒟.rounds h,
   law from keyLaw_slotLaw + KeyLaw.uniform), with P.op = ((1+lam)^m)⁻¹ • run and, for J = ∅,
   P.Sparse (2 (h+2) D) (m (2S+1)^2) (A = windows of the used slots; commutation by disjoint regionSites).
2. ExecAssembly.lean: `RegionCircuitsPoly q → ExecTheorem q`. Plan: q = 1 vacuous; κ₀ = κ₁/(40 (K+1)^2), n₀ = 2,
   δ = κ₁/(8 (K+1)), D = ⌈E^δ⌉ (≥ shifts S · stride S for large E), h = s/(4D), s = ⌈E^(1/2+κ₁/2)⌉,
   lam = ζ q^(b+2)/θ, α = (1+lam)^m ≤ exp(2 q^2 E^-3) ≤ 1 + 1/E, error 0, C ≥ 81. Checks: 2S+1 ≤ L, depth
   C_c (D+Y)^K ≤ ⌈E^(κ₁/4)⌉, area ((h+2)D)^2 + m(1+b+2 winCard) + C_c(h^2+m+1)Y^K ≤ s^2, work ≤ ⌊κ N^2⌋ with
   nRow ≤ 9 N/s, Sparse monotone in r and a (lemma still to write). Prove the asymptotics with `∀ᶠ E in atTop`.
3. Cosmetic: some doc-comment lines in ExecCells/ExecMesh/ExecSupport heads exceed 110 characters; several
   "unused section variable [NeZero q]" linter warnings (add `omit ... in`). `#print axioms` not yet run.
