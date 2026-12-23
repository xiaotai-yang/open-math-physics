import GibbsDepth.CircuitVisitsTorusAux
import GibbsDepth.FinalVisit
import GibbsDepth.FirstCodes

set_option linter.unusedSectionVars false

/-!
# The visits on the torus (part V of the change of scale with circuits)

`visits_of_patch`: one visit on a patch (`CircuitVisits.PatchVisitStatement`) gives the visits of the change
of scale on the torus (`VisitsStatement` of `ScaleCircuits.lean`). This is the circuit version of
`TileCodes.exists_setup` and `ChangeOfScale.visitOK_main`, with the exact codes of `ExactCodes.lean` and
without the conversion stage.

1. *The data* (`Setup`, `exists_setup`). The torus is cut into tiles of side between `K X` and `2 K X`, `K =
   8 ⌈C⌉ ^ 2`. The storage sites are maximally mixed spins of the input, in the cores of the tiles. Every
   tile has a code for the messages with `j ≤ 9` visits left (`Rest`), generators of the labels, the noise
   rate `e^{-X^{1/20}}`, and the spreads `σ j`.
2. *The classes* (`Setup.good j`). The input of a tile with `j` visits left is the mixture of the vectors of
   a member of its code, with any labels, and with centers within `(10 - j) σ₉` of the noisy letters.
3. *The nine stages* (`exists_main_visit`). The codes of the `3 × 3` tiles around a tile are one code on the
   block. The patch statement is used for the finite type of the sites of the `5 × 5` tiles, and the result
   is extended to the torus (`resolvedBy_of_patch`).
4. *The two ends* (`Setup.exists_first`, `Setup.final_visit`), from `FirstCodes.lean` and `FinalVisit.lean`.

**The order of the constants.** The fraction `κ₀` of the storage sites hidden by the codes depends only on
`q`. It is given to the patch statement together with the constants of the weak list, and the patch statement
returns `K₁` (the independence of the labels), so there is no circle: the tiles are not chosen after `K₁`.
The side of the tiles is limited by the count of the gates in `PreWeakForm`.
-/

-- the decidable equality of the message types needs a larger instance size
set_option synthInstance.maxSize 1024

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace VisitsTorus
open ExactCodes QuantumCode HidingCode CircuitVisits Visits Blocks ChangeOfScale WordPhase

/-! ### Messages -/

/-- The digits of a tile for the later visits: a seed for each of the `j` later visits, and one more digit. -/
def Rest (n₀ j : ℕ) : Type := (Fin j × Fin n₀) ⊕ Unit

instance (n₀ j : ℕ) : Fintype (Rest n₀ j) := inferInstanceAs (Fintype ((Fin j × Fin n₀) ⊕ Unit))

instance (n₀ j : ℕ) : DecidableEq (Rest n₀ j) := inferInstanceAs (DecidableEq ((Fin j × Fin n₀) ⊕ Unit))

theorem card_rest (n₀ j : ℕ) : Fintype.card (Rest n₀ j) = j * n₀ + 1 := by
  change Fintype.card ((Fin j × Fin n₀) ⊕ Unit) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]

/-- The next seed and the later digits. -/
def restEquiv (n₀ j : ℕ) : Fin n₀ ⊕ Rest n₀ j ≃ Rest n₀ (j + 1) := Fintype.equivOfCardEq (by
  rw [Fintype.card_sum, card_rest, card_rest, Fintype.card_fin]; ring)

section Equivs
variable {𝓑 : Type*} (A : Finset 𝓑) (n₀ j : ℕ)

/-- The digits of the tiles of `A` after a visit: the seeds, and the later digits. -/
def newDigits : (A × Fin n₀) ⊕ (A × Rest n₀ j) ≃ A × (Fin n₀ ⊕ Rest n₀ j) := (Equiv.prodSumDistrib _ _ _).symm

/-- The digits of the tiles of `A` before a visit: the seeds, the next seeds, and the later digits. -/
def oldDigits : (A × Fin n₀) ⊕ ((A × Fin n₀) ⊕ (A × Rest n₀ j)) ≃ A × (Fin n₀ ⊕ Rest n₀ (j + 1)) :=
  (Equiv.sumCongr (Equiv.refl _) ((newDigits A n₀ j).trans
    (Equiv.prodCongr (Equiv.refl _) (restEquiv n₀ j)))).trans (Equiv.prodSumDistrib _ _ _).symm

theorem newDigits_inl (b : A) (i : Fin n₀) : newDigits A n₀ j (.inl (b, i)) = (b, .inl i) := rfl

theorem oldDigits_inl (b : A) (i : Fin n₀) : oldDigits A n₀ j (.inl (b, i)) = (b, .inl i) := rfl

end Equivs

/-! ### The data of one change of scale -/

/-- **The data that are fixed during one change of scale**, for tiles `cell hn` of the torus and the new
length `X`: the storage sites `U` (in the cores of the tiles, sparse at the scale `y₀`), the noise rate `δ`,
the spreads `σ j`, the generators `Mg` of the labels with `n₀` digits of the seed per tile, and the codes of
the tiles with `j ≤ 9` visits left. The constants `K₁`, `κ₀` are those of `PatchVisitStatement`. -/
structure Setup (q : ℕ) [NeZero q] (L : ℕ) [NeZero L] {n : ℕ} (hn : 1 ≤ n) (X K₁ : ℕ) (κ₀ : ℝ) where
  m : ℕ
  n₀ : ℕ
  d : ℕ
  y₀ : ℕ
  κ : ℕ
  k₁ : ℕ
  U : Finset (Site L)
  δ : ℝ
  σ : ℕ → ℝ
  Mg : ∀ b, {x : Site L // cell hn x = b} → Matrix (Fin (m + 2)) (Fin n₀) (ZMod q)
  code : ∀ j ≤ 9, ∀ b, Code q {x : Site L // cell hn x = b} (Fin d) (Fin n₀ ⊕ Rest n₀ j) 5
    (U.subtype fun x => cell hn x = b) (FewSites (U.subtype fun x => cell hn x = b) κ k₁)
  site : ∀ b, {x : Site L // cell hn x = b}
  site_notMem : ∀ b, (site b : Site L) ∉ U
  exists_mem : ∀ b, ∃ x : {x : Site L // cell hn x = b}, (x : Site L) ∈ U
  core : U ⊆ StorageSites.core hn X
  sparse : ∀ (x : Site L) (r : ℕ), #{u ∈ U | Site.dist x u ≤ r} ≤ (r / y₀ + 3) ^ 2
  y₀_pos : 1 ≤ y₀
  y₀_pow : y₀ ^ 4 ≤ X
  κ_pos : 1 ≤ κ
  κ_ge : κ₀ * ((X : ℝ) / y₀) ^ 2 ≤ κ
  k₁_ge : K₁ * X ≤ k₁
  m_ge : (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m
  m_le : (q : ℝ) ^ m ≤ (X : ℝ) ^ 5
  smallUniform : ∀ b, SmallUniform (K₁ * X) (Mg b)
  δ_pos : 0 < δ
  δ_le : δ ≤ (X : ℝ) ^ (-20 : ℝ)
  δ_small : 2 * (q : ℝ) ^ 3 * δ ≤ 1
  σ_pos : ∀ j, 0 < σ j
  σ_le : ∀ j ≤ 9, σ j ≤ σ 9
  σ_nine : σ 9 ≤ δ / (640 * q ^ 2)
  σ_succ : ∀ j < 9, σ j ≤ (X : ℝ) ^ (-20 : ℝ) * σ (j + 1)
  σ_log : ∀ j ≤ 9, Real.log (1 / σ j) ≤ (X : ℝ) ^ (1 / 10 : ℝ)

/-- The frame of the density `c + σ H_z` on the tiles. -/
abbrev tileFrame {q L n : ℕ} [NeZero q] [NeZero L] (hn : 1 ≤ n) (U : Finset (Site L)) (w : Site L → Fin q)
    (δ : ℝ) (b : Fin n × Fin n) (c : {x : Site L // cell hn x = b} → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) :
    {x : Site L // cell hn x = b} → Fin q × Fin q → Word (Fin 6) q → Fin q → ℂ :=
  labelFrame (U.subtype fun x => cell hn x = b) (fun x => w x) (fun _ => δ) c σ

/-- **The inputs of the tile `b` with `j` visits left**: the mixture of the vectors of a member of the code,
with any labels, and with centers within `(10 - j) σ₉` of the noisy letters `w`. -/
def Setup.good {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] {hn : 1 ≤ n} {X K₁ : ℕ} {κ₀ : ℝ}
    (S : Setup q L hn X K₁ κ₀) (w : Site L → Fin q) (j : ℕ) (b : Fin n × Fin n)
    (ρ : Op {x : Site L // cell hn x = b} q) : Prop :=
  ∃ (hj : j ≤ 9) (p : Word (Fin S.d) q) (r : {x : Site L // cell hn x = b} × Fin 6 → ZMod q)
    (a : {x : Site L // cell hn x = b} → Fin q × Fin q)
    (s : {x : Site L // cell hn x = b} → Fin (S.m + 2) → ZMod q)
    (c : {x : Site L // cell hn x = b} → Matrix (Fin q) (Fin q) ℂ),
    (∀ x, (c x).IsHermitian ∧ trace (c x) = 1 ∧
      ‖c x - noisyLetter S.δ (w x)‖ ≤ ((10 - j : ℕ) : ℝ) * S.σ 9) ∧
    ρ = codeDensity (labelVecs (S.code j hj b) p r (S.Mg b) a s (tileFrame hn S.U w S.δ b c (S.σ j)))

/-! ### The centers -/

/-- A visit moves the centers by at most the spread. -/
theorem nextCenter_ok {V : Type*} {q m : ℕ} [NeZero q] {c : V → Matrix (Fin q) (Fin q) ℂ} {x : V}
    {τ : Matrix (Fin q) (Fin q) ℂ} {B σ : ℝ} (h : (c x).IsHermitian ∧ trace (c x) = 1 ∧ ‖c x - τ‖ ≤ B)
    (hσ : 0 ≤ σ) (a : V → Fin q × Fin q) : (nextCenter m c σ a x).IsHermitian ∧
      trace (nextCenter m c σ a x) = 1 ∧
      ‖nextCenter m c σ a x - τ‖ ≤ B + σ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [TileCodes.nextCenter_eq]
    exact h1.add (TileCodes.isHermitian_real_smul (TileCodes.isHermitian_finsetSum _ fun z _ =>
      TileCodes.isHermitian_real_smul (ProductLaws.simplex_isHermitian z) _) σ)
  · rw [TileCodes.nextCenter_eq, trace_add, trace_smul, trace_sum]
    simp only [trace_smul, ProductLaws.trace_simplex, smul_zero, sum_const_zero, add_zero]
    exact h2
  · calc ‖nextCenter m c σ a x - τ‖ ≤ ‖nextCenter m c σ a x - c x‖ + ‖c x - τ‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ σ + B := add_le_add (TileCodes.norm_nextCenter_sub_le c hσ a x) h3
      _ = B + σ := add_comm _ _

/-! ### Labelled codes on the block of a visit -/

/-- A family of functions on the parts of a partition, evaluated at a point of one part. -/
theorem at_symm_apply {𝓑 V α : Type*} {X : 𝓑 → Type*} (e : (Σ b, X b) ≃ V) (f : ∀ b, X b → α) (b : 𝓑)
    (x : X b) :
    f (e.symm (e ⟨b, x⟩)).1 (e.symm (e ⟨b, x⟩)).2 = f b x := by
  have h : ∀ p : Σ b, X b, p = ⟨b, x⟩ → f p.1 p.2 = f b x := by rintro _ rfl; rfl
  exact h _ (e.symm_apply_apply ⟨b, x⟩)

section BlockDensity
variable {Λ 𝓑 D S Y Y' : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype 𝓑] [DecidableEq 𝓑] [Fintype D]
  [DecidableEq D] [Fintype S] [DecidableEq S] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  {q m : ℕ} [NeZero q] {π : Λ → 𝓑} {A : Finset 𝓑} {Pt : Finset Λ}

/-- The glued code of the block, through the patch, has the inputs of its tiles. -/
theorem block_density (hI : tileSites π A ⊆ Pt) {U : ∀ b : A, Finset {x // π x = b}}
    {gd : ∀ b : A, Finset {x // π x = b} → Prop} (C : ∀ b : A, Code q {x // π x = b} D (S ⊕ Y) 5 (U b) (gd b))
    (eY : (A × S) ⊕ Y' ≃ A × (S ⊕ Y)) (heY : ∀ b i, eY (.inl (b, i)) = (b, .inl i)) (p : Word (A × D) q)
    (r : ((tileSites π A).subtype (· ∈ Pt) : Finset Pt) × Fin 6 → ZMod q)
    (Mg : ∀ b : A, {x // π x = b} → Matrix (Fin (m + 2)) S (ZMod q))
    (a : ((tileSites π A).subtype (· ∈ Pt) : Finset Pt) → Fin q × Fin q)
    (s : ((tileSites π A).subtype (· ∈ Pt) : Finset Pt) → Fin (m + 2) → ZMod q)
    (w : ((tileSites π A).subtype (· ∈ Pt) : Finset Pt) → Fin q) (δ : ℝ)
    (c : ((tileSites π A).subtype (· ∈ Pt) : Finset Pt) → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    {ρ : ∀ b, Op {x // π x = b} q}
    (hρ : ∀ b : A, ρ b = codeDensity (labelVecs (C b) (tileWord p b)
      (tileShift (patchParts π A hI) r b) (Mg b) (fun x => a (patchParts π A hI ⟨b, x⟩))
      (fun x => s (patchParts π A hI ⟨b, x⟩))
      (labelFrame (U b) (fun x => w (patchParts π A hI ⟨b, x⟩)) (fun _ => δ)
        (fun x => c (patchParts π A hI ⟨b, x⟩)) σ))) :
    embed Pt (embed ((tileSites π A).subtype (· ∈ Pt)) (codeDensity (labelVecs
      (reindexCode (glueCode (patchParts π A hI) C) eY) p r (glueGen (patchParts π A hI) Mg) a s
        (labelFrame (glueSites (patchParts π A hI) U) w (fun _ => δ) c σ)))) = fiberOpOn π A ρ := by
  rw [codeDensity_glueCode _ C eY heY, fiberOpOn_eq_embed_patch π A hI]
  congr 3
  funext b
  rw [hρ b]
  exact congrArg (fun F => codeDensity (labelVecs (C b) (tileWord p b)
    (tileShift (patchParts π A hI) r b) (Mg b) (fun x => a (patchParts π A hI ⟨b, x⟩))
    (fun x => s (patchParts π A hI ⟨b, x⟩)) F))
      (labelFrame_glueSites (patchParts π A hI) U w (fun _ => δ) c σ b)

end BlockDensity

/-! ### The visits of the nine stages -/

section MainVisit
variable {q : ℕ} [NeZero q]

/-- An exact weak change on the patch, as a gate of the torus. -/
def embedGate {L : ℕ} [NeZero L] (Pt : Finset (Site L)) (B Bi : Op Pt q) (h : B * Bi = 1) :
    Gate (Site L) q where
  supp := Pt
  op := embed Pt B
  inv := embed Pt Bi
  supp_op := supportedOn_embed Pt B
  supp_inv := supportedOn_embed Pt Bi
  op_inv := by rw [← map_mul, h, map_one]
  inv_op := by rw [← map_mul, mul_eq_one_comm.mp h, map_one]

theorem restrict_embedGate {L : ℕ} [NeZero L] (Pt : Finset (Site L)) (B Bi : Op Pt q) (h : B * Bi = 1) :
    restrict (embedGate Pt B Bi h).supp ((embedGate Pt B Bi h).op - 1) = B - 1 := by
  change restrict Pt (embed Pt B - 1) = B - 1
  rw [map_sub, restrict_embed, restrict_one]

/-- **From the patch to the torus.** One visit on the patch `Pt` of the tile `b₀`: the weak changes `B` and
the unitaries `W` on the patch, with their blocks and circuits, replace the inputs of the block of tiles in
the presence of any factor on the patch off the block. Then the visit on the torus is possible. -/
theorem resolvedBy_of_patch {L n : ℕ} [NeZero L] {hn : 1 ≤ n} {F P X : ℕ} {c' : ℝ}
    {l ln lr : List (WGate L q)} (b₀ : Fin n × Fin n) {A Dl : Finset (Fin n × Fin n)}
    {mark : WGate L q → Prop} [DecidablePred mark]
    (hmark : ∀ e, mark e ↔ cell hn e.center ∈ Dl) (h1 : wprod l = wprod ln * wprod lr)
    (h2 : wprod (l.filter fun e => ¬ mark e) = wprod (ln.filter fun e => ¬ mark e) * wprod lr)
    (h3 : SupportedOn (tileSites (cell hn) A)ᶜ (wprod lr)) (hlnP : ∀ e ∈ ln, e.gate.supp ⊆ patchOf hn 2 b₀)
    {new : ∀ b, Op {x : Site L // cell hn x = b} q → Prop} {ρ : ∀ b, Op {x : Site L // cell hn x = b} q}
    {E : Type} [Fintype E] {p : E → ℝ} {B Bi W : E → Op (patchOf (L := L) hn 2 b₀) q}
    {A₀ : Op (patchOf (L := L) hn 2 b₀) q} {A' : E → Op (patchOf (L := L) hn 2 b₀) q}
    (hA₀ : embed _ A₀ = fiberOpOn (cell hn) A ρ)
    (hA' : ∀ f, ∃ ρ' : ∀ b, Op {x : Site L // cell hn x = b} q, (∀ b ∈ A, new b (ρ' b)) ∧
      embed _ (A' f) = fiberOpOn (cell hn) A ρ')
    (hp : ∀ f, 0 ≤ p f) (hW : ∀ f, W f ∈ unitary (Op (patchOf (L := L) hn 2 b₀) q)) (hB : ∀ f, B f * Bi f = 1)
    (hBn : ∀ f, ‖B f - 1‖ + ‖Bi f - 1‖ ≤ Real.exp (-(c' * (X * Real.log X))))
    (hBb : ∀ f (N : ℕ), ∃ b : Op (patchOf (L := L) hn 2 b₀) q, HasBlock (F * (P * (X + N + 1) ^ P))
      (P * (X + 1) ^ P * (Nat.log 2 (N + 2) + 1)) (Real.exp (-(c' * (X * Real.log X)))) b ∧
        ‖b - (B f - 1)‖ ≤ (1 / 2) ^ N)
    (hWc : ∀ f (N : ℕ), ApproxOn (F * (P * (X + N + 1) ^ P)) (P * (X + 1) ^ P * (Nat.log 2 (N + 2) + 1))
      ((1 / 2) ^ N) (W f))
    (hrep : ∀ ω : Op (patchOf (L := L) hn 2 b₀) q,
      SupportedOn ((tileSites (cell hn) A).subtype (· ∈ patchOf hn 2 b₀))ᶜ ω →
      gprod (ln.map fun e => patchGate (patchOf hn 2 b₀) e.gate) * (A₀ * ω) *
          (gprod (ln.map fun e => patchGate (patchOf hn 2 b₀) e.gate))ᴴ =
        ∑ f, (p f : ℂ) • (B f * W f *
          gprod ((ln.filter fun e => ¬ mark e).map fun e => patchGate (patchOf hn 2 b₀) e.gate) * (A' f * ω) *
          (gprod ((ln.filter fun e => ¬ mark e).map fun e => patchGate (patchOf hn 2 b₀) e.gate))ᴴ *
            (W f)ᴴ * (B f)ᴴ)) :
    ResolvedBy (visitPB hn F P X c') (visitPW hn F P X) (After (cell hn) new ρ (· ∈ A) (· ∈ Dl) l)
      [patchOf hn 2 b₀] (wprod l * fiberOp (cell hn) ρ * (wprod l)ᴴ) := by
  have hG : embed (patchOf hn 2 b₀) (gprod (ln.map fun e => patchGate (patchOf hn 2 b₀) e.gate)) = wprod ln :=
    embed_gprod_patchGate hlnP
  have hG' : embed (patchOf hn 2 b₀) (gprod ((ln.filter fun e => ¬ mark e).map fun e =>
      patchGate (patchOf hn 2 b₀) e.gate)) = wprod (ln.filter fun e => ¬ mark e) :=
    embed_gprod_patchGate fun e he => hlnP e (List.mem_of_mem_filter he)
  have hWu : ∀ f, W f * (W f)ᴴ = 1 := fun f => by
    have h4 := hW f
    rw [Unitary.mem_iff] at h4
    exact h4.2
  refine resolvedBy_of_replacement hmark h1 h2 h3 hA₀.symm
    (B := fun f => embedGate (patchOf hn 2 b₀) (B f) (Bi f) (hB f))
    (W := fun f => embedGate (patchOf hn 2 b₀) (W f) (W f)ᴴ (hWu f)) hp
    (fun f => ⟨Finset.Subset.rfl, ⟨⟨b₀, .inl rfl⟩, ?_, fun N => ?_⟩, Finset.Subset.rfl,
      Unitary.map_mem (embed _) (hW f), ⟨b₀, .inl rfl⟩, fun N => ?_⟩) hA' fun ω hω => ?_
  · refine le_trans (le_of_eq ?_) (hBn f)
    rw [Gate.size]
    change ‖embed _ (B f) - 1‖ + ‖embed _ (Bi f) - 1‖ = _
    rw [← map_one (embed (patchOf (L := L) hn 2 b₀)), ← map_sub, ← map_sub, norm_embed, norm_embed]
  · obtain ⟨b, h4, h5⟩ := hBb f N
    exact ⟨b, h4, by rw [restrict_embedGate]; exact h5⟩
  · change ApproxOn _ _ _ (restrict (patchOf hn 2 b₀) (embed _ (W f)))
    rw [restrict_embed]
    exact hWc f N
  · have h4 := patch_to_torus hrep hω
    rw [hG, hG'] at h4
    exact h4

set_option maxHeartbeats 1000000 in
/-- **The visits of the nine stages.** One visit on the patch of a tile gives the visits on the torus, for
all data of a change of scale. -/
theorem exists_main_visit (h : PatchVisitStatement q) {C c κ₀ : ℝ} (P : ℕ) (hC : 1 ≤ C) (hc : 0 < c)
    (hκ₀ : 0 < κ₀) {K : ℕ} (hK : C ^ 2 ≤ K) (hK' : K ≤ 50 * ⌈C⌉₊ ^ 2) :
    ∃ (X₀ K₁ P' : ℕ) (c' : ℝ), 0 < c' ∧ ∀ {L n : ℕ} [NeZero L] {hn : 1 ≤ n} {X F : ℕ}
      (S : Setup q L hn X K₁ κ₀) (w : Site L → Fin q) {l₀ : List (WGate L q)}, X₀ ≤ X → 1 ≤ F →
      K * X ≤ L / n → L / n + 1 ≤ 2 * (K * X) → PreWeakForm C c X l₀ → (∀ e ∈ l₀, e.gate.supp.Nonempty) →
      (∀ e ∈ l₀, HasBlock (F * (P * (X + 1) ^ P)) (P * (X + 1) ^ P) (sizeBound c X e.len)
        (restrict e.gate.supp (e.gate.op - 1))) →
      ∀ b₀ : Fin n × Fin n, ∀ j < 9, VisitOKBy (visitPB hn F P' X c') (visitPW hn F P' X) (cell hn) l₀
        (S.good w (j + 1)) (S.good w j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩ := by
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ K := (one_le_pow₀ hC).trans hK
    exact_mod_cast h1
  have hK1' : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hK1)
  have hCK : C ≤ 100 * (K : ℝ) ^ 2 := by
    have h1 : C ≤ C ^ 2 := by nlinarith
    have h2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by
      have h3 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      nlinarith
    linarith
  obtain ⟨X₁, K₁, P₁, c', hc', H⟩ := h (100 * (K : ℝ) ^ 2) c κ₀ P (by linarith) hc hκ₀
  refine ⟨max X₁ 1, K₁, P₁, c', hc', ?_⟩
  intro L n _ hn X F S w l₀ hX hF hL1 hL2 hl₀ hne hblk b₀ j hj l hl ρ hρ
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hlw : PreWeakForm C c X l := preWeakForm_sublist hl₀ hl
  set A := around 1 b₀ with hA
  set Pt := patchOf (L := L) hn 2 b₀ with hPt
  let mark : WGate L q → Prop := fun e => cell hn e.center = b₀
  -- the gates of the patch
  have hm : ∀ e ∈ l, mark e → ¬ Disjoint e.gate.supp (tileSites (cell hn) A) := fun e he hme hd => by
    obtain ⟨x, hx⟩ := hne e (hl.subset he)
    exact disjoint_left.mp hd hx (mem_block_of_dist hn hme (dist_center_le hlw hC hK hL1 he hx))
  obtain ⟨ln, lr, hln, h1, h2, h3, hlnP, hlen⟩ :=
    exists_split hn hlw (fun e he => hne e (hl.subset he)) hC hX1 hK hK' hL1 hL2 b₀ mark hm
  have hI : tileSites (cell hn) A ⊆ Pt := block_subset_patch hn b₀
  -- the old codes of the block
  have hρ' : ∀ b : A, S.good w (j + 1) b (ρ b) := fun b => hρ b b.2
  choose hj' p r a s c₀ hc₀ hρc using hρ'
  let e := patchParts (cell hn) A hI
  let pI : Word (A × Fin S.d) q := fun i => p i.1 i.2
  let rI : ((tileSites (cell hn) A).subtype (· ∈ Pt) : Finset Pt) × Fin 6 → ZMod q :=
    fun z => r (e.symm z.1).1 ((e.symm z.1).2, z.2)
  let aI : ((tileSites (cell hn) A).subtype (· ∈ Pt) : Finset Pt) → Fin q × Fin q :=
    fun x => a (e.symm x).1 (e.symm x).2
  let sI : ((tileSites (cell hn) A).subtype (· ∈ Pt) : Finset Pt) → Fin (S.m + 2) → ZMod q :=
    fun x => s (e.symm x).1 (e.symm x).2
  let cI : ((tileSites (cell hn) A).subtype (· ∈ Pt) : Finset Pt) → Matrix (Fin q) (Fin q) ℂ :=
    fun x => c₀ (e.symm x).1 (e.symm x).2
  let wI : ((tileSites (cell hn) A).subtype (· ∈ Pt) : Finset Pt) → Fin q := fun x => w x
  have hcI : ∀ x, (cI x).IsHermitian ∧ trace (cI x) = 1 ∧
      ‖cI x - noisyLetter S.δ (wI x)‖ ≤ ((10 - (j + 1) : ℕ) : ℝ) * S.σ 9 := fun x => by
    have h4 := hc₀ (e.symm x).1 (e.symm x).2
    have h5 : ((e.symm x).2 : Site L) = x := rfl
    rwa [h5] at h4
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hσ9 := S.σ_pos 9
  -- the storage sites of the block
  let UI := glueSites e fun b : A => S.U.subtype fun x => cell hn x = b
  have hUI : ∀ x : ((tileSites (cell hn) A).subtype (· ∈ Pt) : Finset Pt), x ∈ UI ↔ (x : Site L) ∈ S.U :=
      fun x => by
    obtain ⟨⟨b, z⟩, rfl⟩ := e.surjective x
    exact (mem_glueSites e).trans mem_subtype
  -- the new centers
  let cN := nextCenter S.m cI (S.σ (j + 1)) aI
  have hcN : ∀ x, (cN x).IsHermitian ∧ trace (cN x) = 1 ∧
      ‖cN x - noisyLetter S.δ (wI x)‖ ≤ ((10 - j : ℕ) : ℝ) * S.σ 9 := fun x => by
    obtain ⟨h4, h5, h6⟩ := nextCenter_ok (m := S.m) (hcI x) (S.σ_pos (j + 1)).le aI
    refine ⟨h4, h5, h6.trans ?_⟩
    have h7 : ((10 - j : ℕ) : ℝ) = ((10 - (j + 1) : ℕ) : ℝ) + 1 := by
      rw [show 10 - j = 10 - (j + 1) + 1 by omega]; push_cast; ring
    rw [h7, add_mul, one_mul]
    exact add_le_add_right (S.σ_le _ (by omega)) _
  -- one visit on the patch
  obtain ⟨E', _, p', a', s', B, Bi, W, hp, hW, hB, hBn, hBb, hWc, hrep⟩ :=
    H (V := Pt) (E := WGate L q) (dist := patchDist Pt) (X := X) (F := F)
      (gate := fun e => patchGate Pt e.gate) (len := WGate.len) (l := ln) (mark := mark)
      (D := (tileSites (cell hn) {b₀}).subtype (· ∈ Pt))
      (I := (tileSites (cell hn) A).subtype (· ∈ Pt)) ((le_max_left _ _).trans hX) hF (patchDist_triangle Pt)
      (card_ball_patch_le hK1 Pt) (weakList_patch (preWeakForm_sublist hlw hln) hlen hlnP hCK)
      (fun e he hme x hx => by
        have hc1 : e.center ∈ Pt :=
          hI (mem_block_of_dist hn hme (by rw [Site.dist_self]; exact Nat.zero_le _))
        rw [patchGate_supp (hlnP e he), mem_subtype] at hx
        refine Transport.mem_near.mpr ⟨⟨e.center, hc1⟩,
          mem_subtype.mpr ((mem_tileSites_singleton hn).mpr hme), ?_⟩
        exact (hlw.near e (hln.subset he) x hx).trans (mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg _)))
      (card_region_le hn hL2 (N := 1) (card_singleton b₀).le (by norm_num) Pt)
      (near_subset_block hn hK1 hL1 Pt b₀)
      (card_region_le hn hL2 (N := 9) (card_around_le hn b₀) (by norm_num) Pt)
      (card_patch_le hn hX1 hL2 b₀)
      (fun e he => hasBlock_patchGate (hlnP e he) (hblk e (hl.subset (hln.subset he))))
      (m := S.m) (y₀ := S.y₀) (κ := S.κ) (k₁ := S.k₁) (S := A × Fin S.n₀) (Y' := A × Rest S.n₀ j)
      (D₁ := A × Fin S.d) (D₂ := A × Fin S.d) (U := UI)
      (reindexCode (glueCode e fun b : A => S.code (j + 1) (by omega) b) (oldDigits A S.n₀ j))
      (reindexCode (glueCode e fun b : A => S.code j (by omega) b) (newDigits A S.n₀ j))
      pI rI 0 0 (Mg := glueGen e fun b : A => S.Mg b) (a := aI) (s := sI) (w := wI)
      (δ := fun _ => S.δ) (c₀ := cI) (σ := S.σ (j + 1)) (σ' := S.σ j)
      ⟨e ⟨⟨b₀, mem_around.mpr (Close.refl 1 b₀)⟩, S.site b₀⟩, fun h4 => S.site_notMem b₀ ((hUI _).mp h4)⟩
      (fun x hx => storage_off_rim hn S.core Pt b₀ ((hUI x).mp hx))
      (fun x t => by
        refine le_trans (card_le_card_of_injOn (fun u => ((u : Pt) : Site L)) (fun u hu => ?_)
          fun u _ v _ huv => Subtype.ext (Subtype.ext huv)) (S.sparse x t)
        obtain ⟨h4, h5⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨(hUI u).mp h4, h5⟩)
      S.y₀_pos S.y₀_pow S.κ_ge S.k₁_ge
      (fun T hT => ⟨fun b => fewSites_tilePart e hT b, fun b => fewSites_tilePart e hT b⟩)
      S.m_ge S.m_le (smallUniform_glueGen e fun b => S.smallUniform b) (fun x => ⟨(hcI x).1, (hcI x).2.1⟩)
      (fun x _ => by
        have h4 : S.σ 9 * (640 * (q : ℝ) ^ 2) ≤ S.δ := (le_div_iff₀ (by positivity)).mp S.σ_nine
        have h5 : ((10 - (j + 1) : ℕ) : ℝ) ≤ 10 := by exact_mod_cast Nat.sub_le 10 (j + 1)
        have h6 : 10 * S.σ 9 ≤ S.δ / (64 * q ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        refine ⟨S.δ_pos, S.δ_le, (hcI x).2.2.trans ((mul_le_mul_of_nonneg_right h5 hσ9.le).trans h6), ?_⟩
        have h7 := S.σ_le (j + 1) (by omega)
        linarith)
      (S.σ_pos _) (S.σ_log _ (by omega)) (S.σ_pos _) (S.σ_succ j hj) (S.σ_log _ (by omega))
  -- the inputs of the tiles after the visit
  let ρN : E' → ∀ b, Op {x : Site L // cell hn x = b} q := fun f b => if hb : b ∈ A then
    codeDensity (labelVecs (S.code j (by omega) b) 0 0 (S.Mg b) (fun x => a' f (e ⟨⟨b, hb⟩, x⟩))
      (fun x => s' f (e ⟨⟨b, hb⟩, x⟩))
      (tileFrame hn S.U w S.δ b (fun x => cN (e ⟨⟨b, hb⟩, x⟩)) (S.σ j))) else 1
  have hold : embed Pt (embed ((tileSites (cell hn) A).subtype (· ∈ Pt)) (codeDensity (labelVecs
      (reindexCode (glueCode e fun b : A => S.code (j + 1) (by omega) b) (oldDigits A S.n₀ j)) pI rI
        (glueGen e fun b : A => S.Mg b) aI sI (labelFrame UI wI (fun _ => S.δ) cI (S.σ (j + 1)))))) =
        fiberOpOn (cell hn) A ρ :=
    block_density hI _ _ (oldDigits_inl A S.n₀ j) pI rI _ aI sI wI S.δ cI _ fun b => by
      have e1 : tileShift e rI b = r b := funext fun z => at_symm_apply e (fun b x => r b (x, z.2)) b z.1
      have e2 : (fun x => aI (e ⟨b, x⟩)) = a b := funext (at_symm_apply e a b)
      have e3 : (fun x => sI (e ⟨b, x⟩)) = s b := funext (at_symm_apply e s b)
      have e4 : (fun x => cI (e ⟨b, x⟩)) = c₀ b := funext (at_symm_apply e c₀ b)
      change _ = codeDensity (labelVecs (S.code (j + 1) _ b) (p b) (tileShift e rI b) (S.Mg b)
        (fun x => aI (e ⟨b, x⟩)) (fun x => sI (e ⟨b, x⟩))
        (tileFrame hn S.U w S.δ b (fun x => cI (e ⟨b, x⟩)) _))
      rw [e1, e2, e3, e4]
      exact hρc b
  have hnew : ∀ f, embed Pt (embed ((tileSites (cell hn) A).subtype (· ∈ Pt)) (codeDensity (labelVecs
      (reindexCode (glueCode e fun b : A => S.code j (by omega) b) (newDigits A S.n₀ j)) 0 0
        (glueGen e fun b : A => S.Mg b) (a' f) (s' f) (labelFrame UI wI (fun _ => S.δ) cN (S.σ j))))) =
        fiberOpOn (cell hn) A (ρN f) := fun f =>
    block_density hI _ _ (newDigits_inl A S.n₀ j) 0 0 _ (a' f) (s' f) wI S.δ cN _ fun b => dif_pos b.2
  exact resolvedBy_of_patch b₀ (mark := mark) (fun e => mem_singleton.symm) h1 h2 h3 hlnP hold
    (fun f => ⟨ρN f, fun b hb =>
      ⟨by omega, 0, 0, _, _, _, fun x => hcN (e ⟨⟨b, hb⟩, x⟩), dif_pos hb⟩, hnew f⟩) hp hW hB hBn hBb hWc hrep

end MainVisit

/-! ### The first codes and the final visits -/

section Ends
variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] {hn : 1 ≤ n} {X K₁ : ℕ} {κ₀ : ℝ}

theorem noisyLetter_ok (δ : ℝ) (a : Fin q) :
    (noisyLetter δ a).IsHermitian ∧ trace (noisyLetter δ a) = 1 := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  constructor
  · rw [noisyLetter]
    refine (TileCodes.isHermitian_real_smul ?_ _).add (TileCodes.isHermitian_real_smul isHermitian_one _)
    rw [IsHermitian, conjTranspose_single, star_one]
  · rw [noisyLetter, trace_add, trace_smul, trace_smul, trace_single_eq_same, trace_one, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

/-- The centers of the first codes are within the spread of the noisy letters. -/
theorem firstCenter_ok {V : Type*} (m : ℕ) (w : V → Fin q) (δ : V → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (a : V → Fin q × Fin q) (x : V) : (firstCenter m w δ σ a x).IsHermitian ∧
      trace (firstCenter m w δ σ a x) = 1 ∧ ‖firstCenter m w δ σ a x - noisyLetter (δ x) (w x)‖ ≤ σ := by
  obtain ⟨h1, h2⟩ := noisyLetter_ok (δ x) (w x)
  refine ⟨?_, ?_, ?_⟩
  · rw [firstCenter]
    exact h1.sub (TileCodes.isHermitian_real_smul (TileCodes.isHermitian_finsetSum _ fun z _ =>
      TileCodes.isHermitian_real_smul (ProductLaws.simplex_isHermitian z) _) σ)
  · rw [firstCenter, trace_sub, trace_smul, trace_sum]
    simp only [trace_smul, ProductLaws.trace_simplex, smul_zero, sum_const_zero, sub_zero]
    exact h2
  · rw [firstCenter, sub_sub_cancel_left, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ]
    refine mul_le_of_le_one_right hσ ((norm_sum_le _ _).trans ?_)
    calc ∑ z, ‖(labelLaw q m (a x) z : ℂ) • ProductLaws.simplex z‖ ≤ ∑ z, labelLaw q m (a x) z := by
          refine sum_le_sum fun z _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (labelLaw_pos _ _).le]
          exact mul_le_of_le_one_right (labelLaw_pos _ _).le (ProductLaws.norm_simplex_le z)
      _ = 1 := sum_labelLaw _

/-- **The first codes.** The noisy input is an exact positive combination of inputs in which every tile has
nine visits left. The pure letters `w'` of the classes depend on the branch. -/
theorem Setup.exists_first (hq : 2 ≤ q) (S : Setup q L hn X K₁ κ₀) {R : Finset (Site L)} (hR : S.U ⊆ R)
    (w : Word (Site L) q) : ∃ (E : Type) (_ : Fintype E) (p : E → ℝ) (w' : E → Site L → Fin q)
      (ρ : E → ∀ b, Op {x : Site L // cell hn x = b} q), (∀ e, 0 ≤ p e) ∧ (∀ e b, S.good (w' e) 9 b (ρ e b)) ∧
      productOp (noisyDens S.δ w R) = ∑ e, (p e : ℂ) • fiberOp (cell hn) (ρ e) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hσ : 16 * (q : ℝ) ^ 2 * S.σ 9 ≤ S.δ := by
    have h1 : S.σ 9 * (640 * (q : ℝ) ^ 2) ≤ S.δ := (le_div_iff₀ (by positivity)).mp S.σ_nine
    have h2 : 0 ≤ (q : ℝ) ^ 2 * S.σ 9 := mul_nonneg (by positivity) (S.σ_pos 9).le
    linarith
  obtain ⟨E, _, p, w', s, m, r, hp, h⟩ := FirstCodes.exists_first_codes hq (cell hn) hR (S.code 9 le_rfl) S.Mg
    (fun _ => (0, 0)) w S.δ_pos S.δ_small (S.σ_pos 9).le hσ
  refine ⟨E, inferInstance, p, w', _, hp, fun e b => ⟨le_rfl, m e b, r e b, _, s e b, _, fun x => ?_, rfl⟩, h⟩
  obtain ⟨h1, h2, h3⟩ := firstCenter_ok S.m (fun x : {x : Site L // cell hn x = b} => w' e x) (fun _ => S.δ)
    (S.σ_pos 9).le (fun _ => (0, 0)) x
  exact ⟨h1, h2, h3.trans (by norm_num)⟩

/-- **The final visits.** The code of a tile without visits left is an average over unitaries with exact
circuits, applied to one maximally mixed spin. -/
theorem Setup.final_visit (hq : 2 ≤ q) (S : Setup q L hn X K₁ κ₀) (w : Site L → Fin q) {F P : ℕ} {c' : ℝ}
    (hF : 1 ≤ F) (hP : synthDepth q 1 ≤ P) (b : Fin n × Fin n)
    (hd : FinalCode.finalDepth q 5 S.m (Fintype.card {x : Site L // cell hn x = b}) S.d (S.n₀ + 1) ≤
      P * (X + 1) ^ P)
    (hw : FinalCode.finalWork 5 S.m S.d (S.n₀ + 1) ≤ P * (X + 1) ^ P) :
    VisitOKBy (visitPB hn F P X c') (visitPW hn F P X) (cell hn) [] (S.good w 0)
      (fun b ρ => ρ = TileCodes.pointDens (S.site b)) ⟨{b}, ∅, patchOf hn 0 b⟩ := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  obtain ⟨x₁, hx₁⟩ := S.exists_mem b
  have hcard : Fintype.card (Fin S.n₀ ⊕ Rest S.n₀ 0) = S.n₀ + 1 := by
    rw [Fintype.card_sum, card_rest, Fintype.card_fin]; ring
  refine FinalCode.visitOK_final_code hq hn hF hP S.site b (S.code 0 (by omega) b) (x₁ := x₁)
    (mem_subtype.mpr hx₁) ⟨?_, ?_⟩ (fun h => S.site_notMem b (mem_subtype.mp h)) (.inr (Sum.inr ()))
    (m := S.m) (by rwa [Fintype.card_fin, hcard]) (by rwa [Fintype.card_fin, hcard]) fun ρ hρ => ?_
  · exact ((card_le_card inter_subset_left).trans (card_singleton x₁).le).trans S.κ_pos
  · rw [sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr (mem_subtype.mpr hx₁)), card_empty]
    exact Nat.zero_le _
  · obtain ⟨hj, p, r, a, s, c, hc, rfl⟩ := hρ
    refine ⟨p, r, FirstCodes.seedMat (S.Mg b), a, s, tileFrame hn S.U w S.δ b c (S.σ 0),
      fun x hx z => if_pos hx, fun x z u => ?_, by rw [FirstCodes.labelVecs_eq_cols]⟩
    refine (FirstCodes.isFrame_labelFrame hq (S.σ_pos 0).le (fun x _ => ⟨(hc x).1, (hc x).2.1⟩) (fun x _ =>
      ⟨S.δ_pos, S.δ_small, ?_⟩) x z).unit u
    have h1 : S.σ 9 * (640 * (q : ℝ) ^ 2) ≤ S.δ := (le_div_iff₀ (by positivity)).mp S.σ_nine
    have h2 := S.σ_le 0 (by omega)
    have h3 : ‖c x - noisyLetter S.δ (w x)‖ ≤ 10 * S.σ 9 := (hc x).2.2.trans (by norm_num)
    have h4 : 0 ≤ (q : ℝ) ^ 2 * S.σ 9 := mul_nonneg (by positivity) (S.σ_pos 9).le
    calc 8 * (q : ℝ) ^ 2 * (‖c x - noisyLetter S.δ (w x)‖ + S.σ 0) ≤
          8 * (q : ℝ) ^ 2 * (10 * S.σ 9 + S.σ 9) := by gcongr
      _ = 88 * ((q : ℝ) ^ 2 * S.σ 9) := by ring
      _ ≤ S.δ := by linarith

end Ends

/-! ### Larger costs -/

section Mono
variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] {hn : 1 ≤ n}

theorem visitOKBy_mono {F P P' X : ℕ} {c : ℝ} (hP : P ≤ P') {l₀ : List (WGate L q)}
    {old new : ∀ b, Op {x : Site L // cell hn x = b} q → Prop} {w : Visit (Fin n × Fin n) (Site L)}
    (h : VisitOKBy (visitPB hn F P X c) (visitPW hn F P X) (cell hn) l₀ old new w) :
    VisitOKBy (visitPB hn F P' X c) (visitPW hn F P' X) (cell hn) l₀ old new w := by
  have h1 : ∀ N, F * (P * (X + N + 1) ^ P) ≤ F * (P' * (X + N + 1) ^ P') := fun N =>
    Nat.mul_le_mul_left F (Nat.mul_le_mul hP (Nat.pow_le_pow_right (Nat.succ_pos _) hP))
  have h2 : ∀ N, P * (X + 1) ^ P * (Nat.log 2 (N + 2) + 1) ≤
      P' * (X + 1) ^ P' * (Nat.log 2 (N + 2) + 1) := fun N => Nat.mul_le_mul_right _
        (Nat.mul_le_mul hP (Nat.pow_le_pow_right (Nat.succ_pos _) hP))
  intro l hl ρ hρ
  refine (h l hl ρ hρ).mono (fun _ h => h) (fun _ _ g _ hg => ⟨hg.1, hg.2.1, fun N => ?_⟩)
    fun _ _ g _ _ hg => ⟨hg.1, fun N => (hg.2 N).mono (h1 N) (h2 N) le_rfl⟩
  obtain ⟨b, h3, h4⟩ := hg.2.2 N
  exact ⟨b, h3.mono (h1 N) (h2 N), h4⟩

end Mono

/-! ### The parameters -/

section Parameters

/-- The numerical facts about the new length `X`, for the constants `K`, `K₁` of the tiles and of the patch
statement and the constants `c₀`, `ρ` of the codes. -/
structure Nums (q K K₁ : ℕ) (c₀ ρ : ℝ) (X : ℕ) : Prop where
  large : 4096 ^ 2 ≤ X
  q_le : 2 * q ^ 3 ≤ X
  z_le : 5 * K ^ 2 * q ^ 3 ≤ X
  rho : 256 ≤ ρ * X
  rate : (K₁ + 1) * (Real.log (5 * K ^ 2) + 2 * Real.log X) +
    (10 * (K₁ * (6 * Real.log X / Real.log 2 + 1) + 1) + 1) * Real.log q ≤ c₀ * ((X : ℝ) ^ (3 / 4 : ℝ) / 128)
  delta : 20 * Real.log X ≤ (X : ℝ) ^ (1 / 20 : ℝ)
  sigma : 180 * Real.log X + Real.log (640 * q ^ 2) + (X : ℝ) ^ (1 / 20 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ)

open Filter TileCodes.Params in
theorem eventually_nums (q K K₁ : ℕ) {c₀ ρ : ℝ} (hc₀ : 0 < c₀) (hρ : 0 < ρ) :
    ∀ᶠ X : ℕ in atTop, Nums q K K₁ c₀ ρ X := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A₁ : ℝ := (K₁ + 1) * Real.log (5 * K ^ 2) + (10 * K₁ + 11) * Real.log q with hA₁
  set A₂ : ℝ := 2 * (K₁ + 1) + 60 * K₁ * Real.log q / Real.log 2 with hA₂
  have e1 : ∀ᶠ x : ℝ in atTop, 256 * A₁ / c₀ ≤ x ^ (3 / 4 : ℝ) := ev_const_le_rpow _ (by norm_num)
  have e2 : ∀ᶠ x : ℝ in atTop, 256 * A₂ / c₀ * Real.log x ≤ x ^ (3 / 4 : ℝ) := ev_mul_log_le _ (by norm_num)
  have e3 : ∀ᶠ x : ℝ in atTop, 20 * Real.log x ≤ x ^ (1 / 20 : ℝ) := ev_mul_log_le _ (by norm_num)
  have e4 : ∀ᶠ x : ℝ in atTop, 540 * Real.log x ≤ x ^ (1 / 10 : ℝ) := ev_mul_log_le _ (by norm_num)
  have e5 : ∀ᶠ x : ℝ in atTop, 3 * Real.log (640 * q ^ 2) ≤ x ^ (1 / 10 : ℝ) :=
    ev_const_le_rpow _ (by norm_num)
  have e6 : ∀ᶠ x : ℝ in atTop, 3 * x ^ (1 / 20 : ℝ) ≤ x ^ (1 / 10 : ℝ) := ev_mul_rpow_le 3 (by norm_num)
  have e7 : ∀ᶠ x : ℝ in atTop, 256 / ρ ≤ x := eventually_ge_atTop _
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hN.eventually e1, hN.eventually e2, hN.eventually e3, hN.eventually e4, hN.eventually e5,
    hN.eventually e6, hN.eventually e7, eventually_ge_atTop (4096 ^ 2), eventually_ge_atTop (2 * q ^ 3),
    eventually_ge_atTop (5 * K ^ 2 * q ^ 3)] with X h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨h8, h9, h10, ?_, ?_, h3, by linarith⟩
  · rwa [div_le_iff₀ hρ, mul_comm] at h7
  · rw [div_le_iff₀ hc₀] at h1
    have h11 : 256 * A₂ / c₀ * Real.log X = 256 * A₂ * Real.log X / c₀ := by ring
    rw [h11, div_le_iff₀ hc₀] at h2
    have h12 : (K₁ + 1) * (Real.log (5 * K ^ 2) + 2 * Real.log X) +
        (10 * (K₁ * (6 * Real.log X / Real.log 2 + 1) + 1) + 1) * Real.log q = A₁ + A₂ * Real.log X := by
      rw [hA₁, hA₂]; field_simp; ring
    rw [h12]
    linarith

variable {q K K₁ X y : ℕ} {c₀ ρ : ℝ}

/-- The old length is much shorter than the new one. -/
theorem length_facts (hX : 4096 ^ 2 ≤ X) (hy : 1 ≤ y) (hyX : y ^ 8 ≤ X) :
    1024 * y ≤ X ∧ (8 * y) ^ 4 ≤ X ∧ (y : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
  have h4 : (y ^ 4) ^ 2 ≤ X := by rwa [← pow_mul]
  have h5 : 4096 * y ^ 4 ≤ X := by
    rcases le_total (y ^ 4) 4096 with h | h
    · exact (Nat.mul_le_mul_left 4096 h).trans hX
    · calc 4096 * y ^ 4 ≤ y ^ 4 * y ^ 4 := Nat.mul_le_mul_right _ h
        _ = (y ^ 4) ^ 2 := by ring
        _ ≤ X := h4
  refine ⟨?_, by rw [mul_pow]; exact h5, ?_⟩
  · calc 1024 * y ≤ 4096 * y ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.le_self_pow (by norm_num) y)
      _ ≤ X := h5
  · have h6 : ((y : ℝ) ^ 2) ^ (4 : ℕ) ≤ X := by
      rw [← pow_mul]; exact_mod_cast hyX
    calc (y : ℝ) ^ 2 = (((y : ℝ) ^ 2) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((y : ℝ) ^ 2) 4, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h6 (by norm_num)

/-- The number of storage sites of a tile. -/
theorem storage_facts (hX : 4096 ^ 2 ≤ X) (hy : 1 ≤ y) (hyX : y ^ 8 ≤ X) {s u : ℕ} (hs : 8 * X ≤ s)
    (hu : s ^ 2 ≤ 8192 * y ^ 2 * u) :
    (X : ℝ) ^ 2 ≤ 128 * (y : ℝ) ^ 2 * u ∧ (X : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) / 128) ≤ u := by
  have h1 : (8 * X) ^ 2 ≤ 8192 * y ^ 2 * u := (Nat.pow_le_pow_left hs 2).trans hu
  have h2 : X ^ 2 ≤ 128 * y ^ 2 * u := by nlinarith
  have h3 : (X : ℝ) ^ 2 ≤ 128 * (y : ℝ) ^ 2 * u := by exact_mod_cast h2
  refine ⟨h3, ?_⟩
  have hX0 : (0 : ℝ) < X := by
    have : 0 < X := by omega
    exact_mod_cast this
  have h4 := (length_facts hX hy hyX).2.2
  have h5 : 0 < (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have h6 : (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ) = X := by
    rw [← Real.rpow_add hX0]; norm_num
  have h7 : (X : ℝ) ^ 2 ≤ 128 * (X : ℝ) ^ (1 / 4 : ℝ) * u :=
    h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) (Nat.cast_nonneg u))
  refine le_of_mul_le_mul_left ?_ h5
  calc (X : ℝ) ^ (1 / 4 : ℝ) * (X * ((X : ℝ) ^ (3 / 4 : ℝ) / 128)) =
        X * ((X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (3 / 4 : ℝ)) / 128 := by ring
    _ = (X : ℝ) ^ 2 / 128 := by rw [h6]; ring
    _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) * u := by rw [div_le_iff₀ (by norm_num)]; linarith

/-- The number of digits of the seed of a tile, for the labels with `m + 2` digits and at most `N` sites. -/
def seedDigits (q K₁ X N m : ℕ) : ℕ := K₁ * X * (Nat.log 2 ((N + 1) * q ^ (m + 2)) + 1) + 1

theorem seed_cond {N m v : ℕ} (hv : v ≤ N) :
    ((v + 1) * q ^ (m + 2)) ^ (K₁ * X) < 2 ^ seedDigits q K₁ X N m := by
  have h1 : (v + 1) * q ^ (m + 2) ≤ 2 ^ (Nat.log 2 ((N + 1) * q ^ (m + 2)) + 1) :=
    (Nat.mul_le_mul_right _ (by omega)).trans (Nat.lt_pow_succ_log_self (by norm_num) _).le
  calc ((v + 1) * q ^ (m + 2)) ^ (K₁ * X) ≤ (2 ^ (Nat.log 2 ((N + 1) * q ^ (m + 2)) + 1)) ^ (K₁ * X) :=
        Nat.pow_le_pow_left h1 _
    _ = 2 ^ (K₁ * X * (Nat.log 2 ((N + 1) * q ^ (m + 2)) + 1)) := by rw [← pow_mul, mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

/-- The rate of the codes of the tiles, for all messages. -/
theorem rate_facts (hq : 2 ≤ q) (hK : 1 ≤ K) (h : Nums q K K₁ c₀ ρ X) (hc₀ : 0 < c₀) {N u j : ℕ}
    (hN : N ≤ (2 * (K * X)) ^ 2) (hu : (X : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) / 128) ≤ u) (hj : j ≤ 9) {n₀ : ℕ}
    (hn₀ : n₀ = seedDigits q K₁ X N (TileCodes.Params.mOf q X)) :
    ((K₁ * X + 1 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) + ((n₀ + (j * n₀ + 1) : ℕ) : ℝ) * Real.log q ≤
      c₀ * u := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hX2 : 2 ≤ X := by have := h.large; omega
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hX0 : (0 : ℝ) < X := by linarith
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hN1 : N + 1 ≤ 5 * K ^ 2 * X ^ 2 := by
    have h1 : 1 ≤ K ^ 2 * X ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hlN : Real.log ((N : ℝ) + 1) ≤ Real.log (5 * K ^ 2) + 2 * Real.log X := by
    have h1 : (N : ℝ) + 1 ≤ 5 * (K : ℝ) ^ 2 * (X : ℝ) ^ 2 := by exact_mod_cast hN1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlN0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  -- the seed
  have hz : (N + 1) * q ^ (TileCodes.Params.mOf q X + 2) ≤ X ^ 6 := by
    calc (N + 1) * q ^ (TileCodes.Params.mOf q X + 2) ≤ 5 * K ^ 2 * X ^ 2 * (q * X ^ 3 * q ^ 2) := by
          rw [pow_add]
          exact Nat.mul_le_mul hN1 (Nat.mul_le_mul_right _ (TileCodes.Params.mOf_bounds hq hX2).2)
      _ = 5 * K ^ 2 * q ^ 3 * X ^ 5 := by ring
      _ ≤ X * X ^ 5 := Nat.mul_le_mul_right _ h.z_le
      _ = X ^ 6 := by ring
  have hlog : (Nat.log 2 ((N + 1) * q ^ (TileCodes.Params.mOf q X + 2)) : ℝ) ≤
      6 * Real.log X / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    have h1 : ((2 ^ Nat.log 2 ((N + 1) * q ^ (TileCodes.Params.mOf q X + 2)) : ℕ) : ℝ) ≤
        ((X ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.pow_log_le_self 2 (by positivity)).trans hz
    push_cast at h1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hn : (n₀ : ℝ) ≤ X * (K₁ * (6 * Real.log X / Real.log 2 + 1) + 1) := by
    rw [hn₀, seedDigits]
    push_cast
    have h1 : (K₁ : ℝ) * X * (Nat.log 2 ((N + 1) * q ^ (TileCodes.Params.mOf q X + 2)) + 1) ≤
        K₁ * X * (6 * Real.log X / Real.log 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hY : ((n₀ + (j * n₀ + 1) : ℕ) : ℝ) ≤ X * (10 * (K₁ * (6 * Real.log X / Real.log 2 + 1) + 1) + 1) := by
    have h1 : n₀ + (j * n₀ + 1) ≤ 10 * n₀ + 1 := by nlinarith
    have h2 : ((n₀ + (j * n₀ + 1) : ℕ) : ℝ) ≤ 10 * (n₀ : ℝ) + 1 := by exact_mod_cast h1
    linarith
  calc ((K₁ * X + 1 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) + ((n₀ + (j * n₀ + 1) : ℕ) : ℝ) * Real.log q
      ≤ X * (K₁ + 1) * (Real.log (5 * K ^ 2) + 2 * Real.log X) +
          X * (10 * (K₁ * (6 * Real.log X / Real.log 2 + 1) + 1) + 1) * Real.log q := by
        refine add_le_add (mul_le_mul ?_ hlN hlN0 (by positivity)) (mul_le_mul_of_nonneg_right hY hlq)
        push_cast
        nlinarith
    _ = X * ((K₁ + 1) * (Real.log (5 * K ^ 2) + 2 * Real.log X) +
          (10 * (K₁ * (6 * Real.log X / Real.log 2 + 1) + 1) + 1) * Real.log q) := by ring
    _ ≤ X * (c₀ * ((X : ℝ) ^ (3 / 4 : ℝ) / 128)) := mul_le_mul_of_nonneg_left h.rate hX0.le
    _ = c₀ * (X * ((X : ℝ) ^ (3 / 4 : ℝ) / 128)) := by ring
    _ ≤ c₀ * u := mul_le_mul_of_nonneg_left hu hc₀.le

/-- The number of storage sites that the codes hide. -/
theorem kappa_facts (h : Nums q K K₁ c₀ ρ X) (hρ : 0 < ρ) (hy : 1 ≤ y) (hyX : y ^ 8 ≤ X) {u : ℕ}
    (hu : (X : ℝ) ^ 2 ≤ 128 * (y : ℝ) ^ 2 * u) :
    1 ≤ ⌊ρ * u⌋₊ ∧ ρ / 4 * ((X : ℝ) / ((8 * y : ℕ) : ℝ)) ^ 2 ≤ (⌊ρ * u⌋₊ : ℝ) := by
  have hX1 : (1 : ℝ) ≤ X := by
    have := h.large
    exact_mod_cast (by omega : 1 ≤ X)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : (y : ℝ) ^ 2 ≤ X := (length_facts h.large hy hyX).2.2.trans
    ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans (Real.rpow_one _).le)
  -- the quantity `ρ (X / y) ^ 2 / 256` is at least one
  set t : ℝ := ρ * (X : ℝ) ^ 2 / (256 * (y : ℝ) ^ 2) with ht
  have h2 : 1 ≤ t := by
    rw [ht, one_le_div (by positivity)]
    calc 256 * (y : ℝ) ^ 2 ≤ ρ * X * X := mul_le_mul h.rho h1 (by positivity) (by nlinarith)
      _ = ρ * (X : ℝ) ^ 2 := by ring
  have h3 : 2 * t ≤ ρ * u := by
    rw [ht, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu hρ.le]
  have h4 := Nat.lt_floor_add_one (ρ * u)
  constructor
  · exact Nat.le_floor (by push_cast; linarith)
  · have h5 : ρ / 4 * ((X : ℝ) / ((8 * y : ℕ) : ℝ)) ^ 2 = t := by
      rw [ht]; push_cast; field_simp; ring
    rw [h5]
    linarith

end Parameters

/-! ### The noise and the spreads -/

section Spreads
variable {q K K₁ X : ℕ} {c₀ ρ : ℝ}

/-- The noise rate of the input. -/
def noiseRate (X : ℕ) : ℝ := Real.exp (-(X : ℝ) ^ (1 / 20 : ℝ))

/-- The spread of the codes with `j` visits left. -/
def spread (q X j : ℕ) : ℝ := ((X : ℝ) ^ (20 * (9 - j)))⁻¹ * (noiseRate X / (640 * q ^ 2))

theorem noiseRate_pos (X : ℕ) : 0 < noiseRate X := Real.exp_pos _

theorem Nums.X_pos (h : Nums q K K₁ c₀ ρ X) : (0 : ℝ) < X := by
  have := h.large
  exact_mod_cast (by omega : 0 < X)

theorem noiseRate_le (h : Nums q K K₁ c₀ ρ X) : noiseRate X ≤ (X : ℝ) ^ (-20 : ℝ) := by
  have h1 : (X : ℝ) ^ (-20 : ℝ) = Real.exp (Real.log X * (-20)) := Real.rpow_def_of_pos h.X_pos _
  rw [noiseRate, h1, Real.exp_le_exp]
  linarith [h.delta]

theorem noiseRate_small (h : Nums q K K₁ c₀ ρ X) : 2 * (q : ℝ) ^ 3 * noiseRate X ≤ 1 := by
  have hX0 := h.X_pos
  have hX1 : (1 : ℝ) ≤ X := by
    have := h.large
    exact_mod_cast (by omega : 1 ≤ X)
  have h1 : 2 * (q : ℝ) ^ 3 ≤ X := by exact_mod_cast h.q_le
  have h2 : noiseRate X ≤ (X : ℝ)⁻¹ := (noiseRate_le h).trans (by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  calc 2 * (q : ℝ) ^ 3 * noiseRate X ≤ X * (X : ℝ)⁻¹ := mul_le_mul h1 h2 (noiseRate_pos X).le hX0.le
    _ = 1 := mul_inv_cancel₀ hX0.ne'

variable [NeZero q]

theorem spread_pos (h : Nums q K K₁ c₀ ρ X) (j : ℕ) : 0 < spread q X j := by
  have hX0 := h.X_pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have := noiseRate_pos X
  rw [spread]
  positivity

theorem spread_nine : spread q X 9 = noiseRate X / (640 * q ^ 2) := by simp [spread]

theorem spread_le_nine (h : Nums q K K₁ c₀ ρ X) (j : ℕ) : spread q X j ≤ spread q X 9 := by
  have hX1 : (1 : ℝ) ≤ X := by
    have := h.large
    exact_mod_cast (by omega : 1 ≤ X)
  have h1 := spread_pos h 9
  rw [spread_nine] at h1 ⊢
  exact mul_le_of_le_one_left h1.le (inv_le_one_of_one_le₀ (one_le_pow₀ hX1))

theorem spread_succ (h : Nums q K K₁ c₀ ρ X) {j : ℕ} (hj : j < 9) :
    spread q X j = (X : ℝ) ^ (-20 : ℝ) * spread q X (j + 1) := by
  have h1 : (X : ℝ) ^ (-20 : ℝ) = ((X : ℝ) ^ 20)⁻¹ := by
    rw [Real.rpow_neg h.X_pos.le]; norm_cast
  rw [spread, spread, h1, ← mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  omega

theorem spread_log (h : Nums q K K₁ c₀ ρ X) (j : ℕ) :
    Real.log (1 / spread q X j) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  have hX0 := h.X_pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hδ := noiseRate_pos X
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by
    have := h.large
    exact_mod_cast (by omega : 1 ≤ X))
  have h1 : ((20 * (9 - j) : ℕ) : ℝ) ≤ 180 := by exact_mod_cast (by omega : 20 * (9 - j) ≤ 180)
  rw [one_div, Real.log_inv, spread, Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow,
    Real.log_div hδ.ne' (by positivity), noiseRate, Real.log_exp]
  have h2 := mul_le_mul_of_nonneg_right h1 hlX
  linarith [h.sigma]

end Spreads

/-! ### The setup of one change of scale -/

section SetupExists
variable {L n : ℕ} [NeZero L] (hn : 1 ≤ n)

/-- Every tile has a site that is not a storage site. -/
theorem exists_site {U : Finset (Site L)} {y : ℕ} (hs : 16 ≤ L / n)
    (hball : ∀ (x₀ : Site L) (r : ℕ), #{x ∈ U | Site.dist x₀ x ≤ r} ≤ (2 * (r / (16 * y)) + 3) ^ 2)
    (hy : 1 ≤ y) (b : Fin n × Fin n) : ∃ x : {x : Site L // cell hn x = b}, (x : Site L) ∉ U := by
  by_contra! h
  have h1 : (L / n) ^ 2 ≤ Fintype.card {x : Site L // cell hn x = b} := TileCodes.le_card_fiber_cell hn b
  have h2 : 0 < Fintype.card {x : Site L // cell hn x = b} := lt_of_lt_of_le (by positivity) h1
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp h2
  have h3 : Fintype.card {x : Site L // cell hn x = b} ≤
      #{x ∈ U | Site.dist (x₀ : Site L) x ≤ 2 * (L / n + 1)} := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun x => (x : Site L)) (fun x _ => mem_filter.mpr ⟨h x, ?_⟩)
      fun x _ y _ hxy => Subtype.ext hxy
    exact StorageSites.dist_le_of_cell_eq hn (x₀.2.trans x.2.symm)
  have h4 := (Nat.pow_le_pow_iff_left two_ne_zero).mp ((h1.trans h3).trans (hball _ _))
  have h5 : 2 * (L / n + 1) / (16 * y) ≤ 2 * (L / n + 1) / 16 :=
    Nat.div_le_div_left (Nat.le_mul_of_pos_right 16 hy) (by norm_num)
  omega

end SetupExists

/-- **The parameters and the codes of one change of scale exist.** The fraction `κ₀` of the storage sites
that the codes hide depends only on `q`. For given constants `K`, `K₁` and all large `X` there are storage
sites among the maximally mixed spins `R`, labels, spreads and codes on all tiles, and the costs of the final
stage are polynomial in `X`. -/
theorem exists_setup (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ K K₁ : ℕ, 8 ≤ K → ∃ X₀ P : ℕ,
    ∀ {L y X n : ℕ} [NeZero L] (hn : 1 ≤ n) {R : Finset (Site L)}, X₀ ≤ X → 1 ≤ y → y ^ 8 ≤ X →
      K * X ≤ L / n → L / n + 1 ≤ 2 * (K * X) → (∀ x, ∃ r ∈ R, Site.dist x r ≤ y) →
      ∃ S : Setup q L hn X K₁ κ₀, S.U ⊆ R ∧ S.δ = noiseRate X ∧
        (∀ b, FinalCode.finalDepth q 5 S.m (Fintype.card {x : Site L // cell hn x = b}) S.d (S.n₀ + 1) ≤
          P * (X + 1) ^ P) ∧ FinalCode.finalWork 5 S.m S.d (S.n₀ + 1) ≤ P * (X + 1) ^ P := by
  obtain ⟨c₀, ρ, dd, hc₀, hρ, -, hcodes⟩ := StorageSites.exists_tile_codes q hq 5
  obtain ⟨Cc, Kc, hcost⟩ := FinalCode.exists_cost_bound q 5
  refine ⟨ρ / 4, by positivity, fun K K₁ hK => ?_⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (eventually_nums q K K₁ hc₀ hρ)
  refine ⟨X₀, Cc * (8 * K ^ 2 + 2) ^ Kc + 5 * Kc + 16 * K ^ 2 + 64, ?_⟩
  intro L y X n _ hn R hX hy hyX hL1 hL2 hR
  have h := hX₀ X hX
  have hXl := h.large
  have hX2 : 2 ≤ X := by omega
  have hK1 : 1 ≤ K := by omega
  obtain ⟨hy1, hy2, -⟩ := length_facts hXl hy hyX
  have hs : 8 * X ≤ L / n := (Nat.mul_le_mul_right X hK).trans hL1
  -- the storage sites
  obtain ⟨U, u, hUR, hUc, hUu, hu1, hus, hball⟩ := StorageSites.exists_storage hn hy hy1 hs hR
  obtain ⟨hu2, hu3⟩ := storage_facts hXl hy hyX hs hus
  set N := (L / n + 1) ^ 2 with hN
  have hN1 : N ≤ (2 * (K * X)) ^ 2 := Nat.pow_le_pow_left hL2 2
  have hcard : ∀ b, Fintype.card {x : Site L // cell hn x = b} ≤ N := fun b =>
    TileCodes.card_fiber_cell_le hn b
  set m := TileCodes.Params.mOf q X with hm
  set n₀ := seedDigits q K₁ X N m with hn₀
  obtain ⟨hm1, hm2⟩ := TileCodes.Params.mOf_bounds hq hX2
  have hm3 : q ^ m ≤ X ^ 5 := by
    calc q ^ m ≤ q * X ^ 3 := hm2
      _ ≤ X * X ^ 3 := Nat.mul_le_mul_right _ (by
          have h1 : q ≤ q ^ 3 := Nat.le_self_pow (by norm_num) q
          have := h.q_le
          omega)
      _ = X ^ 4 := by ring
      _ ≤ X ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  -- the labels
  choose Mg hMg using fun b => exists_smallUniform (I := {x : Site L // cell hn x = b}) (S := Fin n₀)
    (q := q) (m := m) (k := K₁ * X) (by rw [Fintype.card_fin]; exact seed_cond (hcard b))
  -- the codes
  have hC := fun j (hj : j ≤ 9) => hcodes hn (Y := Fin n₀ ⊕ Rest n₀ j) U u (K₁ * X + 1) hUu
      (Nat.le_add_left 1 _) (by
    have h1 := rate_facts hq hK1 h hc₀ hN1 hu3 hj hn₀
    rw [Fintype.card_sum, card_rest, Fintype.card_fin]
    exact h1)
  obtain ⟨hκ1, hκ2⟩ := kappa_facts h hρ hy hyX hu2
  -- the costs of the final stage
  have hdu : dd u N (K₁ * X + 1) + (n₀ + 1) ≤ u := by
    have h1 := (hC 0 (by omega)).1
    rw [Fintype.card_sum, card_rest, Fintype.card_fin, ← hN] at h1
    omega
  have huN : ∀ b, u ≤ Fintype.card {x : Site L // cell hn x = b} := fun b => by
    rw [← hUu b, Fintype.card_subtype]
    exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  have hmX : m ≤ X ^ 5 := (Nat.lt_pow_self (by omega : 1 < q)).le.trans hm3
  have hsum : m + (N + N) + 1 ≤ (8 * K ^ 2 + 2) * (X + 1) ^ 5 := by
    have h1 : X ^ 5 ≤ (X + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ X) 5
    have h2 : X ^ 2 ≤ (X + 1) ^ 5 := (Nat.pow_le_pow_left (Nat.le_succ X) 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos X) (by norm_num))
    have h3 : 1 ≤ (X + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos X)
    have h4 : (2 * (K * X)) ^ 2 = 4 * K ^ 2 * X ^ 2 := by ring
    have h5 : 8 * K ^ 2 * X ^ 2 ≤ 8 * K ^ 2 * (X + 1) ^ 5 := Nat.mul_le_mul_left _ h2
    calc m + (N + N) + 1 ≤ (X + 1) ^ 5 + 8 * K ^ 2 * (X + 1) ^ 5 + (X + 1) ^ 5 := by
          rw [h4] at hN1; linarith
      _ = _ := by ring
  set P := Cc * (8 * K ^ 2 + 2) ^ Kc + 5 * Kc + 16 * K ^ 2 + 64 with hP
  have hu0 := huN (⟨0, hn⟩, ⟨0, hn⟩)
  have huN' : u ≤ N := hu0.trans (hcard _)
  refine ⟨{
    m := m
    n₀ := n₀
    d := dd u N (K₁ * X + 1)
    y₀ := 8 * y
    κ := ⌊ρ * u⌋₊
    k₁ := K₁ * X + 1
    U := U
    δ := noiseRate X
    σ := spread q X
    Mg := Mg
    code := fun j hj b => ((hC j hj).2 b).some
    site := fun b => (exists_site hn (by omega) hball hy b).choose
    site_notMem := fun b => (exists_site hn (by omega) hball hy b).choose_spec
    exists_mem := fun b => by
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hUu b]; exact hu1)
      exact ⟨⟨x, (mem_filter.mp hx).2⟩, (mem_filter.mp hx).1⟩
    core := hUc
    sparse := fun x r => (hball x r).trans (Nat.pow_le_pow_left (by
      have h1 : r / (16 * y) = r / (8 * y) / 2 := by rw [Nat.div_div_eq_div_mul]; congr 1; ring
      omega) 2)
    y₀_pos := by omega
    y₀_pow := hy2
    κ_pos := hκ1
    κ_ge := hκ2
    k₁_ge := Nat.le_succ _
    m_ge := by exact_mod_cast hm1
    m_le := by exact_mod_cast hm3
    smallUniform := hMg
    δ_pos := noiseRate_pos X
    δ_le := noiseRate_le h
    δ_small := noiseRate_small h
    σ_pos := spread_pos h
    σ_le := fun j _ => spread_le_nine h j
    σ_nine := spread_nine.le
    σ_succ := fun j hj => (spread_succ h hj).le
    σ_log := fun j _ => spread_log h j }, hUR, rfl, fun b => ?_, ?_⟩
  · have h1 := hcost m (Fintype.card {x : Site L // cell hn x = b}) (dd u N (K₁ * X + 1)) (n₀ + 1)
    refine (le_trans (Nat.le_add_left _ _) h1).trans ?_
    calc Cc * (m + Fintype.card {x : Site L // cell hn x = b} + dd u N (K₁ * X + 1) + (n₀ + 1) + 1) ^ Kc
        ≤ Cc * ((8 * K ^ 2 + 2) * (X + 1) ^ 5) ^ Kc := by
          refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans ?_ hsum) _)
          have := hcard b
          omega
      _ = Cc * (8 * K ^ 2 + 2) ^ Kc * (X + 1) ^ (5 * Kc) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ P * (X + 1) ^ P := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos X) (by omega))
  · calc FinalCode.finalWork 5 m (dd u N (K₁ * X + 1)) (n₀ + 1) ≤ 2 * (m + (N + N) + 1) + 32 := by
          rw [FinalCode.finalWork, CodeCircuits.encWork]
          omega
      _ ≤ 2 * ((8 * K ^ 2 + 2) * (X + 1) ^ 5) + 32 * (X + 1) ^ 5 := by
          have h3 : 1 ≤ (X + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos X)
          omega
      _ = (16 * K ^ 2 + 36) * (X + 1) ^ 5 := by ring
      _ ≤ P * (X + 1) ^ P := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (Nat.succ_pos X) (by omega))

/-! ### The visits on the torus -/

/-- **The visits (part V).** One visit on a patch gives the visits of the change of scale on the torus:
tiles, the first codes as an exact average, the nine stages, and the final stage. -/
theorem visits_of_patch (q : ℕ) [NeZero q] (hq : 2 ≤ q) (h : PatchVisitStatement q) : VisitsStatement q := by
  intro C c P hC hc
  obtain ⟨κ₀, hκ₀, hsetup⟩ := exists_setup q hq
  have hC1 : 1 ≤ ⌈C⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    rw [Nat.ceil_eq_zero] at h0
    linarith
  set K := 8 * ⌈C⌉₊ ^ 2 with hKdef
  have hC2 : 1 ≤ ⌈C⌉₊ ^ 2 := Nat.one_le_pow _ _ hC1
  have hK8 : 8 ≤ K := by omega
  have hK : C ^ 2 ≤ K := by
    have h1 : C ^ 2 ≤ (⌈C⌉₊ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (Nat.le_ceil C) 2
    have h2 : (0 : ℝ) ≤ (⌈C⌉₊ : ℝ) ^ 2 := by positivity
    rw [hKdef]
    push_cast
    linarith
  obtain ⟨X₁, K₁, P₁, c', hc', Hmain⟩ := exists_main_visit h P hC hc hκ₀ hK (by omega : K ≤ 50 * ⌈C⌉₊ ^ 2)
  obtain ⟨X₂, P₂, hS⟩ := hsetup K K₁ hK8
  refine ⟨K, max P₁ (max P₂ (synthDepth q 1)), 8, max X₁ (max X₂ (6 * K + 1)), c', by omega, hc', ?_⟩
  intro L _ y X F l w R hX hy hyX hXL hF hl hne hblk hR
  have hXX₁ : X₁ ≤ X := (le_max_left _ _).trans hX
  have hXX₂ : X₂ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXK : 6 * K + 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX1 : 1 ≤ X := by omega
  -- the tiles
  obtain ⟨n, hn6, hn, -, hL1, hL2⟩ := exists_arc_number_dvd (L := L) (m := 6) (w := K * X) (by norm_num)
    (Nat.mul_pos (by omega) hX1) (by
      calc 6 * (K * X) = 6 * K * X := by ring
        _ ≤ X * X := Nat.mul_le_mul_right X (by omega)
        _ = X ^ 2 := (sq X).symm
        _ ≤ X ^ 8 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ ≤ L := hXL)
  obtain ⟨S, hUR, hδ, hd, hw⟩ := hS hn hXX₂ hy hyX hL1 hL2 hR
  obtain ⟨E, _, p, w', ρ, hp, hgood, hsum⟩ := S.exists_first hq hUR w
  have hP₂ : P₂ * (X + 1) ^ P₂ ≤ max P₂ (synthDepth q 1) * (X + 1) ^ max P₂ (synthDepth q 1) :=
    Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (Nat.succ_pos X) (le_max_left _ _))
  refine ⟨n, hn, hn6, hL1, by omega, E, inferInstance, p,
    fun e => wprod l * fiberOp (cell hn) (ρ e) * (wprod l)ᴴ, hp, ?_, fun e =>
      ⟨S.good (w' e), S.site, ⟨ρ e, hgood e, rfl⟩, fun b₀ j hj => ?_, fun b => ?_⟩⟩
  · rw [hδ, noiseRate] at hsum
    rw [hsum, Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun e _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  · exact visitOKBy_mono (le_max_left _ _) (Hmain S (w' e) hXX₁ hF hL1 hL2 hl hne hblk b₀ j hj)
  · exact visitOKBy_mono (le_max_right _ _) (S.final_visit hq (w' e) hF (le_max_right _ _) b
      ((hd b).trans hP₂) (hw.trans hP₂))

end VisitsTorus
end GibbsDepth
