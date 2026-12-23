import GibbsDepth.CircuitStages
import GibbsDepth.CircuitVisits
import GibbsDepth.StorageSites

set_option linter.unusedSectionVars false

/-!
# Tools for the visits on the torus

The step from one visit on a patch (`CircuitVisits.PatchVisitStatement`) to the visits of the change of scale
on the torus (`CircuitVisitsTorus.lean`). A patch `Pt` is a set of sites, and the patch statement is used for
the finite type of its elements.

* `patchGate`, `embed_gprod_patchGate`, `size_patchGate_le`, `hasBlock_patchGate`, `map_cone_patchGate`: the
  gates inside a patch as gates on the spins of the patch, with the same products, blocks and cones.
* `weakList_patch`: a short list in `PreWeakForm` inside a patch is a `WeakList` on the patch.
* `patch_to_torus`: **an identity on the patch holds on all sites.** The patch statement allows any factor on
  the patch off the block of tiles. On the torus the factor may act on all sites off the block. It is a sum
  of products of an operator on the patch and an operator off the patch (`exists_decomp`).
* `reindexCode`, `codeDensity_glueCode`, `labelFrame_glueSites`, `fewSites_tilePart`: labelled codes on
  several tiles as one labelled code, whose seed consists of the seeds of all tiles.
* `patchParts`, `fiberOpOn_eq_embed_patch`: the block of tiles as a region of the patch.
* `exists_split`, `card_patch_le`, `near_subset_block` and others: the geometry of one visit for tiles of
  side between `K X` and `2 K X`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace VisitsTorus

section PatchTools
open GateBlocks

/-! ### Gates on a patch -/

section Patch
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {q : ℕ} [NeZero q] {S Pt : Finset Λ}

theorem map_incl (h : S ⊆ Pt) : (univ : Finset S).map (incl h) = S.subtype (· ∈ Pt) := by
  ext x
  rw [mem_map, mem_subtype]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact y.2
  · exact fun hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩

theorem supportedOn_restrict (h : S ⊆ Pt) {A : Op Λ q} (hA : SupportedOn S A) :
    SupportedOn (S.subtype (· ∈ Pt)) (restrict Pt A) := by
  rw [restrict_of_subset h hA, ← map_incl h]
  exact supportedOn_extendOp _ (SupportedOn.univ _)

/-- A gate inside the patch `Pt`, as a gate on the spins of the patch. -/
def patchGate (Pt : Finset Λ) (g : Gate Λ q) : Gate Pt q :=
  if h : g.supp ⊆ Pt then
    { supp := g.supp.subtype (· ∈ Pt)
      op := restrict Pt g.op
      inv := restrict Pt g.inv
      supp_op := supportedOn_restrict h g.supp_op
      supp_inv := supportedOn_restrict h g.supp_inv
      op_inv := by rw [← restrict_mul_left (g.supp_op.mono h), g.op_inv, restrict_one]
      inv_op := by rw [← restrict_mul_left (g.supp_inv.mono h), g.inv_op, restrict_one] }
  else Gate.idle ∅

variable {g : Gate Λ q}

theorem patchGate_supp (h : g.supp ⊆ Pt) : (patchGate Pt g).supp = g.supp.subtype (· ∈ Pt) := by
  rw [patchGate, dif_pos h]

theorem patchGate_op (h : g.supp ⊆ Pt) : (patchGate Pt g).op = restrict Pt g.op := by
  rw [patchGate, dif_pos h]

theorem patchGate_inv (h : g.supp ⊆ Pt) : (patchGate Pt g).inv = restrict Pt g.inv := by
  rw [patchGate, dif_pos h]

theorem size_patchGate_le (h : g.supp ⊆ Pt) : (patchGate Pt g).size ≤ g.size := by
  rw [Gate.size, Gate.size, patchGate_op h, patchGate_inv h, ← restrict_one Pt, ← map_sub, ← map_sub]
  exact add_le_add (norm_restrict_le _ _) (norm_restrict_le _ _)

theorem embed_gprod_patchGate {E : Type*} {gate : E → Gate Λ q} {l : List E}
    (h : ∀ e ∈ l, (gate e).supp ⊆ Pt) :
    embed Pt (gprod (l.map fun e => patchGate Pt (gate e))) = gprod (l.map gate) := by
  induction l with
  | nil => rw [List.map_nil, List.map_nil, gprod_nil, gprod_nil, map_one]
  | cons e l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.map_cons, gprod_cons, gprod_cons, map_mul, ih h.2, patchGate_op h.1,
      embed_restrict ((gate e).supp_op.mono h.1)]

/-- The blocks of the deviations do not change on the patch. -/
theorem hasBlock_patchGate (h : g.supp ⊆ Pt) {d w : ℕ} {α : ℝ}
    (hb : HasBlock d w α (restrict g.supp (g.op - 1))) :
    HasBlock d w α (restrict (patchGate Pt g).supp ((patchGate Pt g).op - 1)) := by
  rw [patchGate, dif_pos h]
  dsimp only
  have h1 : SupportedOn g.supp (g.op - 1) := g.supp_op.sub (SupportedOn.one _)
  let e : g.supp ↪ (g.supp.subtype (· ∈ Pt) : Finset Pt) :=
    ⟨fun x => ⟨⟨x, h x.2⟩, mem_subtype.mpr x.2⟩, fun x y hxy => Subtype.ext
      (congrArg (fun z : (g.supp.subtype (· ∈ Pt) : Finset Pt) => ((z : Pt) : Λ)) hxy)⟩
  have h2 : restrict (g.supp.subtype (· ∈ Pt)) (restrict Pt g.op - 1) =
      extendOp e (restrict g.supp (g.op - 1)) := by
    have h3 : restrict Pt g.op - 1 =
        embed (g.supp.subtype (· ∈ Pt)) (extendOp e (restrict g.supp (g.op - 1))) := by
      rw [← extendOp_subtype, ← extendOp_trans, ← restrict_one Pt, ← map_sub, restrict_of_subset h h1]
      rfl
    rw [h3, restrict_embed]
  rw [h2]
  exact hb.extend e

theorem disjoint_subtype_iff {Z : Finset Pt} :
    Disjoint (S.subtype (· ∈ Pt)) Z ↔ Disjoint S (Z.map (Function.Embedding.subtype (· ∈ Pt))) := by
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx'
    exact h (mem_subtype.mpr hx) hy
  · intro h x hx hx'
    exact h (mem_subtype.mp hx) (mem_map_of_mem _ hx')

/-- Cones on the patch. -/
theorem map_cone_patchGate {E : Type*} {gate : E → Gate Λ q} {l : List E}
    (h : ∀ e ∈ l, (gate e).supp ⊆ Pt) (Z : Finset Pt) :
    (cone (l.map fun e => patchGate Pt (gate e)) Z).map (Function.Embedding.subtype (· ∈ Pt)) =
      cone (l.map gate) (Z.map (Function.Embedding.subtype (· ∈ Pt))) := by
  induction l generalizing Z with
  | nil => rfl
  | cons e l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.map_cons, cone, cone, patchGate_supp h.1]
    by_cases hd : Disjoint (gate e).supp (Z.map (Function.Embedding.subtype (· ∈ Pt)))
    · rw [if_pos hd, if_pos (disjoint_subtype_iff.mpr hd), ih h.2]
    · rw [if_neg hd, if_neg fun h' => hd (disjoint_subtype_iff.mp h'), ih h.2, map_union,
        subtype_map_of_mem h.1]

end Patch

/-! ### The weak list on a patch -/

section WeakListPatch
variable {L q : ℕ} [NeZero L] [NeZero q] {C C₁ c : ℝ} {X : ℕ} {Pt : Finset (Site L)}

/-- The distance of two sites of a patch. -/
def patchDist (Pt : Finset (Site L)) (x y : Pt) : ℕ := Site.dist (x : Site L) y

theorem mem_near_patch {Z : Finset Pt} {r : ℝ} {x : Pt} : x ∈ Transport.near (patchDist Pt) Z r ↔
    (x : Site L) ∈ Transport.near Site.dist (Z.map (Function.Embedding.subtype (· ∈ Pt))) r := by
  rw [Transport.mem_near, Transport.mem_near]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, mem_map_of_mem _ hy, h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
    exact ⟨y', hy', h⟩

/-- A short list in weak form inside a patch is a weak list on the patch. -/
theorem weakList_patch {l : List (WGate L q)} (h : PreWeakForm C c X l) (hlen : l.length ≤ X ^ 4)
    (hs : ∀ e ∈ l, e.gate.supp ⊆ Pt) (hC : C ≤ C₁) :
    Transport.WeakList (patchDist Pt) C₁ c X (fun e : WGate L q => patchGate Pt e.gate) WGate.len l where
  len_pos := h.len_pos
  len_le e he := (h.len_le e he).trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg X))
  size_short e he hl := (size_patchGate_le (hs e he)).trans (h.size_short e he hl)
  size_long e he hl := (size_patchGate_le (hs e he)).trans (h.size_long e he hl)
  length_le := hlen
  cone_subset w hw l' hl' hlw Z x hx := by
    have h1 := mem_map_of_mem (Function.Embedding.subtype (· ∈ Pt)) hx
    rw [map_cone_patchGate (gate := WGate.gate) fun e he => hs e (hl'.subset he)] at h1
    exact mem_near_patch.mpr (Transport.near_mono Finset.Subset.rfl
      (mul_le_mul_of_nonneg_right hC (by positivity)) (h.cone_subset w hw l' hl' hlw _ h1))
  cone_reverse_subset w hw l' hl' hlw Z x hx := by
    rw [← List.map_reverse] at hx
    have h1 := mem_map_of_mem (Function.Embedding.subtype (· ∈ Pt)) hx
    rw [map_cone_patchGate (gate := WGate.gate) fun e he => hs e (hl'.subset (List.mem_reverse.mp he)),
      List.map_reverse] at h1
    exact mem_near_patch.mpr (Transport.near_mono Finset.Subset.rfl
      (mul_le_mul_of_nonneg_right hC (by positivity)) (h.cone_reverse_subset w hw l' hl' hlw _ h1))

end WeakListPatch

/-! ### From a patch to all sites -/

section Extend
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {q : ℕ} [NeZero q] {I₀ Pt : Finset Λ}

/-- An operator off the region `I₀` of a patch is a sum of products of an operator on the rest of the patch
and an operator off the patch. -/
theorem exists_decomp (I₀ Pt : Finset Λ) {ω : Op Λ q} (hω : SupportedOn I₀ᶜ ω) :
    ∃ (κ : Type) (_ : Fintype κ) (α : κ → Op Pt q) (β : κ → Op Λ q),
      (∀ k, SupportedOn (I₀.subtype (· ∈ Pt))ᶜ (α k)) ∧ (∀ k, SupportedOn Ptᶜ (β k)) ∧
      ω = ∑ k, embed Pt (α k) * β k := by
  let M : ((I₀ᶜ : Finset Λ) → Fin q × Fin q) → Λ → Matrix (Fin q) (Fin q) ℂ := fun w x =>
    if h : x ∈ I₀ᶜ then siteWeyl (w ⟨x, h⟩) else 1
  refine ⟨(I₀ᶜ : Finset Λ) → Fin q × Fin q, inferInstance, fun w => productOp fun x : Pt => M w x,
    fun w => weylCoeff ω w • productOp fun x => if x ∈ Pt then 1 else M w x, fun w => ?_, fun w => ?_, ?_⟩
  · refine LocalStability.supportedOn_productOp fun x hx => dif_neg fun h => ?_
    rw [notMem_compl, mem_subtype] at hx
    exact mem_compl.mp h hx
  · exact (LocalStability.supportedOn_productOp fun x hx => if_pos (notMem_compl.mp hx)).smul _
  · conv_lhs => rw [← hω.sum_weyl]
    refine sum_congr rfl fun w _ => ?_
    have h1 : embed Pt (productOp fun x : Pt => M w x) = productOp fun x => if x ∈ Pt then M w x else 1 := by
      rw [LocalReplacement.productOp_eq_embed (I := Pt) (M := fun x => if x ∈ Pt then M w x else 1)
        fun x hx => if_neg hx]
      congr 2
      funext x
      rw [if_pos x.2]
    rw [h1, Matrix.mul_smul, productOp_mul, LocalStability.weyl_eq_productOp]
    congr 2
    funext x
    by_cases hx : x ∈ Pt
    · rw [if_pos hx, if_pos hx, Matrix.mul_one]
    · rw [if_neg hx, if_neg hx, Matrix.one_mul]

/-- Conjugation inside the patch, next to an operator off the patch. -/
theorem embed_conj_mul (M A α : Op Pt q) {β : Op Λ q} (hβ : SupportedOn Ptᶜ β) :
    embed Pt M * (embed Pt A * (embed Pt α * β)) * (embed Pt M)ᴴ = embed Pt (M * (A * α) * Mᴴ) * β := by
  have h1 : β * (embed Pt M)ᴴ = (embed Pt M)ᴴ * β :=
    (hβ.commute (supportedOn_embed Pt M).conjTranspose disjoint_compl_left).eq
  calc embed Pt M * (embed Pt A * (embed Pt α * β)) * (embed Pt M)ᴴ =
      embed Pt M * (embed Pt A * embed Pt α) * (β * (embed Pt M)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h1, map_mul, map_mul, map_mul, embed_conjTranspose]
      simp only [Matrix.mul_assoc]

/-- **From a patch to all sites.** An identity on the patch `Pt`, in the presence of any factor off the
region `I₀` of the patch, holds on all sites, in the presence of any factor off `I₀`. -/
theorem patch_to_torus {E : Type} [Fintype E] {G H A₀ : Op Pt q} {A B W : E → Op Pt q} {p : E → ℝ}
    (h : ∀ ω : Op Pt q, SupportedOn (I₀.subtype (· ∈ Pt))ᶜ ω → G * (A₀ * ω) * Gᴴ =
      ∑ e, (p e : ℂ) • (B e * W e * H * (A e * ω) * Hᴴ * (W e)ᴴ * (B e)ᴴ))
    {ω : Op Λ q} (hω : SupportedOn I₀ᶜ ω) :
    embed Pt G * (embed Pt A₀ * ω) * (embed Pt G)ᴴ = ∑ e, (p e : ℂ) • (embed Pt (B e) * embed Pt (W e) *
      embed Pt H * (embed Pt (A e) * ω) * (embed Pt H)ᴴ * (embed Pt (W e))ᴴ * (embed Pt (B e))ᴴ) := by
  obtain ⟨κ, _, α, β, hα, hβ, rfl⟩ := exists_decomp I₀ Pt hω
  have h1 : ∀ e k, embed Pt (B e) * embed Pt (W e) * embed Pt H * (embed Pt (A e) * (embed Pt (α k) * β k)) *
      (embed Pt H)ᴴ * (embed Pt (W e))ᴴ * (embed Pt (B e))ᴴ =
        embed Pt (B e * W e * H * (A e * α k) * Hᴴ * (W e)ᴴ * (B e)ᴴ) * β k := fun e k => by
    have h2 := embed_conj_mul (B e * W e * H) (A e) (α k) (hβ k)
    have h3 : (embed Pt (B e * W e * H))ᴴ = (embed Pt H)ᴴ * (embed Pt (W e))ᴴ * (embed Pt (B e))ᴴ := by
      rw [map_mul, map_mul, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]
    have h4 : (B e * W e * H)ᴴ = Hᴴ * (W e)ᴴ * (B e)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [h3, h4, map_mul, map_mul] at h2
    simpa only [Matrix.mul_assoc] using h2
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  simp only [h1, embed_conj_mul _ _ _ (hβ _), h _ (hα _), map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul,
    smul_sum]
  rw [sum_comm]

end Extend

end PatchTools

section CodeTools
open ExactCodes QuantumCode HidingCode CircuitVisits GradedGram

/-! ### Other names for the digits of a message -/

section Reindex
variable {q : ℕ} [NeZero q] {V D Y Y' : Type*} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [Fintype Y] [Fintype Y'] {J : ℕ} {U : Finset V} {good : Finset V → Prop}

/-- A code with other names for the digits of the message. -/
def reindexCode (c : Code q V D Y J U good) (e : Y' ≃ Y) : Code q V D Y' J U good where
  G := c.G.submatrix id (Equiv.sumCongr (Equiv.refl D) e)
  good_empty := c.good_empty
  far T hT v hv := by
    obtain ⟨x, hx, hxT, h⟩ := c.far T hT (v ∘ (Equiv.sumCongr (Equiv.refl D) e).symm) fun h0 => hv (by
      funext i
      have h1 := congrFun h0 (Equiv.sumCongr (Equiv.refl D) e i)
      rwa [Function.comp_apply, Equiv.symm_apply_apply] at h1)
    exact ⟨x, hx, hxT, by rwa [submatrix_mulVec_equiv]⟩
  indep T hT z hz hz' h0 := c.indep T hT z hz hz' h0

theorem letters_reindexCode (c : Code q V D Y J U good) (e : Y' ≃ Y) (r : V × Fin (J + 1) → ZMod q)
    (s : Word D q) (y : Word Y' q) (x : V) :
    (reindexCode c e).letters r s y x = c.letters r s (fun i => y (e.symm i)) x := by
  have h1 : (Sum.elim (digits s) (digits y) ∘ (Equiv.sumCongr (Equiv.refl D) e).symm : D ⊕ Y → ZMod q) =
      Sum.elim (digits s) (digits fun i => y (e.symm i)) := by
    funext i
    rcases i with i | i <;> rfl
  rw [Code.letters, Code.letters, reindexCode, submatrix_mulVec_equiv, h1]
  rfl

theorem vec_reindexCode (c : Code q V D Y J U good) (e : Y' ≃ Y) (p : Word D q)
    (r : V × Fin (J + 1) → ZMod q) (f : Word Y' q → V → Word (Fin (J + 1)) q → Fin q → ℂ) (y : Word Y' q) :
    (reindexCode c e).vec p r f y = c.vec p r (fun y' => f fun i => y' (e i)) fun i => y (e.symm i) := by
  rw [Code.vec, Code.vec]
  simp only [letters_reindexCode, Equiv.symm_apply_apply]

end Reindex

/-! ### Labelled codes on several tiles -/

section Glue
variable {q : ℕ} [NeZero q] {𝓑 V D S Y Y' : Type*} [Fintype 𝓑] [DecidableEq 𝓑] {X : 𝓑 → Type*}
  [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
  [Fintype S] [Fintype Y] [Fintype Y'] {m : ℕ} (e : (Σ b, X b) ≃ V)

theorem shortLabel_glueGen_apply (Mg : ∀ b, X b → Matrix (Fin (m + 2)) S (ZMod q)) (a : V → Fin q × Fin q)
    (l : 𝓑 × S → ZMod q) (s : V → Fin (m + 2) → ZMod q) (b : 𝓑) (x : X b) :
    shortLabel (glueGen e Mg) a l s (e ⟨b, x⟩) = shortLabel (Mg b) (fun z => a (e ⟨b, z⟩)) (fun j => l (b, j))
      (fun z => s (e ⟨b, z⟩)) x := by
  rw [shortLabel_glueGen]
  have h : ∀ p : Σ b, X b, p = ⟨b, x⟩ → shortLabel (Mg p.1) (fun z => a (e ⟨p.1, z⟩)) (fun j => l (p.1, j))
      (fun z => s (e ⟨p.1, z⟩)) p.2 = shortLabel (Mg b) (fun z => a (e ⟨b, z⟩)) (fun j => l (b, j))
        (fun z => s (e ⟨b, z⟩)) x := by rintro _ rfl; rfl
  exact h _ (e.symm_apply_apply ⟨b, x⟩)

/-- **The mixture of the vectors of a labelled code on several tiles** is the tensor product of the mixtures
on the tiles. The seeds of all tiles form the seed of the glued code. -/
theorem codeDensity_glueCode [DecidableEq S] [DecidableEq Y] [DecidableEq Y'] {U : ∀ b, Finset (X b)}
    {good : ∀ b, Finset (X b) → Prop}
    (c : ∀ b, Code q (X b) D (S ⊕ Y) 5 (U b) (good b)) (eY : (𝓑 × S) ⊕ Y' ≃ 𝓑 × (S ⊕ Y))
    (heY : ∀ b i, eY (.inl (b, i)) = (b, .inl i)) (p : Word (𝓑 × D) q) (r : V × Fin 6 → ZMod q)
    (Mg : ∀ b, X b → Matrix (Fin (m + 2)) S (ZMod q)) (a : V → Fin q × Fin q) (s : V → Fin (m + 2) → ZMod q)
    (F : V → Fin q × Fin q → Word (Fin 6) q → Fin q → ℂ) :
    codeDensity (labelVecs (reindexCode (glueCode e c) eY) p r (glueGen e Mg) a s F) =
      glueOp e fun b => codeDensity (labelVecs (c b) (tileWord p b) (tileShift e r b) (Mg b)
        (fun x => a (e ⟨b, x⟩)) (fun x => s (e ⟨b, x⟩)) fun x => F (e ⟨b, x⟩)) := by
  let E : Word ((𝓑 × S) ⊕ Y') q ≃ (𝓑 → Word (S ⊕ Y) q) :=
    (Equiv.arrowCongr eY (Equiv.refl (Fin q))).trans (Equiv.curry 𝓑 (S ⊕ Y) (Fin q))
  rw [← codeDensity_glueVec e fun b => labelVecs (c b) (tileWord p b) (tileShift e r b) (Mg b)
    (fun x => a (e ⟨b, x⟩)) (fun x => s (e ⟨b, x⟩)) fun x => F (e ⟨b, x⟩),
    ← TileCodes.codeDensity_comp_equiv E]
  congr 1
  funext y
  rw [labelVecs, vec_reindexCode]
  refine vec_glueCode e c p r (f' := fun b y x => F (e ⟨b, x⟩) (shortLabel (Mg b) (fun x => a (e ⟨b, x⟩))
    (seedOf y) (fun x => s (e ⟨b, x⟩)) x)) _ fun b x => ?_
  rw [shortLabel_glueGen_apply]
  congr 2
  funext j
  change ZMod.finEquiv q (y (eY.symm (eY (.inl (b, j))))) = ZMod.finEquiv q (y (eY.symm (b, .inl j)))
  rw [heY]

/-- The one-site vectors of the glued code. -/
theorem labelFrame_glueSites (U : ∀ b, Finset (X b)) (w : V → Fin q) (δ : V → ℝ)
    (c : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (b : 𝓑) :
    (fun x : X b => labelFrame (glueSites e U) w δ c σ (e ⟨b, x⟩)) = labelFrame (U b) (fun x => w (e ⟨b, x⟩))
      (fun x => δ (e ⟨b, x⟩)) (fun x => c (e ⟨b, x⟩)) σ := by
  funext x z
  rw [labelFrame, labelFrame, gradedFrame, gradedFrame]
  exact if_congr (mem_glueSites e) rfl rfl

/-- A set with few sites has few sites in every tile. -/
theorem fewSites_tilePart {U : ∀ b, Finset (X b)} {κ k₁ : ℕ} {T : Finset V}
    (h : FewSites (glueSites e U) κ k₁ T) (b : 𝓑) : FewSites (U b) κ k₁ (tilePart e T b) := by
  have hinj : Function.Injective fun x : X b => e ⟨b, x⟩ := fun x y hxy => by simpa using e.injective hxy
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · refine card_le_card_of_injOn _ (fun x hx => ?_) hinj.injOn
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_tilePart e).mp h1, (mem_glueSites e).mpr h2⟩
  · refine card_le_card_of_injOn _ (fun x hx => ?_) hinj.injOn
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_tilePart e).mp h1, fun h3 => h2 ((mem_glueSites e).mp h3)⟩

end Glue

/-! ### A block of tiles inside a patch -/

section Block
variable {Λ 𝓑 : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype 𝓑] [DecidableEq 𝓑] {q : ℕ} (π : Λ → 𝓑)
  (A : Finset 𝓑) {Pt : Finset Λ}

/-- The partition of a block of tiles, as a region of a patch. -/
def patchParts (h : tileSites π A ⊆ Pt) :
    (Σ b : A, {x // π x = b}) ≃ ((tileSites π A).subtype (· ∈ Pt) : Finset Pt) where
  toFun p := ⟨⟨p.2, h (mem_tileSites_of_fiber π p.1 p.2)⟩, mem_subtype.mpr (mem_tileSites_of_fiber π p.1 p.2)⟩
  invFun x := ⟨⟨π x.1, (mem_tileSites π).mp (mem_subtype.mp x.2)⟩, ⟨x.1, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨b, hb⟩, ⟨x, hx⟩⟩
    have hx' : π x = b := hx
    subst hx'
    rfl
  right_inv _ := rfl

theorem patchParts_apply (h : tileSites π A ⊆ Pt) (b : A) (x : {x // π x = b}) :
    ((patchParts π A h ⟨b, x⟩ : Pt) : Λ) = x := rfl

/-- The operators on the tiles of the block, through the patch. -/
theorem fiberOpOn_eq_embed_patch (h : tileSites π A ⊆ Pt) (ρ : ∀ b, Op {x // π x = b} q) :
    fiberOpOn π A ρ = embed Pt (embed ((tileSites π A).subtype (· ∈ Pt))
      (glueOp (patchParts π A h) fun b : A => ρ b)) := by
  rw [fiberOpOn_eq_embed]
  ext i j
  rw [embed_apply, embed_apply, embed_apply, ← ite_and]
  refine WordPhase.ite_congr' ⟨fun h1 => ⟨fun x hx => h1 x fun hx' => hx (h hx'), fun x hx => h1 x fun hx' =>
    hx (mem_subtype.mpr hx')⟩, fun h1 x hx => ?_⟩ rfl rfl
  by_cases hP : x ∈ Pt
  · exact h1.2 ⟨x, hP⟩ fun hx' => hx (mem_subtype.mp hx')
  · exact h1.1 x hP

end Block

end CodeTools

/-! ### The geometry of one visit -/

section Geometry
open Blocks TorusGeometry ChangeOfScale
variable {L n q : ℕ} [NeZero L] {C c : ℝ} {X K : ℕ} (hn : 1 ≤ n)

theorem preWeakForm_sublist {l l' : List (WGate L q)} (h : PreWeakForm C c X l) (hl : l'.Sublist l) :
    PreWeakForm C c X l' :=
  ⟨fun e he => h.len_pos e (hl.subset he), fun e he => h.len_le e (hl.subset he),
    fun e he => h.near e (hl.subset he), fun e he => h.size_short e (hl.subset he),
    fun e he => h.size_long e (hl.subset he), fun w hw l'' hl'' => h.cone_subset w hw l'' (hl''.trans hl),
    fun w hw l'' hl'' => h.cone_reverse_subset w hw l'' (hl''.trans hl),
    fun A hA => ((hl.filter _).length_le).trans (h.count A hA)⟩

/-- A length that is at most `C (C X)` is at most one tile side. -/
theorem le_side (hK : C ^ 2 ≤ K) (hL1 : K * X ≤ L / n) {d : ℕ} (hd : (d : ℝ) ≤ C * (C * X)) : d ≤ L / n := by
  have h1 : ((K * X : ℕ) : ℝ) ≤ ((L / n : ℕ) : ℝ) := by exact_mod_cast hL1
  push_cast at h1
  have h2 : (d : ℝ) ≤ ((L / n : ℕ) : ℝ) := by
    calc (d : ℝ) ≤ C ^ 2 * X := by rw [sq, mul_assoc]; exact hd
      _ ≤ K * X := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg X)
      _ ≤ _ := h1
  exact_mod_cast h2

/-- The gates are shorter than one tile side. -/
theorem dist_center_le {l : List (WGate L q)} (h : PreWeakForm C c X l) (hC : 1 ≤ C) (hK : C ^ 2 ≤ K)
    (hL1 : K * X ≤ L / n) {e : WGate L q} (he : e ∈ l) {x : Site L} (hx : x ∈ e.gate.supp) :
    Site.dist e.center x ≤ L / n :=
  le_side hK hL1 ((h.near e he x hx).trans (mul_le_mul_of_nonneg_left (h.len_le e he) (by linarith)))

/-- The cone of a region, read backwards through the list, stays within one tile side. -/
theorem cone_subset_near {l : List (WGate L q)} (h : PreWeakForm C c X l) (hC : 1 ≤ C) (hX : 1 ≤ X)
    (hK : C ^ 2 ≤ K) (hL1 : K * X ≤ L / n) (Z : Finset (Site L)) {x : Site L}
    (hx : x ∈ cone (l.map WGate.gate).reverse Z) : ∃ y ∈ Z, Site.dist y x ≤ L / n := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hCX : (1 : ℝ) ≤ C * X := by nlinarith
  have hw : 1 ≤ ⌊C * X⌋₊ := Nat.le_floor (by exact_mod_cast hCX)
  have hlw : ∀ e ∈ l, e.len ≤ ⌊C * X⌋₊ := fun e he => Nat.le_floor (h.len_le e he)
  obtain ⟨y, hy, hxy⟩ := Transport.mem_near.mp
    (h.cone_reverse_subset ⌊C * X⌋₊ hw l (List.Sublist.refl l) hlw Z hx)
  refine ⟨y, hy, le_side hK hL1 (hxy.trans (mul_le_mul_of_nonneg_left
    (max_le ?_ (Nat.floor_le (by positivity))) (by linarith)))⟩
  calc (X : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    _ = X := Real.rpow_one _
    _ ≤ C * X := le_mul_of_one_le_left (by positivity) hC

theorem block_subset_patch (b₀ : Fin n × Fin n) :
    tileSites (cell (L := L) hn) (around 1 b₀) ⊆ patchOf hn 2 b₀ := fun x hx =>
  mem_patch_of_dist hn hx (by rw [Site.dist_self]; exact Nat.zero_le _)

/-- **The gates reached from the block of `b₀`.** They act inside the patch, and there are at most `X ^ 4` of
them. The tiles are not too large, so that the count of `PreWeakForm` applies to the patch. -/
theorem exists_split {l : List (WGate L q)} (hl : PreWeakForm C c X l) (hne : ∀ e ∈ l, e.gate.supp.Nonempty)
    (hC : 1 ≤ C) (hX : 1 ≤ X) (hK : C ^ 2 ≤ K) (hK' : K ≤ 50 * ⌈C⌉₊ ^ 2) (hL1 : K * X ≤ L / n)
    (hL2 : L / n + 1 ≤ 2 * (K * X)) (b₀ : Fin n × Fin n) (mark : WGate L q → Prop) [DecidablePred mark]
    (hm : ∀ e ∈ l, mark e → ¬ Disjoint e.gate.supp (tileSites (cell hn) (around 1 b₀))) :
    ∃ ln lr : List (WGate L q), ln.Sublist l ∧ wprod l = wprod ln * wprod lr ∧
      wprod (l.filter fun e => ¬ mark e) = wprod (ln.filter fun e => ¬ mark e) * wprod lr ∧
      SupportedOn (tileSites (cell hn) (around 1 b₀))ᶜ (wprod lr) ∧
      (∀ e ∈ ln, e.gate.supp ⊆ patchOf hn 2 b₀) ∧ ln.length ≤ X ^ 4 := by
  obtain ⟨ln, lr, hln, -, h1, h2, h3, hcone⟩ :=
    exists_cone_split l (tileSites (cell hn) (around 1 b₀)) mark hm
  have hlnP : ∀ e ∈ ln, e.gate.supp ⊆ patchOf hn 2 b₀ := fun e he x hx => by
    obtain ⟨y, hy, hxy⟩ := cone_subset_near hl hC hX hK hL1 _ (hcone e he hx)
    exact mem_patch_of_dist hn hy hxy
  refine ⟨ln, lr, hln, h1, h2, h3, hlnP, ?_⟩
  have hdiam : DiamLE (patchOf (L := L) hn 2 b₀) (1000 * ⌈C⌉₊ ^ 2 * X) := by
    refine (diamLE_patchOf hn 2 b₀).mono ?_
    calc (4 * 2 + 2) * (L / n + 1) ≤ 10 * (2 * (K * X)) := Nat.mul_le_mul_left _ hL2
      _ = 20 * (K * X) := by ring
      _ ≤ 20 * (50 * ⌈C⌉₊ ^ 2 * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right X hK')
      _ = 1000 * ⌈C⌉₊ ^ 2 * X := by ring
  have h4 := hl.count _ hdiam
  have h5 : ln.filter (fun e => decide (¬ Disjoint e.gate.supp (patchOf hn 2 b₀))) = ln :=
    List.filter_eq_self.mpr fun e he => by
      obtain ⟨x, hx⟩ := hne e (hln.subset he)
      simpa using fun hd => disjoint_left.mp hd hx (hlnP e he hx)
  have h6 := (hln.filter (fun e => decide (¬ Disjoint e.gate.supp (patchOf hn 2 b₀)))).length_le
  rw [h5] at h6
  exact h6.trans h4

/-! The numbers of sites, for tiles of side less than `2 K X`. -/

theorem sq_side_le (hL2 : L / n + 1 ≤ 2 * (K * X)) :
    (((L / n + 1) ^ 2 : ℕ) : ℝ) ≤ 4 * (K : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
  have h1 : (L / n + 1) ^ 2 ≤ (2 * (K * X)) ^ 2 := Nat.pow_le_pow_left hL2 2
  calc (((L / n + 1) ^ 2 : ℕ) : ℝ) ≤ (((2 * (K * X)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = _ := by push_cast; ring

/-- The number of sites of a region of the patch that consists of at most `N` tiles. -/
theorem card_region_le (hL2 : L / n + 1 ≤ 2 * (K * X)) {A : Finset (Fin n × Fin n)} {N : ℕ} (hA : #A ≤ N)
    (hN : N ≤ 25) (Pt : Finset (Site L)) :
    (#((tileSites (cell (L := L) hn) A).subtype (· ∈ Pt)) : ℝ) ≤ 100 * (K : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
  have h1 : #((tileSites (cell (L := L) hn) A).subtype (· ∈ Pt)) ≤ 25 * (L / n + 1) ^ 2 := by
    rw [card_subtype]
    exact ((card_filter_le _ _).trans (card_tileSites_le hn A)).trans (Nat.mul_le_mul_right _ (hA.trans hN))
  calc (#((tileSites (cell (L := L) hn) A).subtype (· ∈ Pt)) : ℝ) ≤ ((25 * (L / n + 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = 25 * (((L / n + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 25 * (4 * (K : ℝ) ^ 2 * (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq_side_le hL2) (by norm_num)
    _ = _ := by ring

theorem card_patch_le (hX : 1 ≤ X) (hL2 : L / n + 1 ≤ 2 * (K * X)) (b₀ : Fin n × Fin n) :
    (Fintype.card (patchOf (L := L) hn 2 b₀) : ℝ) ≤ 100 * (K : ℝ) ^ 2 * (X : ℝ) ^ 4 := by
  have h1 : #(patchOf (L := L) hn 2 b₀) ≤ 25 * (L / n + 1) ^ 2 := by
    rw [patchOf_eq_tileSites]
    exact (card_tileSites_le hn _).trans (Nat.mul_le_mul_right _ (StorageSites.card_around 2 b₀))
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  rw [Fintype.card_coe]
  calc (#(patchOf (L := L) hn 2 b₀) : ℝ) ≤ ((25 * (L / n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = 25 * (((L / n + 1) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 25 * (4 * (K : ℝ) ^ 2 * (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (sq_side_le hL2) (by norm_num)
    _ = 100 * (K : ℝ) ^ 2 * (X : ℝ) ^ 2 := by ring
    _ ≤ 100 * (K : ℝ) ^ 2 * (X : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 (by norm_num)) (by positivity)

/-- Balls in a patch. -/
theorem card_ball_patch_le (hK : 1 ≤ K) (Pt : Finset (Site L)) (x : Pt) (r : ℕ) :
    (#{y : Pt | patchDist Pt x y ≤ r} : ℝ) ≤ 100 * (K : ℝ) ^ 2 * (1 + r) ^ 2 := by
  have h1 : #{y : Pt | patchDist Pt x y ≤ r} ≤ #{y : Site L | Site.dist (x : Site L) y ≤ r} :=
    card_le_card_of_injOn (fun y => (y : Site L))
      (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩) fun _ _ _ _ h => Subtype.ext h
  have h2 : #{y : Pt | patchDist Pt x y ≤ r} ≤ (2 * r + 1) ^ 2 := h1.trans (Site.card_ball_le (x : Site L) r)
  have h3 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hK)
  have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  calc (#{y : Pt | patchDist Pt x y ≤ r} : ℝ) ≤ (((2 * r + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr h2
    _ = (2 * (r : ℝ) + 1) ^ 2 := by push_cast; ring
    _ ≤ 4 * (1 + r) ^ 2 := by nlinarith
    _ ≤ 100 * (K : ℝ) ^ 2 * (1 + r) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem patchDist_triangle (Pt : Finset (Site L)) (x y z : Pt) :
    patchDist Pt x z ≤ patchDist Pt x y + patchDist Pt y z := Site.dist_triangle _ _ _

/-- The block contains the sites near the tile `b₀`. -/
theorem near_subset_block (hK : 1 ≤ K) (hL1 : K * X ≤ L / n) (Pt : Finset (Site L)) (b₀ : Fin n × Fin n) :
    Transport.near (patchDist Pt) ((tileSites (cell hn) {b₀}).subtype (· ∈ Pt)) X ⊆
      (tileSites (cell hn) (around 1 b₀)).subtype (· ∈ Pt) := fun y hy => by
  obtain ⟨x, hx, hxy⟩ := Transport.mem_near.mp hy
  have h1 : Site.dist (x : Site L) y ≤ X := by exact_mod_cast hxy
  exact mem_subtype.mpr (mem_block_of_dist hn ((mem_tileSites_singleton hn).mp (mem_subtype.mp hx))
    (h1.trans ((Nat.le_mul_of_pos_left X hK).trans hL1)))

/-- The storage sites are off the rim of the tile `b₀`: they are in this tile, or far from it. -/
theorem storage_off_rim {U : Finset (Site L)} (hU : U ⊆ StorageSites.core hn X) (Pt : Finset (Site L))
    (b₀ : Fin n × Fin n) {x : Pt} (hx : (x : Site L) ∈ U) :
    x ∈ Transport.near (patchDist Pt) ((tileSites (cell hn) {b₀}).subtype (· ∈ Pt)) ((X : ℝ) / 8) ∨
      x ∉ Transport.near (patchDist Pt) ((tileSites (cell hn) {b₀}).subtype (· ∈ Pt)) X := by
  by_cases h : cell hn (x : Site L) = b₀
  · refine .inl (Transport.mem_near.mpr ⟨x, mem_subtype.mpr ((mem_tileSites_singleton hn).mpr h), ?_⟩)
    rw [patchDist, Site.dist_self, Nat.cast_zero]
    positivity
  · refine .inr fun h' => ?_
    obtain ⟨y, hy, hxy⟩ := Transport.mem_near.mp h'
    have h1 : Site.dist (y : Site L) x ≤ X := by exact_mod_cast hxy
    have h2 := (StorageSites.mem_core hn).mp (hU hx) y fun h3 => h
      (h3.symm.trans ((mem_tileSites_singleton hn).mp (mem_subtype.mp hy)))
    rw [Site.dist_comm] at h1
    omega

end Geometry

end VisitsTorus
end GibbsDepth
