import GibbsDepth.TileCodes
import GibbsDepth.ScaleSteps
import GibbsDepth.LocalReplacement

/-!
# One change of scale (Proposition 14, geometric part)

The torus is cut into tiles of side between `C3 X` and `2 C3 X` (`C3 = ⌈C⌉₊ ^ 2`), with a number `n` of
tiles per axis divisible by `6`. The gates with empty support are scalars and are removed first. The proof
of `weakFormChange` has three kinds of visits (Section 18.6), each one resolution with one weak change and
one unitary on the `5 × 5` tiles around a tile `b₀`.

1. *Conversion* (`visitOK_conv`, Theorem 2 of the local replacement): on the blocks of the residue class
   `(0, 0)` modulo `3` the noisy product input is replaced by codes with nine visits left.
2. *Nine stages* (`visitOK_main`, Theorem 1): in stage `i` every tile is changed once from `j + 1` to `j`
   visits left, and the gates with center in the tiles of the residue class `i` modulo `3` are deleted.
3. *Final stage* (`Setup.visitOK_final`): with no gates left, every code is resolved into one maximally
   mixed spin.

The patches of one round are disjoint, so `branchSum_of_resolved` gives `2 (4 + 36 + 1) = 82` layers
(`branchSum_stages`). `T1` and `T2` restate the two theorems of `LocalReplacement.lean`; `t1` and `t2`
prove them from that file, and `weakFormChange_of` derives the change of scale from them.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

-- the decidable equality of the message types needs a larger instance size
set_option synthInstance.maxSize 1024

namespace GibbsDepth
namespace ChangeOfScale
open TileCodes Visits Blocks

/-! ### The statements of the local replacement -/

/-- The body of the statement of `LocalReplacement.local_replacement_patch` (Theorem 1 of the local
replacement), for given `X₀` and `c'`. -/
def T1Body (q : ℕ) [NeZero q] (C c : ℝ) (X₀ : ℕ) (c' : ℝ) : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Type} {dist : V → V → ℕ} {X : ℕ}
      {gate : E → Gate V q} {len : E → ℕ} {l : List E} {mark : E → Prop} [DecidablePred mark]
      {D I P : Finset V}, X₀ ≤ X →
      (∀ x y z, dist x z ≤ dist x y + dist y z) →
      (∀ x (r : ℕ), (#{y | dist x y ≤ r} : ℝ) ≤ C * (1 + r) ^ 2) →
      Transport.WeakList dist C c X gate len l →
      (∀ e ∈ l, mark e → (gate e).supp ⊆ Transport.near dist D (C * len e)) →
      (#D : ℝ) ≤ C * X ^ 2 → Transport.near dist D X ⊆ I → (#I : ℝ) ≤ C * X ^ 2 →
      I ⊆ P → (∀ e ∈ l, (gate e).supp ⊆ P) →
      FewBody ((gprod (l.map gate))ᴴ * gprod (l.map gate)) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4
        (Real.exp (-c * X * Real.log X)) →
      FewBody ((gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ *
        gprod ((l.filter fun e => ¬ mark e).map gate)) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4
        (Real.exp (-c * X * Real.log X)) →
      ∀ {m : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D' : Type} [Fintype D'] [DecidableEq D']
        [Nonempty D'] {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)} {a : I → Fin q × Fin q}
        {s : I → Fin (m + 2) → ZMod q} {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' δ : ℝ}
        {v : (S → ZMod q) × ((S → ZMod q) × D') → Word I q → ℂ}
        {u : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → (S → ZMod q) × D' →
          Word I q → ℂ},
        (X : ℝ) ^ 3 ≤ (q : ℝ) ^ m → (q : ℝ) ^ m ≤ (X : ℝ) ^ 5 →
        SmallUniform ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ Mg →
        (∀ x, trace (c₀ x) = 1) → (∀ x, (c₀ x - ((2 * σ : ℝ) : ℂ) • 1).PosSemidef) →
        0 < σ → σ ≤ 1 → Real.log (1 / σ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
        Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ (fun L => labelled c₀ σ (shortLabel Mg a L.1 s)) v →
        0 < σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ → Real.log (1 / σ') ≤ (X : ℝ) ^ (1 / 10 : ℝ) →
        (∀ a' s', Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ
          (fun L => labelled (nextCenter m c₀ σ a) σ' (shortLabel Mg a' L.1 s')) (u a' s')) →
        (Fintype.card ((S → ZMod q) × ((S → ZMod q) × D')) : ℝ) ^ 2 * δ ≤
          Real.exp (-(X * Real.log X)) →
        ∃ (E' : Type) (_ : Fintype E') (p : E' → ℝ) (a' : E' → I → Fin q × Fin q)
          (s' : E' → I → Fin (m + 2) → ZMod q) (B Bi W : E' → Op V q),
          (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op V q)) ∧ (∀ e, B e * Bi e = 1) ∧
          (∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ Real.exp (-c' * X * Real.log X)) ∧
          (∀ e, SupportedOn P (B e) ∧ SupportedOn P (Bi e) ∧ SupportedOn P (W e)) ∧
          ∀ ω : Op V q, SupportedOn Iᶜ ω →
            gprod (l.map gate) * (embed I (codeDensity v) * ω) * (gprod (l.map gate))ᴴ =
              ∑ e, (p e : ℂ) • (B e * W e * gprod ((l.filter fun e => ¬ mark e).map gate) *
                (embed I (codeDensity (u (a' e) (s' e))) * ω) *
                (gprod ((l.filter fun e => ¬ mark e).map gate))ᴴ * (W e)ᴴ * (B e)ᴴ)

/-- The statement of `LocalReplacement.local_replacement_patch` (Theorem 1 of the local replacement). -/
def T1 (q : ℕ) [NeZero q] (C c : ℝ) : Prop := ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧ T1Body q C c X₀ c'

/-- The body of the statement of `LocalReplacement.product_conversion_patch` (Theorem 2 of the local
replacement), for given `X₀` and `c'`. -/
def T2Body (q : ℕ) [NeZero q] (c : ℝ) (X₀ : ℕ) (c' : ℝ) : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V] {X : ℕ} {I P : Finset V} {G : Op V q}, X₀ ≤ X →
      I ⊆ P → SupportedOn P G → ‖Gᴴ * G - 1‖ ≤ 1 / 8 →
      FewBody (Gᴴ * G) ⌊(X : ℝ) ^ (4 / 3 : ℝ)⌋₊ 4 (Real.exp (-c * X * Real.log X)) →
      ∀ {m : ℕ} {S : Type} [Fintype S] [DecidableEq S] {D' : Type} [Fintype D'] [DecidableEq D']
        [Nonempty D'] {Mg : I → Matrix (Fin (m + 2)) S (ZMod q)}
        {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ δ : ℝ}
        {J : (I → Fin q × Fin q) → (I → Fin (m + 2) → ZMod q) → Type}
        [∀ a' s', Fintype (J a' s')] {w : ∀ a' s', J a' s' → ℝ}
        {u : ∀ a' s', J a' s' → (S → ZMod q) × D' → Word I q → ℂ} (j₀ : ∀ a' s', J a' s'),
        (∀ x, trace (c₀ x) = 1) → (∀ x, (c₀ x - ((2 * σ : ℝ) : ℂ) • 1).PosSemidef) → 0 ≤ σ →
        (∀ a' s' j, 0 ≤ w a' s' j) →
        (∀ a' s' j, Hides ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊ δ
          (fun L => labelled c₀ σ (shortLabel Mg a' L.1 s')) (u a' s' j)) →
        (∀ a' s' L, ∑ j, (w a' s' j : ℂ) • vecMulVec (u a' s' j L) (star (u a' s' j L)) =
          productOp (labelled c₀ σ (shortLabel Mg a' L.1 s'))) →
        (Fintype.card ((S → ZMod q) × D') : ℝ) ^ 2 * δ ≤ Real.exp (-(X * Real.log X)) →
        ∃ (E' : Type) (_ : Fintype E') (p : E' → ℝ) (a' : E' → I → Fin q × Fin q)
          (s' : E' → I → Fin (m + 2) → ZMod q) (B Bi W : E' → Op V q),
          (∀ e, 0 ≤ p e) ∧ (∀ e, W e ∈ unitary (Op V q)) ∧ (∀ e, B e * Bi e = 1) ∧
          (∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ Real.exp (-c' * X * Real.log X)) ∧
          (∀ e, SupportedOn P (B e) ∧ SupportedOn P (Bi e) ∧ SupportedOn P (W e)) ∧
          ∀ ω : Op V q, SupportedOn Iᶜ ω →
            G * (embed I (productOp c₀) * ω) * Gᴴ =
              ∑ e, (p e : ℂ) • (B e * W e * G *
                (embed I (codeDensity (u (a' e) (s' e) (j₀ (a' e) (s' e)))) * ω) * Gᴴ *
                (W e)ᴴ * (B e)ᴴ)

/-- The statement of the conversion of a product input (Theorem 2 of the local replacement). -/
def T2 (q : ℕ) [NeZero q] (c : ℝ) : Prop := ∃ (X₀ : ℕ) (c' : ℝ), 0 < c' ∧ T2Body q c X₀ c'

/-! ### Weak lists -/

section WeakLists
variable {L q : ℕ} [NeZero L] {C c : ℝ} {X : ℕ}

theorem _root_.GibbsDepth.WeakForm.sublist {l l' : List (WGate L q)} (h : WeakForm C c X l)
    (hl : l'.Sublist l) :
    WeakForm C c X l' :=
  ⟨⟨fun e he => h.len_pos e (hl.subset he), fun e he => h.len_le e (hl.subset he),
    fun e he => h.near e (hl.subset he), fun e he => h.size_short e (hl.subset he),
    fun e he => h.size_long e (hl.subset he), fun w hw l'' hl'' => h.cone_subset w hw l'' (hl''.trans hl),
    fun w hw l'' hl'' => h.cone_reverse_subset w hw l'' (hl''.trans hl),
    fun A hA => ((hl.filter _).length_le).trans (h.count A hA)⟩,
    fun l'' hl'' => h.few l'' (hl''.trans hl)⟩

/-- A short sublist of a list in weak form is a weak list in the sense of Lemma 26, for every larger
constant. -/
theorem weakList_of_weakForm {l : List (WGate L q)} (h : WeakForm C c X l) (hlen : l.length ≤ X ^ 4)
    {C₁ : ℝ} (hC₁ : C ≤ C₁) :
    Transport.WeakList Site.dist C₁ c X WGate.gate WGate.len l where
  len_pos := h.len_pos
  len_le e he := (h.len_le e he).trans (mul_le_mul_of_nonneg_right hC₁ (Nat.cast_nonneg X))
  size_short := h.size_short
  size_long := h.size_long
  length_le := hlen
  cone_subset w hw l' hl' hlw Z := (h.cone_subset w hw l' hl' hlw Z).trans
    (Transport.near_mono Finset.Subset.rfl (mul_le_mul_of_nonneg_right hC₁ (by positivity)))
  cone_reverse_subset w hw l' hl' hlw Z := (h.cone_reverse_subset w hw l' hl' hlw Z).trans
    (Transport.near_mono Finset.Subset.rfl (mul_le_mul_of_nonneg_right hC₁ (by positivity)))

/-- A short product of weak gates is close to a unitary for large `X`. -/
theorem norm_gram_wprod_le {l : List (WGate L q)} (h : WeakForm C c X l) (hlen : l.length ≤ X ^ 4)
    (hX : 2 ≤ X) (hc : 100 ≤ c * (X : ℝ) ^ (1 / 8 : ℝ)) : ‖(wprod l)ᴴ * wprod l - 1‖ ≤ 1 / 8 := by
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hX8 : 0 < (X : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hc0 : 0 < c := by
    by_contra hc0
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc0) hX8.le
    linarith
  -- every gate is small
  have hsize : ∀ e ∈ l, e.gate.size ≤ ((X : ℝ) ^ 100)⁻¹ := by
    intro e he
    have e1 : (X : ℝ) ^ (-100 : ℝ) = ((X : ℝ) ^ 100)⁻¹ := by
      rw [Real.rpow_neg hX0.le]
      norm_cast
    by_cases hs : (e.len : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ)
    · exact (h.size_short e he hs).trans e1.le
    · replace hs := not_lt.mp hs
      refine (h.size_long e he hs).trans ?_
      have h1 : (100 : ℝ) * Real.log X ≤ c * e.len * Real.log X :=
        mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hs hc0.le)) hlX
      calc Real.exp (-c * e.len * Real.log X) ≤ Real.exp (-(100 * Real.log X)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = ((X : ℝ) ^ 100)⁻¹ := by
            rw [Real.exp_neg, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
              Real.exp_log hX0]
  -- the total size is small
  have hT : Transport.totalSize WGate.gate l ≤ 1 / 100 := by
    refine (Transport.totalSize_le WGate.gate hsize).trans ?_
    have h1 : (l.length : ℝ) ≤ (X : ℝ) ^ 4 := by exact_mod_cast hlen
    have h2 : (100 : ℝ) ≤ (X : ℝ) ^ 96 := by
      calc (100 : ℝ) ≤ 2 ^ 96 := by norm_num
        _ ≤ (X : ℝ) ^ 96 := pow_le_pow_left₀ (by norm_num) hX2 96
    calc (l.length : ℝ) * ((X : ℝ) ^ 100)⁻¹ ≤ (X : ℝ) ^ 4 * ((X : ℝ) ^ 100)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((X : ℝ) ^ 96)⁻¹ := by
          rw [show (100 : ℕ) = 4 + 96 by norm_num, pow_add]
          field_simp
      _ ≤ 1 / 100 := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) h2
  have hT0 := Transport.totalSize_nonneg WGate.gate l
  have hG := Transport.norm_gp_sub_filter_le WGate.gate (fun _ => false) l
  simp only [List.filter_false, Bool.not_false, List.filter_true, Transport.gp_nil] at hG
  have hE : Real.exp (Transport.totalSize WGate.gate l) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval hT0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      linarith)
  have h3 : ‖wprod l - 1‖ ≤ 1 / 50 := by
    have : ‖Transport.gp WGate.gate l - 1‖ ≤ 1 / 50 := by nlinarith
    exact this
  have e : (wprod l)ᴴ * wprod l - 1 = (wprod l)ᴴ * (wprod l - 1) + (wprod l - 1)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.mul_one]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  have h4 : ‖wprod l‖ ≤ 1 + 1 / 50 := by
    have := norm_add_le (wprod l - 1) 1
    rw [sub_add_cancel] at this
    linarith [Transport.norm_one_le (V := Site L) (q := q)]
  refine (add_le_add (norm_mul_le _ _) le_rfl).trans ?_
  rw [l2_opNorm_conjTranspose]
  nlinarith [norm_nonneg (wprod l - 1), norm_nonneg (wprod l)]

end WeakLists

/-! ### The geometry of one visit -/

section Geometry
variable {L n : ℕ} [NeZero L] (hn : 1 ≤ n)

theorem mem_tileSites_singleton {b : Fin n × Fin n} {x : Site L} :
    x ∈ tileSites (cell hn) {b} ↔ cell hn x = b := by
  rw [mem_tileSites, mem_singleton]

theorem tileSites_singleton_subset (b : Fin n × Fin n) :
    tileSites (cell (L := L) hn) {b} ⊆ patchOf hn 0 b := fun x hx => by
  rw [mem_patchOf, (mem_tileSites_singleton hn).mp hx]
  exact Close.refl 0 b

theorem tileSites_around (b : Fin n × Fin n) :
    tileSites (cell (L := L) hn) (around 1 b) = patchOf hn 1 b := (patchOf_eq_tileSites hn 1 b).symm

/-- A site within one tile side of the tile `b` lies in the block of `b`. -/
theorem mem_block_of_dist {b : Fin n × Fin n} {x y : Site L} (hx : cell hn x = b)
    (h : Site.dist x y ≤ L / n) : y ∈ tileSites (cell hn) (around 1 b) := by
  rw [tileSites_around]
  have hx' : x ∈ patchOf hn 0 b := by
    rw [mem_patchOf, hx]
    exact Close.refl 0 b
  exact mem_patchOf_of_dist_le (i := 1) hx' (by rwa [one_mul])

/-- A site within one tile side of the block of `b` lies in the patch of `b`. -/
theorem mem_patch_of_dist {b : Fin n × Fin n} {x y : Site L}
    (hx : x ∈ tileSites (cell hn) (around 1 b)) (h : Site.dist x y ≤ L / n) : y ∈ patchOf hn 2 b := by
  rw [tileSites_around] at hx
  exact mem_patchOf_of_dist_le (i := 1) hx (by rwa [one_mul])

omit [NeZero L] in
include hn in
theorem card_around_le (b : Fin n × Fin n) : #(around 1 b) ≤ 9 := by
  have h1 := card_arcDist_le hn b.1 1
  have h2 := card_arcDist_le hn b.2 1
  have h3 : #(around 1 b) ≤ #(({k ∈ range n | arcDist n b.1 k ≤ 1}) ×ˢ
      ({k ∈ range n | arcDist n b.2 k ≤ 1})) := by
    refine card_le_card_of_injOn (fun b' => ((b'.1 : ℕ), (b'.2 : ℕ))) (fun b' hb' => ?_) ?_
    · have h := mem_around.mp hb'
      simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_setOf_eq, mem_range]
      exact ⟨⟨b'.1.2, by rw [arcDist_comm]; exact h.1⟩,
        ⟨b'.2.2, by rw [arcDist_comm]; exact h.2⟩⟩
    · intro b' _ b'' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [card_product] at h3
  nlinarith

theorem card_tileSites_le (A : Finset (Fin n × Fin n)) :
    #(tileSites (cell (L := L) hn) A) ≤ #A * (L / n + 1) ^ 2 := by
  have h : tileSites (cell (L := L) hn) A = A.biUnion fun b => univ.filter fun x => cell hn x = b := by
    ext x
    simp [mem_tileSites]
  rw [h]
  refine card_biUnion_le_card_mul _ _ _ fun b _ => ?_
  rw [← Fintype.card_subtype]
  exact card_fiber_cell_le hn b

end Geometry

/-! ### From one replacement to one visit -/

section Replacement
variable {L q : ℕ} [NeZero L] {𝓑 : Type} [Fintype 𝓑] [DecidableEq 𝓑] {π : Site L → 𝓑}

/-- **One visit from one replacement.** Split the product into the gates reached from the block `A` and
the others. If the replacement on the block holds for every input `ω` off the block, the visit is a
resolution with one weak change and one unitary on the patch. -/
theorem resolved_of_replacement {η : ℝ} {new : ∀ b, Op {x // π x = b} q → Prop} {A Dl : Finset 𝓑}
    {Pt : Finset (Site L)} {l ln lr : List (WGate L q)} {ρ : ∀ b, Op {x // π x = b} q}
    {mark : WGate L q → Prop} [DecidablePred mark] (hmark : ∀ e, mark e ↔ π e.center ∈ Dl)
    (h1 : wprod l = wprod ln * wprod lr)
    (h2 : wprod (l.filter fun e => ¬ mark e) = wprod (ln.filter fun e => ¬ mark e) * wprod lr)
    (h3 : SupportedOn (tileSites π A)ᶜ (wprod lr)) {Y₀ : Op (tileSites π A) q}
    (hY₀ : fiberOpOn π A ρ = embed (tileSites π A) Y₀)
    {E' : Type} [Fintype E'] {p : E' → ℝ} {B Bi W : E' → Op (Site L) q}
    {Y : E' → Op (tileSites π A) q} (hp : ∀ e, 0 ≤ p e) (hW : ∀ e, W e ∈ unitary (Op (Site L) q))
    (hB : ∀ e, B e * Bi e = 1) (hBn : ∀ e, ‖B e - 1‖ + ‖Bi e - 1‖ ≤ η)
    (hsupp : ∀ e, SupportedOn Pt (B e) ∧ SupportedOn Pt (Bi e) ∧ SupportedOn Pt (W e))
    (hY : ∀ e, ∃ ρ' : ∀ b, Op {x // π x = b} q, (∀ b ∈ A, new b (ρ' b)) ∧
      embed (tileSites π A) (Y e) = fiberOpOn π A ρ')
    (hrep : ∀ ω : Op (Site L) q, SupportedOn (tileSites π A)ᶜ ω →
      wprod ln * (embed (tileSites π A) Y₀ * ω) * (wprod ln)ᴴ =
        ∑ e, (p e : ℂ) • (B e * W e * wprod (ln.filter fun e => ¬ mark e) *
          (embed (tileSites π A) (Y e) * ω) * (wprod (ln.filter fun e => ¬ mark e))ᴴ * (W e)ᴴ * (B e)ᴴ)) :
    Resolved η (After π new ρ (· ∈ A) (· ∈ Dl) l) [Pt] (wprod l * fiberOp π ρ * (wprod l)ᴴ) := by
  set ω := wprod lr * fiberOpOn π Aᶜ ρ * (wprod lr)ᴴ with hω
  have hω' : SupportedOn (tileSites π A)ᶜ ω :=
    (h3.mul (supportedOn_fiberOpOn_compl π A ρ)).mul h3.conjTranspose
  -- the old product acts on the block through the reached gates
  have hcomm : ∀ ρ' : ∀ b, Op {x // π x = b} q, wprod lr * fiberOpOn π A ρ' = fiberOpOn π A ρ' * wprod lr :=
    fun ρ' => (h3.commute (supportedOn_fiberOpOn π A ρ') disjoint_compl_left).eq
  have e1 : wprod l * fiberOp π ρ * (wprod l)ᴴ = wprod ln * (fiberOpOn π A ρ * ω) * (wprod ln)ᴴ := by
    rw [h1, fiberOp_eq_mul π A, hω, conjTranspose_mul]
    calc wprod ln * wprod lr * (fiberOpOn π A ρ * fiberOpOn π Aᶜ ρ) * ((wprod lr)ᴴ * (wprod ln)ᴴ) =
          wprod ln * ((wprod lr * fiberOpOn π A ρ) * fiberOpOn π Aᶜ ρ * (wprod lr)ᴴ) * (wprod ln)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcomm]; simp only [Matrix.mul_assoc]
  choose ρ' hρ'new hρ' using hY
  -- the new inputs after each operation
  have e2 : ∀ e, wprod (ln.filter fun e => ¬ mark e) * (embed (tileSites π A) (Y e) * ω) *
      (wprod (ln.filter fun e => ¬ mark e))ᴴ =
      wprod (keep π (· ∈ Dl) l) * fiberOp π (fun b => if b ∈ A then ρ' e b else ρ b) *
        (wprod (keep π (· ∈ Dl) l))ᴴ := by
    intro e
    have hk : keep π (· ∈ Dl) l = l.filter fun e => ¬ mark e := by
      rw [keep]
      refine List.filter_congr fun e' _ => ?_
      simp [hmark]
    rw [hk, h2, hρ' e, fiberOp_replace π A, hω, conjTranspose_mul]
    calc wprod (ln.filter fun e => ¬ mark e) *
          (fiberOpOn π A (ρ' e) * (wprod lr * fiberOpOn π Aᶜ ρ * (wprod lr)ᴴ)) *
          (wprod (ln.filter fun e => ¬ mark e))ᴴ =
          wprod (ln.filter fun e => ¬ mark e) *
            ((fiberOpOn π A (ρ' e) * wprod lr) * fiberOpOn π Aᶜ ρ * (wprod lr)ᴴ) *
            (wprod (ln.filter fun e => ¬ mark e))ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
  have hBi : ∀ e, Bi e * B e = 1 := fun e => mul_eq_one_comm.mp (hB e)
  have hWu : ∀ e, W e * (W e)ᴴ = 1 ∧ (W e)ᴴ * W e = 1 := fun e => by
    have := hW e
    rw [Unitary.mem_iff] at this
    exact ⟨this.2, this.1⟩
  let Bg : E' → Gate (Site L) q := fun e =>
    { supp := Pt, op := B e, inv := Bi e, supp_op := (hsupp e).1, supp_inv := (hsupp e).2.1,
      op_inv := hB e, inv_op := hBi e }
  let Wg : E' → Gate (Site L) q := fun e =>
    { supp := Pt, op := W e, inv := (W e)ᴴ, supp_op := (hsupp e).2.2,
      supp_inv := (hsupp e).2.2.conjTranspose, op_inv := (hWu e).1, inv_op := (hWu e).2 }
  refine ⟨E', inferInstance, p, Bg, Wg, fun e => wprod (keep π (· ∈ Dl) l) *
      fiberOp π (fun b => if b ∈ A then ρ' e b else ρ b) * (wprod (keep π (· ∈ Dl) l))ᴴ, hp,
    fun e => ⟨Finset.Subset.rfl, hBn e, Finset.Subset.rfl, hW e⟩, fun e => ?_, ?_⟩
  · refine ⟨fun b => if b ∈ A then ρ' e b else ρ b, fun b hb => ?_, fun b hb => ?_, rfl⟩
    · have hb' : b ∈ A := hb
      simp only [if_pos hb']
      exact hρ'new e b hb'
    · have hb' : b ∉ A := hb
      simp only [if_neg hb']
  · have e3 : ∀ e, B e * W e * wprod (ln.filter fun e => ¬ mark e) * (embed (tileSites π A) (Y e) * ω) *
        (wprod (ln.filter fun e => ¬ mark e))ᴴ * (W e)ᴴ * (B e)ᴴ =
        B e * W e * (wprod (keep π (· ∈ Dl) l) * fiberOp π (fun b => if b ∈ A then ρ' e b else ρ b) *
          (wprod (keep π (· ∈ Dl) l))ᴴ) * (B e * W e)ᴴ := fun e => by
      rw [← e2 e, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, hY₀, hrep ω hω']
    simp only [e3]
    rfl

end Replacement

/-! ### Gates near a tile -/

section Gates
variable {L n q : ℕ} [NeZero L] {C c : ℝ} {X : ℕ}

/-- The gates are shorter than one tile side. -/
theorem dist_center_le {l : List (WGate L q)} (h : WeakForm C c X l) (hC : 1 ≤ C)
    (hL1 : Params.C3 C * X ≤ L / n) {e : WGate L q} (he : e ∈ l) {x : Site L} (hx : x ∈ e.gate.supp) :
    Site.dist e.center x ≤ L / n := by
  have h1 := h.near e he x hx
  have h2 := h.len_le e he
  have h3 := Params.le_C3 hC
  have h4 : (Site.dist e.center x : ℝ) ≤ Params.C3 C * X := by
    calc (Site.dist e.center x : ℝ) ≤ C * e.len := h1
      _ ≤ C * (C * X) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = C ^ 2 * X := by ring
      _ ≤ Params.C3 C * X := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg X)
  have h5 : ((Params.C3 C * X : ℕ) : ℝ) ≤ ((L / n : ℕ) : ℝ) := by exact_mod_cast hL1
  push_cast at h5
  exact_mod_cast h4.trans h5

/-- The cone of a region, read backwards through the list, stays within one tile side. -/
theorem cone_subset_near {l : List (WGate L q)} (h : WeakForm C c X l) (hC : 1 ≤ C) (hX : 1 ≤ X)
    (hL1 : Params.C3 C * X ≤ L / n) (Z : Finset (Site L)) {x : Site L}
    (hx : x ∈ cone (l.map WGate.gate).reverse Z) : ∃ y ∈ Z, Site.dist y x ≤ L / n := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hCX : (1 : ℝ) ≤ C * X := by nlinarith
  have hw : 1 ≤ ⌊C * X⌋₊ := Nat.le_floor (by exact_mod_cast hCX)
  have hlw : ∀ e ∈ l, e.len ≤ ⌊C * X⌋₊ := fun e he => Nat.le_floor (h.len_le e he)
  have h1 := h.cone_reverse_subset ⌊C * X⌋₊ hw l (List.Sublist.refl l) hlw Z hx
  obtain ⟨y, hy, hxy⟩ := Transport.mem_near.mp h1
  refine ⟨y, hy, ?_⟩
  have h2 : max ((X : ℝ) ^ (1 / 8 : ℝ)) (⌊C * X⌋₊ : ℝ) ≤ C * X := by
    refine max_le ?_ (Nat.floor_le (by positivity))
    calc (X : ℝ) ^ (1 / 8 : ℝ) ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      _ = X := Real.rpow_one _
      _ ≤ C * X := le_mul_of_one_le_left (by positivity) hC
  have h3 := Params.le_C3 hC
  have h4 : (Site.dist y x : ℝ) ≤ Params.C3 C * X := by
    calc (Site.dist y x : ℝ) ≤ C * max ((X : ℝ) ^ (1 / 8 : ℝ)) (⌊C * X⌋₊ : ℝ) := hxy
      _ ≤ C * (C * X) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = C ^ 2 * X := by ring
      _ ≤ Params.C3 C * X := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg X)
  have h5 : ((Params.C3 C * X : ℕ) : ℝ) ≤ ((L / n : ℕ) : ℝ) := by exact_mod_cast hL1
  push_cast at h5
  exact_mod_cast h4.trans h5

end Gates

/-! ### The numbers of messages -/

theorem card_oldMsgs {𝓑 : Type*} [DecidableEq 𝓑] (A : Finset 𝓑) (n₀ q j : ℕ) [NeZero q] :
    Fintype.card ((A × Fin n₀ → ZMod q) × ((A × Fin n₀ → ZMod q) × (A → Msg n₀ q j))) =
      q ^ (#A * n₀ * (j + 2) + #A) := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin, Msg]
  ring

/-- The bound of the local replacement for the number of messages against the hiding error. -/
theorem card_sq_mul_le {𝓑 : Type*} [DecidableEq 𝓑] (A : Finset 𝓑) {n₀ q j k : ℕ} [NeZero q] {dt X : ℝ}
    (hdt : 0 ≤ dt)
    (h : (q : ℝ) ^ (2 * k) * 2 ^ #A * dt * (q : ℝ) ^ (4 * k) *
      ((q : ℝ) ^ (#A * n₀ * (j + 2) + #A)) ^ 2 ≤ Real.exp (-(X * Real.log X))) :
    (Fintype.card ((A × Fin n₀ → ZMod q) × ((A × Fin n₀ → ZMod q) × (A → Msg n₀ q j))) : ℝ) ^ 2 *
      ((q : ℝ) ^ (2 * k) * 2 ^ #A * dt) ≤ Real.exp (-(X * Real.log X)) := by
  rw [card_oldMsgs]
  push_cast
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h1 : (1 : ℝ) ≤ (q : ℝ) ^ (4 * k) := one_le_pow₀ hq
  refine le_trans ?_ h
  have h2 : 0 ≤ ((q : ℝ) ^ (#A * n₀ * (j + 2) + #A)) ^ 2 * ((q : ℝ) ^ (2 * k) * 2 ^ #A * dt) := by
    positivity
  nlinarith

/-! ### The block of a visit -/

section Block
variable {q : ℕ} {C c : ℝ} {L X n : ℕ} [NeZero L] (hn : 1 ≤ n)

/-- The geometric facts of the block of `b₀` for the local replacement, with the constant `36 C3 ^ 2`. -/
theorem block_facts (hC : 1 ≤ C) (hL1 : Params.C3 C * X ≤ L / n)
    (hL2 : L / n + 1 ≤ 2 * (Params.C3 C * X)) (b₀ : Fin n × Fin n) :
    (∀ (x : Site L) (r : ℕ), (#{y | Site.dist x y ≤ r} : ℝ) ≤ 36 * (Params.C3 C : ℝ) ^ 2 * (1 + r) ^ 2) ∧
    C ≤ 36 * (Params.C3 C : ℝ) ^ 2 ∧
    (#(tileSites (cell (L := L) hn) {b₀}) : ℝ) ≤ 36 * (Params.C3 C : ℝ) ^ 2 * (X : ℝ) ^ 2 ∧
    (#(tileSites (cell (L := L) hn) (around 1 b₀)) : ℝ) ≤ 36 * (Params.C3 C : ℝ) ^ 2 * (X : ℝ) ^ 2 ∧
    Transport.near (Site.dist (L := L)) (tileSites (cell (L := L) hn) {b₀}) X ⊆
      tileSites (cell hn) (around 1 b₀) ∧
    tileSites (cell (L := L) hn) (around 1 b₀) ⊆ patchOf hn 2 b₀ ∧
    DiamLE (patchOf (L := L) hn 2 b₀) (1000 * ⌈C⌉₊ ^ 2 * X) := by
  have hC3 : (1 : ℝ) ≤ Params.C3 C := by exact_mod_cast Params.one_le_C3 hC
  have h5 : (1 : ℝ) ≤ (Params.C3 C : ℝ) ^ 2 := one_le_pow₀ hC3
  have hsq : ((L / n : ℕ) + 1 : ℝ) ^ 2 ≤ 4 * (Params.C3 C : ℝ) ^ 2 * (X : ℝ) ^ 2 := by
    have : ((L / n + 1 : ℕ) : ℝ) ≤ ((2 * (Params.C3 C * X) : ℕ) : ℝ) := by exact_mod_cast hL2
    push_cast at this
    have h0 : (0 : ℝ) ≤ (L / n : ℕ) + 1 := by positivity
    nlinarith
  refine ⟨fun x r => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · have h4 : (#{y | Site.dist x y ≤ r} : ℝ) ≤ ((2 * r + 1) ^ 2 : ℕ) := by
      exact_mod_cast Site.card_ball_le x r
    push_cast at h4
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (1 + (r : ℝ))), sq_nonneg (r : ℝ),
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · have := Params.le_C3 hC
    nlinarith
  · have h4 : (#(tileSites (cell (L := L) hn) {b₀}) : ℝ) ≤
        ((#({b₀} : Finset (Fin n × Fin n)) * (L / n + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast card_tileSites_le hn {b₀}
    rw [card_singleton] at h4
    push_cast at h4
    nlinarith
  · have h4 : (#(tileSites (cell (L := L) hn) (around 1 b₀)) : ℝ) ≤
        ((#(around 1 b₀) * (L / n + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast card_tileSites_le hn (around 1 b₀)
    have h6 : (#(around 1 b₀) : ℝ) ≤ 9 := by exact_mod_cast card_around_le hn b₀
    push_cast at h4
    nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg ((L / n : ℕ) + 1 : ℝ))]
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := Transport.mem_near.mp hy
    refine mem_block_of_dist hn ((mem_tileSites_singleton hn).mp hx) ?_
    have : (Site.dist x y : ℝ) ≤ ((L / n : ℕ) : ℝ) := by
      have h6 : ((Params.C3 C * X : ℕ) : ℝ) ≤ ((L / n : ℕ) : ℝ) := by exact_mod_cast hL1
      push_cast at h6
      have h7 : (X : ℝ) ≤ Params.C3 C * X := le_mul_of_one_le_left (Nat.cast_nonneg X) hC3
      linarith
    exact_mod_cast this
  · exact mem_patch_of_dist hn hx (by rw [Site.dist_self]; exact Nat.zero_le _)
  · refine (diamLE_patchOf hn 2 b₀).mono ?_
    have : (4 * 2 + 2) * (L / n + 1) ≤ 20 * (Params.C3 C * X) := by omega
    refine this.trans ?_
    rw [Params.C3]
    nlinarith

/-- **The gates reached from the block of `b₀`.** They act inside the patch, and there are at most
`X ^ 4` of them. -/
theorem exists_block_split {l : List (WGate L q)} (hlw : WeakForm C c X l)
    (hne : ∀ e ∈ l, e.gate.supp.Nonempty) (hC : 1 ≤ C) (hX1 : 1 ≤ X) (hL1 : Params.C3 C * X ≤ L / n)
    (hL2 : L / n + 1 ≤ 2 * (Params.C3 C * X)) (b₀ : Fin n × Fin n) (mark : WGate L q → Prop)
    [DecidablePred mark] (hm : ∀ e ∈ l, mark e → ¬ Disjoint e.gate.supp (tileSites (cell hn) (around 1 b₀))) :
    ∃ ln lr : List (WGate L q), ln.Sublist l ∧ wprod l = wprod ln * wprod lr ∧
      wprod (l.filter fun e => ¬ mark e) = wprod (ln.filter fun e => ¬ mark e) * wprod lr ∧
      SupportedOn (tileSites (cell hn) (around 1 b₀))ᶜ (wprod lr) ∧
      (∀ e ∈ ln, e.gate.supp ⊆ patchOf hn 2 b₀) ∧ ln.length ≤ X ^ 4 := by
  obtain ⟨ln, lr, hln, -, h1, h2, h3, hcone⟩ :=
    exists_cone_split l (tileSites (cell hn) (around 1 b₀)) mark hm
  have hlnP : ∀ e ∈ ln, e.gate.supp ⊆ patchOf hn 2 b₀ := fun e he x hx => by
    obtain ⟨y, hy, hxy⟩ := cone_subset_near hlw hC hX1 hL1 _ (hcone e he hx)
    exact mem_patch_of_dist hn hy hxy
  refine ⟨ln, lr, hln, h1, h2, h3, hlnP, ?_⟩
  have h4 := hlw.count _ (block_facts hn hC hL1 hL2 b₀).2.2.2.2.2.2
  have h5 : ln.filter (fun e => decide (¬ Disjoint e.gate.supp (patchOf hn 2 b₀))) = ln :=
    List.filter_eq_self.mpr fun e he => by
      obtain ⟨x, hx⟩ := hne e (hln.subset he)
      simpa using fun hd => disjoint_left.mp hd hx (hlnP e he hx)
  have h6 := (hln.filter (fun e => decide (¬ Disjoint e.gate.supp (patchOf hn 2 b₀)))).length_le
  rw [h5] at h6
  exact h6.trans h4

end Block

/-! ### The visits of the nine stages -/

section MainVisit
variable {q : ℕ} [NeZero q] {C c : ℝ} {L X n : ℕ} [NeZero L] {hn : 1 ≤ n}

/-- **One visit of the nine stages (Section 18.6).** The inputs of the block of `b₀` are codes with
`j + 1` visits left. Theorem 1 of the local replacement deletes the gates with center in the tile `b₀`
and gives codes with `j` visits left, at the cost of one weak change and one unitary on the patch. -/
theorem visitOK_main (hC : 1 ≤ C) {X₀₁ : ℕ} {c'₁ : ℝ}
    (H : T1Body q (36 * (Params.C3 C : ℝ) ^ 2) c X₀₁ c'₁) (hX : X₀₁ ≤ X) (hX1 : 1 ≤ X)
    (hL1 : Params.C3 C * X ≤ L / n) (hL2 : L / n + 1 ≤ 2 * (Params.C3 C * X))
    (P : Setup (Site L) (Fin n × Fin n) q (cell hn)) (hk : P.k = ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊)
    (hm1 : (X : ℝ) ^ 3 ≤ (q : ℝ) ^ P.m) (hm2 : (q : ℝ) ^ P.m ≤ (X : ℝ) ^ 5)
    (hσs : ∀ j < 9, P.σ j = ((X : ℝ) ^ 20)⁻¹ * P.σ (j + 1))
    (hσl : ∀ j ≤ 9, Real.log (P.σ j)⁻¹ ≤ (X : ℝ) ^ (1 / 10 : ℝ)) (hσ1 : P.σ 9 ≤ 1)
    (hmsg : ∀ a ≤ 9, ∀ j ≤ 8, (q : ℝ) ^ (2 * P.k) * 2 ^ a * P.dt * (q : ℝ) ^ (4 * P.k) *
      ((q : ℝ) ^ (a * P.n₀ * (j + 2) + a)) ^ 2 ≤ Real.exp (-((X : ℝ) * Real.log X)))
    {l₀ : List (WGate L q)} (hl₀ : WeakForm C c X l₀) (hne : ∀ e ∈ l₀, e.gate.supp.Nonempty)
    {η : ℝ} (hη : Real.exp (-c'₁ * X * Real.log X) ≤ η) (b₀ : Fin n × Fin n) {j : ℕ} (hj : j < 9) :
    VisitOK (cell hn) η l₀ (P.Coded (j + 1)) (P.Coded j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩ := by
  intro l hl ρ hρ
  have hρ' : ∀ b ∈ around 1 b₀, P.Coded (j + 1) b (ρ b) := hρ
  have hlw : WeakForm C c X l := hl₀.sublist hl
  set A := around 1 b₀ with hA
  set mark : WGate L q → Prop := fun e => cell hn e.center = b₀ with hmark
  -- the marked gates meet the block
  have hm : ∀ e ∈ l, mark e → ¬ Disjoint e.gate.supp (tileSites (cell hn) A) := by
    intro e he hme hd
    obtain ⟨x, hx⟩ := hne e (hl.subset he)
    exact disjoint_left.mp hd hx (mem_block_of_dist hn hme (dist_center_le hlw hC hL1 he hx))
  obtain ⟨ln, lr, hln, h1, h2, h3, hlnP, hlen⟩ :=
    exists_block_split hn hlw (fun e he => hne e (hl.subset he)) hC hX1 hL1 hL2 b₀ mark hm
  have hlnl := hln.trans hl
  obtain ⟨hball, hCC, hD, hI, hnear, hIP, -⟩ := block_facts (X := X) hn hC hL1 hL2 b₀
  -- the old codes of the block
  obtain ⟨cg, ag, sg, v, hcg, hv, hρI⟩ := P.glue_old A (by omega : j + 1 ≤ 9) hρ'
  -- the new centers and codes
  set c' : Site L → Matrix (Fin q) (Fin q) ℂ := fun x => nextCenter P.m cg (P.σ (j + 1)) ag x with hc'
  have hcc' : ∀ x, cell hn x ∈ A → CenterOK P.τ (P.σ 9) j (c' x) x := fun x hx =>
    centerOK_nextCenter (hcg x hx) hj (P.σ_pos _).le (P.σ_le _ (by omega)) ag
  have hnew : ∀ (a' : tileSites (cell hn) A → Fin q × Fin q)
      (s' : tileSites (cell hn) A → Fin (P.m + 2) → ZMod q),
      ∃ (u : (A × Fin P.n₀ → ZMod q) × (A → Msg P.n₀ q j) → Word (tileSites (cell hn) A) q → ℂ)
        (ρ' : ∀ b, Op {x // cell hn x = b} q), (∀ b ∈ A, P.Coded j b (ρ' b)) ∧
        Hides P.k ((q : ℝ) ^ (2 * P.k) * 2 ^ #A * P.dt)
          (fun L (x : tileSites (cell hn) A) => labelled (fun x : tileSites (cell hn) A => c' x) (P.σ j)
            (shortLabel (blockGenOn (cell hn) A fun _ y => P.Mg y) a' L.1 s') x) u ∧
        embed (tileSites (cell hn) A) (codeDensity u) = fiberOpOn (cell hn) A ρ' := by
    intro a' s'
    classical
    let aV : Site L → Fin q × Fin q := fun x => if h : x ∈ tileSites (cell hn) A then a' ⟨x, h⟩ else (0, 0)
    let sV : Site L → Fin (P.m + 2) → ZMod q := fun x =>
      if h : x ∈ tileSites (cell hn) A then s' ⟨x, h⟩ else 0
    obtain ⟨E, _, p, u, e₀, ρ', -, -, hu, -, hρ'c, hρ'e⟩ :=
      P.glue_codes A (by omega : j ≤ 9) c' hcc' aV sV
    have ea : (fun x : tileSites (cell hn) A => aV x) = a' := funext fun x => by simp [aV, x.2]
    have es : (fun x : tileSites (cell hn) A => sV x) = s' := funext fun x => by simp [sV, x.2]
    refine ⟨u e₀, ρ', hρ'c, ?_, hρ'e⟩
    have := hu e₀
    rwa [ea, es] at this
  choose u ρ' hρ'c hu hρ'e using hnew
  -- Theorem 1 of the local replacement
  have hmarkD : ∀ e ∈ ln, mark e → e.gate.supp ⊆ Transport.near (Site.dist (L := L))
      (tileSites (cell (L := L) hn) {b₀}) (36 * (Params.C3 C : ℝ) ^ 2 * e.len) := by
    intro e he hme x hx
    refine Transport.mem_near.mpr ⟨e.center, (mem_tileSites_singleton hn).mpr hme, ?_⟩
    have h4 := hlw.near e (hln.subset he) x hx
    have h5 : (0 : ℝ) ≤ e.len := Nat.cast_nonneg _
    nlinarith
  have hsmall := card_sq_mul_le A (n₀ := P.n₀) (j := j) P.dt_nonneg
    (hmsg #A (card_around_le hn b₀) j (by omega))
  have hσ0 : 0 < P.σ (j + 1) := P.σ_pos _
  have hσ0' : 0 < P.σ j := P.σ_pos _
  have hσle : P.σ (j + 1) ≤ 1 := (P.σ_le _ (by omega)).trans hσ1
  have hσ' : P.σ j ≤ (X : ℝ) ^ (-20 : ℝ) * P.σ (j + 1) := by
    rw [hσs j hj, Real.rpow_neg (Nat.cast_nonneg X)]
    norm_cast
  rw [hk] at hv hu hsmall
  obtain ⟨E', _, p, a'e, s'e, B, Bi, W, hp, hW, hB, hBn, hsupp, hrep⟩ :=
    H (V := Site L) (E := WGate L q) (dist := Site.dist) (gate := WGate.gate) (len := WGate.len)
      (l := ln) (mark := mark) (D := tileSites (cell hn) {b₀}) (I := tileSites (cell hn) A)
      (P := patchOf hn 2 b₀) hX Site.dist_triangle hball
      (weakList_of_weakForm (hlw.sublist hln) hlen hCC) hmarkD hD hnear hI hIP hlnP
      (hl₀.few ln hlnl hlen)
      (hl₀.few _ (List.filter_sublist.trans hlnl) ((List.filter_sublist.length_le).trans hlen))
      (m := P.m) (S := A × Fin P.n₀) (D' := A → Msg P.n₀ q j)
      (Mg := blockGenOn (cell hn) A fun _ y => P.Mg y) (a := fun x => ag x) (s := fun x => sg x)
      (c₀ := fun x => cg x) (σ := P.σ (j + 1)) (σ' := P.σ j) (v := v) (u := u) hm1 hm2
      (by rw [← hk]; exact smallUniform_blockGenOn (cell hn) fun b => P.smallUniform b)
      (fun x => (hcg x ((mem_tileSites (cell hn)).mp x.2)).2.1)
      (fun x => sub_posSemidef_of_centerOK (hcg x ((mem_tileSites (cell hn)).mp x.2)) (P.τ_ge x)
        (P.σ_pos 9).le (P.σ_le _ (by omega)))
      hσ0 hσle (by rw [one_div]; exact hσl _ (by omega)) hv hσ0' hσ'
      (by rw [one_div]; exact hσl _ (by omega)) (fun a' s' => hu a' s') hsmall
  refine resolved_of_replacement (mark := mark) (fun e => by simp [hmark]) h1 h2 h3 hρI hp hW hB
    (fun e => (hBn e).trans hη) hsupp (fun e => ⟨ρ' (a'e e) (s'e e), hρ'c _ _, hρ'e _ _⟩) ?_
  intro ω hω
  exact hrep ω hω

/-- **One visit of the conversion stage.** The inputs of the block of `b₀` are the product input. The
conversion of Theorem 2 of the local replacement gives codes with nine visits left, at the cost of one weak
change and one unitary on the patch. No gates are deleted. -/
theorem visitOK_conv (hC : 1 ≤ C) {X₀₂ : ℕ} {c'₂ : ℝ}
    (H : T2Body q c X₀₂ c'₂) (hX : X₀₂ ≤ X) (hX2 : 2 ≤ X) (hcX : 100 ≤ c * (X : ℝ) ^ (1 / 8 : ℝ))
    (hL1 : Params.C3 C * X ≤ L / n) (hL2 : L / n + 1 ≤ 2 * (Params.C3 C * X))
    (P : Setup (Site L) (Fin n × Fin n) q (cell hn)) (hk : P.k = ⌊(X : ℝ) ^ (3 / 2 : ℝ)⌋₊)
    (hmsg : ∀ a ≤ 9, ∀ j ≤ 8, (q : ℝ) ^ (2 * P.k) * 2 ^ a * P.dt * (q : ℝ) ^ (4 * P.k) *
      ((q : ℝ) ^ (a * P.n₀ * (j + 2) + a)) ^ 2 ≤ Real.exp (-((X : ℝ) * Real.log X)))
    {l₀ : List (WGate L q)} (hl₀ : WeakForm C c X l₀) (hne : ∀ e ∈ l₀, e.gate.supp.Nonempty)
    {η : ℝ} (hη : Real.exp (-c'₂ * X * Real.log X) ≤ η) (b₀ : Fin n × Fin n) :
    VisitOK (cell hn) η l₀ P.Product (P.Coded 9) ⟨around 1 b₀, ∅, patchOf hn 2 b₀⟩ := by
  intro l hl ρ hρ
  have hρ' : ∀ b ∈ around 1 b₀, P.Product b (ρ b) := hρ
  have hlw : WeakForm C c X l := hl₀.sublist hl
  have hX1 : 1 ≤ X := by omega
  set A := around 1 b₀ with hA
  obtain ⟨ln, lr, hln, h1, h2, h3, hlnP, hlen⟩ :=
    exists_block_split hn hlw (fun e he => hne e (hl.subset he)) hC hX1 hL1 hL2 b₀ (fun _ => False)
      (fun _ _ h => h.elim)
  have hlnl := hln.trans hl
  obtain ⟨-, -, -, -, -, hIP, -⟩ := block_facts (X := X) hn hC hL1 hL2 b₀
  -- the old input on the block
  have hρI : fiberOpOn (cell hn) A ρ =
      embed (tileSites (cell hn) A) (productOp fun x : tileSites (cell hn) A => P.τ x) := by
    have e1 : fiberOpOn (cell hn) A ρ = fiberOpOn (cell hn) A
        (fun b => productOp fun y : {x : Site L // cell hn x = b} => P.τ (y : Site L)) :=
      fiberOpOn_congr (cell hn) fun b hb => hρ' b hb
    rw [e1, fiberOpOn_eq_embed, fiberOpSub_productOp]
  -- the new codes
  have hτ : ∀ x, cell hn x ∈ A → CenterOK P.τ (P.σ 9) 9 (P.τ x) x := fun x _ =>
    ⟨P.τ_herm x, P.τ_trace x, by simp⟩
  have hnew : ∀ (a' : tileSites (cell hn) A → Fin q × Fin q)
      (s' : tileSites (cell hn) A → Fin (P.m + 2) → ZMod q),
      ∃ (E : Type) (_ : Fintype E) (p : E → ℝ)
        (V' : E → (A × Fin P.n₀ → ZMod q) × (A → Msg P.n₀ q 9) → Word (tileSites (cell hn) A) q → ℂ)
        (e₀ : E) (ρ' : ∀ b, Op {x // cell hn x = b} q), (∀ e, 0 ≤ p e) ∧
        (∀ e, Hides P.k ((q : ℝ) ^ (2 * P.k) * 2 ^ #A * P.dt)
          (fun L => labelled (fun x : tileSites (cell hn) A => P.τ x) (P.σ 9)
            (shortLabel (blockGenOn (cell hn) A fun _ y => P.Mg y) a' L.1 s')) (V' e)) ∧
        (∀ L, ∑ e, (p e : ℂ) • vecMulVec (V' e L) (star (V' e L)) =
          productOp (labelled (fun x : tileSites (cell hn) A => P.τ x) (P.σ 9)
            (shortLabel (blockGenOn (cell hn) A fun _ y => P.Mg y) a' L.1 s'))) ∧
        (∀ b ∈ A, P.Coded 9 b (ρ' b)) ∧
        embed (tileSites (cell hn) A) (codeDensity (V' e₀)) = fiberOpOn (cell hn) A ρ' := by
    intro a' s'
    classical
    let aV : Site L → Fin q × Fin q := fun x => if h : x ∈ tileSites (cell hn) A then a' ⟨x, h⟩ else (0, 0)
    let sV : Site L → Fin (P.m + 2) → ZMod q := fun x =>
      if h : x ∈ tileSites (cell hn) A then s' ⟨x, h⟩ else 0
    obtain ⟨E, _, p, u, e₀, ρ', hp0, -, hu, hav, hρ'c, hρ'e⟩ :=
      P.glue_codes A le_rfl P.τ hτ aV sV
    have ea : (fun x : tileSites (cell hn) A => aV x) = a' := funext fun x => by simp [aV, x.2]
    have es : (fun x : tileSites (cell hn) A => sV x) = s' := funext fun x => by simp [sV, x.2]
    refine ⟨E, inferInstance, p, u, e₀, ρ', hp0, fun e => ?_, fun L => ?_, hρ'c, hρ'e⟩
    · have := hu e
      rwa [ea, es] at this
    · have := hav L
      unfold blockDens at this
      simp only [ea, es] at this
      exact this
  choose Ens hEns pe V' e₀ ρ' hpe0 hV' hav hρ'c hρ'e using hnew
  -- Theorem 2 of the local replacement
  have hsmall := card_sq_mul_le A (n₀ := P.n₀) (j := 8) P.dt_nonneg
    (hmsg #A (card_around_le hn b₀) 8 le_rfl)
  have hcard : Fintype.card ((A × Fin P.n₀ → ZMod q) × (A → Msg P.n₀ q 9)) =
      Fintype.card ((A × Fin P.n₀ → ZMod q) × ((A × Fin P.n₀ → ZMod q) × (A → Msg P.n₀ q 8))) := by
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin, Msg]
    ring
  rw [← hcard] at hsmall
  rw [hk] at hV' hsmall
  have hGP : SupportedOn (patchOf hn 2 b₀) (wprod ln) := supportedOn_gprod fun g hg => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
    exact hlnP e he
  obtain ⟨E', _, p, a'e, s'e, B, Bi, W, hp, hW, hB, hBn, hsupp, hrep⟩ :=
    H (V := Site L) (X := X) (I := tileSites (cell hn) A) (P := patchOf hn 2 b₀) (G := wprod ln)
      hX hIP hGP (norm_gram_wprod_le (hlw.sublist hln) hlen hX2 hcX) (hl₀.few ln hlnl hlen)
      (m := P.m) (S := A × Fin P.n₀) (D' := A → Msg P.n₀ q 9)
      (Mg := blockGenOn (cell hn) A fun _ y => P.Mg y) (c₀ := fun x => P.τ x) (σ := P.σ 9)
      (J := Ens) (w := pe) (u := V') e₀ (fun x => P.τ_trace x)
      (fun x => sub_posSemidef_of_centerOK (hτ x ((mem_tileSites (cell hn)).mp x.2)) (P.τ_ge x)
        (P.σ_pos 9).le le_rfl)
      (P.σ_pos 9).le hpe0 hV' hav hsmall
  have hf : ∀ l' : List (WGate L q), (l'.filter fun e => ¬ (fun _ => False) e) = l' := fun l' =>
    List.filter_eq_self.mpr fun e _ => by simp
  refine resolved_of_replacement (mark := fun _ => False) (Dl := ∅) (fun e => by simp) h1 h2 h3 hρI hp hW
    hB (fun e => (hBn e).trans hη) hsupp
    (fun e => ⟨ρ' (a'e e) (s'e e), hρ'c _ _, hρ'e _ _⟩) ?_
  intro ω hω
  rw [hf]
  exact hrep ω hω

end MainVisit

/-! ### The order of the visits -/

section Order
variable {L n : ℕ} [NeZero L] (hn : 1 ≤ n)

theorem close_zero {b b' : Fin n × Fin n} (h : Close 0 b' b) : b' = b := by
  have h1 := (arcDist_eq_zero b'.1.2 b.1.2).mp (Nat.le_zero.mp h.1)
  have h2 := (arcDist_eq_zero b'.2.2 b.2.2).mp (Nat.le_zero.mp h.2)
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem mem_patchOf_zero {b : Fin n × Fin n} {x : Site L} : x ∈ patchOf hn 0 b ↔ cell hn x = b := by
  rw [mem_patchOf]
  exact ⟨close_zero, fun h => h ▸ Close.refl 0 _⟩

theorem disjoint_patchOf_zero {b b' : Fin n × Fin n} (h : b ≠ b') :
    Disjoint (patchOf (L := L) hn 0 b) (patchOf hn 0 b') :=
  disjoint_left.mpr fun _ hx hx' =>
    h (((mem_patchOf_zero hn).mp hx).symm.trans ((mem_patchOf_zero hn).mp hx'))

/-- The visits of the conversion stage. -/
def convVisits : List (Visit (Fin n × Fin n) (Site L)) :=
  (stageLabels n (0, 0)).map fun b₀ => ⟨around 1 b₀, ∅, patchOf hn 2 b₀⟩

/-- The visits of the nine stages. -/
def mainStages : List (List (Visit (Fin n × Fin n) (Site L))) :=
  threes.map fun i => (stageLabels n i).map fun b₀ => ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩

/-- The visits of the final stage. -/
def finalVisits : List (Visit (Fin n × Fin n) (Site L)) :=
  (univ : Finset (Fin n × Fin n)).toList.map fun b => ⟨{b}, ∅, patchOf hn 0 b⟩

/-- The rounds of patches: four for the conversion, four for each of the nine stages, and one for the
final stage. -/
def rounds : List (List (Finset (Site L))) :=
  (twos.map fun j => (labelsOf n (0, 0) j).map (patchOf hn 2)) ++
    ((threes.flatMap fun i => twos.map fun j => (labelsOf n i j).map (patchOf hn 2)) ++
      [(univ : Finset (Fin n × Fin n)).toList.map (patchOf hn 0)])

theorem length_rounds : (rounds (L := L) hn).length = 41 := by
  simp only [rounds, List.length_append, List.length_map, List.length_flatMap, length_twos,
    List.length_singleton]
  decide

theorem rounds_flatten : (rounds (L := L) hn).flatten = (convVisits hn).map Visit.patch ++
    ((mainStages hn).flatten.map Visit.patch ++ (finalVisits hn).map Visit.patch) := by
  simp only [rounds, convVisits, mainStages, finalVisits, stageLabels, List.flatten_append,
    List.map_flatten, List.map_map, Function.comp_def, List.flatMap_def, List.flatten_flatten,
    List.flatten_singleton]

theorem rounds_disjoint (hn6 : 6 ∣ n) : ∀ Ps ∈ rounds (L := L) hn, Ps.Pairwise Disjoint := by
  have key : ∀ i j : ℕ × ℕ, ((labelsOf n i j).map (patchOf (L := L) hn 2)).Pairwise Disjoint := by
    intro i j
    rw [List.pairwise_map]
    refine (nodup_labelsOf i j).pairwise_of_forall_ne fun b hb b' hb' hne => ?_
    exact disjoint_patchOf hn6 hn (by norm_num) hne ((mem_labelsOf.mp hb).trans (mem_labelsOf.mp hb').symm)
  intro Ps hPs
  simp only [rounds, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hPs
  rcases hPs with ⟨j, -, rfl⟩ | ⟨i, -, j, -, rfl⟩ | rfl
  · exact key _ _
  · exact key _ _
  · rw [List.pairwise_map]
    exact (nodup_toList _).pairwise_of_forall_ne fun b _ b' _ hne => disjoint_patchOf_zero hn hne

theorem rounds_diam {r : ℕ} (hr : 10 * (L / n + 1) ≤ r) :
    ∀ Ps ∈ rounds (L := L) hn, ∀ P ∈ Ps, DiamLE P r := by
  intro Ps hPs P hP
  simp only [rounds, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hPs
  rcases hPs with ⟨j, -, rfl⟩ | ⟨i, -, j, -, rfl⟩ | rfl
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hP
    exact (diamLE_patchOf hn 2 b).mono (by omega)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hP
    exact (diamLE_patchOf hn 2 b).mono (by omega)
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hP
    exact (diamLE_patchOf hn 0 b).mono (by omega)

/-- The blocks of one stage are disjoint and cover the torus. -/
theorem stage_blocks (hn6 : 6 ∣ n) {i : ℕ × ℕ} (hi : i.1 < 3 ∧ i.2 < 3)
    (del : Fin n × Fin n → Finset (Fin n × Fin n)) :
    ((stageLabels n i).map fun b₀ => (⟨around 1 b₀, del b₀, patchOf hn 2 b₀⟩ :
      Visit (Fin n × Fin n) (Site L))).Pairwise (fun w w' => Disjoint w.blk w'.blk) ∧
    ∀ b, ∃ w ∈ (stageLabels n i).map fun b₀ => (⟨around 1 b₀, del b₀, patchOf hn 2 b₀⟩ :
      Visit (Fin n × Fin n) (Site L)), b ∈ w.blk := by
  constructor
  · rw [List.pairwise_map]
    refine (nodup_stageLabels i).pairwise_of_forall_ne fun b hb b' hb' hne => ?_
    exact disjoint_block hn6 hne (((mem_stageLabels hi).mp hb).trans ((mem_stageLabels hi).mp hb').symm)
  · intro b
    obtain ⟨b₀, hb₀, hb⟩ := exists_block hn6 hn b hi
    exact ⟨_, List.mem_map.mpr ⟨b₀, (mem_stageLabels hi).mpr hb₀, rfl⟩, hb⟩

end Order

/-! ### All stages -/

section Stages
variable {q : ℕ} [NeZero q] {L n : ℕ} [NeZero L] {hn : 1 ≤ n}

/-- The final input is a branch with no layers: one maximally mixed spin in every tile. -/
theorem branchSum_final (P : Setup (Site L) (Fin n × Fin n) q (cell hn)) {r : ℕ}
    (hr : 2 * (L / n + 1) ≤ r) (η : ℝ) {A : Op (Site L) q} (hA : State (cell hn) P.Final [] A) :
    BranchSum 0 r η A := by
  classical
  obtain ⟨ρ, hρ, rfl⟩ := hA
  have e1 : ρ = fun b => P.finalDens b := funext fun b => hρ b
  subst e1
  set R' : Finset (Site L) := univ.filter fun x => (P.site (cell hn x) : Site L) = x with hR'
  have e2 : fiberOp (cell hn) (fun b => P.finalDens b) = inputDens (fun _ => 0) R' := by
    unfold Setup.finalDens
    rw [fiberOp_productOp, inputDens]
    congr 1
    funext x
    have e3 : ((⟨x, rfl⟩ : {y // cell hn y = cell hn x}) = P.site (cell hn x)) ↔ x ∈ R' := by
      rw [hR', mem_filter, Subtype.ext_iff]
      simp [eq_comm]
    by_cases h : x ∈ R'
    · rw [if_pos (e3.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (e3.mp h')), if_neg h]
  have hsite : ∀ x : Site L, (P.site (cell hn x) : Site L) ∈ R' := by
    intro x
    have h := (P.site (cell hn x)).2
    rw [hR', mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have := congrArg (fun b => (P.site b : Site L)) h
    exact this
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => [], fun _ => fun _ => 0, fun _ => R',
    fun _ => zero_le_one, fun _ => ⟨⟨le_rfl, by simp⟩, by simp⟩, fun _ x => ?_, ?_⟩
  · refine ⟨_, hsite x, ?_⟩
    have hx : x ∈ patchOf hn 0 (cell hn x) := (mem_patchOf_zero hn).mpr rfl
    have hy : (P.site (cell hn x) : Site L) ∈ patchOf hn 0 (cell hn x) :=
      (mem_patchOf_zero hn).mpr (P.site (cell hn x)).2
    exact ((diamLE_patchOf hn 0 _) x hx _ hy).trans (by omega)
  · rw [wprod, List.map_nil, gprod_nil, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, e2]
    simp

/-- **All stages.** If the visits of the conversion, of the nine stages and of the final stage are
possible, the operator is a branch sum with `2 (4 + 36 + 1) = 82` layers. -/
theorem branchSum_stages (hn6 : 6 ∣ n) (P : Setup (Site L) (Fin n × Fin n) q (cell hn)) {η : ℝ}
    {l₀ : List (WGate L q)}
    (hconv : ∀ b₀, VisitOK (cell hn) η l₀ P.Product (P.Coded 9) ⟨around 1 b₀, ∅, patchOf hn 2 b₀⟩)
    (hmain : ∀ b₀, ∀ j < 9,
      VisitOK (cell hn) η l₀ (P.Coded (j + 1)) (P.Coded j) ⟨around 1 b₀, {b₀}, patchOf hn 2 b₀⟩)
    (hfin : ∀ b, VisitOK (cell hn) η [] (P.Coded 0) P.Final ⟨{b}, ∅, patchOf hn 0 b⟩)
    {r : ℕ} (hr : 10 * (L / n + 1) ≤ r) :
    BranchSum 82 r η (wprod l₀ * productOp P.τ * (wprod l₀)ᴴ) := by
  have h00 : (0 : ℕ) < 3 ∧ (0 : ℕ) < 3 := ⟨by norm_num, by norm_num⟩
  -- the conversion stage
  have hA0 : State (cell hn) P.Product l₀ (wprod l₀ * productOp P.τ * (wprod l₀)ᴴ) :=
    ⟨fun b => productOp fun y : {x // cell hn x = b} => P.τ y, fun b => rfl, by
      rw [productOp_eq_fiberOp (cell hn)]⟩
  have hb0 := stage_blocks (L := L) hn hn6 (i := (0, 0)) h00 fun _ => ∅
  have h0 := resolved_full_stage (vs := convVisits hn) (fun w hw => by
      obtain ⟨b₀, -, rfl⟩ := List.mem_map.mp hw
      exact hconv b₀) hb0.1 hb0.2 (List.Sublist.refl l₀) hA0
  rw [keep_false (fun b ⟨w, hw, hb⟩ => by
    obtain ⟨b₀, -, rfl⟩ := List.mem_map.mp hw
    exact (Finset.notMem_empty b hb).elim)] at h0
  -- the nine stages
  have h1 : ∀ A, State (cell hn) (P.Coded 9) l₀ A →
      Resolved η (State (cell hn) (P.Coded 0) []) ((mainStages hn).flatten.map Visit.patch) A := by
    intro A hA
    have hlen : (mainStages (L := L) hn).length = 9 := by simp [mainStages, length_threes]
    have h := resolved_stages (good := fun j => P.Coded j) (N := 9) (stages := mainStages hn)
      (fun vs hvs w hw j hj => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hvs
        obtain ⟨b₀, -, rfl⟩ := List.mem_map.mp hw
        exact hmain b₀ j hj)
      (fun vs hvs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvs
        exact (stage_blocks hn hn6 (mem_threes.mp hi) fun b₀ => {b₀}).1)
      (fun vs hvs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hvs
        exact (stage_blocks hn hn6 (mem_threes.mp hi) fun b₀ => {b₀}).2)
      hlen.le (List.Sublist.refl l₀) (by rw [hlen]; exact hA)
    rwa [keep_true fun b => ?_] at h
    refine ⟨⟨around 1 b, {b}, patchOf hn 2 b⟩, List.mem_flatten.mpr ⟨_, List.mem_map.mpr
      ⟨residue 3 b, mem_threes.mpr ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩, rfl⟩,
      List.mem_map.mpr ⟨b, (mem_stageLabels ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num)⟩).mpr
        rfl, rfl⟩⟩, mem_singleton_self b⟩
  -- the final stage
  have h2 : ∀ A, State (cell hn) (P.Coded 0) [] A →
      Resolved η (State (cell hn) P.Final []) ((finalVisits hn).map Visit.patch) A := by
    intro A hA
    have h := resolved_full_stage (vs := finalVisits hn) (l₀ := []) (fun w hw => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hw
        exact hfin b)
      (by
        rw [finalVisits, List.pairwise_map]
        exact (nodup_toList _).pairwise_of_forall_ne fun b _ b' _ hne =>
          disjoint_singleton.mpr hne)
      (fun b => ⟨_, List.mem_map.mpr ⟨b, mem_toList.mpr (mem_univ b), rfl⟩, mem_singleton_self b⟩)
      (List.Sublist.refl []) hA
    rwa [keep_false (fun b ⟨w, hw, hb⟩ => by
      obtain ⟨b', -, rfl⟩ := List.mem_map.mp hw
      exact (Finset.notMem_empty b hb).elim)] at h
  have h3 : ∀ A, State (cell hn) P.Final [] A → BranchSum 0 r η A :=
    fun A hA => branchSum_final P (by omega) η hA
  -- composition
  have h23 : ∀ A, State (cell hn) (P.Coded 0) [] A →
      Resolved η (BranchSum 0 r η) ((finalVisits hn).map Visit.patch) A :=
    fun A hA => (h2 A hA).mono h3 le_rfl
  have h123 : ∀ A, State (cell hn) (P.Coded 9) l₀ A →
      Resolved η (BranchSum 0 r η)
        ((mainStages hn).flatten.map Visit.patch ++ (finalVisits hn).map Visit.patch) A :=
    fun A hA => Resolved.append ((h1 A hA).mono h23 le_rfl)
  have htot := Resolved.append (h0.mono h123 le_rfl)
  rw [← rounds_flatten] at htot
  have h4 := branchSum_of_resolved (rounds_disjoint hn hn6) (rounds_diam hn hr) htot
  rwa [length_rounds] at h4

end Stages

/-! ### The change of scale -/

section Main
variable {q : ℕ} [NeZero q] {L : ℕ} [NeZero L]

omit [NeZero q] in
/-- Gates with empty support are scalars. -/
theorem wprod_eq_smul_filter (l : List (WGate L q)) :
    ∃ a : ℂ, wprod l = a • wprod (l.filter fun e => decide e.gate.supp.Nonempty) := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons e l ih =>
    obtain ⟨a, h⟩ := ih
    have e2 : ∀ l' : List (WGate L q), wprod (e :: l') = e.gate.op * wprod l' := fun l' => by
      rw [wprod, List.map_cons, gprod_cons, wprod]
    by_cases he : e.gate.supp.Nonempty
    · refine ⟨a, ?_⟩
      rw [List.filter_cons_of_pos (by simpa using he), e2, e2, h, mul_smul_comm]
    · have he' : e.gate.supp = ∅ := not_nonempty_iff_eq_empty.mp he
      obtain ⟨b, hb⟩ : ∃ b : ℂ, e.gate.op = b • 1 :=
        ⟨_, (he' ▸ e.gate.supp_op : SupportedOn ∅ e.gate.op).eq_smul_one⟩
      refine ⟨b * a, ?_⟩
      rw [List.filter_cons_of_neg (by simpa using he), e2, hb, h, smul_mul_assoc, Matrix.one_mul,
        smul_smul]

/-- **One change of scale (Proposition 14, geometric part)**, from the local replacement (Theorems 1
and 2 of Section 18.5) at the constant `36 C3 ^ 2`. -/
theorem weakFormChange_of (hq : 2 ≤ q) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c)
    (h1 : T1 q (36 * (Params.C3 C : ℝ) ^ 2) c) (h2 : T2 q c) :
    WeakFormChange q C c := by
  obtain ⟨X₁, c₁, hc₁, H1⟩ := h1
  obtain ⟨X₂, c₂, hc₂, H2⟩ := h2
  obtain ⟨X₃, hX₃⟩ := exists_setup q hq hC
  obtain ⟨X₄, hX₄⟩ : ∃ X₄ : ℕ, ∀ X ≥ X₄, 100 / c ≤ (X : ℝ) ^ (1 / 8 : ℝ) :=
    Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually_ge_atTop (100 / c)))
  have hC3 := Params.one_le_C3 hC
  refine ⟨20 * Params.C3 C, min (min c₁ c₂) 1, max (max X₁ X₂) (max X₃ (max X₄ 2)), by omega,
    lt_min (lt_min hc₁ hc₂) one_pos, ?_⟩
  intro L X _ hX hL l hl w R δ hδ0 hδ1 hR
  have hX2 : 2 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX))
  have hX1 : 1 ≤ X := by omega
  have hXX₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXX₂ : X₂ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXX₃ : X₃ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hcX : 100 ≤ c * (X : ℝ) ^ (1 / 8 : ℝ) := by
    have := hX₄ X ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX)))
    rw [div_le_iff₀ hc] at this
    linarith
  -- the gates with nonempty supports
  obtain ⟨a, ha⟩ := wprod_eq_smul_filter l
  set l₀ := l.filter fun e => decide e.gate.supp.Nonempty with hl₀
  have hl₀w : WeakForm C c X l₀ := hl.sublist List.filter_sublist
  have hne : ∀ e ∈ l₀, e.gate.supp.Nonempty := fun e he => by
    simpa using (List.mem_filter.mp he).2
  -- the tiles
  obtain ⟨n, hn6, hn1, -, hL1, hL2⟩ := exists_arc_number_dvd (L := L) (m := 6) (w := Params.C3 C * X)
    (by norm_num) (Nat.one_le_iff_ne_zero.mpr (by positivity)) (by nlinarith)
  obtain ⟨P, hτ, hk, hm1, hm2, hσs, hσl, hσ1, hmsg, hdt⟩ :=
    hX₃ hn1 hXX₃ hL1 hL2 w R δ hδ0 hδ1 hR
  set η := Real.exp (-min (min c₁ c₂) 1 * X * Real.log X) with hη
  have hXlog : 0 ≤ (X : ℝ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg X) (Real.log_nonneg (by exact_mod_cast hX1))
  have hη1 : Real.exp (-c₁ * X * Real.log X) ≤ η := by
    rw [hη, Real.exp_le_exp, mul_assoc, mul_assoc, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hXlog
  have hη2 : Real.exp (-c₂ * X * Real.log X) ≤ η := by
    rw [hη, Real.exp_le_exp, mul_assoc, mul_assoc, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hXlog
  have hη3 : 6 * ((q : ℝ) ^ 2 * P.dt) ≤ η := by
    refine hdt.trans ?_
    rw [hη, Real.exp_le_exp, mul_assoc, neg_mul, neg_le_neg_iff]
    exact mul_le_of_le_one_left hXlog (min_le_right _ _)
  have hB := branchSum_stages hn6 P (η := η) (l₀ := l₀)
    (fun b₀ => visitOK_conv hC H2 hXX₂ hX2 hcX hL1 hL2 P hk hmsg hl₀w hne hη2 b₀)
    (fun b₀ j hj => visitOK_main hC H1 hXX₁ hX1 hL1 hL2 P hk hm1 hm2 hσs hσl hσ1 hmsg hl₀w hne hη1 b₀ hj)
    (fun b => P.visitOK_final hη3 b (tileSites_singleton_subset hn1 b))
    (r := 20 * Params.C3 C * X) (by nlinarith)
  rw [hτ] at hB
  -- put back the scalars
  have e : wprod l * productOp (noisyDens δ w R) * (wprod l)ᴴ =
      ∑ _u : Unit, (((‖a‖ ^ 2 : ℝ)) : ℂ) • (wprod l₀ * productOp (noisyDens δ w R) * (wprod l₀)ᴴ) := by
    rw [Fintype.sum_unique, ha, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [e]
  exact (branchSum_sum (fun _ => sq_nonneg ‖a‖) fun _ => hB).mono (by norm_num) le_rfl le_rfl

end Main

/-- Theorem 1 of the local replacement, in the form used here. -/
theorem t1 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) : T1 q C c :=
  LocalReplacement.local_replacement_patch hq hC hc

/-- Theorem 2 of the local replacement, in the form used here. -/
theorem t2 {q : ℕ} [NeZero q] {c : ℝ} (hc : 0 < c) : T2 q c :=
  LocalReplacement.product_conversion_patch hc

end ChangeOfScale

open ChangeOfScale in
/-- **One change of scale (Proposition 14, geometric part).** A branch in weak form with a noisy product
input, whose maximally mixed spins meet every ball of radius `X ^ (1/16)`, is an exact positive
resolution with at most `100` layers of diameter `C' X` and weak changes of size `exp (-c' X log X)`. -/
theorem weakFormChange (q : ℕ) [NeZero q] (hq : 2 ≤ q) {C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) :
    WeakFormChange q C c := by
  have h36 : (1 : ℝ) ≤ 36 * (TileCodes.Params.C3 C : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ TileCodes.Params.C3 C := by exact_mod_cast TileCodes.Params.one_le_C3 hC
    nlinarith
  exact weakFormChange_of hq hC hc (t1 hq h36 hc) (t2 hc)

end GibbsDepth
