import GibbsDepth.Model
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Circuits inside a region

`DepthOn Λ d U` says that `U` is a product of at most `d` layers of one-site and
nearest-neighbor two-site unitaries whose supports all lie in the region `Λ`. It is the
localized form of `HasDepth`, and `depthOn_univ` identifies the two when `Λ` is everything.

The closure properties are collected here: monotonicity, products, adjoints, one gate, and
the parallel composition of circuits on disjoint regions. The namespace `CircAux` holds the
facts about supports that these proofs need. Its main tool is `lift Z a`, the operator `a`
on the words of `Z` extended by the identity. Every operator supported on `Z` has this form.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker

namespace GibbsDepth

/-! ### Supports -/

namespace CircAux

section Support
variable {V : Type*} {q : ℕ} {Z Z' : Finset V} {A B : Op V q}

/-- A support may be enlarged. -/
theorem mono (h : SupportedOn Z A) (hZ : Z ⊆ Z') : SupportedOn Z' A where
  zero i j hij := h.zero i j fun hz => hij fun x hx => hz x fun hx' => hx (hZ hx')
  same i j i' j' h₁ h₂ h₃ h₄ := by
    by_cases hij : AgreeOff Z i j
    · refine h.same i j i' j' hij (fun x hx => ?_) (fun x hx => h₃ x (hZ hx))
        (fun x hx => h₄ x (hZ hx))
      by_cases hx' : x ∈ Z'
      · rw [← h₃ x hx', hij x hx, h₄ x hx']
      · exact h₂ x hx'
    · rw [h.zero i j hij, h.zero i' j' fun hz => hij fun x hx => ?_]
      by_cases hx' : x ∈ Z'
      · rw [h₃ x hx', hz x hx, h₄ x hx']
      · exact h₁ x hx'

theorem smul (c : ℂ) (h : SupportedOn Z A) : SupportedOn Z (c • A) where
  zero i j hij := by rw [smul_apply, h.zero i j hij, smul_zero]
  same i j i' j' h₁ h₂ h₃ h₄ := by rw [smul_apply, smul_apply, h.same i j i' j' h₁ h₂ h₃ h₄]

theorem conjTranspose (h : SupportedOn Z A) : SupportedOn Z Aᴴ where
  zero i j hij := by
    rw [conjTranspose_apply, h.zero j i fun e => hij fun x hx => (e x hx).symm, star_zero]
  same i j i' j' h₁ h₂ h₃ h₄ := by
    rw [conjTranspose_apply, conjTranspose_apply, h.same j i j' i' (fun x hx => (h₁ x hx).symm)
      (fun x hx => (h₂ x hx).symm) h₄ h₃]

variable [DecidableEq V]

/-- The word with the letters of `j` on `Z` and those of `i` elsewhere. -/
def mix (Z : Finset V) (j i : Word V q) : Word V q := fun x => if x ∈ Z then j x else i x

theorem mix_on {i j : Word V q} {x : V} (h : x ∈ Z) : mix Z j i x = j x := if_pos h

theorem mix_off {i j : Word V q} {x : V} (h : x ∉ Z) : mix Z j i x = i x := if_neg h

variable [Fintype V]

theorem one (Z : Finset V) : SupportedOn Z (1 : Op V q) where
  zero i j h := one_apply_ne fun e => h fun _ _ => by rw [e]
  same i j i' j' h h' h₁ h₂ := by
    simp only [one_apply]
    refine if_congr ⟨fun e => funext fun x => ?_, fun e => funext fun x => ?_⟩ rfl rfl
    · by_cases hx : x ∈ Z
      · rw [← h₁ x hx, e, h₂ x hx]
      · exact h' x hx
    · by_cases hx : x ∈ Z
      · rw [h₁ x hx, e, h₂ x hx]
      · exact h x hx

/-- A product with disjoint supports has a single intermediate word. -/
theorem mul_entry (h : SupportedOn Z A) (h' : SupportedOn Z' B) (hd : Disjoint Z Z')
    (i j : Word V q) : (A * B) i j = A i (mix Z j i) * B (mix Z j i) j := by
  rw [mul_apply]
  refine Finset.sum_eq_single _ (fun k _ hk => ?_) fun hk => absurd (mem_univ _) hk
  by_cases hi : AgreeOff Z i k
  · by_cases hj : AgreeOff Z' k j
    · refine absurd (funext fun x => ?_) hk
      by_cases hx : x ∈ Z
      · rw [mix_on hx, hj x (disjoint_left.mp hd hx)]
      · rw [mix_off hx, hi x hx]
    · rw [h'.zero k j hj, mul_zero]
  · rw [h.zero i k hi, zero_mul]

/-- Operators with disjoint supports commute. -/
theorem comm (h : SupportedOn Z A) (h' : SupportedOn Z' B) (hd : Disjoint Z Z') :
    A * B = B * A := by
  ext i j
  rw [mul_entry h h' hd, mul_entry h' h hd.symm]
  by_cases hij : AgreeOff (Z ∪ Z') i j
  · have e₁ : A i (mix Z j i) = A (mix Z' j i) j := by
      refine h.same _ _ _ _ (fun x hx => (mix_off hx).symm) (fun x hx => ?_) (fun x hx => ?_)
        fun x hx => mix_on hx
      · by_cases hx' : x ∈ Z'
        · exact mix_on hx'
        · rw [mix_off hx', hij x (by simp [hx, hx'])]
      · rw [mix_off (disjoint_left.mp hd hx)]
    have e₂ : B (mix Z j i) j = B i (mix Z' j i) := by
      refine h'.same _ _ _ _ (fun x hx => ?_) (fun x hx => (mix_off hx).symm)
        (fun x hx => mix_off (disjoint_right.mp hd hx)) fun x hx => (mix_on hx).symm
      by_cases hx' : x ∈ Z
      · exact mix_on hx'
      · rw [mix_off hx', hij x (by simp [hx, hx'])]
    rw [e₁, e₂, mul_comm]
  · unfold AgreeOff at hij
    push Not at hij
    obtain ⟨x, hx, hne⟩ := hij
    rw [mem_union, not_or] at hx
    rw [h'.zero _ j fun e => hne (by rw [← e x hx.2, mix_off hx.1]),
      h.zero _ j fun e => hne (by rw [← e x hx.1, mix_off hx.2]), mul_zero, mul_zero]

/-- Split a word into its letters on `Z` and its letters off `Z`. -/
def split (Z : Finset V) (q : ℕ) :
    Word V q ≃ Word {x // x ∈ Z} q × Word {x // x ∉ Z} q :=
  Equiv.piEquivPiSubtypeProd (fun x => x ∈ Z) (fun _ => Fin q)

/-- Extend an operator on the words of `Z` by the identity. -/
def lift (Z : Finset V) (a : Op {x // x ∈ Z} q) : Op V q :=
  (a ⊗ₖ (1 : Op {x // x ∉ Z} q)).submatrix (split Z q) (split Z q)

open Classical in
theorem lift_apply (a : Op {x // x ∈ Z} q) (i j : Word V q) :
    lift Z a i j = if AgreeOff Z i j then a (fun x => i x) (fun x => j x) else 0 := by
  have h : ((fun x : {x // x ∉ Z} => i x) = fun x : {x // x ∉ Z} => j x) ↔ AgreeOff Z i j :=
    ⟨fun e x hx => congrFun e ⟨x, hx⟩, fun e => funext fun x => e x x.2⟩
  change a (fun x => i x) (fun x => j x) *
    (1 : Op {x // x ∉ Z} q) (fun x => i x) (fun x => j x) = _
  rw [one_apply, mul_ite, mul_one, mul_zero]
  exact if_congr h rfl rfl

@[simp] theorem lift_one : lift Z (1 : Op {x // x ∈ Z} q) = 1 := by
  rw [lift, one_kronecker_one, submatrix_one_equiv]

theorem lift_mul (a b : Op {x // x ∈ Z} q) : lift Z (a * b) = lift Z a * lift Z b := by
  rw [lift, lift, lift, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

theorem lift_star (a : Op {x // x ∈ Z} q) : lift Z aᴴ = (lift Z a)ᴴ := by
  rw [lift, lift, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

theorem lift_smul (c : ℂ) (a : Op {x // x ∈ Z} q) : lift Z (c • a) = c • lift Z a := by
  rw [lift, lift, smul_kronecker]
  rfl

theorem lift_supported (a : Op {x // x ∈ Z} q) : SupportedOn Z (lift Z a) where
  zero i j h := by rw [lift_apply, if_neg h]
  same i j i' j' h h' h₁ h₂ := by
    rw [lift_apply, lift_apply, if_pos h, if_pos h']
    congr 1 <;> funext x
    exacts [h₁ x x.2, h₂ x x.2]

/-- Every operator supported on `Z` is the extension of an operator on the words of `Z`. -/
theorem exists_lift (h : SupportedOn Z A) : ∃ a, A = lift Z a := by
  rcases isEmpty_or_nonempty (Word V q) with he | ⟨⟨w⟩⟩
  · exact ⟨0, by ext i; exact he.elim i⟩
  let ex (u : Word {x // x ∈ Z} q) : Word V q := fun x => if hx : x ∈ Z then u ⟨x, hx⟩ else w x
  refine ⟨fun u v => A (ex u) (ex v), ?_⟩
  ext i j
  rw [lift_apply]
  split_ifs with hij
  · exact h.same _ _ _ _ hij (fun x hx => by simp [ex, hx]) (fun x hx => by simp [ex, hx])
      fun x hx => by simp [ex, hx]
  · exact h.zero i j hij

theorem lift_injective (h : Nonempty (Word V q)) :
    Function.Injective (lift Z : Op {x // x ∈ Z} q → Op V q) := by
  obtain ⟨w⟩ := h
  intro a b hab
  let ex (u : Word {x // x ∈ Z} q) : Word V q := fun x => if hx : x ∈ Z then u ⟨x, hx⟩ else w x
  have he (u : Word {x // x ∈ Z} q) : (fun x : {x // x ∈ Z} => ex u x) = u := by
    funext x; simp [ex, x.2]
  ext u v
  have hoff : AgreeOff Z (ex u) (ex v) := fun x hx => by simp [ex, hx]
  have := congrFun (congrFun hab (ex u)) (ex v)
  rwa [lift_apply, lift_apply, if_pos hoff, if_pos hoff, he, he] at this

theorem mul (h : SupportedOn Z A) (h' : SupportedOn Z B) : SupportedOn Z (A * B) := by
  obtain ⟨a, rfl⟩ := exists_lift h
  obtain ⟨b, rfl⟩ := exists_lift h'
  rw [← lift_mul]
  exact lift_supported _

theorem list_prod {l : List (Op V q)} (h : ∀ A ∈ l, SupportedOn Z A) :
    SupportedOn Z l.prod := by
  induction l with
  | nil => exact one Z
  | cons A l ih =>
    rw [List.prod_cons]
    exact mul (h A (by simp)) (ih fun B hB => h B (by simp [hB]))

end Support

end CircAux

/-! ### Layers and circuits inside a region -/

variable {L q : ℕ} [NeZero L] {Λ Λ' Z : Finset (Site L)} {d d' : ℕ} {U W : Op (Site L) q}

/-- One layer all of whose gates have their support in `Λ`. -/
def IsLayerOn (Λ : Finset (Site L)) (U : Op (Site L) q) : Prop :=
  ∃ gates : List (Finset (Site L) × Op (Site L) q),
    gates.Pairwise (fun g h => Disjoint g.1 h.1) ∧
    (∀ g ∈ gates, g.1 ⊆ Λ ∧ Elementary g.1 ∧ SupportedOn g.1 g.2 ∧
      g.2 ∈ unitary (Op (Site L) q)) ∧
    U = (gates.map Prod.snd).prod

/-- `U` is a product of at most `d` layers all of whose gates have their support in `Λ`. -/
def DepthOn (Λ : Finset (Site L)) (d : ℕ) (U : Op (Site L) q) : Prop :=
  ∃ layers : List (Op (Site L) q),
    layers.length ≤ d ∧ (∀ W ∈ layers, IsLayerOn Λ W) ∧ U = layers.prod

namespace IsLayerOn

theorem one (Λ : Finset (Site L)) : IsLayerOn Λ (1 : Op (Site L) q) :=
  ⟨[], List.Pairwise.nil, by simp, by simp⟩

theorem mono (h : IsLayerOn Λ U) (hΛ : Λ ⊆ Λ') : IsLayerOn Λ' U := by
  obtain ⟨gates, hp, hg, hU⟩ := h
  exact ⟨gates, hp, fun g hm => ⟨(hg g hm).1.trans hΛ, (hg g hm).2⟩, hU⟩

theorem isLayer (h : IsLayerOn Λ U) : IsLayer U := by
  obtain ⟨gates, hp, hg, hU⟩ := h
  exact ⟨gates, hp, fun g hm => (hg g hm).2, hU⟩

theorem gate (hZ : Elementary Z) (hΛ : Z ⊆ Λ) (hs : SupportedOn Z U)
    (hu : U ∈ unitary (Op (Site L) q)) : IsLayerOn Λ U :=
  ⟨[(Z, U)], List.pairwise_singleton _ _, by simpa using ⟨hΛ, hZ, hs, hu⟩, by simp⟩

theorem unitary (h : IsLayerOn Λ U) : U ∈ unitary (Op (Site L) q) := by
  obtain ⟨gates, -, hg, rfl⟩ := h
  refine list_prod_mem fun A hA => ?_
  obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hA
  exact (hg g hm).2.2.2

theorem supportedOn (h : IsLayerOn Λ U) : SupportedOn Λ U := by
  obtain ⟨gates, -, hg, rfl⟩ := h
  refine CircAux.list_prod fun A hA => ?_
  obtain ⟨g, hm, rfl⟩ := List.mem_map.mp hA
  exact CircAux.mono (hg g hm).2.2.1 (hg g hm).1

/-- The adjoint of a layer lists the adjoint gates in the opposite order. -/
theorem conjTranspose (h : IsLayerOn Λ U) : IsLayerOn Λ Uᴴ := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  refine ⟨(gates.map fun g => (g.1, g.2ᴴ)).reverse, ?_, ?_, ?_⟩
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact hp.imp fun h => h.symm
  · intro g' hm'
    obtain ⟨g, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm')
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hg g hm
    exact ⟨h₁, h₂, CircAux.conjTranspose h₃, Unitary.star_mem h₄⟩
  · rw [conjTranspose_list_prod, List.map_reverse, List.map_map, List.map_map]
    rfl

/-- Layers on disjoint regions combine to one layer. -/
theorem par (hd : Disjoint Λ Λ') (h : IsLayerOn Λ U) (h' : IsLayerOn Λ' W) :
    IsLayerOn (Λ ∪ Λ') (U * W) := by
  obtain ⟨gates, hp, hg, rfl⟩ := h
  obtain ⟨gates', hp', hg', rfl⟩ := h'
  refine ⟨gates ++ gates', List.pairwise_append.mpr ⟨hp, hp', fun g hm g' hm' => ?_⟩, ?_, ?_⟩
  · exact disjoint_of_subset_left (hg g hm).1 (disjoint_of_subset_right (hg' g' hm').1 hd)
  · intro g hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨(hg g hm).1.trans subset_union_left, (hg g hm).2⟩
    · exact ⟨(hg' g hm).1.trans subset_union_right, (hg' g hm).2⟩
  · rw [List.map_append, List.prod_append]

end IsLayerOn

/-- With the whole torus as region, `DepthOn` is `HasDepth`. -/
theorem depthOn_univ : DepthOn univ d U ↔ HasDepth d U := by
  constructor
  · rintro ⟨layers, hl, hW, hU⟩
    exact ⟨layers, hl, fun W hm => (hW W hm).isLayer, hU⟩
  · rintro ⟨layers, hl, hW, hU⟩
    refine ⟨layers, hl, fun W hm => ?_, hU⟩
    obtain ⟨gates, hp, hg, hU⟩ := hW W hm
    exact ⟨gates, hp, fun g hm => ⟨subset_univ _, hg g hm⟩, hU⟩

namespace DepthOn

/-- The region and the depth may be enlarged. -/
theorem mono (h : DepthOn Λ d U) (hΛ : Λ ⊆ Λ') (hd : d ≤ d') : DepthOn Λ' d' U := by
  obtain ⟨layers, hl, hW, hU⟩ := h
  exact ⟨layers, hl.trans hd, fun W hm => (hW W hm).mono hΛ, hU⟩

theorem mono_depth (h : DepthOn Λ d U) (hd : d ≤ d') : DepthOn Λ d' U := h.mono subset_rfl hd

theorem mono_region (h : DepthOn Λ d U) (hΛ : Λ ⊆ Λ') : DepthOn Λ' d U := h.mono hΛ le_rfl

theorem hasDepth (h : DepthOn Λ d U) : HasDepth d U :=
  depthOn_univ.mp (h.mono_region (subset_univ Λ))

/-- The identity has depth zero. -/
theorem one (Λ : Finset (Site L)) (d : ℕ) : DepthOn Λ d (1 : Op (Site L) q) :=
  ⟨[], Nat.zero_le _, by simp, by simp⟩

theorem layer (h : IsLayerOn Λ U) : DepthOn Λ 1 U := ⟨[U], by simp, by simpa using h, by simp⟩

/-- One elementary gate has depth one. -/
theorem gate (hZ : Elementary Z) (hΛ : Z ⊆ Λ) (hs : SupportedOn Z U)
    (hu : U ∈ unitary (Op (Site L) q)) : DepthOn Λ 1 U :=
  layer (.gate hZ hΛ hs hu)

/-- Depths add under products. -/
theorem mul (h : DepthOn Λ d U) (h' : DepthOn Λ d' W) : DepthOn Λ (d + d') (U * W) := by
  obtain ⟨layers, hl, hW, rfl⟩ := h
  obtain ⟨layers', hl', hW', rfl⟩ := h'
  refine ⟨layers ++ layers', by rw [List.length_append]; omega, fun W hm => ?_, by simp⟩
  exact (List.mem_append.mp hm).elim (hW W) (hW' W)

/-- A product of `n` circuits of depth `d` has depth `n * d`. -/
theorem list_prod {l : List (Op (Site L) q)} (h : ∀ U ∈ l, DepthOn Λ d U) :
    DepthOn Λ (l.length * d) l.prod := by
  induction l with
  | nil => exact one Λ _
  | cons U l ih =>
    rw [List.prod_cons, List.length_cons, add_mul, one_mul, add_comm]
    exact (h U (by simp)).mul (ih fun W hW => h W (by simp [hW]))

/-- Adjoints keep the depth. -/
theorem conjTranspose (h : DepthOn Λ d U) : DepthOn Λ d Uᴴ := by
  obtain ⟨layers, hl, hW, rfl⟩ := h
  refine ⟨(layers.map Matrix.conjTranspose).reverse, by simpa using hl, fun W' hm' => ?_,
    conjTranspose_list_prod _⟩
  obtain ⟨W, hm, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm')
  exact (hW W hm).conjTranspose

theorem unitary (h : DepthOn Λ d U) : U ∈ unitary (Op (Site L) q) := by
  obtain ⟨layers, -, hW, rfl⟩ := h
  exact list_prod_mem fun W hm => (hW W hm).unitary

theorem supportedOn (h : DepthOn Λ d U) : SupportedOn Λ U := by
  obtain ⟨layers, -, hW, rfl⟩ := h
  exact CircAux.list_prod fun W hm => (hW W hm).supportedOn

theorem zero_iff : DepthOn Λ 0 U ↔ U = 1 := by
  refine ⟨fun ⟨layers, hl, _, hU⟩ => ?_, fun h => h ▸ one Λ 0⟩
  rw [hU, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl), List.prod_nil]

/-- Split off the first layer. -/
theorem succ_iff :
    DepthOn Λ (d + 1) U ↔ ∃ W U', IsLayerOn Λ W ∧ DepthOn Λ d U' ∧ U = W * U' := by
  constructor
  · rintro ⟨_ | ⟨W, layers⟩, hl, hW, rfl⟩
    · exact ⟨1, 1, .one Λ, one Λ d, by simp⟩
    · exact ⟨W, layers.prod, hW W (by simp),
        ⟨layers, by simpa using hl, fun W' hm => hW W' (by simp [hm]), rfl⟩, by simp⟩
  · rintro ⟨W, U', hW, h, rfl⟩
    rw [add_comm]
    exact (layer hW).mul h

/-- **Parallel composition.** Circuits on two disjoint regions run at the same time. -/
theorem par (hd : Disjoint Λ Λ') (h : DepthOn Λ d U) (h' : DepthOn Λ' d W) :
    DepthOn (Λ ∪ Λ') d (U * W) := by
  induction d generalizing U W with
  | zero => rw [zero_iff.mp h, zero_iff.mp h', mul_one]; exact one _ 0
  | succ d ih =>
    obtain ⟨A, U, hA, hU, rfl⟩ := succ_iff.mp h
    obtain ⟨B, W, hB, hW, rfl⟩ := succ_iff.mp h'
    refine succ_iff.mpr ⟨A * B, U * W, hA.par hd hB, ih hU hW, ?_⟩
    rw [mul_assoc, ← mul_assoc U, CircAux.comm hU.supportedOn hB.supportedOn hd, mul_assoc,
      mul_assoc]

/-- Parallel composition of a list of circuits on pairwise disjoint regions inside `Λ`. -/
theorem parallel {l : List (Finset (Site L) × Op (Site L) q)}
    (hd : l.Pairwise fun g h => Disjoint g.1 h.1) (hΛ : ∀ g ∈ l, g.1 ⊆ Λ)
    (h : ∀ g ∈ l, DepthOn g.1 d g.2) : DepthOn Λ d (l.map Prod.snd).prod := by
  suffices DepthOn (l.toFinset.biUnion Prod.fst) d (l.map Prod.snd).prod from
    this.mono_region (biUnion_subset.mpr fun g hg => hΛ g (List.mem_toFinset.mp hg))
  clear hΛ
  induction l with
  | nil => exact one _ d
  | cons g l ih =>
    rw [List.pairwise_cons] at hd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, biUnion_insert]
    refine (h g (by simp)).par ?_ (ih hd.2 fun g' hg' => h g' (by simp [hg']))
    exact (disjoint_biUnion_right _ _ _).mpr fun g' hg' => hd.1 g' (List.mem_toFinset.mp hg')

/-- Parallel composition over a list of indices. -/
theorem parallel_map {ι : Type*} [DecidableEq ι] {l : List ι} {R : ι → Finset (Site L)}
    {F : ι → Op (Site L) q} (hd : l.Pairwise fun a b => Disjoint (R a) (R b))
    (h : ∀ a ∈ l, DepthOn (R a) d (F a)) :
    DepthOn (l.toFinset.biUnion R) d (l.map F).prod := by
  have := parallel (Λ := l.toFinset.biUnion R) (d := d) (l := l.map fun a => (R a, F a))
    (List.pairwise_map.mpr hd) (fun g hg => ?_) (fun g hg => ?_)
  · rwa [List.map_map] at this
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact subset_biUnion_of_mem R (List.mem_toFinset.mpr ha)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
    exact h a ha

/-- Circuits on pairwise disjoint regions commute, so their product is well defined. -/
theorem commute_of_disjoint {ι : Type*} {s : Finset ι} {R : ι → Finset (Site L)}
    {F : ι → Op (Site L) q} (hd : (s : Set ι).PairwiseDisjoint R)
    (h : ∀ a ∈ s, DepthOn (R a) d (F a)) :
    (s : Set ι).Pairwise (Function.onFun Commute F) := fun a ha b hb hab =>
  CircAux.comm (h a ha).supportedOn (h b hb).supportedOn (hd ha hb hab)

/-- Parallel composition over a finite set of indices. -/
theorem parallel_noncommProd {ι : Type*} {s : Finset ι} {R : ι → Finset (Site L)}
    {F : ι → Op (Site L) q} (hd : (s : Set ι).PairwiseDisjoint R)
    (h : ∀ a ∈ s, DepthOn (R a) d (F a)) :
    DepthOn (s.biUnion R) d (s.noncommProd F (commute_of_disjoint hd h)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [noncommProd_empty]; exact one _ d
  | insert a s ha ih =>
    rw [noncommProd_insert_of_notMem _ _ _ _ ha, biUnion_insert]
    refine (h a (mem_insert_self a s)).par ?_
      (ih (hd.subset (by simp)) fun b hb => h b (mem_insert_of_mem hb))
    refine (disjoint_biUnion_right _ _ _).mpr fun b hb => ?_
    exact hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)

end DepthOn

end GibbsDepth
