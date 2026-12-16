import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Splitting a qubit configuration across a cut

The sites may come from an infinite ambient lattice. Only finite sets of
physical sites determine a matrix dimension.
-/
namespace Gibbs
open Finset
variable {α : Type*} [DecidableEq α] {X Y Λ : Finset α}

abbrev Bits (X : Finset α) := (x : X) → Bool

lemma card_bits (X : Finset α) : Fintype.card (Bits X) = 2 ^ X.card := by
  simp [Bits]

def selectBits (h : X ⊆ Λ) (s : Bits Λ) : Bits X := fun i => s ⟨i.val, h i.property⟩

omit [DecidableEq α] in
lemma select_trans (h : X ⊆ Y) (k : Y ⊆ Λ) (s : Bits Λ) :
    selectBits h (selectBits k s) = selectBits (h.trans k) s := rfl

def joinBits (X Λ : Finset α) (u : Bits X) (v : Bits (Λ \ X)) : Bits Λ :=
  fun i => if hx : i.val ∈ X then u ⟨i.val,hx⟩
    else v ⟨i.val, mem_sdiff.mpr ⟨i.property,hx⟩⟩

@[simp] lemma select_join (h : X ⊆ Λ) (u : Bits X) (v : Bits (Λ \ X)) :
    selectBits h (joinBits X Λ u v) = u := by
  funext i
  simp [selectBits, joinBits, i.property]

@[simp] lemma rest_join (u : Bits X) (v : Bits (Λ \ X)) :
    selectBits (sdiff_subset : Λ \ X ⊆ Λ) (joinBits X Λ u v) = v := by
  funext i
  simp [selectBits, joinBits, (mem_sdiff.mp i.property).2]

def split (h : X ⊆ Λ) : Bits Λ ≃ Bits X × Bits (Λ \ X) where
  toFun s := (selectBits h s, selectBits sdiff_subset s)
  invFun p := joinBits X Λ p.1 p.2
  left_inv := by
    intro s
    funext i
    by_cases hx : i.val ∈ X <;> simp [joinBits, selectBits, hx]
  right_inv := by
    intro p
    simp

@[simp] lemma split_fst (h : X ⊆ Λ) (s : Bits Λ) : (split h s).1 = selectBits h s := rfl
@[simp] lemma split_snd (h : X ⊆ Λ) (s : Bits Λ) :
    (split h s).2 = selectBits sdiff_subset s := rfl

def AgreeOff (X : Finset α) (s t : Bits Λ) : Prop :=
  ∀ i : Λ, i.val ∉ X → s i = t i

lemma rest_eq_iff (X : Finset α) (s t : Bits Λ) :
    selectBits (sdiff_subset : Λ \ X ⊆ Λ) s = selectBits sdiff_subset t ↔ AgreeOff X s t := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i.val, mem_sdiff.mpr ⟨i.property,hi⟩⟩
  · intro h
    funext i
    exact h ⟨i.val, (mem_sdiff.mp i.property).1⟩ (mem_sdiff.mp i.property).2

lemma agreeOff_trans (h : X ⊆ Y) (k : Y ⊆ Λ) (s t : Bits Λ) :
    AgreeOff X s t ↔ AgreeOff X (selectBits k s) (selectBits k t) ∧ AgreeOff Y s t := by
  constructor
  · intro a
    exact ⟨fun i hi => a ⟨i.val,k i.property⟩ hi, fun i hi => a i (fun u => hi (h u))⟩
  · rintro ⟨b,c⟩ i hi
    by_cases hy : i.val ∈ Y
    · exact b ⟨i.val,hy⟩ hi
    · exact c i hy

end Gibbs
