import Gibbs.Peierls.Integrate
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A bond and its neighbors -/
namespace Gibbs.Peierls
open Finset
variable {n : ℕ}

def band (i : Index n) := univ.filter fun j : Index n =>
  i.val ≤ j.val+1 ∧ j.val ≤ i.val+1

@[simp] lemma mem_band {i j : Index n} :
    j ∈ band i ↔ i.val ≤ j.val+1 ∧ j.val ≤ i.val+1 := by simp [band]

lemma card_band (i : Index n) : (band i).card ≤ 3 := by
  suffices (band i).card ≤ (range 3).card by simpa
  apply card_le_card_of_injOn fun j => j.val + 1 - i.val
  · intro j hj
    obtain ⟨p,q⟩ := mem_band.mp hj
    exact mem_range.mpr (by dsimp only; omega)
  · intro a ha b hb g
    have u := mem_band.mp ha
    have v := mem_band.mp hb
    apply Fin.ext
    dsimp only at g
    omega

def neighbors (e : Bond n) : Finset (Bond n) :=
  univ ×ˢ (band e.2.1 ×ˢ band e.2.2)

lemma card_neighbors (e : Bond n) : (neighbors e).card ≤ 18 := by
  rw [neighbors,card_product,card_product,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (card_band _) (card_band _))

def neighborhood (C : Finset (Bond n)) := C.biUnion neighbors

lemma neighbor_mem {C : Finset (Bond n)} {a b : Bond n} (u : a ∈ C) (v : b ∈ neighbors a) :
    b ∈ neighborhood C := mem_biUnion.mpr ⟨a,u,v⟩

lemma self_neighbor (e : Bond n) : e ∈ neighbors e := by simp [neighbors]

lemma sub_neighborhood (C : Finset (Bond n)) : C ⊆ neighborhood C :=
  fun e h => neighbor_mem h (self_neighbor e)

lemma neighborhood_size (C : Finset (Bond n)) : (neighborhood C).card ≤ 18*C.card := by
  refine card_biUnion_le.trans ((sum_le_sum fun e _ => card_neighbors e).trans ?_)
  simp [mul_comm]

def plaquette (i j : Index n) : Finset (Bond n) :=
  {hor i j,ver i j,ver (nextI i) j,hor i (nextI j)}

lemma plaquette_bounds {a : Bond n} {i j : Index n} (h : a ∈ plaquette i j) :
    (i.val ≤ a.2.1.val ∧ a.2.1.val ≤ i.val+1) ∧
    (j.val ≤ a.2.2.val ∧ a.2.2.val ≤ j.val+1) := by
  have p := step_bounds i
  have q := step_bounds j
  simp only [plaquette,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp only [hor,ver] <;> omega

lemma adjacent {a b : Bond n} {i j : Index n} (x : a ∈ plaquette i j)
    (y : b ∈ plaquette i j) : b ∈ neighbors a := by
  have u := plaquette_bounds x
  have v := plaquette_bounds y
  simp only [neighbors,mem_product,mem_univ,mem_band,true_and]
  omega

lemma Square.of_agree {C D : Finset (Bond n)} {i j : Index n} (h : Square C i j)
    (a : ∀ e ∈ plaquette i j, bit D e = bit C e) : Square D i j := by
  rw [Square,a (hor i j) (by simp [plaquette]),a (ver i j) (by simp [plaquette]),
    a (ver (nextI i) j) (by simp [plaquette]),a (hor i (nextI j)) (by simp [plaquette])]
  exact h

end Gibbs.Peierls
