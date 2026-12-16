import Gibbs.Grid.Address

/-! # Disjoint enlarged boxes and bounded overlap -/
noncomputable section
open Finset
namespace Gibbs
namespace Grid
variable {d r s z k M : ℕ} {Λ X Y I S P Q : Region d} {x y p q : Site d}

def box (Λ : Region d) (z : ℕ) (p : Site d) : Region d :=
  Λ ∩ ball (center z p) (2*z)

def wide (Λ : Region d) (z : ℕ) (p : Site d) : Region d :=
  Λ ∩ ball (center z p) (3*z)

lemma box_mem : x ∈ box Λ z p ↔ x ∈ Λ ∧ Near (2*z) (center z p) x := by
  rw [box,mem_inter,mem_ball]

lemma wide_mem : x ∈ wide Λ z p ↔ x ∈ Λ ∧ Near (3*z) (center z p) x := by
  rw [wide,mem_inter,mem_ball]

lemma box_sub : box Λ z p ⊆ wide Λ z p := by
  intro x h
  obtain ⟨a,b⟩ := box_mem.mp h
  exact wide_mem.mpr ⟨a,b.mono (by omega)⟩

lemma wide_sub : wide Λ z p ⊆ Λ := inter_subset_left

lemma wide_small : Small (wide Λ z p) (6*z) := by
  intro _ u _ v
  exact (((wide_mem.mp u).2.symm).trans (wide_mem.mp v).2).mono (by omega)

lemma box_away (l : r ≤ z) : Apart r (Λ \ wide Λ z p) (box Λ z p) := by
  intro x i y j a
  obtain ⟨u,v⟩ := mem_sdiff.mp i
  exact v (wide_mem.mpr ⟨u,((box_mem.mp j).2.trans a.symm).mono (by omega)⟩)

lemma wide_disjoint (h : 0 < z) (j : color p = color q) (b : p ≠ q) :
    Disjoint (wide Λ z p) (wide Λ z q) := by
  apply disjoint_left.mpr
  intro x i l
  exact b (separate_color h j (((wide_mem.mp i).2.trans (wide_mem.mp l).2.symm).mono
    (by omega)))

def touches (Λ : Region d) (z : ℕ) (P Y : Region d) :=
  P.filter fun p => ¬Disjoint Y (wide Λ z p)

lemma touch_card (h : 0 < z) (j : Small Y (M*z)) :
    (touches Λ z P Y).card ≤ (2*(M+6)+1)^d := by
  rcases (touches Λ z P Y).eq_empty_or_nonempty with a|a
  · simp [a]
  apply small_card _ a
  intro p i q l
  obtain ⟨x,f,g⟩ := not_disjoint_iff.mp (mem_filter.mp i).2
  obtain ⟨y,u,v⟩ := not_disjoint_iff.mp (mem_filter.mp l).2
  apply index_bound h
  exact (((wide_mem.mp g).2.trans (j x f y u)).trans (wide_mem.mp v).2.symm).mono
    (by rw [add_mul]; omega)

end Grid
end Gibbs
