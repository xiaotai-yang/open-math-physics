import Gibbs.Rotation.Circuit

/-! # Realize the correction in four to the dimension many layers -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

def chosen (Λ : Region d) (z : ℕ) (C : Finset (Color d)) :=
  (Λ.image (index z)).filter fun p => color p ∈ C

lemma enlarged (Λ : Region d) (z : ℕ) (C : Finset (Color d)) (c : Color d) :
    chosen Λ z (insert c C) = chosen Λ z C ∪ group Λ z c := by
  ext p
  simp only [chosen,Grid.group,mem_filter,mem_insert,mem_union]
  tauto

lemma separate (Λ : Region d) (z : ℕ) {C : Finset (Color d)} {c : Color d} (e : c ∉ C) :
    Disjoint (chosen Λ z C) (group Λ z c) := by
  apply disjoint_left.mpr
  intro p h g
  exact e ((mem_filter.mp g).2 ▸ (mem_filter.mp h).2)

theorem layers (a : Available D Λ z b δ) (x : 0 < z) (C : Finset (Color d)) :
    ∃ U, Run D Λ z b δ (chosen Λ z C) U ∧ Range D U (C.card*(6*z)) := by
  induction C using Finset.induction_on with
  | empty =>
    rw [show chosen Λ z ∅ = ∅ by simp [chosen],card_empty,zero_mul]
    exact ⟨_,.start,Range.identity _ _⟩
  | @insert c C j ih =>
    obtain ⟨U,h,u⟩ := ih
    obtain ⟨V,v⟩ := per_color (P := group Λ z c) a (filter_subset _ _)
    rw [enlarged,card_insert_of_notMem j,Nat.succ_mul]
    exact ⟨U*V,h.append v (separate Λ z j),
      u.compose ((v.parallel (group_sep x c)).range (group_sep x c))⟩

theorem implement (a : Available D Λ z b δ) (x : 0 < z) :
    ∃ U, Run D Λ z b δ (Λ.image (index z)) U ∧ Range D U (4^d*(6*z)) := by
  simpa only [chosen,mem_univ,filter_true,card_univ,colors] using layers a x univ

end Rotation
end Gibbs
