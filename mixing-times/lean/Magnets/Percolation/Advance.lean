import Magnets.Percolation.Slack

/-! # Removing a discovered cluster and continuing from its exits -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def outer (Q : Region d) (e : Edge d) := if e.1 ∈ Q then e.2 else e.1

def pending (Λ W Q : Region d) (x : Site d) (F : Finset (Edge d)) :=
  (W.erase x ∪ (exits Q x F).image (outer Q)) ∩ (Λ \ cluster Q F x)

lemma pending_bound (Λ W Q : Region d) (x : Site d) (F : Finset (Edge d)) :
    (pending Λ W Q x F).card ≤ (W.erase x).card + (exits Q x F).card :=
  (card_le_card inter_subset_left).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

lemma pending_hide (m : x ∈ Q) (k : G ⊆ rest K Λ (cluster Q F x)) (W : Region d) :
    pending Λ W Q x (replacePart (rest K Λ (cluster Q F x)) F G) = pending Λ W Q x F := by
  rw [pending,pending,exits_hide m k,cluster_hide m k]

lemma inner_step (q : x ∈ Q) (w : y ∈ Q) (a : stepIn F x y) : stepIn (inside F Q) x y :=
  a.imp (fun h => mem_filter.mpr ⟨h,by simp [ends,insert_subset_iff,q,w]⟩)
    (fun h => mem_filter.mpr ⟨h,by simp [ends,insert_subset_iff,q,w]⟩)

lemma to_pending {z : Site d} (v : z ∈ cluster Q F x) (j : y ∈ Λ \ cluster Q F x)
    (a : stepIn F z y) : y ∈ pending Λ W Q x F := by
  have i : z ∈ Q := cluster_sub v
  have o : y ∉ Q := fun u => (mem_sdiff.mp j).2
    (step_closed (cluster_sealed Q F x) v (inner_step i u a))
  refine mem_inter.mpr ⟨mem_union_right _ ?_,j⟩
  rcases a with h|h
  · exact mem_image.mpr ⟨(z,y),mem_doors.mpr ⟨h,fun b => o (b (right_in _)),.inl v⟩,
      if_pos i⟩
  exact mem_image.mpr ⟨(y,z),mem_doors.mpr ⟨h,fun b => o (b (left_in _)),.inr v⟩,if_neg o⟩

lemma advance (l : Internal Λ F) (m : x ∈ Q) (w : W ⊆ Λ) :
    reach Λ F W ⊆ cluster Q F x ∪
      reach (Λ \ cluster Q F x) (inside F (Λ \ cluster Q F x)) (pending Λ W Q x F) := by
  let D := cluster Q F x
  let U := Λ \ D
  let B := pending Λ W Q x F
  let R := reach U (inside F U) B
  have start : B ⊆ R := seeds inter_subset_right _
  have next : ∀ {y z}, y ∈ D ∪ R → stepIn F y z → z ∈ D ∪ R := by
    intro y z g h
    by_cases b : z ∈ D
    · exact mem_union_left _ b
    have j := mem_sdiff.mpr ⟨step_internal l h,b⟩
    refine mem_union_right _ ?_
    rcases mem_union.mp g with u|u
    · exact start (to_pending u j h)
    exact spread j u (inner_step (reach_sub u) j h)
  apply reach_min (fun _ h => ⟨fun g => next g (.inl h),fun g => next g (.inr h)⟩)
  intro y h
  by_cases g : y ∈ D
  · exact mem_union_left _ g
  have e : y ≠ x := by rintro rfl; exact g (core F m)
  exact mem_union_right _ (start (mem_inter.mpr ⟨mem_union_left _ (mem_erase.mpr ⟨e,h⟩),
    mem_sdiff.mpr ⟨w h,g⟩⟩))

end Percolation
end Magnets
