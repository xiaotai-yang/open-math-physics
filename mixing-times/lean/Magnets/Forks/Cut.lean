import Magnets.Percolation.Reach

/-! # Deleting sites and stopping a path on its first visit to a set -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace Forks
variable {z w : Site d} {P : Region d}

def away (F : Finset (Edge d)) (Q : Region d) :=
  F.filter fun e => e.1 ∉ Q ∧ e.2 ∉ Q

lemma mem_away : e ∈ away F Q ↔ e ∈ F ∧ e.1 ∉ Q ∧ e.2 ∉ Q := mem_filter

lemma away_sub : away F Q ⊆ F := filter_subset _ _

lemma avoid (h : stepIn F x y) (i : x ∉ Q) (j : y ∉ Q) : stepIn (away F Q) x y :=
  h.imp (fun a => mem_away.mpr ⟨a,i,j⟩) (fun a => mem_away.mpr ⟨a,j,i⟩)

def Attaches (F : Finset (Edge d)) (Q : Region d) (x : Site d) :=
  ∃ y ∈ Q, linked F x y

def Joined (F : Finset (Edge d)) (Q : Region d) :=
  ∀ x ∈ Q, ∀ y ∈ Q, linked (inside F Q) x y

lemma Joined.link (c : Joined F Q) (g : Disjoint Q P)
    (i : Attaches (away F P) Q x) (j : Attaches (away F P) Q y) :
    linked (away F P) x y := by
  obtain ⟨u,a,b⟩ := i
  obtain ⟨v,s,t⟩ := j
  apply (b.trans _).trans (linked_symm t)
  refine linked_mono ?_ (c _ a _ s)
  intro e m
  obtain ⟨k,h⟩ := mem_filter.mp m
  exact mem_away.mpr ⟨k,disjoint_left.mp g (h (left_in _)),disjoint_left.mp g (h (right_in _))⟩

lemma first (h : linked F x y) (k : x ∉ Q) (m : y ∈ Q) :
    ∃ z ∈ Q, ∃ w ∉ Q, stepIn F z w ∧ linked (away F Q) w x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact (k m).elim
  | @head a b e _ ih =>
    by_cases v : b ∈ Q
    · exact ⟨b,v,a,k,step_symm e,.refl⟩
    obtain ⟨z,u,w,j,s,l⟩ := ih v
    exact ⟨z,u,w,j,s,l.tail (avoid (step_symm e) v k)⟩

lemma alternatives (g : Disjoint Q P) (i : x ∉ Q) (j : x ∉ P)
    (h : Attaches F Q x) :
    Attaches (away F P) Q x ∨ Attaches (away F Q) P x := by
  obtain ⟨y,a,b⟩ := h
  obtain ⟨z,u,w,v,s,t⟩ := first b (notMem_union.mpr ⟨i,j⟩) (mem_union_left P a)
  have f {I : Region d} (l : I ⊆ Q ∪ P) (p : z ∉ I) : linked (away F I) x z := by
    apply linked_symm
    exact .head (avoid s p (fun m => v (l m))) (linked_mono (by
      intro e h
      obtain ⟨k,n,r⟩ := mem_away.mp h
      exact mem_away.mpr ⟨k,fun m => n (l m),fun m => r (l m)⟩) t)
  rcases mem_union.mp u with k|k
  · exact .inl ⟨_,k,f subset_union_right (disjoint_left.mp g k)⟩
  exact .inr ⟨_,k,f subset_union_left (disjoint_right.mp g k)⟩

end Forks
end Percolation
end Magnets
