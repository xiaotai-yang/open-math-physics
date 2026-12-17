import Magnets.Percolation.Reach

/-! # Retain only the part of a path up to its first exit -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace ReachOut
variable {z : Site d}

lemma inner (p : x ∈ Q) (q : y ∈ Q) (s : stepIn F x y) : stepIn (inside F Q) x y := by
  rcases s with t|t
  · exact .inl (mem_filter.mpr ⟨t,by simp [ends,insert_subset_iff,p,q]⟩)
  exact .inr (mem_filter.mpr ⟨t,by simp [ends,insert_subset_iff,p,q]⟩)

lemma stop_or (h : linked F x y) (m : x ∈ I) (b : I ⊆ Q)
    (w : ∀ a ∈ I, ∀ z, stepIn F a z → z ∈ Q) :
    (y ∈ I ∧ linked (inside F Q) x y) ∨
      ∃ z ∉ I, linked (inside F Q) x z := by
  induction h with
  | refl => exact .inl ⟨m,.refl⟩
  | @tail i j _ s ih =>
    rcases ih with ⟨k,l⟩|h
    · have e := l.tail (inner (b k) (w i k j s) s)
      by_cases n : j ∈ I
      · exact .inl ⟨n,e⟩
      exact .inr ⟨j,n,e⟩
    exact .inr h

lemma near_step (f : F ⊆ axial Λ) (s : stepIn F x y) : Near 1 x y := by
  rcases s with a|a
  · exact axial_short _ _ (f a)
  exact (axial_short _ _ (f a)).symm

def Long (x : Site d) (r : ℕ) (F : Finset (Edge d)) :=
  ∃ y, linked F x y ∧ ¬ Near r x y

lemma long_mono (h : n ≤ r) (a : Long x r F) : Long x n F := by
  obtain ⟨y,l,r⟩ := a
  exact ⟨y,l,fun n => r (n.mono h)⟩

lemma short_arm (m : F ⊆ axial Λ) (x : Site d) (r : ℕ) :
    Long x r F ↔ Long x r (F ∩ axial (ball x (r+1))) := by
  have i : ball x r ⊆ ball x (r+1) := fun _ l =>
    mem_ball.mpr ((mem_ball.mp l).mono (Nat.le_succ _))
  constructor
  · rintro ⟨y,k,v⟩
    have h := stop_or k (mem_ball.mpr (near_self _ _)) i
      (fun _ a _ z => mem_ball.mpr ((mem_ball.mp a).trans (near_step m z)))
    obtain ⟨z,u,l⟩ := h.resolve_left fun c => v (mem_ball.mp c.1)
    refine ⟨z,linked_mono ?_ l,fun v => u (mem_ball.mpr v)⟩
    intro e p
    have t := inside_ok _ p
    exact mem_inter.mpr ⟨inside_sub p,mem_axial.mpr
      ⟨⟨t (left_in _),t (right_in _)⟩,(mem_axial.mp (m (inside_sub p))).2⟩⟩
  rintro ⟨y,k,v⟩
  exact ⟨y,linked_mono inter_subset_left k,v⟩

end ReachOut
end Percolation
end Magnets
