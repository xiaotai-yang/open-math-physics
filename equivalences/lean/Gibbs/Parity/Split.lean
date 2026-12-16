import Gibbs.Parity.Code

/-! # A fiber-preserving exchange that keeps both local readings -/
noncomputable section
open Finset
open scoped Classical symmDiff
namespace Gibbs.Parity
variable {d : ℕ} {Λ X Y U V A B C : Region d} {L : Code Λ} {s t v w : Bits Λ}
local infixl:64 " ⊻ " => combine

/-- A part of the syndrome can be realized with zero on X and the whole reading on Y. -/
def Split (L : Code Λ) (B X Y : Region d) (s : Bits Λ) :=
  ∃ t, L.read t = B ∧ Match X t (zeros Λ) ∧ Match Y t s

lemma peel_right (i : Disjoint A B) : (A ∪ B) ∆ B = A := by
  rw [union_comm,← show B ∆ A = B ∪ A from i.symm.symmDiff_eq_sup]
  rw [symmDiff_comm B A, symmDiff_assoc, symmDiff_self,symmDiff_bot]

lemma add_parts (i : Disjoint A B) : A ∆ B = A ∪ B := i.symmDiff_eq_sup

lemma Split.flip (q : Split L B X Y s) (g : L.read s = A ∪ B) (i : Disjoint A B) :
    Split L A Y X s := by
  obtain ⟨t,e,p,h⟩ := q
  refine ⟨s ⊻ t,?_,h.symm.diff,fun j u => ?_⟩
  · rw [L.plus,g,e,peel_right i]
  · simp [p _ u]

def CanSplit (L : Code Λ) (A B X Y : Region d) :=
  ∀ s, L.read s = A ∪ B → Split L B X Y s

lemma CanSplit.flip (q : CanSplit L A B X Y) (i : Disjoint A B) :
    CanSplit L B A Y X := by
  intro s g
  rw [union_comm] at g
  exact (q s g).flip g i

lemma CanSplit.shrink (q : CanSplit L A B X Y) (u : U ⊆ X) (v : V ⊆ Y) :
    CanSplit L A B U V := by
  intro s g
  obtain ⟨t,e,p,h⟩ := q s g
  exact ⟨t,e,p.shrink u,h.shrink v⟩

def adjust (f : Bits Λ → Bits Λ) (p : Bits Λ × Bits Λ) :=
  (p.1 ⊻ f (p.1 ⊻ p.2),p.2 ⊻ f (p.1 ⊻ p.2))

@[simp] lemma undo (f : Bits Λ → Bits Λ) (p : Bits Λ × Bits Λ) :
    adjust f (adjust f p) = p := by simp [adjust]

structure Choice (L : Code Λ) (A B X Y : Region d) (f : Bits Λ → Bits Λ) : Prop where
  cut : ∀ s, L.read s = A ∪ B →
    L.read (f s) = B ∧ Match X (f s) (zeros Λ) ∧ Match Y (f s) s

lemma CanSplit.choice (h : CanSplit L A B X Y) : ∃ f, Choice L A B X Y f := by
  unfold CanSplit Split at h
  choose! f a b c using h
  exact ⟨f,⟨fun s i => ⟨a s i,b s i,c s i⟩⟩⟩


end Gibbs.Parity
