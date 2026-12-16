import Gibbs.Pruning.Guard

/-! # Choose an incoming word once per internal edge -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
namespace Gibbs.Pruning
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}

def Pass (n : ℕ) (w : Style) (Q : Clip) (e : Edge) (v : Tape) :=
  ∀ s, guard s → Released n w Q (fromSide s) → entry w s = e → Accept n w Q s v

lemma Pass.zero (n : ℕ) (w : Style) (Q : Clip) (e : Edge) :
    Pass n w Q e 0 := fun _ _ _ _ => accept_zero ..

lemma choose_tape (n : ℕ) (w : Style) (Q : Clip) (e : Edge) (a : 𝔹) :
    ∃ v, Word n (tag e) v a ∧ Pass n w Q e v ∧ (a = 0 → v = 0) := by
  rcases binary a with rfl|rfl
  · exact ⟨0,Word.zero _ _,Pass.zero _ _ _ _,fun _ => rfl⟩
  by_cases h : ∃ s, guard s ∧ Released n w Q (fromSide s) ∧ entry w s = e
  · obtain ⟨s,i,j,rfl⟩ := h
    obtain ⟨v,m,t⟩ := j s i rfl
    refine ⟨v,m,fun u _ _ d => ?_,by simp⟩
    exact (entry_injective _ d).symm ▸ t
  exact ⟨_,regular_word _ _ _,fun u a b c => (h ⟨u,a,b,c⟩).elim,by simp⟩

structure Internal (n : ℕ) (w : Style) (Q : Clip) (g : Gate) (f : Canvas) (K : Edge → Tape) : Prop where
  send : Sends n K f w g
  pass : ∀ e, Pass n w Q e (K e)
  off : ∀ e, (Connected w g e → f e = 0) → K e = 0

theorem select (n : ℕ) (w : Style) (Q : Clip) (g : Gate) (f : Canvas) :
    ∃ K, Internal n w Q g f K := by
  have y (e : Edge) := choose_tape n w Q e (if Connected w g e then f e else 0)
  choose K a b c using y
  exact ⟨K,fun e i => by simpa only [if_pos i] using a e,b,fun e k =>
    c e (by split;exact k ‹_›;rfl)⟩

end Gibbs.Pruning
