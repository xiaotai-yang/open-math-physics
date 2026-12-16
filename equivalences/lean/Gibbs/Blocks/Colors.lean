import Gibbs.Blocks.Integer

/-! # Alternating intervals and the clearance lost at a mark -/
noncomputable section
open Finset
namespace Gibbs.Blocks

variable {s r k : ℕ} {x y z : ℤ} {m : Finset ℤ}

def far (m : Finset ℤ) (r : ℕ) (x : ℤ) := ∀ y ∈ m, ¬ close r x y

def early (m : Finset ℤ) (s : ℕ) (x : ℤ) :=
  slot s x % 2 = 0 ∧ far m (300*s) (edge s x)

def late (m : Finset ℤ) (s : ℕ) (x : ℤ) :=
  slot s x % 2 ≠ 0 ∧ far m (400*s) (edge s x)

def leave (m : Finset ℤ) (s : ℕ) (x : ℤ) := ¬early m s x ∧ ¬late m s x

lemma same_color (h : 0 < s) (a : close (17*s) x y)
    (b : (slot s x % 2 = 0) ↔ (slot s y % 2 = 0)) :
    slot s x = slot s y := by
  obtain ⟨u,v⟩ := nearby h a
  omega

lemma clear_point (h : 0 < s) (a : early m s x ∨ late m s x) : far m (100*s) x := by
  have e := between h x
  intro y l t
  unfold close at t
  rcases a with a|a
  · exact a.2 y l (by unfold close; omega)
  exact a.2 y l (by unfold close; omega)

lemma near_mark (h : 0 < s) (a : leave m s x) : ∃ z ∈ m, close (500*s) x z := by
  have v : ¬ far m (400*s) (edge s x) := by
    intro b
    by_cases w : slot s x % 2 = 0
    · exact a.1 ⟨w,fun y u n => b y u (n.mono (by omega))⟩
    exact a.2 ⟨w,b⟩
  unfold far at v
  push Not at v
  obtain ⟨z,l,t⟩ := v
  have e := between h x
  exact ⟨z,l,by unfold close at *; omega⟩

lemma late_away (h : 0 < s) (a : late m s x) (b : leave m s y) :
    ¬close (17*s) x y := by
  intro v
  by_cases w : slot s y % 2 = 0
  · apply b.1
    refine ⟨w,fun z l t => a.2 z l ?_⟩
    exact ((near_edge h v).trans t).mono (by omega)
  have e := same_color h v (iff_of_false a.1 w)
  exact b.2 ⟨w,by rw [edge,←e]; exact a.2⟩

end Gibbs.Blocks
