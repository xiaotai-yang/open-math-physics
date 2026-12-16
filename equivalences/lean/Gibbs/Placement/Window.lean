import Gibbs.Placement.Range

/-! # A short enclosing rectangle with admissible edges -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
open Gibbs.Seams
namespace Gibbs.Placement
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}
variable {A : Plan}
variable {H : Clip}
variable {l h r₀ t₀ : ℤ} {i₁ i₂ : Index}
variable {J : Pane}

def NearBy (z : Pt) (r : ℤ) (c : Pt) :=
  ∀ a, atAxis z a-r ≤ atAxis c a ∧ atAxis c a ≤ atAxis z a+r

lemma step_close (c : Pt) (p : Dir) : NearBy c 1 (neighbor c p) := by
  intro a
  unfold neighbor
  rcases Bool.eq_or_eq_not a p.1 with rfl|rfl
  · rw [first]
    unfold step;split <;> omega
  change _ ≤ cross (point p.1 _ _) p.1 ∧ cross (point p.1 _ _) p.1 ≤ _
  rw [second]
  unfold cross
  omega

lemma NearBy.add (a : NearBy c r d) (b : NearBy d t z) : NearBy c (r+t) z := by
  intro i
  have := a i
  have := b i
  omega

lemma NearBy.symm (a : NearBy c r d) : NearBy d r c := by
  intro i
  have := a i
  omega

lemma NearBy.more (a : NearBy c r d) (o : r ≤ t) : NearBy c t d := by
  intro i
  have := a i
  omega

structure Window (P : Pane) (n : ℕ) (z : Pt) (J : Pane) : Prop where
  low : ∀ a, atAxis z a-7 ≤ J.lo a ∧ J.lo a ≤ atAxis z a-4 ∧ lineOK P n z a (J.lo a)
  high : ∀ a, atAxis z a+4 ≤ J.hi a ∧ J.hi a ≤ atAxis z a+7 ∧ lineOK P n z a (J.hi a)

theorem enclose (k : Wide P (length (n+1))) (c : Pt) : ∃ J, Window P n c J := by
  choose l h using fun a => place k c a (x := atAxis c a-7) le_rfl (by omega)
  choose r v using fun a => place k c a (x := atAxis c a+4) (by omega) le_rfl
  exact ⟨⟨l,r⟩,fun a => ⟨(h a).1,by dsimp;have := (h a).2.1;omega,(h a).2.2⟩,
    fun a => ⟨(v a).1,by dsimp;have := (v a).2.1;omega,(v a).2.2⟩⟩

lemma Window.around (w : Window P n z J) (i : J.retains c) : NearBy z 7 c := by
  intro a
  exact ⟨(w.low a).1.trans (i a).1,(i a).2.le.trans (w.high a).2.1⟩

lemma Window.contains (w : Window P n z J) (i : NearBy z 3 c) : J.retains c := by
  intro a
  have := (w.low a).2.1
  have := (w.high a).1
  have := i a
  unfold Pane.within
  omega

end Gibbs.Placement
