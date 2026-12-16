import Gibbs.Seams.Retain

/-! # Validity of the old seam away from changes in the retained intervals -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
namespace Gibbs.Seams
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}
variable {A : Plan}

def steady (P : Pane) (a : Bool) (l h : ℤ) :=
  (P.lo a ≤ l ∨ h ≤ P.lo a) ∧ (P.hi a ≤ l ∨ h ≤ P.hi a)

lemma steady.moves {l h : ℤ} (d : steady P a l h) (i : P.within a x)
    (o : l ≤ x) (s : x < h) (u : l ≤ r) (v : r < h) : P.within a r := by
  unfold steady at d
  unfold Pane.within at *
  omega

def straight (L : ℤ) (P : Pane) (e : Edge) :=
  steady P e.1 (L*e.2.2-L) (L*e.2.2+L)

def aligned (n : ℕ) (P : Pane) (e : Edge) :=
  ∀ i, steady P (!e.1)
    (length (n+1)*e.2.1 + length n * digit (tag e) i)
    (length (n+1)*e.2.1 + length n * digit (tag e) i + length n)

lemma straight.full (j : straight (length (n+1)) P e)
    (h : Active n w (P.localize (length (n+1)) (endAt e b)).retains) :
    clear n P e b := by
  have r := occupies_axis h e.1
  have u := len_pos (n+1)
  unfold straight steady at j
  cases b <;> simp [clear,Pane.localize,Pane.full,side,endAt,up,mul_sub] at r ⊢ <;> omega

lemma straight.move (j : straight L P e) (l : 0 < L) {b₀ : Bool}
    (i : P.retains (lip L e b₀ x))
    (v : 0 ≤ t) (k : t < L) (b : Bool) :
    P.within e.1 (L*atAxis (endAt e b) e.1 + t) := by
  have y := i e.1
  rw [lip_formula,first] at y
  have z := highlow b₀
  rw [endAt,first,mul_sub]
  exact steady.moves j y (by omega) (by omega)
    (by cases b <;> simp [up] <;> omega) (by cases b <;> simp [up] <;> omega)

end Gibbs.Seams
