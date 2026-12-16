import Gibbs.Seams.Pairing

/-! # Raw positions on either lip of a seam -/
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

def lip (L : ℤ) (e : Edge) (b : Bool) (x : ℤ) :=
  tile L (endAt e b) (face L (side e b) x)

lemma lip_formula (L : ℤ) (e : Edge) (b : Bool) (x : ℤ) :
    lip L e b x = point e.1 (L*e.2.2-up b) (L*e.2.1+x) := by
  rcases e with ⟨a,r,t⟩
  cases a <;> cases b <;> simp [lip,point,tile,endAt,face,side,wall,up,mul_sub]

lemma lip_at (L : ℤ) (c : Pt) (p : Dir) (x : ℤ) :
    lip L (tap c p) p.2 x = tile L c (face L p x) := by rw [lip,back_end,back_side]

def trim (A : Plan) (n : ℕ) (e : Edge) : Tape := fun x =>
  if ∃ b, A.box.retains (lip (length (n+1)) e b x) then extract (length (n+1)) A.old e x else 0

lemma kept {b : Bool} (h : A.box.retains (lip (length (n+1)) e b x)) :
    trim A n e x = extract (length (n+1)) A.old e x := if_pos ⟨b,h⟩

def exposedSlot (n : ℕ) (P : Pane) (e : Edge) (b : Bool) (i : Index) :=
  Occupies n (viewAt (length n) (face N (side e b) (digit (tag e) i))
    (P.localize (length (n+1)) (endAt e b)).retains)

def deletedSlot (n : ℕ) (P : Pane) (e : Edge) (i : Index) :=
  ∀ b x, 0 ≤ x → x < length n →
    ¬P.retains (lip (length (n+1)) e b (length n*digit (tag e) i+x))

lemma slot_keep {u : Index} (h : exposedSlot n A.box e b u) :
    On (length n) (batch n (tag e) (trim A n e) u)
      (batch n (tag e) (extract (length (n+1)) A.old e) u) := by
  intro x l r
  apply kept (b := b)
  have t := h _ (face_in (len_pos _) l r (side e b))
  rw [lip,next,face_tile]
  rw [viewAt,Pane.local_clip,viewAt,next] at t
  exact t

lemma slot_drop {u : Index} (h : deletedSlot n A.box e u) :
    On (length n) (batch n (tag e) (trim A n e) u) 0 := by
  intro x l r
  exact if_neg (by rintro ⟨b,i⟩; exact h b x l r i)

end Gibbs.Seams
