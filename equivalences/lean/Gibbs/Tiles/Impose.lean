import Gibbs.Tiles.Request

/-! # Complete a collection of internal words by imposing the four outer tapes -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}

def Outer (L : ℤ) (e : Edge) := e.2.2 = 0 ∨ e.2.2 = L

def inject (L : ℤ) (T : Dir → Tape) (f : Canvas) : Canvas := fun e =>
  if Outer L e then T (e.1,decide (e.2.2 = L)) e.2.1 else f e

def patch (n : ℕ) (T : Dir → Tape) (K : Edge → Tape) : Edge → Tape := fun e =>
  if Outer N e then piece n (T (e.1,decide (e.2.2 = N))) e.2.1 else K e

lemma inject_rim (l : 0 < L) (T : Dir → Tape) (f : Canvas) (p : Dir) (x : ℤ) :
    inject L T f (rim L p x) = T p x := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [inject,Outer,rim,l.ne]

lemma patch_rim (n : ℕ) (T : Dir → Tape) (K : Edge → Tape) (p : Dir) (x : ℤ) :
    patch n T K (rim N p x) = piece n (T p) x := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [patch,Outer,rim,large.ne]

lemma rim_of_outer (i : Rect 0 L c) (h : Outer L (tap c p)) :
    c = face L p (cross c p.1) := by
  rw [face,← pair p.1 c] -- simplify the cross coordinate again
  rw [second]
  have a := i.axis p.1
  congr 1
  unfold Outer tap at h
  cases r : p.2 <;> simp [r,up,wall] at h ⊢ <;> omega

lemma is_rim (i : Rect 0 L c) (h : Outer L (tap c p)) :
    tap c p = rim L p (cross c p.1) := by
  conv => lhs;rw [rim_of_outer i h]
  exact to_face _ _ _

lemma imposed (n : ℕ) (T : Dir → Tape) (K : Edge → Tape) (F : Pt → Canvas) :
    Exact (n+1) T (sew (length n) (patch n T K) F) := by
  intro p x h j
  let u := length n
  have a := Int.emod_nonneg x (len_pos n).ne'
  have b := Int.emod_lt_of_pos x (len_pos n)
  have t := seam (patch n T K) F (rim N p (x / u)) _ a b
  rw [extract,line_rim,patch_rim,piece,Int.mul_ediv_add_emod] at t
  rw [border,next]
  exact t

end Gibbs.Tiles
