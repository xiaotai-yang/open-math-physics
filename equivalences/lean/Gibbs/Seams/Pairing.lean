import Gibbs.Seams.Ends

/-! # Whenever both sides of an internal seam require a label, they read the same bit -/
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

lemma occupies_axis (h : Active n w P.retains) (a : Bool) :
    P.lo a < length (n+1) ∧ 0 < P.hi a := by
  have := plenty
  have u := h.not_past (a,false)
  have v := h.not_past (a,true)
  simp only [Pane.past,Bool.false_eq_true,↓reduceIte,not_le] at u v
  rw [next]
  exact ⟨u.trans_le (mul_le_mul_of_nonneg_left (by unfold N;omega) (len_pos _).le),
    lt_of_le_of_lt (mul_nonneg (len_pos _).le (by omega)) v⟩

lemma other_full (e : Edge) (b : Bool)
    (h : A.needs n (endAt e (!b)) (side e (!b))) :
    (A.crop n (endAt e b)).full (length (n+1)) (side e b) := by
  have y := occupies_axis h.2 e.1
  cases b <;> simp [Pane.full,Plan.crop,Pane.localize,side,endAt,up,mul_sub] at y ⊢ <;> omega

lemma same_read (i : A.Valid n (endAt e b))
    (l : A.needs n (endAt e b) (side e b))
    (r : A.needs n (endAt e (!b)) (side e (!b))) :
    A.value n (endAt e b) (side e b) =
    Words.read (n+1) (tag e) (extract (length (n+1)) A.old e) := by
  have y := i.2.agree l.2 i.1 l.1 (other_full _ _ r)
  rw [tint,Plan.prior,restrict_rim,back_tap] at y
  exact y.symm

lemma joint (h : ∀ b, A.Valid n (endAt e b)) :
    ∃ v, ∀ b, A.request n (endAt e b) (side e b) v := by
  have k : A.needs n (endAt e false) (side e false) → A.needs n (endAt e true) (side e true) →
      A.value n (endAt e false) (side e false) = A.value n (endAt e true) (side e true) :=
    fun i j => (same_read (h false) i j).trans (same_read (h true) j i).symm
  obtain ⟨v,u,y⟩ := common ((tint e false).trans (tint e true).symm) (h false).1 (h true).1 k
  exact ⟨v,fun b => by cases b;exact u;exact y⟩

end Gibbs.Seams
