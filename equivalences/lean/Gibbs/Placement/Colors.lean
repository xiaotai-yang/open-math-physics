import Gibbs.Placement.Wide

/-! # Pick the seam parity whose data slots miss the transverse cut -/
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

def compatible (P : Pane) (n : ℕ) (a : Bool) (t : ℤ) (b : Bool) :=
  ∀ r, t-8 ≤ r → r ≤ t+8 → ∀ i, steady P (!a)
    (length (n+1)*r + length n * digit (a,b) i)
    (length (n+1)*r + length n * digit (a,b) i + length n)

lemma forbidden_cut (h : ¬ compatible P n a t b) :
    ∃ x, Around (length (n+1)) t x ∧ (x = P.lo (!a) ∨ x = P.hi (!a)) ∧
      ∃ i, x/length n % N = digit (a,b) i := by
  unfold compatible at h
  push Not at h
  obtain ⟨r,j,k,i,u⟩ := h
  obtain ⟨x,v,l,d⟩ := cuts u
  refine ⟨x,within_ten (len_pos _) j k ?_ ?_,v,i,value_slot l d⟩
  · have := mul_nonneg (len_pos n).le (bound (a,b) i).1
    have := len_pos (n+1)
    omega
  have s := mul_le_mul_of_nonneg_left (show digit (a,b) i + 1 ≤ N by
    have := bound (a,b) i;omega) (len_pos n).le
  rw [mul_add,mul_one,← next] at s
  omega

theorem parity (k : Wide P (length (n+1))) (a : Bool) (t : ℤ) :
    ∃ b, compatible P n a t b := by
  by_contra! h
  obtain ⟨x,i,t₀,j,v⟩ := forbidden_cut (h false)
  obtain ⟨y,m,t₁,l,r⟩ := forbidden_cut (h true)
  rw [k.same i m t₀ t₁] at v
  have a := slots.indexed (v.symm.trans r)
  exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj a)).1).2

end Gibbs.Placement
