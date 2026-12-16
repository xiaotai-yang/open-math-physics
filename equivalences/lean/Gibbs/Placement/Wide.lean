import Gibbs.Seams.Join

/-! # At most one transverse cut occurs in a short window -/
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

def Wide (P : Pane) (L : ℤ) := ∀ a, 20*L ≤ P.hi a - P.lo a
def Around (L t x : ℤ) := L*t - 10*L < x ∧ x < L*t + 10*L

lemma Wide.same (k : Wide P L) (m : Around L t x) (j : Around L t r)
    (u : x = P.lo a ∨ x = P.hi a) (v : r = P.lo a ∨ r = P.hi a) : x = r := by
  have := k a
  unfold Around at *
  omega

lemma cuts (j : ¬steady P a l h) :
    ∃ x, (x = P.lo a ∨ x = P.hi a) ∧ l < x ∧ x < h := by
  unfold steady at j
  by_cases m : P.lo a ≤ l ∨ h ≤ P.lo a
  · exact ⟨_,Or.inr rfl,by omega⟩
  · exact ⟨_,Or.inl rfl,by omega⟩

lemma within_ten (p : 0 < L) (d : t-8 ≤ r) (e : r ≤ t+8)
    (i : L*r-L < x) (j : x < L*r+L) : Around L t x := by
  have u := mul_le_mul_of_nonneg_left d p.le
  have v := mul_le_mul_of_nonneg_left e p.le
  rw [mul_sub] at u
  rw [mul_add] at v
  unfold Around
  omega

lemma value_slot (l : length (n+1)*r + length n*digit p i₁ < x)
    (h : x < length (n+1)*r + length n*digit p i₁ + length n) :
    x/length n % N = digit p i₁ := by
  have j := l.le
  rw [next,mul_assoc,← mul_add] at j h
  have v := (Int.ediv_eq_iff_of_pos (len_pos n)).mpr
    (show (N*r+digit p i₁)*length n ≤ x ∧ x < (N*r+digit p i₁)*length n+length n by
      rw [mul_comm];exact ⟨j,h⟩)
  rw [v,reduce _ _ (bound _ _).1 (bound _ _).2]

end Gibbs.Placement
