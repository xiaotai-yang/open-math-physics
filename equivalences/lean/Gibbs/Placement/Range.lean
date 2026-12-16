import Gibbs.Placement.Colors

/-! # Two candidate seam lines of the desired parity suffice -/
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

lemma normals (s : 0 < L) (k : Wide P L) (a : Bool)
    (l : t-8 ≤ x) (u : x+2 ≤ t+8) :
    steady P a (L*x-L) (L*x+L) ∨ steady P a (L*(x+2)-L) (L*(x+2)+L) := by
  by_contra! h
  obtain ⟨m,v,i,j⟩ := cuts h.1
  obtain ⟨r,w,d,e⟩ := cuts h.2
  have y := k.same (within_ten s l (by omega) i j)
    (within_ten s (by omega) u d e) v w
  rw [mul_add] at d
  omega

lemma adjust (b : Bool) (x : ℤ) : ∃ y : ℤ, x ≤ y ∧ y ≤ x+1 ∧ decide (y%2=1) = b := by
  cases b
  · by_cases h : x%2=1
    · exact ⟨x+1,by simp;omega⟩
    · exact ⟨x,by simp [h]⟩
  by_cases h : x%2=1
  · exact ⟨x,by simp [h]⟩
  · exact ⟨x+1,by simp;omega⟩

def lineOK (P : Pane) (n : ℕ) (c : Pt) (a : Bool) (x : ℤ) :=
  steady P a (length (n+1)*x-length (n+1)) (length (n+1)*x+length (n+1)) ∧
  compatible P n a (cross c a) (decide (x%2 = 1))

lemma place (k : Wide P (length (n+1))) (c : Pt) (a : Bool)
    (l : atAxis c a-7 ≤ x) (h : x ≤ atAxis c a+4) :
    ∃ r, x ≤ r ∧ r ≤ x+3 ∧ lineOK P n c a r := by
  obtain ⟨b,o⟩ := parity k a (cross c a)
  obtain ⟨y,i,j,m⟩ := adjust b x
  rcases normals (len_pos _) k a (t := atAxis c a) (x := y) (by omega) (by omega) with v|v
  · exact ⟨y,i,by omega,v,by rw [m];exact o⟩
  have e : (y+2)%2 = y%2 := by omega
  exact ⟨y+2,by omega,by omega,v,by simp only [e,m];exact o⟩

end Gibbs.Placement
