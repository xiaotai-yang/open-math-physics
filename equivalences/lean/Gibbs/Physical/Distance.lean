import Gibbs.Physical.Retained

/-! # Convert distances in cells into distances on the qubit lattice -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Placement
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
namespace Gibbs.Physical
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ} {P : Pruning.Pane}
  {X Y Λ : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
variable {q₀ : Site 2} {o : ℕ}

def center (m : Site 2) := block scale (location m)

lemma centering (m : Site 2) (a : Bool) :
    scale*atAxis (center m) a ≤ m (axis a) ∧
      m (axis a) < scale*atAxis (center m) a+scale := by
  rw [center,Dilation.on_block,at_location]
  exact ⟨Dilation.lower positive _,Dilation.upper positive _⟩

lemma close (i : q₀ ∈ foot c) (v : Near o m q₀) : NearBy (center m) (o+2 : ℤ) c := by
  intro a
  have t := member.mp i a
  have e := v (axis a)
  have u := centering m a
  have l : (o:ℤ) ≤ scale * o := by
    have k := mul_le_mul_of_nonneg_right (show 1 ≤ scale by have := at_least;omega)
      (Int.natCast_nonneg o)
    rwa [one_mul] at k
  have := positive
  constructor <;> apply le_of_mul_le_mul_left _ positive
  · rw [mul_sub,mul_add]
    omega
  rw [mul_add,mul_add]
  omega

lemma confines (i : q₀ ∈ foot c) (v : NearBy (center m) L c)
    (u : scale*(L+4) ≤ (o:ℤ)) : Near o m q₀ := by
  intro j
  obtain ⟨a,rfl⟩ := axis_all j
  have t := member.mp i a
  have e := centering m a
  have b := mul_le_mul_of_nonneg_left (v a).1 positive.le
  have d := mul_le_mul_of_nonneg_left (v a).2 positive.le
  have := positive
  rw [mul_sub] at b
  rw [mul_add] at d u
  omega

def budget : ℕ := (scale*(10*Dilation.factor)).toNat
def radius (o : ℕ) : ℤ := Dilation.factor * (o+2 : ℤ)

lemma budget_large : stride ≤ budget := by
  have := Dilation.factor_large
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ 10*Dilation.factor by omega) positive.le
  rw [mul_one] at h
  change stride ≤ (scale*(10*Dilation.factor)).toNat
  change (stride:ℤ) ≤ _ at h
  omega

lemma covers (h : 0 < o) : scale*(radius o+4) ≤ ((budget * o : ℕ):ℤ) := by
  have j := Dilation.factor_large
  have k : 0 < (o:ℤ) := by omega
  rw [budget,Nat.cast_mul,Int.toNat_of_nonneg (mul_nonneg positive.le (by omega)),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ positive.le
  have t := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ o by omega) Dilation.factor_pos.le
  rw [mul_one] at t
  rw [radius,mul_add,mul_assoc 10]
  omega

end Gibbs.Physical
