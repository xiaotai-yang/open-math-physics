import Gibbs.Physical.Footprint

/-! # All retained cells lie in the array, even with an extra layer of spins -/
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

def width (k : ℕ) : ℕ := (scale * length k).toNat
def square (k : ℕ) : Region 2 := cube 0 (width k)
def padded (k : ℕ) : Region 2 := cube (fun _ => -1) (width k + 2)
def grid (k : ℕ) := Ico 0 (length k) ×ˢ Ico 0 (length k)

lemma in_grid : c ∈ grid k ↔ Rect 0 (length k) c := by
  simp only [grid,mem_product,mem_Ico,Rect,and_assoc]

lemma width_eq (k : ℕ) : (width k:ℤ) = scale * length k :=
  Int.toNat_of_nonneg (mul_nonneg positive.le (len_pos _).le)

lemma inner (k : ℕ) : square k ⊆ padded k := by
  intro x i
  rw [square,mem_cube] at i
  refine mem_cube.mpr fun a => ?_
  have t := i a
  simp only [Pi.zero_apply] at t
  omega

lemma bounded (j : c ∈ grid k) : foot c ⊆ square k := by
  apply foot_sub.mpr
  intro a
  have t := (in_grid.mp j).axis a
  have h := mul_le_mul_of_nonneg_left (show atAxis c a + 1 ≤ length k by omega) positive.le
  rw [mul_add,mul_one] at h
  rw [width_eq,Pi.zero_apply,zero_add]
  exact ⟨mul_nonneg positive.le t.1,h⟩

lemma limits_of (u : foot c ⊆ padded k) (a : Bool) :
    0 ≤ atAxis c a ∧ atAxis c a < length k := by
  have i := foot_sub.mp u a
  simp only [Nat.cast_add,Nat.cast_ofNat,width_eq] at i
  have v := at_least
  constructor
  · by_contra! h
    have y := mul_le_mul_of_nonneg_left (show atAxis c a ≤ -1 by omega) positive.le
    rw [mul_neg_one] at y
    omega
  by_contra! h
  have := mul_le_mul_of_nonneg_left h positive.le
  omega

lemma original (u : foot c ⊆ padded k) : c ∈ grid k :=
  in_grid.mpr ⟨(limits_of u false).1,(limits_of u false).2,limits_of u true⟩

end Gibbs.Physical
