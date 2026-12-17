import Magnets.Hull.Entries

/-!
# A weak patch swap lies in the two-copy cone

The allowable interval can shrink with patch size. Its width is independent
of the surrounding volume, and patch size is fixed before choosing separation.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

def unitOp (l : S ⊆ Λ) (x y : Bits S) := localOp l (Matrix.single x y 1)
def crossOp (l : S ⊆ Λ) (x y : Bits S) := unitOp l x y ⊗ₖ unitOp l y x
def swapOp (l : S ⊆ Λ) := ∑ x, ∑ y, crossOp l x y

def width (δ : ℝ) (n : ℕ) := (min δ 1)^n*(min δ 1)^n / (2:ℝ)^n / (2:ℝ)^n

lemma width_pos (p : 0 < δ) (n : ℕ) : 0 < width δ n := by unfold width;positivity

lemma width_mono (p : 0 < δ) {m : ℕ} (h : m ≤ n) : width δ n ≤ width δ m := by
  have l : 0 ≤ min δ 1 := le_min p.le zero_le_one
  have y := pow_le_pow_of_le_one l (min_le_right δ 1) h
  have z := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
  unfold width
  exact div_le_div₀ (by positivity) (div_le_div₀ (by positivity)
    (mul_le_mul y y (by positivity) (by positivity)) (by positivity) z) (by positivity) z

lemma allow_swap (g : Signs s) (p : 0 < δ) (l : S ⊆ Λ) (m : S.card ≤ n) :
    Allows (Two s δ S) (width δ n) (swapOp l) := by
  have y := patch_unit g (lt_min p zero_lt_one) (min_le_left δ 1) (min_le_right δ 1) l
  have z (x y' : Bits S) : Allows (Two s δ S)
      ((min δ 1)^S.card*(min δ 1)^S.card) (crossOp l x y') :=
    Allows.tensor (fun _ _ i j => Two.tensor i j) (y x y') (y y' x) (by positivity)
  have u := Allows.sum _ (fun x => Allows.sum _ (z x))
  rw [card_bits,Nat.cast_pow,Nat.cast_ofNat] at u
  exact u.weaken (width_mono p m)

end Magnets.Lee.Flow
