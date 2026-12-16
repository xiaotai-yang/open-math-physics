import Gibbs.Insertion.Size

/-! # Adding arbitrary sites and increasing the radius of the support -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}

lemma size_add (Λ X Y : Region d) (s : ℕ) :
    size Λ (X ∪ Y) s ≤ size Λ X s + Y.card := by
  rw [show size Λ X s + Y.card = 1 + (size Λ X s - 1 + Y.card) by ring]
  apply size_bound
  intro r i
  have t : hood Λ (X ∪ Y) r ⊆ hood Λ X r ∪ hood Λ Y r := by
    intro z hz
    obtain ⟨p,x,h,g⟩ := mem_hood.mp hz
    rcases mem_union.mp h with hx|hy
    · exact mem_union_left _ (mem_hood.mpr ⟨p,x,hx,g⟩)
    · exact mem_union_right _ (mem_hood.mpr ⟨p,x,hy,g⟩)
  have b := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card t).trans (card_union_le _ _))
  rw [Nat.cast_add] at b
  rw [add_mul]
  exact b.trans (add_le_add (vol_cost _ _ _ i) (vol_hood _ _ _))

lemma size_hood (Λ X : Region d) {b : ℝ} (k : 0 ≤ b) (p : (h:ℝ) ≤ b*s) :
    size Λ (hood Λ X h) s ≤ (1+b)^d * size Λ X s := by
  have u : 1 ≤ (1+b)^d := one_le_pow₀ (by linarith)
  refine le_trans (size_bound (a := (size Λ X s - 1)*(1+b)^d) ?_) (by nlinarith)
  intro r t
  have y : vol d (h+r) ≤ (1+b)^d * vol d r := by
    unfold vol
    rw [←mul_pow,Nat.cast_add]
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t : (s:ℝ) ≤ r) k]
  have l := double_hood (I := X) (Λ := Λ) (le_refl (h+r))
  apply (Nat.cast_le.mpr (card_le_card l)).trans
  rw [mul_assoc]
  exact (vol_cost Λ X s (by omega : s ≤ h+r)).trans
    (mul_le_mul_of_nonneg_left y (sub_nonneg.mpr (size_one _ _ _)))

end Gibbs.Insertion

