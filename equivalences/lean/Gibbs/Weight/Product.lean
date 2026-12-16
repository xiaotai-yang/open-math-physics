import Gibbs.Weight.Range

/-! # Weight products and changes of center -/
noncomputable section
open Real Finset
namespace Gibbs.Weight
open Direct
variable {d n m r p q k s : ℕ} {x y z : Site d} {Λ I : Region d}
  {a b c C δ ε : ℝ}


lemma w_pos (p : ℕ) (x y : Site d) : 0 < w p x y := inv_pos.mpr (pow_pos (pos x y) _)

lemma w_one (p : ℕ) (x y : Site d) : w p x y ≤ 1 := by
  have h : 1 ≤ width x y := le_trans (by norm_num) (three x y)
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

lemma self (p : ℕ) (x : Site d) : w p x x = ((3:ℝ)^p)⁻¹ := by simp [w,width,same]
lemma flip (p : ℕ) (x y : Site d) : w p x y = w p y x := by rw [w,w,width,width,symm x y]

lemma w_add (p q : ℕ) (x y : Site d) : w (p+q) x y = w p x y * w q x y := by
  rw [w,w,w,pow_add,mul_inv]

lemma cancel (p q : ℕ) (x y : Site d) :
    w (p+q) x y * width x y ^ p = w q x y := by
  rw [w_add,mul_right_comm,w,inv_mul_cancel₀ (pow_pos (pos x y) p).ne',one_mul]

lemma w_mul (p : ℕ) (x y z : Site d) : w p x y * w p y z ≤ w p x z := by
  rw [w,w,w,←mul_inv,←mul_pow]
  exact inv_anti₀ (pow_pos (pos x z) p) (pow_le_pow_left₀ (pos x z).le (mult x y z) p)

lemma w_le (l : p ≤ q) (x y : Site d) : w q x y ≤ w p x y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [w_add]
  exact mul_le_of_le_one_right (w_pos _ _ _).le (w_one _ _ _)

lemma window (h : Near n x y) (p : ℕ) :
    1 ≤ ((n+3:ℕ):ℝ)^p * w p x y := by
  rw [w,←div_eq_mul_inv,one_le_div (pow_pos (pos _ _) _)]
  exact pow_le_pow_left₀ (pos _ _).le (Nat.cast_le.mpr (Nat.add_le_add_right (short h) _)) _

end Gibbs.Weight
