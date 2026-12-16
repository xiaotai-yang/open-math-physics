import Gibbs.Weight.Volume

/-! # An off-diagonal weight survives composition and motion of a center -/
noncomputable section
open Real Finset
namespace Gibbs.Weight
open Direct
variable {d n m r p q k s : ℕ} {x y z : Site d} {Λ I : Region d}
  {a b c C δ ε : ℝ}


def need (d p q : ℕ) := p+(q+step d)

lemma drops (d p q : ℕ) (x y : Site d) : w (need d p q) x y ≤ w (step d) x y :=
  w_le (by unfold need;omega) _ _

lemma transfer (d p q : ℕ) (x y z : Site d) :
    w (need d p q) x y * (w q y z * width x y ^ p) ≤
      w q x z * w (step d) x y := by
  rw [mul_comm (w q y z),←mul_assoc,need,cancel,w_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (w_mul q x y z) (w_pos _ _ _).le

lemma products (Λ : Region d) (x z : Site d) (p q : ℕ) (h : 0 ≤ a) (g : 0 ≤ b) :
    (∑ y : Λ, 3*(a*w (need d p q) x y.val) *
      ((b*w q y.val z)*width x y.val^p)) ≤
      (3*a*b*budget d)*w q x z := by
  calc
    _ ≤ ∑ y : Λ, (3*a*b*w q x z) * w (step d) x y.val := by
      apply sum_le_sum
      intro y _
      have u := mul_le_mul_of_nonneg_left (transfer d p q x y.val z) (by positivity : 0 ≤ 3*a*b)
      linarith only [u]
    _ ≤ _ := by
      rw [←mul_sum,mul_right_comm (3*a*b) (budget d)]
      have := w_pos q x z
      exact mul_le_mul_of_nonneg_left (row Λ x) (by positivity)

end Gibbs.Weight
