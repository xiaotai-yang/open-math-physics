import Gibbs.Feedback.Algebra

/-! # Off-diagonal decay with arbitrary spatial moments -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Feedback
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {B C : Kernel Λ (D.V Λ)}


def Control (D : Layout d) (Λ : Region d) (p q : ℕ) (a : ℝ) (B : Kernel Λ (D.V Λ)) :=
  ∀ i j : Λ, Tiny D i.val p (a*w q i.val j.val) (B i j)

lemma mono (h : Control D Λ p q a B) (g : a ≤ b) : Control D Λ p q b B :=
  fun i j => Moment.mono (h i j) (mul_le_mul_of_nonneg_right g (w_pos _ _ _).le)

lemma add (h : Control D Λ p q a B) (g : Control D Λ p q b C) :
    Control D Λ p q (a+b) (B+C) := by
  intro i j
  rw [add_mul]
  exact Moment.add (h i j) (g i j)

theorem product (h : Control D Λ p (need d p q) a B) (g : Control D Λ p q b C)
    (v : 0 ≤ a) (l : 0 ≤ b) : Control D Λ p q (3*a*b*Weight.budget d) (mul B C) := by
  intro i j
  exact Moment.mono (Moment.sum (X:=univ) fun k _ =>
    Moment.product (h i k) (Moment.move (g k j) (Weight.near i.val k.val)))
      (products Λ i.val j.val p q v l)

lemma diagonal (D : Layout d) (Λ : Region d) (p q : ℕ) :
    Control D Λ p q (3^q) (diag Λ (D.V Λ)) := by
  intro i j
  unfold diag
  split
  · subst j
    rw [Weight.self,mul_inv_cancel₀ (by positivity)]
    exact ⟨by rw [norm_one],fun _ _ => ⟨1,⟨1,map_one _⟩,by simp⟩⟩
  exact Moment.mono (Moment.zero _ _ _ _) (mul_nonneg (by positivity) (w_pos _ _ _).le)

end Gibbs.Feedback
