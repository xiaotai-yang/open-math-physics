import Gibbs.Feedback.Finite

/-! # Uniform inverse with spatial decay from a finite descent -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Feedback
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {B C : Kernel Λ (D.V Λ)}


lemma improve (h : Control D Λ p (need d p q) a B) (v : 0 ≤ a)
    (g : 3*a*Weight.budget d ≤ 1/2) (e : C = diag Λ (D.V Λ) + mul B C)
    (l : 0 ≤ b) (k : Control D Λ p q b C) :
    Control D Λ p q (3^q+b/2) C := by
  have t := mul_le_mul_of_nonneg_right g l
  rw [e]
  exact mono (add (diagonal D Λ p q) (product h k v l))
    (add_le_add_right (by linarith only [t]) _)

lemma descend (h : Control D Λ p (need d p q) a B) (v : 0 ≤ a)
    (g : 3*a*Weight.budget d ≤ 1/2) (e : C = diag Λ (D.V Λ) + mul B C)
    (n : ℕ) (k : Control D Λ p q ((3+(n:ℝ))*3^q) C) :
    Control D Λ p q (3*3^q) C := by
  induction n with
  | zero => simpa using k
  | succ n ih =>
    apply ih
    apply mono (improve h v g e (by positivity) k)
    rw [Nat.cast_succ]
    linarith only [show 0 ≤ (n:ℝ)*3^q by positivity]

theorem inverse (h : Control D Λ p (need d p q) a B) (v : 0 ≤ a)
    (g : 3*a*Weight.budget d ≤ 1/2) :
    ∃ C : Kernel Λ (D.V Λ), Control D Λ p q (3*3^q) C ∧
      ∀ Y : Λ → Op (D.V Λ), action C (stepMap B Y) = Y := by
  obtain ⟨C,e,t⟩ := solve (unique h v g)
  obtain ⟨b,l⟩ := finite C p q
  obtain ⟨n,r⟩ := exists_nat_gt (b/3^q)
  refine ⟨C,descend h v g e n (mono l ?_),t⟩
  exact (div_le_iff₀ (by positivity)).mp (r.le.trans (le_add_of_nonneg_left (by norm_num)))

end Gibbs.Feedback
