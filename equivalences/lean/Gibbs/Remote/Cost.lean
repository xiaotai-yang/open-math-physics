import Gibbs.Remote.Exterior
import Gibbs.Analysis.Absorb

/-! # Uniform window and recovery errors with polynomially many crossing terms -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma root_exp (v r : ℝ) :
    sqrt (exp (-v*r)) = exp (-(v/2)*r) := by
  rw [Real.sqrt_eq_rpow,← Real.exp_mul]
  congr 1
  ring

lemma window_decay (d R : ℕ) (p : 0 ≤ J) (a : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ s r : ℕ, s ≤ r → ∀ n : ℕ, n ≤ (2*(a*s)+1)^d →
      ∀ x : ℝ, x ≤ J*n →
        windowConstant d R J * (1+x) * exp (-windowRate d R J*r) ≤ K*exp (-c*s) := by
  let C := windowConstant d R J
  have e : 0 < C := windowConstant_pos d R p
  have f := windowRate_pos d R p
  obtain ⟨K,k,t⟩ := bound_from_card (d := d) (show 0 < C*(1+J) by positivity) f a
  refine ⟨K,windowRate d R J/2,k,by positivity,?_⟩
  intro s r h n m x y
  have u : 1+x ≤ (1+J)*(1+n) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply le_trans _ (t s n m)
  rw [mul_assoc C (1+J) (1+n)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left u e.le)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) (neg_nonpos.mpr f.le)))
    (Real.exp_pos _).le (by positivity)

lemma recovery_decay (d R : ℕ) (p : 0 ≤ J) (a : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ s r : ℕ, s ≤ r → ∀ n : ℕ, n ≤ (2*(a*s)+1)^d →
      ∀ x : ℝ, x ≤ J*n → recoveryError d R J x r ≤ K*exp (-c*s) := by
  obtain ⟨K,c,k,g,t⟩ := window_decay d R p a
  refine ⟨2*sqrt K,c/2,by positivity,by positivity,?_⟩
  intro s r h n m x y
  apply le_trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (t s r h n m x y)) zero_le_two)
  rw [Real.sqrt_mul k.le,root_exp,mul_assoc]

lemma small_fatten {a t : ℕ} (p : Small I (a*r)) (u : S ⊆ hood Λ I (t*r)) :
    Small S ((a+2*t)*r) := by
  intro x a y b
  exact (small_hood p Λ (t*r) _ (u a) _ (u b)).mono (le_of_eq (by ring))

lemma grow_hood {u v w : ℕ} (i : S ⊆ hood Λ I u) (g : u+v ≤ w) :
    hood Λ S v ⊆ hood Λ I w := by
  intro x hx
  obtain ⟨a,y,b,k⟩ := mem_hood.mp hx
  exact double_hood g (mem_hood.mpr ⟨a,y,i b,k⟩)

end Remote
end Gibbs
