import Gibbs.Double.Theorem

/-! # A sixteenth power on physical sites gives an eighth power on both copies -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open Recovery Remote Double
variable {d R : ℕ} {J : ℝ} {F : Family d}

lemma amplified_root {δ K c : ℝ} (h : 0 ≤ K) (s : ℕ) :
    sqrt (2 * (δ^16 + (16:ℝ)*(K*exp (-c*s)))) ≤
      2*δ^8 + sqrt (32*K)*exp (-(c/2)*s) := by
  rw [mul_add,show (2:ℝ)*(16*(K*exp (-c*s))) = 32*K*exp (-c*s) by ring]
  refine (sqrt_sum (by positivity) (by positivity)).trans ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 32*K),root_exp]
  refine add_le_add (sqrt_le_iff.mpr ⟨by positivity,?_⟩) le_rfl
  rw [show (2*δ^8)^2 = 4*δ^16 by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem Bounds.double_amplify (b : Bounds F R J) (a k : ℕ) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
    ∀ G ⊆ F, ∀ s : ℕ, R ≤ s → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      BoundaryAt G ((a+12)*64 + 128) s δ →
      DoubleAt G a k (64*s) (36*δ^8 + L*exp (-c*s)) := by
  obtain ⟨D,m,p,q,t⟩ := b.double a k
  obtain ⟨K,n,h,e,l⟩ := b.amplify ((a+12)*64) 16
  let c := min m (n/2)
  refine ⟨18*sqrt (32*K)+D,c,by positivity,lt_min q (by positivity),?_⟩
  intro G sub s u δ x y v
  have r : BoundaryAt G (a+12) (64*s) (2 * (δ^16 + 16*(K*exp (-n*s)))) := by
    intro H z I i j g
    rw [← mul_assoc] at g
    simpa using l G sub s u δ x y v H z I i j g (64*s) le_rfl
  apply (t G sub (64*s) (by omega) _ (by positivity) r).relax
  have k₁ := exp_weaken (min_le_left m (n/2)) (Nat.cast_nonneg s)
  have k₂ := exp_weaken (min_le_right m (n/2)) (Nat.cast_nonneg s)
  have k₃ : exp (-m*((64*s:ℕ):ℝ)) ≤ exp (-m*s) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (by omega)) (neg_nonpos.mpr q.le))
  have w := mul_le_mul_of_nonneg_left (k₃.trans k₁) p.le
  have z := mul_le_mul_of_nonneg_left k₂ (sqrt_nonneg (32*K))
  linarith [amplified_root h.le s (δ := δ) (c := n)]

end Gibbs
