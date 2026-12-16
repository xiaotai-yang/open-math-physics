import Gibbs.Front.Weights
import Gibbs.Nonvanishing.Scale

/-! # Two summable losses, one for each coordinate of a term -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Front
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Averaging
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {d R N n r s k : ℕ} {Λ I W S : Region d} {x y : Site d} {h : I.Nonempty}
  {a b c u v C D L J M T : ℝ}
  {A B K H : Op μ}

lemma geometric (d : ℕ) (j : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∑ i ∈ range n, exp (-a*i) ≤ C := by
  obtain ⟨C,y,k⟩ := vol_series d j
  exact ⟨C,y,fun n => le_trans (sum_le_sum fun i _ =>
    le_mul_of_one_le_left (exp_nonneg _) (Nonvanishing.one_vol d i)) (k n)⟩

lemma expenses (d : ℕ) (j : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (Λ : Region d) (N : ℕ) (x : Site d),
      ∑ p ∈ items Λ N, cost a x p ≤ D := by
  obtain ⟨C,y,k⟩ := geometric d j
  obtain ⟨B,z,l⟩ := decay_sum d j
  refine ⟨C*B,mul_pos y z,fun Λ N x => ?_⟩
  have w := l (singleton_nonempty x) Λ
  rw [card_singleton,Nat.cast_one,mul_one] at w
  rw [items,sum_product]
  apply le_trans _ (mul_le_mul_of_nonneg_left w y.le)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [cost,←sum_mul]
  exact mul_le_mul_of_nonneg_right (k _) (decay_pos _ _ _).le

end Gibbs.Front
