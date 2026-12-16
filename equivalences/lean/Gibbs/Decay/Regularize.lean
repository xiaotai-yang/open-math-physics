import Gibbs.Decay.Mixture

/-! # A positive faithful component excludes every zero eigenvalue -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

open Finset

lemma column_pos (p : S.Faithful) (T : State μ) (j : μ) :
    0 < ∑ i, S.p i * ‖S.overlap T i j‖^2 := by
  obtain ⟨i,_,h⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ i, ‖S.overlap T i j‖^2 ≠ 0 by rw [S.overlap_col]; norm_num)
  exact sum_pos' (fun i _ => mul_nonneg (p i).le (sq_nonneg _))
    ⟨i,mem_univ _,mul_pos (p i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h))⟩

lemma faithful_of_mix (m : B.Mixture a S T) (p : S.Faithful) (r : 0 < a) (s : a ≤ 1) :
    B.Faithful := by
  intro j
  have v := m.re (B.diagOp fun i => if j=i then 1 else 0)
  rw [B.diagOp_self,S.diagOp_mean,T.diagOp_mean] at v
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,Finset.mem_univ,if_true] at v
  rw [v]
  exact add_pos_of_pos_of_nonneg (mul_pos r (column_pos p B j))
    (mul_nonneg (sub_nonneg.mpr s) (sum_nonneg fun i _ => mul_nonneg (T.pos i) (sq_nonneg _)))

lemma mix_faithful (p : S.Faithful) (T : State μ) (q : a ∈ Ioc (0:ℝ) 1) :
    (mix S T a).Faithful :=
  faithful_of_mix (is_mix S T ⟨q.1.le,q.2⟩) p q.1 q.2

end Gibbs.Decay
