import Magnets.Wave.Track

/-! # One step and the comparison at a commuting endpoint -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable {n : ℕ} {c w r z δ H : ℝ} {S U V W : Op μ}

def loss (n : ℕ) (a H δ : ℝ) := δ + (n+1:ℕ) * (a * (H+H))
def toll (n : ℕ) (a z : ℝ) := 8*a⁻¹^(n+1)*z

lemma Track.step (k : Track D s Y S c w) (h : ‖S‖ ≤ 1) (b : c ≤ 1)
    (l : Letter D s Y U δ z) (p : 0 < a) (q : a ≤ 1)
    (j : 1 ≤ n) (i : (n:ℝ)*s = 1/2)
    (f : ‖D.slide s S‖ ≤ H) (g : ‖D.slide (-s) S‖ ≤ H) :
    Track D s Y (U*S) (c+loss n a H δ) (w+toll n a z) := by
  obtain ⟨W,m,r⟩ := k
  obtain ⟨V,u,e,v⟩ := l.approx
  refine ⟨V * clip D s a (n+1) W,?_,?_⟩
  · have d := (m.clip p.le (n+1)).add ((column_error p.le f g (n+1)).neg)
    rw [clip_sub,neg_sub,sub_add_sub_cancel] at d
    exact (step_error d h u e).mono (by unfold loss; linarith)
  apply (defect_mul _ _ _ _ _).trans
  unfold toll
  refine add_le_add ((mul_le_of_le_one_left (defect_pos _ _ _ _) u).trans
    ((clip_contract p.le _ _ _ _ _).trans r))
    (mul_le_mul ?_ v (defect_pos _ _ _ _) (by positivity))
  have o := (m.add (Column.of_norm h))
  rw [sub_add_cancel] at o
  exact ((o.mono (show c+1 ≤ 2 by linarith)).mirror zero_le_two p q j i).trans_eq (by ring)

end Magnets.Wave
