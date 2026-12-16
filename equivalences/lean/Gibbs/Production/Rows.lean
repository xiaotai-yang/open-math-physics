import Gibbs.Production.Idle
import Gibbs.Rows.Letter

/-! # Summing the single-row estimate with and without memory -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

open CkgGap Regularization MeasureTheory
variable {d : ℕ}

def residuals (H : Sample d) (A : Op H.Space) :=
  ∑ k, ∫ u, matHsNorm (row H.energy (Rows.jump H.energy (onsite H.sites k) u) A)^2

theorem all_rows (H : Sample d) (A : Op H.Space) :
    residuals H A ≤ (Rows.loss * Rows.mass) * Rows.patch H.energy H.sites A := by
  rw [residuals,Rows.patch_full,Finset.mul_sum]
  exact sum_le_sum fun _ _ => Rows.integrated _ _ _

omit [DecidableEq κ] in
theorem all_memory_rows (H : Sample d) (A : Op (H.Space × κ)) :
    (∑ i, ∑ j, residuals H (blockMap i j A)) ≤ (Rows.loss * Rows.mass) * withMemory H A := by
  simp only [withMemory,Finset.mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => all_rows _ _

theorem rate_rows (H : Sample d) {ρ : State H.Space} (p : ρ.Faithful) :
    π * residuals H (ρ.eval sqrt) ≤ (Rows.loss * Rows.mass) * rate H.sampler H.target ρ := by
  refine (mul_le_mul_of_nonneg_left (all_rows H _) pi_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (physical H p) (mul_pos Rows.loss_pos Rows.mass_pos).le

theorem complete_rows (H : Sample d) {T : State κ} (p : T.Faithful)
    {ρ : State (H.Space × κ)} (q : ρ.Faithful) :
    π * (∑ i, ∑ j, residuals H (blockMap i j (ρ.eval sqrt))) ≤
      (Rows.loss * Rows.mass) * rate (amplify H.sampler κ) (H.target.prod T) ρ := by
  refine (mul_le_mul_of_nonneg_left (all_memory_rows H _) pi_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (complete H p q) (mul_pos Rows.loss_pos Rows.mass_pos).le

end Gibbs.Production
