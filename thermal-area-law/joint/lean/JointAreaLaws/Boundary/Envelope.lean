import JointAreaLaws.Boundary.Estimate

/-! Comparison of the cut estimates with the same partition function used for the uncut chain. -/
noncomputable section
namespace JointAreaLaws.Boundary
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    {a w u t : ℝ} {E : Finset I → Energy X} {R : Finset (Finset I)}

theorem overhead_cost (ha : 0 ≤ a) (hw : 0 < w) {m : ℕ} (h : m*(a/w) ≤ 1) :
    overhead m a 1 w ≤ exp 2 := by
  rw [overhead,add_comm 1,add_sub_cancel_right,show (2:ℝ) = 1+1 by norm_num,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans _ (exp_le_exp.mpr h)
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm];apply add_one_le_exp) _

theorem average (E : Finset I → Energy X) (ha : 0 ≤ a) (hw : 0 < w)
    (h : Fintype.card I*(a/w) ≤ 1) (hr : Upward R) :
    ∑ F ∈ R,(w^F.card * envelope E (1/2) a F)^2 ≤ (exp 2)^2 * total w E R := by
  have hh := aggregate hr ha zero_le_one hw (fun F => Process.volume (E F) (1/2))
    (envelope E (1/2) a) (fun _ _ => envelope_nn _ _ ha _) (fun _ _ => le_rfl)
  have he : ∑ F ∈ R,(weighted w (fun F => Process.volume (E F) (1/2)) F)^2 = total w E R := by
    simp only [weighted,mul_pow,thermal_sq,total]
  exact hh.trans (mul_le_mul (pow_le_pow_left₀ (overhead_nonneg ha zero_le_one hw)
      (overhead_cost ha hw h) 2) he.le (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem compare {E : Finset I → Energy (I → X)} (ha : 0 ≤ a) (hw : 0 < w) (hw' : w ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (h : Fintype.card I*(a/w) ≤ 1)
    (hu : total w E univ ≤ exp u * (E ∅).Z) (F : Finset I) :
    envelope E t a F ≤ (w⁻¹)^F.card *
      (exp (2+u*t)*Process.volume (E ∅) t) := by
  rw [inv_pow,le_inv_mul_iff₀ (pow_pos hw _)]
  have hh := weighted_residual hw F a 1 (fun i => Process.volume (E i) t)
    (e := envelope E t a F) le_rfl
  have ht₁ := weight_compare hw hw' ht ht' hu
  let c := exp (u*t)*Process.volume (E ∅) t
  have hc : 0 ≤ c := mul_nonneg (exp_pos _).le (exp_pos _).le
  have hv (S : Finset I) :
      (if Disjoint F S then weighted w (fun i => Process.volume (E i) t) (F ∪ S) else 0) ≤ c := by
    split
    · exact ht₁ _
    exact hc
  apply hh.trans
  apply le_trans (sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (hv S) (mul_nonneg (exp_pos _).le (price_nonneg (by positivity)
      zero_le_one S)))
  rw [← Finset.sum_mul,← Finset.mul_sum,price_sum,exp_add,mul_assoc (exp 2)]
  exact mul_le_mul_of_nonneg_right (overhead_cost ha hw h) hc


end JointAreaLaws.Boundary
