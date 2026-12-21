import JointAreaLaws.Process.Price

/-! A squared Hilbert–Schmidt estimate gives a relative error in a sum of partition functions and an additive error in its logarithm. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype X] [DecidableEq X] {t d ε A B : ℝ}

theorem square_stability (s : Finset I) (v w e : I → ℝ)
    (hv : ∀ i ∈ s,0 ≤ v i) (hw : ∀ i ∈ s,0 ≤ w i)
    (hvw : ∀ i ∈ s,|v i-w i| ≤ e i) (he : 0 ≤ ε)
    (h : ∑ i ∈ s,(e i)^2 ≤ ε^2*∑ i ∈ s,(w i)^2) :
    |∑ i ∈ s,(v i)^2 - ∑ i ∈ s,(w i)^2| ≤ (ε^2+2*ε)*∑ i ∈ s,(w i)^2 := by
  have hb : 0 ≤ ∑ i ∈ s,(w i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc := (sum_mul_sq_le_sq_mul_sq s e w).trans (mul_le_mul_of_nonneg_right h hb)
  have hd : ∑ i ∈ s,e i*w i ≤ ε*∑ i ∈ s,(w i)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hc.trans_eq (by ring)
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ s,((e i)^2+2*(e i*w i)) := by
      refine sum_le_sum fun i hi => ?_
      have h1 := hv i hi
      have h2 := hw i hi
      have h3 := hvw i hi
      have h4 := le_trans (abs_nonneg _) h3
      have h5 := le_trans (le_abs_self _) h3
      rw [show (v i)^2-(w i)^2 = (v i-w i)*(v i+w i) by ring,abs_mul,abs_of_nonneg (show 0 ≤ v i+w i by linarith)]
      refine (mul_le_mul h3 (by linarith : v i+w i ≤ e i + 2*w i)
        (by positivity) h4).trans_eq ?_
      ring
    _ ≤ _ := by rw [sum_add_distrib,← Finset.mul_sum];linarith

theorem log_stability (hB : 0 < B) (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (h : |A-B| ≤ ε*B) : 0 < A ∧ |log A-log B| ≤ 2*ε := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  have ha : B/2 ≤ A := by nlinarith
  have hA : 0 < A := by linarith
  refine ⟨hA,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · rw [← log_div hA.ne' hB.ne']
    exact (log_le_sub_one_of_pos (div_pos hA hB)).trans
      (by rw [sub_le_iff_le_add,div_le_iff₀ hB];nlinarith)
  rw [← log_div hB.ne' hA.ne']
  exact (log_le_sub_one_of_pos (div_pos hB hA)).trans
    (by rw [sub_le_iff_le_add,div_le_iff₀ hA];nlinarith)

open scoped Matrix.Norms.Frobenius in
theorem hs_dist (P Q : Op X) : |matHsNorm P - matHsNorm Q| ≤ matHsNorm (P-Q) := by
  simp only [hs_frobenius]
  exact abs_norm_sub_norm_le P Q

variable [Nonempty X]

theorem thermal_sq (E : Energy X) : volume E (1/2)^2 = E.Z := by
  rw [volume,sq,← Real.exp_add,show log E.Z*(1/2)+log E.Z*(1/2) = log E.Z by ring,exp_log E.Z_pos]

theorem thermal_hs (E : Energy X) {z : ℂ} (hz : z.re = 1/2) :
    matHsNorm (heat E z) = volume E (1/2) := by
  rw [heat_normalize,hs_smul,cp_half_hs _ hz,mul_one,Complex.norm_exp]
  simp [Complex.mul_re,volume,hz]


end JointAreaLaws.Process
