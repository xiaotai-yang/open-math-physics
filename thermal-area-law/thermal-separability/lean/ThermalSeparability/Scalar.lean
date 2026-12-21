import ThermalSeparability.Quantum.Compression
import ThermalSeparability.Lattice.Comparison

/-! Scalar KMS comparison from the canonical one, with exact
monotonicity under discarding a subsystem. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Complex.HadamardThreeLines
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {A B G : Type} [Fintype A] [Fintype B] [Fintype G]
  [DecidableEq A] [DecidableEq B] [DecidableEq G]

theorem deform_contraction {ρ : State (A × B)} (hp : ρ.Faithful) (X : Op A) :
    matHsNorm (deform ρ X (1/2)) ≤ matHsNorm X := by
  let Y := deform ρ X (1/2)
  let F := fun z => trace (Yᴴ * deform ρ X z)
  let K := matHsNorm Y * matHsNorm X
  have hK : 0 ≤ K := mul_nonneg (matHsNorm_nonneg _) (matHsNorm_nonneg _)
  have hd : Differentiable ℂ F := fun z =>
    (trace_deriv ((hasDerivAt_const z Yᴴ).mul ((deform_diff hp X z).hasDerivAt))).differentiableAt
  have hb : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) := by
    let C := ‖cp (left ρ) (-1)‖
    refine ⟨Fintype.card (A × B) * (‖Yᴴ‖ * (C * ‖X‖ * C)),?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (trace_op _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (deform_bound _ _ hz.1 hz.2) (norm_nonneg _))) (Nat.cast_nonneg _))
  have hl (z : ℂ) (hz : z.re = 0) : ‖F z‖ ≤ K := by
    rw [show z = z.im*Complex.I by simpa [hz] using (Complex.re_add_im z).symm]
    exact (norm_trace_mul_le_hsNorm _ _).trans_eq (by rw [matHsNorm_conjTranspose,deform_left hp])
  have hr (z : ℂ) (hz : z.re = 1) : ‖F z‖ ≤ K := by
    rw [show z = 1+z.im*Complex.I by simpa [hz] using (Complex.re_add_im z).symm]
    exact (norm_trace_mul_le_hsNorm _ _).trans_eq (by rw [matHsNorm_conjTranspose,deform_right hp])
  have hm : (1/2:ℂ) ∈ verticalClosedStrip 0 1 := by
    change (1/2:ℂ).re ∈ Set.Icc (0:ℝ) 1
    norm_num [Set.mem_Icc]
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' F hm hd.diffContOnCl hb hl hr
  rw [← Real.rpow_add_of_nonneg hK (by norm_num) (by norm_num),sub_add_cancel,Real.rpow_one] at h
  have he : matHsNorm Y ^ 2 ≤ matHsNorm Y * matHsNorm X := by
    rw [matHsNorm_sq]
    exact (Complex.re_le_norm _).trans h
  change matHsNorm Y ≤ _
  nlinarith [matHsNorm_nonneg X,matHsNorm_nonneg Y]

theorem kms_mono {ρ : State (A × B)} (hp : ρ.Faithful) (M : Op A) :
    kmsValue ρ (fstOp A B M) ≤ kmsValue (left ρ) M := by
  rw [kms_square,kms_square,← deform_middle hp]
  exact pow_le_pow_left₀ (matHsNorm_nonneg _) (deform_contraction hp _) _

theorem scalar_comparison {ρ : State ((A × B) × G)} (hp : ρ.Faithful) (M : Op A)
    (hm : ‖M‖ ≤ 1) : 0 ≤ kmsLoss ρ M ∧ kmsLoss ρ M ≤ kms ρ :=
  ⟨sub_nonneg.mpr (kms_mono hp _),(le_abs_self _).trans (kms_loss_bound ρ M hm)⟩

/-- Both the unhalved joint error and the one-sided scalar estimate
have this bound, without any restriction on distance or boundary. -/
theorem scalar_volume (D d R : ℕ) (hr : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d)
      (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
      ∀ M : Op (Λ.Basis A), ‖M‖ ≤ 1 →
        0 ≤ kmsLoss (ends Λ H.σ dis) M ∧
        kmsLoss (ends Λ H.σ dis) M ≤ min 2 (K * √(size Λ A C b) * exp (-c*r/b)) := by
  obtain ⟨K,c,hK,hc,h⟩ := universal_comparison D d R hr
  refine ⟨K,c,hK,hc,?_⟩
  intro b hb Λ H A C r dis gap M hm
  have hs := scalar_comparison (ρ := ends Λ H.σ dis) (faithful_relabel H.E.faithful _) M hm
  exact ⟨hs.1,hs.2.trans (h b hb Λ H A C r dis gap)⟩

end ThermalSeparability
