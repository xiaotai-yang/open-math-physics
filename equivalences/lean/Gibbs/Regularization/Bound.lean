import Gibbs.Regularization.Identity

/-! # Uniform control of both ordered errors from one kind of row -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

def Tested (D : Energy μ) (Y A : Op μ) (M δ : ℝ) : Prop :=
  ∀ s, |s| ≤ 1 → ∀ t,
    ‖move D A s t‖ + ‖D.slide (1/2) (move D A s t)‖ ≤ M ∧
    matHsNorm (row D (move D A s t) Y) ≤ δ * exp (π*|t|)

variable [Nonempty μ]

lemma Mix.first (m : Mix Y τ ρ ε) (h : Tested D Y A M δ) (k : |s| ≤ 1) (t : ℝ) :
    matHsNorm (defectL ρ.spectrumLog D (compress Y τ ρ ε) (move D A s t))
      ≤ (δ + sqrt ε*M) * exp (π*|t|) := by
  obtain ⟨b,q⟩ := h s k t
  rw [m.residual,add_mul]
  apply (hs_add _ _).trans
  apply add_le_add
  · apply (contract_hs _ m.left_bound).trans
    rw [major,scale_row]
    have a : sqrt (1-ε) ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ m.pos.le)
    exact (mul_le_of_le_one_left (matHsNorm_nonneg _) a).trans q
  · apply (contract_hs _ m.right_bound).trans
    rw [minor,scale_row]
    apply le_trans (mul_le_mul_of_nonneg_left ((noise_bound _ _ _).trans b) (sqrt_nonneg _))
    have n := le_trans (add_nonneg (norm_nonneg _) (norm_nonneg _)) b
    exact le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))

lemma Mix.both (m : Mix Y τ ρ ε) (h : Tested D Y A M δ) (k : Tested D Y Aᴴ M δ) :
    controlled D (defectL ρ.spectrumLog D (compress Y τ ρ ε)) A (δ + sqrt ε*M) ∧
    controlled D (defectR ρ.spectrumLog D (compress Y τ ρ ε)) A (δ + sqrt ε*M) := by
  constructor
  · exact fun _ v => m.first h (v.trans (by norm_num))
  · intro s hs t
    change matHsNorm (defectR _ _ _ (move D A s t)) ≤ _
    rw [flip_error,matHsNorm_conjTranspose,slide_move,move_adj]
    apply m.first k
    rw [abs_neg]
    obtain ⟨a,b⟩ := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end Regularization
end Gibbs
