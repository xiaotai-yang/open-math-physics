import Gibbs.Recovery.Contraction

/-! # Extending a state without changing any test of the original system -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable [Nonempty μ] (f : Op ι →⋆ₐ[ℂ] Op μ) {A B : Op ι}

lemma extension (σ : State ι) : ∃ ρ : State μ, ∀ X, ρ.mean (f X) = σ.mean X := by
  letI := σ.has_index
  obtain ⟨r,h,e⟩ := trace_ratio f
  have k := psd_real_smul (inv_pos.mpr h).le (Channel.embed_positive f σ.psd)
  have t : trace (((r⁻¹:ℝ):ℂ) • f σ.mat) = 1 := by
    rw [trace_smul,e,σ.trace_mat,mul_one,smul_eq_mul,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')]
  refine ⟨State.ofMatrix _ k t,fun X => ?_⟩
  rw [State.mean, State.ofMatrix_mat,Matrix.smul_mul,trace_smul,← map_mul,e,smul_eq_mul,
    Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr h.ne')]
  rfl

lemma injective : Function.Injective f := by
  intro A B e
  apply State.separates
  intro σ
  obtain ⟨ρ,h⟩ := extension f σ
  rw [← h,← h,e]

lemma hermitian_of (a : (f A).IsHermitian) : A.IsHermitian :=
  injective f ((embed_star f A).trans a.eq)

lemma norm_of (a : (f A).IsHermitian) : ‖A‖ ≤ ‖f A‖ := by
  apply norm_of_hermitian_tests (hermitian_of f a) (norm_nonneg _)
  intro σ
  obtain ⟨ρ,h⟩ := extension f σ
  rw [← h]
  exact ρ.mean_bound _

end Remote
end Gibbs
