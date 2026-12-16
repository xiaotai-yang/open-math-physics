import Gibbs.Deflection.Gibbs

/-! # A local filter costs its commutator with the unperturbed real-time orbit -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

def product (D : Energy μ) (P B Y : Op μ) :=
  post (post (D.modes P) (brack B).toLinearMap) (LinearMap.mulRight ℂ Y)

lemma filtered (D : Energy μ) (P B Y : Op μ) (t u : ℝ) :
    frequency (residuals D P (B*Y)) t u = B*frequency (residuals D P Y) t u -
      frequency (product D P B Y) t u := by
  rw [applied,applied,product,post_frequency,post_frequency,LinearMap.mulRight_apply,
    ContinuousLinearMap.coe_coe,brack_apply]
  have e : frequency (D.modes P) t u = Parent.evolved D P t u :=
    (Parent.evolved_eq D P t u).symm
  rw [e]
  noncomm_ring

lemma Gradient.slow (h : Gradient D P B Y C) : Slow (product D P B Y) C := by
  intro v
  rw [product,post_signal,post_signal,Energy.modes_signal]
  exact h v

theorem filter_cost (g : Gradient D P B Y C) :
    energy D P (B*Y) ≤ 2 * (factor * C^2 + ‖B‖^2*energy D P Y) := by
  apply (compare (residuals D P (B*Y)) (product D P B Y) (residuals D P Y) id
    (Or.inl rfl) ‖B‖ ?_).trans
  · exact mul_le_mul_of_nonneg_left (add_le_add (g.slow.total g.nonneg) le_rfl) zero_le_two
  intro t u
  rw [filtered,add_comm]
  exact (Ordered.hs_sub _ _).trans (add_le_add
    (matHsNorm_mul_le_opNorm_mul_hsNorm _ _) le_rfl)

end Gibbs.Deflection
