import Gibbs.Deflection.Comparison

/-! # A quadratic energy bound for the Gibbs state of another Hamiltonian -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}

variable [Nonempty μ]

lemma separation (D K : Energy μ) (p : P.IsHermitian) (t u : ℝ) :
    let Y := K.gibbs.eval sqrt
    let W := move D K P Y
    frequency (residuals D P Y) t u =
      frequency W t u - (frequency W t (-1-u))ᴴ := by
  dsimp only
  have v := vanishes K P t u
  rw [applied,Parent.partner_eq K p] at v
  rw [applied,Parent.partner_eq D p,move_frequency,move_frequency,conjTranspose_mul,
    K.gibbs.sqrt_hermitian.eq,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
  exact (sub_zero _).symm.trans ((congrArg (_ - ·) v.symm).trans (by abel))

theorem perturbed (p : P.IsHermitian) (a : 0 ≤ C)
    (h : ∀ t, matHsNorm ((D.rotate t P - K.rotate t P)*K.gibbs.eval sqrt) ≤
      C * exp |t|) :
    energy D P (K.gibbs.eval sqrt) ≤ 4 * factor * C^2 := by
  let Y := K.gibbs.eval sqrt
  let W := move D K P Y
  have y : Slow W C := by intro t;unfold W;rw [real_move];exact h t
  apply (compare (residuals D P Y) W W (fun u => -1-u) (Or.inr rfl) 1 ?_).trans
  · linarith only [y.total a]
  intro t u
  rw [separation D K p]
  apply (Ordered.hs_sub _ _).trans_eq
  rw [matHsNorm_conjTranspose,one_mul]

end Gibbs.Deflection
