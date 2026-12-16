import Gibbs.Deflection.Scale

/-! # A static consequence of a spectral gap at the surface entropy scale -/
noncomputable section
open Matrix Finset Real Filter MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Deflection
open CkgGap CKG Rows
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] 
  {D K : Energy μ} {X Y P A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t u : ℝ}
variable {Z U V : Op H.Space} {τ ω : State H.Space} {a b' x y : ℝ}

open Rotation
variable {M L : ℝ}

theorem uniform (g : Gap F) (u : 0 < δ) (n : 0 < M) (l : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ H ∈ F, ∀ (A : Op H.Space), A.IsHermitian → ‖A‖ ≤ M*(r:ℝ)^2 →
    (∀ τ : State H.Space, Budget H τ A (ε*(r:ℝ)^2 + C*total H τ)) →
    ∀ σ : State H.Space, σ.entropy H.target ≤ L*r →
      wt σ A ≤ wt H.target A + δ*(r:ℝ)^2 := by
  obtain ⟨γ,p,h⟩ := g
  obtain ⟨T₀,w,ε,t,q,v,i,e,b,z⟩ := choose p u n l
  refine ⟨ε,i,fun C => ?_⟩
  filter_upwards [large C T₀,eventually_gt_atTop 0] with r k s H j A a m y σ x
  have o : 0 < (r:ℝ) := by positivity
  have d : 0 < T₀/r := by positivity
  obtain ⟨K,f⟩ := tilt H.energy a (T₀/r)
  have y₁ := bound d.le f (y K.gibbs)
  have y₂ := absorption o z k (total_nn H K.gibbs) y₁
  have y₃ := (response (h H j) p q v y₂ A).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left m (by positivity)))
  have m₁ : wt σ A - wt K.gibbs A ≤ δ/2*(r:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ d
    apply (charge f σ).trans
    apply x.trans
    exact (mul_le_mul_of_nonneg_right b o.le).trans_eq (by field_simp)
  linarith only [y₃,m₁,mul_le_mul_of_nonneg_right e (sq_nonneg (r:ℝ))]

end Gibbs.Deflection
