import Gibbs.Ordered.Curvature

/-! # A derivative estimate without a global bound on the Hamiltonian -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

lemma power_comm (X : Energy μ) (s : ℝ) : Commute X.mat (X.power s) := by
  show X.mat*X.power s = X.power s*X.mat
  apply X.toBasis_injective
  simp only [Energy.toBasis_mul,Energy.toBasis_mat,Energy.power,Energy.to_from,
    diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

lemma first_order (D X : Energy μ) (U r : Op μ) (h : Commute X.mat r) :
    ham 1 D.mat U*r - ham (-1) X.mat (U*r) =
      Complex.I • (brack (X.mat+D.mat) U*r) := by
  simp only [ham_apply,Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul,neg_smul,
    Matrix.smul_mul,sub_neg_eq_add,←smul_add,brack_apply]
  congr 1
  rw [Matrix.mul_assoc U r X.mat,←h.eq]
  noncomm_ring

lemma slope {U r : Op μ} (D X : Energy μ) (h : Commute X.mat r) (ht : 0 ≤ t) :
    matHsNorm ((U*r + (t:ℂ) • (ham 1 D.mat U*r)) -
      (U*r + (t:ℂ) • ham (-1) X.mat (U*r))) =
      t * matHsNorm (brack (X.mat+D.mat) U*r) := by
  rw [add_sub_add_left_eq_sub,←smul_sub,first_order _ _ _ _ h,hs_smul,hs_smul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg ht]

theorem quotient (D X : Energy μ) (U : Op μ) {r : Op μ}
    (h : Commute X.mat r) (p : matHsNorm r = 1) (ht : 0 ≤ t) :
    t * matHsNorm (brack (X.mat+D.mat) U*r) ≤
      matHsNorm (D.rotate t U*r - X.rotate (-t) (U*r)) +
        (‖brack D.mat (brack D.mat U)‖ +
          matHsNorm (brack X.mat (brack X.mat (U*r)))) * t^2 := by
  rw [←slope D X h ht, add_mul]
  apply hs_four
  · rw [hs_rev,←sub_sub,←Matrix.smul_mul,←sub_mul,←sub_mul]
    exact physical_error D U p ht
  · rw [←sub_sub]
    exact modular_error X _ ht

theorem commutator {ρ : State μ} (q : ρ.Faithful) (D : Energy μ)
    (U : Op μ) (ht : 0 < t) (n : ‖brack D.mat (brack D.mat U)‖ ≤ C)
    (m : matHsNorm (brack ρ.spectrumLog.mat (brack ρ.spectrumLog.mat
      (U*ρ.eval sqrt))) ≤ z)
    (p : matHsNorm (D.rotate t U*ρ.eval sqrt -
      ρ.spectrumLog.rotate (-t) (U*ρ.eval sqrt)) ≤ ε) :
    matHsNorm ((Equilibrium.residual D ρ * U - U * Equilibrium.residual D ρ)
      *ρ.eval sqrt) ≤ ε/t + (C+z)*t := by
  have c : Commute ρ.spectrumLog.mat (ρ.eval sqrt) := by
    rw [←State.log_half q]
    exact power_comm _ _
  have a := quotient D _ U c (lhs_root ρ) ht.le
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,mul_div_cancel₀ _ ht.ne',show t*((C+z)*t)=(C+z)*t^2 by ring]
  exact a.trans (add_le_add p (mul_le_mul_of_nonneg_right (add_le_add n m) (sq_nonneg _)))

end Ordered
end Gibbs
