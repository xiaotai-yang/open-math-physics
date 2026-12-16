import Gibbs.Upgrade.Synthesis

/-! # Balance the two geometric sequences without rounding logarithms -/
noncomputable section
open Real Finset Matrix Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Upgrade
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Interior
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {ρ σ : State μ} {A B : Op μ} {Y : Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b c C D L T δ ε η : ℝ}
  {d R r s n m α : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}
  {i : I ⊆ Z.sites}

lemma balance (p : 0 < C) (q : 0 < c) (r : ℕ) :
    ∃ n : ℕ, 66*(1/2:ℝ)^n+26*(2^n*(C*exp (-c*r))) ≤
      (132+26*C)*exp (-(c/2)*r) := by
  obtain ⟨n,a,b⟩ := exists_nat_pow_near (one_le_exp
    (by positivity : (0:ℝ) ≤ c/2*r)) (by norm_num : (1:ℝ) < 2)
  have s : (1/2:ℝ)^n ≤ 2*exp (-(c/2)*r) := by
    rw [div_pow,one_pow,neg_mul,exp_neg,←div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (exp_pos _),one_mul]
    rw [pow_succ'] at b
    exact b.le
  have t := mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ C*exp (-c*r))
  rw [mul_left_comm (exp _),←exp_add,show c/2*(r:ℝ)+ -c*r = -(c/2)*r by ring] at t
  exact ⟨n,by linarith only [s,t]⟩

end Gibbs.Upgrade
