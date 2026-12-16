import Gibbs.Ordered.Patch

/-! # A faithful central state dominating a possibly singular input -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
namespace Regularization

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}

variable [Nonempty μ]

def blank (μ : Type) [Fintype μ] [DecidableEq μ] : Op μ :=
  (((Fintype.card μ:ℝ)⁻¹:ℝ):ℂ) • (1 : Op μ)

lemma blank_positive : (blank μ).PosDef := by
  have c : 0 < Fintype.card μ := Fintype.card_pos
  exact PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))

lemma blank_trace : trace (blank μ) = 1 := by
  have c : 0 < Fintype.card μ := Fintype.card_pos
  rw [blank,trace_smul,smul_eq_mul,trace_one,Complex.ofReal_inv,Complex.ofReal_natCast]
  exact inv_mul_cancel₀ (by positivity)

omit [Nonempty μ] in
lemma trace_conj {V : Op μ} (p : V ∈ unitary _) (A : Op μ) :
    trace (V*A*Vᴴ) = trace A := by
  rw [trace_mul_comm,←Matrix.mul_assoc,show Vᴴ*V=1 from p.1,one_mul]

omit [Nonempty μ] in
lemma sum_dominates {W : α → Op μ} (p : ∃ j, W j = 1) (a : A.PosSemidef) :
    ((∑ j, W j*A*(W j)ᴴ)-A).PosSemidef := by
  classical
  obtain ⟨k,e⟩ := p
  rw [←sum_erase_add _ _ (mem_univ k),e,conjTranspose_one,one_mul,mul_one,add_sub_cancel_right]
  exact posSemidef_sum _ fun j _ => a.mul_mul_conjTranspose_same _

omit [Nonempty μ] in
lemma sum_trace {W : α → Op μ} (p : ∀ j, W j ∈ unitary _) (a : trace A = 1) :
    trace (∑ j, W j*A*(W j)ᴴ) = Fintype.card α := by
  rw [trace_sum]
  simp only [fun j => trace_conj (p j) A,a,sum_const,card_univ,nsmul_eq_mul,mul_one]

def average (W : α → Op μ) (A : Op μ) :=
  (((2*(Fintype.card α:ℝ))⁻¹:ℝ):ℂ) • (∑ j, W j*A*(W j)ᴴ) + ((1/2:ℝ):ℂ) • blank μ

lemma average_positive (W : α → Op μ) (a : A.PosSemidef) :
    (average W A).PosDef := by
  rw [average,add_comm]
  exact (blank_positive.smul (Complex.zero_lt_real.mpr (by norm_num))).add_posSemidef
    (psd_real_smul (by positivity)
      (posSemidef_sum _ fun j _ => a.mul_mul_conjTranspose_same _))

end Regularization
end Gibbs
