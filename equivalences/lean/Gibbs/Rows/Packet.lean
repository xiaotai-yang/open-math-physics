import Gibbs.Rows.Energy

/-! # The Gaussian window and its accepted counterpart -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

def base := (√(√(2*π)))⁻¹
def accept (u : ℝ) := exp (-max (u+1/2) 0 / 2)

lemma base_pos : 0 < base := by unfold base; positivity
lemma accept_pos (u : ℝ) : 0 < accept u := exp_pos _

lemma bare_eq (u ν : ℝ) : bare u ν = base * exp (-(u-ν)^2/4) := rfl
lemma bare_pos (u ν : ℝ) : 0 < bare u ν := by
  rw [bare_eq]
  exact mul_pos base_pos (exp_pos _)

lemma accepted (u ν : ℝ) : amplitude u ν = accept u * bare u ν := by
  rw [amplitude,accept,bare,mul_left_comm (exp _),←exp_add]
  congr 2
  ring

def packet (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ) :=
  ∑ i, ((bare u (a i):ℂ)*phase (a i) t) • R i

def middle (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ) :=
  ∑ i, ((overlap u (a i):ℂ)*phase (a i) t) • R i

omit [Fintype μ] [DecidableEq μ] in
lemma vector_eq (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ) :
    vector a R t u = (accept u:ℂ) • packet a R t u := by
  simp only [vector,packet,accepted,Complex.ofReal_mul,Finset.smul_sum,mul_assoc,smul_smul]

omit [DecidableEq μ] in
lemma vector_norm (a : ι → ℝ) (R : ι → Op μ) (t u : ℝ) :
    matHsNorm (vector a R t u) = accept u * matHsNorm (packet a R t u) := by
  rw [vector_eq,Ordered.hs_smul,Complex.norm_real,Real.norm_of_nonneg (accept_pos _).le]

lemma overlap_square (u ν : ℝ) : base * (overlap u ν * overlap u ν) = bare u ν := by
  rw [overlap,←exp_add,bare_eq]
  ring_nf

lemma phase_product (t s u ν : ℝ) :
    phase (-u) s * phase ν (t+s) = phase (ν-u) s * phase ν t := by
  rw [phase_add,sub_eq_add_neg,Ordered.phase_plus]
  ring

end Rows
end Gibbs
