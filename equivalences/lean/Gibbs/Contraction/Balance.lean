import Gibbs.Contraction.Blocks

/-! # Scalar offsets give the two Gibbs branches equal probability -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
namespace Flag
variable (D : Energy μ) (K : Energy κ)

def shift (D : Energy μ) (i : μ) := D.E i + Real.log D.Z
def offset (D : Energy μ) : Op μ := D.mat + ((Real.log D.Z : ℝ) : ℂ) • (1 : Op μ)

lemma offset_spectral :
    D.U * diagonal (fun i => (shift D i : ℂ)) * D.Uᴴ = offset D := by
  change D.fromBasis _ = _
  apply D.toBasis_injective
  rw [Energy.to_from,offset,Energy.toBasis_add,Energy.toBasis_smul,Energy.toBasis_one,
    Energy.toBasis_mat,← diagonal_one,← diagonal_smul,diagonal_add]
  congr 1
  funext i
  simp [shift]

def combine : Energy (μ ⊕ κ) :=
  ⟨both D.U K.U,both_unit D.unit K.unit,Sum.elim (shift D) (shift K)⟩

lemma combine_mat : (combine D K).mat = both (offset D) (offset K) := by
  have a : (fun i => ((combine D K).E i : ℂ)) =
      Sum.elim (fun i => (shift D i:ℂ)) (fun i => (shift K i:ℂ)) :=
    funext fun i => by cases i <;> rfl
  rw [Energy.mat,a,both_diag]
  change both D.U K.U * _ * (both D.U K.U)ᴴ = _
  rw [both_star,both_mul,both_mul,offset_spectral,offset_spectral]

variable [Nonempty μ] [Nonempty κ]

lemma branch_weight (i : μ) : Real.exp (-shift D i) = D.gibbs.p i := by
  rw [shift,neg_add,Real.exp_add,Real.exp_neg (Real.log _),Real.exp_log D.Z_pos,← div_eq_mul_inv]
  rfl

lemma combine_Z : (combine D K).Z = 2 := by
  rw [Energy.Z,Fintype.sum_sum_type]
  change ∑ i, Real.exp (-shift D i) + ∑ i, Real.exp (-shift K i) = 2
  simp only [branch_weight,State.sum,one_add_one_eq_two]

lemma branch_diag (D : Energy μ) :
    D.U * diagonal (fun i => (↑(D.gibbs.p i / 2) : ℂ)) * D.Uᴴ =
      (2:ℂ)⁻¹ • D.gibbs.mat := by
  rw [State.mat,State.eval,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  congr 3
  funext i
  simp [div_eq_mul_inv,mul_comm]

lemma combine_gibbs : (combine D K).gibbs.mat =
    both ((2:ℂ)⁻¹ • D.gibbs.mat) ((2:ℂ)⁻¹ • K.gibbs.mat) := by
  have a : (fun i => (↑(id ((combine D K).gibbs.p i)):ℂ)) =
      Sum.elim (fun i => (↑(D.gibbs.p i / 2):ℂ)) (fun i => (↑(K.gibbs.p i / 2):ℂ)) := by
    funext i
    rw [id_eq,show (combine D K).gibbs.p i =
      Real.exp (-(combine D K).E i)/(combine D K).Z from rfl,combine_Z]
    cases i with
    | inl x => exact congrArg (fun y : ℝ => (↑(y/2):ℂ)) (branch_weight D x)
    | inr x => exact congrArg (fun y : ℝ => (↑(y/2):ℂ)) (branch_weight K x)
  rw [State.mat,State.eval,a,both_diag]
  change both D.U K.U * _ * (both D.U K.U)ᴴ = _
  rw [both_star,both_mul,both_mul,branch_diag,branch_diag]

end Flag
end Contraction
end Gibbs
