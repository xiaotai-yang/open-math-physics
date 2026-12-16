import Gibbs.Equilibrium.Logarithm

/-! # The four one-site Paulis erase a qubit -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery CkgGap Double
namespace Equilibrium

variable {μ κ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype α] {A B M L : Op μ} {ρ σ : State μ} {X : α → Op μ} {t δ : ℝ}
variable {γ : Type} [DecidableEq γ] {Λ S T : Finset γ}
  {P V : Op (Bits Λ)} {x : Λ}

lemma slot_y (x : Λ) (A : Op (Bits Λ)) :
    onsite Λ (x,2) * (onsite Λ (x,0)*A*onsite Λ (x,0)) * onsite Λ (x,2) =
      onsite Λ (x,1)*A*onsite Λ (x,1) := by
  have k : onsite Λ (x,0)*onsite Λ (x,2) = -(onsite Λ (x,2)*onsite Λ (x,0)) := by
    rw [onsite_anti x]
    exact (_root_.neg_neg _).symm
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc _ _ A,Matrix.mul_assoc _ (onsite Λ (x,0)),
    k,site_zx,Matrix.smul_mul,mul_neg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.I_mul_I,neg_one_smul]
  exact _root_.neg_neg _

lemma slot_sum (x : Λ) (A : Op (Bits Λ)) :
    (∑ a, slot x a * A * (slot x a)ᴴ) = (4:ℂ) • twirl x A := by
  simp only [fun a => (slot_letter x a).herm.eq]
  rw [Fin.sum_univ_four]
  change onsite Λ (x,0)*A*onsite Λ (x,0) + onsite Λ (x,1)*A*onsite Λ (x,1) +
    onsite Λ (x,2)*A*onsite Λ (x,2) + 1*A*1 = _
  rw [one_mul,mul_one,twirl,ContinuousLinearMap.comp_apply,pinch_apply,pinch_apply,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,slot_y,←smul_add,
    smul_smul,smul_smul,show (4:ℂ)*(2:ℂ)⁻¹*(2:ℂ)⁻¹ = 1 by norm_num,one_smul]
  abel

lemma central_smul (h : Central S P) (z : ℂ) : Central S (z • P) :=
  fun x j => ⟨(h x j).1.smul_left z,(h x j).2.smul_left z⟩

lemma central_step (h : Central S P) (x : Λ) : Central (insert x.val S) (twirl x P) := by
  intro y j
  by_cases b : x.val = y.val
  · rw [←Subtype.ext b]
    exact twirl_central _ _
  exact (h y ((mem_insert.mp j).resolve_left (Ne.symm b))).twirl_other b

end Equilibrium
end Gibbs
