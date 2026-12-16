import Gibbs.Equilibrium.Logarithm

/-! # Complex powers in a spectral frame -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

def pw (S : State μ) (z : ℂ) := NormedSpace.exp (z • S.eval log)

@[simp] lemma pw_zero (S : State μ) : pw S 0 = 1 := by
  simp only [pw,zero_smul,NormedSpace.exp_zero]

lemma pw_add (S : State μ) (z w : ℂ) : pw S (z+w) = pw S z * pw S w := by
  unfold pw
  rw [add_smul, Matrix.exp_add_of_commute _ _
    (((Commute.refl (S.eval log)).smul_left z).smul_right w)]

lemma pw_star (S : State μ) (z : ℂ) : (pw S z)ᴴ = pw S (conj z) := by
  rw [pw,pw,←Matrix.exp_conjTranspose,conjTranspose_smul,(Equilibrium.log_real S).eq]
  rfl

lemma pw_has (S : State μ) (z : ℂ) :
    HasDerivAt (pw S) (pw S z * S.eval log) z := hasDerivAt_exp_smul_const _ _

lemma pw_diff (S : State μ) : Differentiable ℂ (pw S) :=
  fun z => (pw_has S z).differentiableAt

lemma pw_unit (S : State μ) (h : z.re = 0) : pw S z ∈ unitary (Op μ) := by
  have a : conj z = -z := by apply Complex.ext <;> simp [h]
  change (pw S z)ᴴ * pw S z = 1 ∧ pw S z * (pw S z)ᴴ = 1
  rw [pw_star,a,←pw_add,←pw_add,neg_add_cancel,add_neg_cancel,pw_zero]
  exact ⟨rfl,rfl⟩

end Gibbs.Production
