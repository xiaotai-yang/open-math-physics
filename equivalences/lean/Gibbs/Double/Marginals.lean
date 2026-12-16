import Gibbs.Double.Product
import Gibbs.Double.Union

/-! # Replacing the two product factors by the actual marginals -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ : State ι} {η τ : State κ} {ω : State (ι × κ)} {δ : ℝ}

lemma marginals (h : Within ω (σ.prod τ) δ)
    (p : ∀ A, ω.mean (A ⊗ₖ (1 : Op κ)) = ρ.mean A)
    (q : ∀ A, ω.mean ((1 : Op ι) ⊗ₖ A) = η.mean A) :
    Within ω (ρ.prod η) (3*δ) := by
  have x : Within ρ σ δ := by
    have s := h.restrict (leftOp ι κ)
    rw [Within,← State.tests_iff] at s ⊢
    simpa only [State.onAlgebra_mean,left_test,p,State.prod_mean,State.mean_one,mul_one] using s
  have y : Within η τ δ := by
    have s := h.restrict (rightOp ι κ)
    rw [Within,← State.tests_iff] at s ⊢
    simpa only [State.onAlgebra_mean,right_test,q,State.prod_mean,State.mean_one,one_mul] using s
  exact (h.trans (x.both y).symm).relax (by linarith)

variable [Nonempty ι] [Nonempty κ] {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}

def paired (ρ : State μ) (h : Together f g) :=
  (doubled ρ h.joint).onAlgebra (shuffle ι κ)

lemma paired_test (ρ : State μ) (h : Together f g) (A B : Op ι) (C D : Op κ) :
    (paired ρ h).mean ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)) =
      trace (ρ.eval Real.sqrt * (f A * g C * ρ.eval Real.sqrt * (f Bᵀ * g Dᵀ))) := by
  rw [paired,State.onAlgebra_mean,shuffle_test,doubled_test,trans_tensor,Together.test,Together.test]

lemma paired_left (ρ : State μ) (h : Together f g) (X : Op (ι × ι)) :
    (paired ρ h).mean (X ⊗ₖ (1 : Op (κ × κ))) = (doubled ρ f).mean X := by
  induction X using tensor_induction with
  | zero => simp
  | add X Y a b => rw [add_kronecker,State.mean_add,State.mean_add,a,b]
  | tensor A B =>
    rw [← one_kronecker_one,paired_test,doubled_test,transpose_one,map_one,mul_one,mul_one]

lemma paired_right (ρ : State μ) (h : Together f g) (X : Op (κ × κ)) :
    (paired ρ h).mean ((1 : Op (ι × ι)) ⊗ₖ X) = (doubled ρ g).mean X := by
  induction X using tensor_induction with
  | zero => simp
  | add X Y a b => rw [kronecker_add,State.mean_add,State.mean_add,a,b]
  | tensor A B =>
    rw [← one_kronecker_one,paired_test,doubled_test,transpose_one,map_one,one_mul,one_mul]

end Double
end Gibbs
