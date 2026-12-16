import Gibbs.Transport.Independent

/-! # A change of coordinates for the interior and the exterior -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transport
open Feedback Pieces Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {α β : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {T S : Generator ι} {L : Generator μ} {e : μ ≃ ι × κ}
  {a b c t δ ε : ℝ}
def right (e : μ ≃ ι × κ) (B : Op κ) : Op μ :=
  ((1 : Op ι) ⊗ₖ B).submatrix e e

lemma commute (e : μ ≃ ι × κ) (B : Op κ) (A : Op ι) :
    Commute (right e B) (onFactor e A) := by
  simp only [Commute,SemiconjBy,right,onFactor_apply,submatrix_mul_equiv,←mul_kronecker_mul,
    one_mul,mul_one]

lemma tensor (e : μ ≃ ι × κ) (ρ : State μ) (A : Op ι) (B : Op κ) :
    (ρ.relabel e.symm).mean (A ⊗ₖ B) = ρ.mean (onFactor e A * right e B) := by
  rw [Patch.relabel_back,Equiv.symm_symm,right,onFactor_apply,submatrix_mul_equiv,
    ← mul_kronecker_mul,mul_one,one_mul]
  rfl

lemma second (e : μ ≃ ι × κ) (ρ : State μ) (B : Op κ) :
    (ρ.relabel e.symm).second.mean B = ρ.mean (right e B) := by
  rw [←State.marginal_second,tensor,map_one,one_mul]

lemma Lift.second_eq (p : Lift (onFactor e) T L) (u : UCP T) (h : Push L ρ σ) :
    (σ.relabel e.symm).second.mat = (ρ.relabel e.symm).second.mat := by
  apply State.mat_ext
  intro B
  rw [second,second,h,p.exterior u (commute _ _)]

lemma independent (g : Push (replace (onFactor e) α) ρ τ) :
    (τ.relabel e.symm).mat = (α.prod (ρ.relabel e.symm).second).mat := by
  apply State.mat_ext
  intro A
  induction A using tensor_induction with
  | zero => simp
  | add A B v w => rw [State.mean_add,State.mean_add,v,w]
  | tensor X Y =>
    rw [tensor,g,replace_apply,reset_product _ _ _ (commute _ _),
      State.mean_smul,State.prod_mean,second]

end Gibbs.Transport
