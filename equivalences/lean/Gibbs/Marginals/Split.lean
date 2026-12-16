import Gibbs.Marginals.Region

/-! # Physical splitting agrees with taking the two marginals -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Marginals
open Pieces Remote
variable {d : ℕ} {Λ I U V F X Y Z J R : Region d} {i : I ⊆ Λ} {u : U ⊆ Λ} {w : F ⊆ Λ}
  {ρ σ τ η : State (Bits Λ)} {ε δ c : ℝ}
def splitState (ρ : State (Bits Λ)) (i : I ⊆ Λ) := ρ.relabel (split i).symm

lemma split_test (ρ : State (Bits Λ)) (i : I ⊆ Λ) (A : Op (Bits I)) (B : Op (Bits (Λ \ I))) :
    (splitState ρ i).mean (A ⊗ₖ B) =
      ρ.mean (localOp i A * localOp (sdiff_subset : Λ \ I ⊆ Λ) B) := by
  rw [splitState,Patch.relabel_back,Equiv.symm_symm,localOp_complement i B,localOp,
    onFactor_apply,submatrix_mul_equiv,←mul_kronecker_mul,mul_one,one_mul]
  rfl

lemma first (ρ : State (Bits Λ)) (i : I ⊆ Λ) :
    (splitState ρ i).first.mat = (sub ρ i).mat := by
  apply State.mat_ext
  intro A
  rw [State.first_mean,split_test,map_one,mul_one,sub_test]

lemma second (ρ : State (Bits Λ)) (i : I ⊆ Λ) :
    (splitState ρ i).Marginal (sub ρ (sdiff_subset : Λ \ I ⊆ Λ)) := by
  intro A
  rw [split_test,map_one,one_mul,sub_test]

lemma independent (p : Push (clear ρ i) ρ σ) :
    (splitState σ i).mat = ((sub ρ i).prod (sub ρ (sdiff_subset : Λ \ I ⊆ Λ))).mat := by
  apply State.mat_ext
  intro A
  induction A using tensor_induction with
  | zero => simp
  | add A B v w => rw [State.mean_add,State.mean_add,v,w]
  | tensor X Y =>
    rw [split_test,p,clear,replace_apply,
      reset_product _ _ _ (localOp_disjoint _ i sdiff_disjoint Y),
      State.mean_smul,State.prod_mean,sub_test,sub_test,State.onAlgebra_mean]

lemma independent_entropy (p : Push (clear ρ i) ρ σ) :
    σ.vonNeumann = H ρ I + H ρ (Λ \ I) := by
  rw [←relabel σ (split i).symm,←splitState,State.vonNeumann_congr (independent p),
    entropy ρ i,entropy ρ sdiff_subset,State.vonNeumann,State.negEntropy_prod]
  unfold State.vonNeumann
  ring

end Gibbs.Marginals
