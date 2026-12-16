import Gibbs.Alignment.Copy

/-! # Group the two copies at the observed sites before tracing out other sites -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}

lemma both_shuffle (h : Together f g) :
    (Both.commutes h).joint = (both h.joint).comp (shuffle ι κ) := by
  ext T : 1
  induction T using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,map_add,i,j]
  | tensor X Y =>
    induction X using tensor_induction with
    | zero => simp
    | add A B i j => rw [add_kronecker,map_add,map_add,i,j]
    | tensor A B =>
      induction Y using tensor_induction with
      | zero => simp
      | add C D i j => rw [kronecker_add,map_add,map_add,i,j]
      | tensor C D =>
        rw [Together.test,StarAlgHom.comp_apply,shuffle_test,both,both,both,
          tensor_test,tensor_test,tensor_test,Together.test,Together.test,← mul_kronecker_mul]

variable [Nonempty μ] [Nonempty ι] [Nonempty κ]

lemma pair_mean (u : RealForm f) (v : RealForm g) (h : Together f g)
    (ρ : State μ) (A : Op ((ι × ι) × (κ × κ))) :
    (purification ρ).mean ((Both.commutes h).joint A) = (paired ρ h).mean A := by
  rw [both_shuffle h,StarAlgHom.comp_apply,(u.together v h).both_mean,paired,
    State.onAlgebra_mean]

lemma pair_distance (u : RealForm f) (v : RealForm g) (h : Together f g)
    {ρ : State μ} {δ : ℝ} (p : Within (paired ρ h) ((doubled ρ f).prod (doubled ρ g)) δ) :
    Within ((purification ρ).onAlgebra (Both.commutes h).joint)
      (((purification ρ).onAlgebra (both f)).prod ((purification ρ).onAlgebra (both g))) δ := by
  have a : Within ((purification ρ).onAlgebra (Both.commutes h).joint) (paired ρ h) 0 := by
    apply within_of
    intro A
    rw [State.onAlgebra_mean,pair_mean u v h]
  have b : Within (doubled ρ f) ((purification ρ).onAlgebra (both f)) 0 := by
    apply within_of
    intro A
    rw [State.onAlgebra_mean,u.both_mean]
  have c : Within (doubled ρ g) ((purification ρ).onAlgebra (both g)) 0 := by
    apply within_of
    intro A
    rw [State.onAlgebra_mean,v.both_mean]
  exact ((a.trans p).trans (b.both c)).relax (by linarith)

end Alignment
end Gibbs
