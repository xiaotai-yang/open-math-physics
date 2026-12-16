import Gibbs.Recovery.Orbit
import Gibbs.Recovery.Distance
import Gibbs.Remote.Tensor

/-! # Comparing the local states of two amplitudes -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (f : Op κ →⋆ₐ[ℂ] Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ)
  {X Y : Op μ} {U : Op (κ × ι)} {ρ σ : State (κ × ι)}

lemma act_one (X : Op μ) : act f e 1 X = X := by
  rw [← one_kronecker_one,act_tensor,transpose_one,map_one,map_one,one_mul,mul_one]

lemma norm_action (u : U ∈ Matrix.unitaryGroup (κ × ι) ℂ) (X : Op μ) :
    matHsNorm (act f e U X) = matHsNorm X := by
  have t : Uᴴ * U = 1 := u.1
  rw [matHsNorm,matHsNormSq,matInner,act_adjoint,← act_mul,t,act_one]
  rfl

lemma act_diff (U : Op (κ × ι)) (X Y : Op μ) :
    act f e U (X-Y) = act f e U X - act f e U Y := by
  simp only [act,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

variable {f e}

lemma vector_norm (v : VectorState f e X ρ) : matHsNorm X = 1 := by
  have p := v 1
  rw [act_one,State.mean_one] at p
  exact hs_one p

theorem vector_distance (a : VectorState f e X ρ) (b : VectorState f e Y σ) :
    trNorm (ρ.mat - σ.mat) ≤ 2 * matHsNorm (X-Y) := by
  letI := ρ.has_index
  apply trNorm_le_of_forall_unitary
  intro U u
  rw [← State.mean_sub_eq,← a,← b]
  have eq : Xᴴ * act f e U X - Yᴴ * act f e U Y =
      (X-Y)ᴴ * act f e U X + Yᴴ * act f e U (X-Y) := by
    rw [conjTranspose_sub,act_diff,Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [← trace_sub,eq,trace_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_trace_mul_le_hsNorm _ _) (norm_trace_mul_le_hsNorm _ _)).trans
  rw [matHsNorm_conjTranspose,matHsNorm_conjTranspose,norm_action _ _ u,norm_action _ _ u,
    vector_norm a,vector_norm b,mul_one,one_mul,two_mul]

end Double
end Gibbs
