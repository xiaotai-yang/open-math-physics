import Gibbs.Replica.Parallel

/-! # Additive end costs and unchanged propagation speed -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [DecidableEq τ]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ}
  {a b : Spin τ j f}


lemma start (q : Separate a b) :
    ((parallel q).net ι).startCost = (a.net ι).startCost + (b.net ι).startCost := by
  simp only [Network.startCost,Spin.net,parallel,sum_disjSum,Sum.elim_inl,Sum.elim_inr,mul_add]

lemma far (q : Separate a b) (w : τ → ℝ) :
    ((parallel q).net ι).endCost (Sum.elim w w) =
      (a.net ι).endCost w + (b.net ι).endCost w := by
  simp only [Network.endCost,Spin.net,parallel,sum_disjSum,Sum.elim_inl,Sum.elim_inr]

lemma speed (q : Separate a b) {w : τ → ℝ} {v : ℝ}
    (x : (a.net ι).SpeedAt w v) (y : (b.net ι).SpeedAt w v) :
    ((parallel q).net ι).SpeedAt (Sum.elim w w) v := by
  refine ⟨x.1,Sum.rec x.2.1 y.2.1,?_,?_⟩
  · rintro (i|i) h
    · exact x.2.2.1 i (inl_mem_disjSum.mp h)
    · exact y.2.2.1 i (inr_mem_disjSum.mp h)
  · rintro (i|i) h
    · simp only [Spin.net,parallel,Sum.elim_inl,sum_disjSum,sum_empty,add_zero]
      exact x.2.2.2 i (mt inl_mem_disjSum.mpr h)
    · simp only [Spin.net,parallel,Sum.elim_inr,sum_disjSum,sum_empty,zero_add]
      exact y.2.2.2 i (mt inr_mem_disjSum.mpr h)

end Gibbs.Replica
