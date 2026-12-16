import Gibbs.Remote.Slice
import Gibbs.Contraction.Schwarz

/-! # Recovery commutes with replacing any retained register -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
namespace Recovery.Channel
open Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  (P : Channel j f) {α : Type*} [Fintype α] [DecidableEq α]

lemma pull_sum {β : Type*} {s : Finset β} (B : β → Op μ) :
    P.pull (∑ i ∈ s, B i) = ∑ i ∈ s, P.pull (B i) := by
  apply trace_identifies
  intro X
  rw [trace_mul_comm,adjoint,trace_mul_comm _ X,Finset.mul_sum,Finset.mul_sum,trace_sum,trace_sum]
  exact sum_congr rfl fun _ _ => (P.adjoint _ _).symm

lemma pull_left (A : Op ι) (B : Op μ) : P.pull (f (j A)*B) = j A * P.pull B := by
  rw [pull,pull,← compress_left,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc P.V,
    (P.first A).eq,(P.second A).eq]
  simp only [Matrix.mul_assoc]

lemma pull_right (A : Op ι) (B : Op μ) : P.pull (B*f (j A)) = P.pull B * j A := by
  rw [pull,pull,← compress_right,Matrix.add_mul]
  simp only [Matrix.mul_assoc,(P.first.star A).eq,(P.second.star A).eq]

theorem pull_reset (e : Op α →⋆ₐ[ℂ] Op ι) (σ : State α) (B : Op μ) :
    P.pull (reset (f.comp (j.comp e)) σ B) = reset (j.comp e) σ (P.pull B) := by
  simp only [reset,pull_sum,StarAlgHom.comp_apply,← embed_star,pull_right,pull_left]

end Recovery.Channel
end Gibbs
