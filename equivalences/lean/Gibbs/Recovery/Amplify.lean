import Gibbs.Recovery.Channel

/-! # Recovery with any untouched ancillary register -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
namespace Channel
variable {f : Op κ →⋆ₐ[ℂ] Op μ} {j : Op ι →⋆ₐ[ℂ] Op κ}
  {X Y W : Op μ} {σ : State κ}
variable (P : Channel j f) {α : Type*} [Fintype α] [DecidableEq α]

def withMemory (A : Op (κ × α)) :=
  (leftOp μ α P.W)ᴴ * levels α f A * leftOp μ α P.W +
  (leftOp μ α P.V)ᴴ * levels α f A * leftOp μ α P.V

theorem completely_positive {A : Op (κ × α)} (h : A.PosSemidef) :
    (P.withMemory A).PosSemidef :=
  ((embed_positive (levels α f) h).conjTranspose_mul_mul_same _).add
    ((embed_positive (levels α f) h).conjTranspose_mul_mul_same _)

lemma memory_block (A : Op (κ × α)) (i l : α) :
    blockMap i l (P.withMemory A) = P.map (blockMap i l A) := by
  have q (U : Op μ) : blockMap i l ((leftOp μ α U)ᴴ * levels α f A * leftOp μ α U) =
      Uᴴ * f (blockMap i l A) * U := by
    have k := pushed (levels α f A) Uᴴ i l
    rw [embed_star,conjTranspose_conjTranspose,block_levels,conjTranspose_conjTranspose] at k
    exact k
  rw [withMemory,map_add,q,q]
  rfl

omit [DecidableEq μ] [DecidableEq α] in
lemma sum_blocks (A : Op (μ × α)) : trace A = ∑ i, trace (blockMap i i A) := by
  rw [Matrix.trace,Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem trace_memory (A : Op (κ × α)) :
    trace (P.withMemory A) = trace A := by
  rw [sum_blocks,sum_blocks A]
  exact sum_congr rfl fun i _ => by rw [memory_block,trace_map]

end Channel
end Gibbs.Recovery
