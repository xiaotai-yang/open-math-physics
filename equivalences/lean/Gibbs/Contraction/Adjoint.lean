import Gibbs.Recovery.Contraction

/-! # Bimodule and positivity identities for the trace adjoint -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable (f : Op κ →⋆ₐ[ℂ] Op μ) (A B : Op κ) (X Y : Op μ)

lemma compress_add : compress f (X+Y) = compress f X + compress f Y := by
  apply trace_identifies
  intro M
  rw [Matrix.add_mul _ _ M,trace_add,compress_trace,compress_trace,compress_trace,
    Matrix.add_mul,trace_add]

lemma compress_sub : compress f (X-Y) = compress f X - compress f Y := by
  apply trace_identifies
  intro M
  rw [Matrix.sub_mul _ _ M,trace_sub,compress_trace,compress_trace,compress_trace,
    Matrix.sub_mul,trace_sub]

lemma compress_left : compress f (f A * X) = A * compress f X := by
  apply trace_identifies
  intro M
  rw [compress_trace,Matrix.mul_assoc,trace_mul_comm (f A),Matrix.mul_assoc,
    ← map_mul,← compress_trace,← Matrix.mul_assoc,trace_mul_cycle]

lemma compress_right : compress f (X * f A) = compress f X * A := by
  apply trace_identifies
  intro M
  rw [compress_trace,Matrix.mul_assoc,← map_mul,← compress_trace,Matrix.mul_assoc]

lemma compress_pos {X : Op μ} (h : X.PosSemidef) : (compress f X).PosSemidef := by
  apply psd_of_pairings
  intro K k
  obtain ⟨Z,z⟩ := CKG.psd_factor (Channel.embed_positive f k)
  rw [compress_trace,z,← Matrix.mul_assoc,trace_mul_cycle]
  exact (h.mul_mul_conjTranspose_same _).trace_nonneg

lemma compress_star : compress f Xᴴ = (compress f X)ᴴ := by
  apply trace_identifies
  intro M
  rw [compress_trace]
  apply star_injective
  rw [← trace_conjTranspose,← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    ← embed_star,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
    trace_mul_comm (f _),trace_mul_comm Mᴴ,compress_trace]

end Gibbs.Recovery
