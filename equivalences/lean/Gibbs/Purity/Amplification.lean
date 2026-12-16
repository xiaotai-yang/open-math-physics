import Gibbs.Purity.Slice

/-! # Tensoring the compression with an arbitrary memory -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {α ν : Type*} [Fintype α] [DecidableEq α] [Fintype ν] [DecidableEq ν]
  {P : Op α} {T : Matrix α μ ℂ} {σ : State ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {r : Op ι →⋆ₐ[ℂ] Op α}

lemma Compression.amplify (k : Compression f r σ P T) (A : Op (ι × ν)) :
    (T ⊗ₖ (1 : Op ν)) * levels ν f A = levels ν r A * (T ⊗ₖ (1 : Op ν)) := by
  induction A using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,map_add,Matrix.mul_add,Matrix.add_mul,i,j]
  | tensor X Y => rw [levels_tensor,levels_tensor,← mul_kronecker_mul,← mul_kronecker_mul,
      k.intertwines,one_mul,mul_one]

lemma Compression.amplified_bound (k : Compression f r σ P T) (ν : Type*)
    [Fintype ν] [DecidableEq ν] :
    (1 - (T ⊗ₖ (1 : Op ν)) * (T ⊗ₖ (1 : Op ν))ᴴ).PosSemidef := by
  have x := Channel.embed_positive (leftOp α ν) (gram_other k.bound)
  rw [map_sub,map_one,left_test] at x
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul]
  exact x

lemma Compression.positive_lift (k : Compression f r σ P T) {A : Op (ι × ν)}
    (a : A.PosSemidef) :
    (levels ν r A - (T ⊗ₖ (1 : Op ν)) * levels ν f A * (T ⊗ₖ (1 : Op ν))ᴴ).PosSemidef := by
  obtain ⟨C,rfl⟩ := CKG.psd_factor a
  have s := (k.amplified_bound ν).conjTranspose_mul_mul_same (levels ν r C)
  have t := congrArg Matrix.conjTranspose (k.amplify Cᴴ)
  rw [conjTranspose_mul,conjTranspose_mul,← embed_star,← embed_star,conjTranspose_conjTranspose] at t
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← Matrix.mul_assoc _ _ (_ᴴ),
    ← embed_star,← k.amplify,Matrix.mul_assoc _ (_ᴴ),← t] at s
  rw [map_mul,map_mul,← Matrix.mul_assoc _ (levels ν f Cᴴ)]
  simpa only [Matrix.mul_assoc] using s

end Purity
end Gibbs
