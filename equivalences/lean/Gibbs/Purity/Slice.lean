import Gibbs.Purity.Cost

/-! # Compression onto a pure factor with arbitrary additional registers -/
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

def Slice (σ : State ι) (A : Op (ι × ν)) (B : Op ν) :=
  ∀ C : Op ν, trace (B*C) = trace ((σ.mat ⊗ₖ C) * A)

lemma Slice.mean {A : Op (ι × ν)} {B : Op ν} (h : Slice σ A B) (η : State ν) :
    (σ.prod η).mean A = η.mean B := by
  rw [State.mean,State.mean,State.prod_mat,trace_mul_comm η.mat,h]

omit [DecidableEq ι] in
lemma positive_trace {A B : Op ι} (a : A.PosSemidef) (b : B.PosSemidef) :
    0 ≤ trace (A*B) := by
  obtain ⟨X,rfl⟩ := CKG.psd_factor b
  have t := (a.mul_mul_conjTranspose_same X).trace_nonneg
  rwa [Matrix.mul_assoc,trace_mul_comm X,Matrix.mul_assoc] at t

lemma Slice.pos {A : Op (ι × ν)} {B : Op ν} (h : Slice σ A B)
    (a : A.PosSemidef) : B.PosSemidef := by
  apply psd_of_pairings
  intro C c
  rw [h]
  exact positive_trace (σ.psd.kronecker c) a

lemma Compression.slice (k : Compression f r σ P T) (A : Op (ι × ν)) :
    ∃ B : Op ν, Slice σ A B ∧
      leftOp α ν P * levels ν r A * leftOp α ν P = P ⊗ₖ B := by
  induction A using tensor_induction with
  | zero => exact ⟨0,fun _ => by simp,by simp⟩
  | add A B i j =>
    obtain ⟨X,x,u⟩ := i
    obtain ⟨Y,y,v⟩ := j
    exact ⟨X+Y,fun C => by rw [Matrix.add_mul,Matrix.mul_add,trace_add,trace_add,x,y],
      by rw [map_add,Matrix.mul_add,Matrix.add_mul,u,v,kronecker_add]⟩
  | tensor X Y =>
    refine ⟨σ.mean X • Y,fun C => ?_,?_⟩
    · rw [Matrix.smul_mul,trace_smul,smul_eq_mul,← mul_kronecker_mul,trace_kronecker,
        trace_mul_comm Y]
      rfl
    · rw [levels_tensor,left_test,← mul_kronecker_mul,← mul_kronecker_mul,
        one_mul,mul_one,k.inside,smul_kronecker,kronecker_smul]

end Purity
end Gibbs
