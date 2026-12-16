import Gibbs.Replica.Retained

/-! # An arbitrary common outer potential and two choices of the inner Hamiltonian -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype α] [DecidableEq α]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op α →⋆ₐ[ℂ] Op μ}
  {D E : Energy μ} {X Y : Op μ} {δ ε : ℝ}

open Contraction.Flag

def Common (j : Op ι →⋆ₐ[ℂ] Op κ) (f : Op κ →⋆ₐ[ℂ] Op μ) (T : Op μ)
    (D E : Energy μ) :=
  ∃ (A B : Op ι) (V : Op μ), A.IsHermitian ∧ B.IsHermitian ∧ V.IsHermitian ∧
    (∀ Y, Commute V (f Y)) ∧ D.mat = T + f (j A) + V ∧ E.mat = T + f (j B) + V

lemma common_flag [Nonempty μ] {T : Op μ} (b : Common j f T D E) :
    ∃ (W : Op (ι × Bool)) (U : Op (μ × Bool)), W.IsHermitian ∧ U.IsHermitian ∧
      (∀ Y, Commute U (levels Bool f Y)) ∧
      (joint D E).mat = leftOp μ Bool T + levels Bool f (levels Bool j W) + U := by
  obtain ⟨A,B,V,x,y,z,o,w,v⟩ := b
  let t (G : Energy μ) : Op ι := (log G.Z:ℂ) • (1:Op ι)
  have u (G : Energy μ) : (t G).IsHermitian := by
    unfold t
    rw [Matrix.IsHermitian,conjTranspose_smul,conjTranspose_one,Complex.star_def,Complex.conj_ofReal]
  refine ⟨diag (A+t D) (B+t E),leftOp μ Bool V,diag_herm (x.add (u D)) (y.add (u E)),
    embed_hermitian _ z,level_commute o,?_⟩
  rw [Gibbs.Replica.joint_mat,← diag_left T,← diag_left V,diag_map,diag_map,diag_add,diag_add]
  simp only [t,map_add,map_smul,map_one,offset,w,v]
  congr 1 <;> abel

end Gibbs.Replica
