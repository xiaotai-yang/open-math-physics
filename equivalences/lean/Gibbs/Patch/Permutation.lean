import Gibbs.Patch.Target

/-! # Relabelling tensor factors is a unitary operation -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ : State μ} {δ : ℝ} {U V : Op μ}

def perm (e : μ ≃ μ) : Op μ := (1 : Op μ).submatrix e (Equiv.refl μ)

omit [Fintype μ] in
lemma perm_adjoint (e : μ ≃ μ) :
    (perm e)ᴴ = (1 : Op μ).submatrix (Equiv.refl μ) e := by
  rw [perm,conjTranspose_submatrix,conjTranspose_one]

lemma permute (e : μ ≃ μ) (X : Op μ) : perm e * X * (perm e)ᴴ = renameOp e X := by
  rw [perm_adjoint,perm,one_submatrix_mul,mul_submatrix_one,submatrix_submatrix]
  rfl

lemma perm_unitary (e : μ ≃ μ) : perm e ∈ unitary (Op μ) := by
  constructor
  · rw [star_eq_conjTranspose,perm_adjoint,perm,submatrix_mul_equiv,one_mul,submatrix_one_equiv]
  have h := permute e (1 : Op μ)
  rw [mul_one,map_one] at h
  exact h

lemma state_mean (u : U ∈ unitary (Op μ)) (ρ : State μ) (X : Op μ) :
    (ρ.conjBy u).mean X = ρ.mean (Uᴴ * X * U) := by
  rw [State.mean,State.mean,State.mat,State.eval_conjBy,State.mat,
    Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm U]
  simp only [Matrix.mul_assoc]

lemma rotate_close (u : U ∈ unitary (Op μ)) (h : Within ρ σ δ) :
    Within (ρ.conjBy u) (σ.conjBy u) δ :=
  (state_contraction (T := fun τ : State μ => τ.conjBy u)
    (fun X => ⟨Uᴴ * X * U,fun τ => state_mean u τ X⟩) ρ σ).trans h

lemma together_rotate (u : U ∈ unitary (Op μ)) (v : V ∈ unitary (Op μ)) (ρ : State μ) :
    Within ((ρ.conjBy v).conjBy u) (ρ.conjBy ((unitary _).mul_mem u v)) 0 := by
  apply within_of
  intro A
  rw [state_mean,state_mean,state_mean,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma perm_state (e : μ ≃ μ) (ρ : State μ) :
    (ρ.conjBy (perm_unitary e)).mat = (ρ.relabel e).mat := by
  rw [State.mat,State.eval_conjBy,permute,State.relabel_mat]
  rfl

end Patch
end Gibbs
