import Gibbs.Double.Marginals
import Gibbs.Recovery.Tilt

/-! # Pure vectors as one-column matrices -/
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

abbrev Ket (μ : Type*) := Matrix μ Unit ℂ

def Renders (x : Ket μ) (ρ : State μ) := x * xᴴ = ρ.mat

def unitVec (x : Ket μ) : Prop := trace (xᴴ*x) = 1

def Pure (ρ : State μ) := ∃ x, Renders x ρ

variable {x y : Ket μ} {ρ σ : State μ}

lemma Renders.unit (p : Renders x ρ) : unitVec x := by
  rw [unitVec,trace_mul_comm,show x*xᴴ = _ from p,ρ.trace_mat]

lemma Renders.mean (p : Renders x ρ) (A : Op μ) :
    ρ.mean A = trace (xᴴ * (A*x)) := by
  rw [State.mean,← show x*xᴴ = ρ.mat from p,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

omit [DecidableEq μ] in
lemma scalar_entry (A : Op Unit) : trace A = A () () := by simp [Matrix.trace]

omit [DecidableEq μ] in
lemma unit_star (p : unitVec x) : xᴴ * x = 1 := by
  rw [unitVec,scalar_entry] at p
  ext i j : 1
  cases i; cases j
  simpa using p

def state (x : Ket μ) (p : unitVec x) : State μ :=
  State.ofMatrix (x*xᴴ) (CkgGap.posSemidef_mul_conjTranspose_self _)
    ((trace_mul_comm _ _).trans p)

lemma renders_state (p : unitVec x) : Renders x (state x p) :=
  (State.ofMatrix_mat _ _ _).symm

def vec (X : Matrix μ κ ℂ) : Ket (μ × κ) := Matrix.of fun p _ => X p.1 p.2

omit [DecidableEq μ] [DecidableEq κ] in
lemma vec_inner (X Y : Matrix μ κ ℂ) :
    trace ((vec X)ᴴ * vec Y) = trace (Xᴴ * Y) := by
  rw [scalar_entry,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,vec,of_apply]

omit [DecidableEq μ] [DecidableEq κ] in
lemma vec_action (X : Matrix μ κ ℂ) (A : Op μ) (B : Op κ) :
    (A ⊗ₖ B) * vec X = vec (A * X * Bᵀ) := by
  ext ⟨i,j⟩ z : 1
  simp only [vec,Matrix.mul_apply,of_apply,kroneckerMap_apply,Fintype.sum_prod_type,
    transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma vec_unit (ρ : State μ) : unitVec (vec (ρ.eval Real.sqrt)) := by
  rw [unitVec,vec_inner,ρ.sqrt_hermitian.eq,ρ.sqrt_square,ρ.trace_mat]

end Alignment
end Gibbs
