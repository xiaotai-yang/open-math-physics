import Gibbs.Alignment.Theorem

/-! # Purity of the full canonical vector, and compression onto a pure factor -/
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
variable {x : Ket μ} {ρ σ : State μ}

lemma mean_mat (h : ∀ A, ρ.mean A = σ.mean A) : ρ.mat = σ.mat :=
  trace_identifies h

lemma pure_relabel (p : Pure ρ) (e : ι ≃ μ) : Pure (ρ.relabel e) := by
  obtain ⟨x,h⟩ := p
  refine ⟨x.submatrix e id,?_⟩
  rw [Renders,conjTranspose_submatrix,State.relabel_mat,← show x*xᴴ = ρ.mat from h]
  exact submatrix_mul_equiv x xᴴ e (Equiv.refl Unit) e

lemma Pure.idempotent (p : Pure ρ) : ρ.mat * ρ.mat = ρ.mat := by
  obtain ⟨x,h⟩ := p
  rw [← show x*xᴴ = ρ.mat from h,← Matrix.mul_assoc,Matrix.mul_assoc x xᴴ x,
    unit_star h.unit,Matrix.mul_one]

lemma Pure.collapse (p : Pure ρ) (A : Op μ) :
    ρ.mat * A * ρ.mat = ρ.mean A • ρ.mat := by
  obtain ⟨x,h⟩ := p
  have a : xᴴ * (A*x) = ρ.mean A • (1 : Op Unit) := by
    ext i j : 1
    cases i;cases j
    simp [h.mean A,scalar_entry]
  rw [← show x*xᴴ = ρ.mat from h,← Matrix.mul_assoc,Matrix.mul_assoc x,
    Matrix.mul_assoc x,Matrix.mul_assoc xᴴ,a,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

variable [Nonempty μ]

lemma vec_density (ρ : State μ) :
    Renders (vec (ρ.eval Real.sqrt)) (doubled ρ (StarAlgHom.id ℂ (Op μ))) := by
  let X := vec (ρ.eval Real.sqrt)
  have r : Renders X (state _ (vec_unit ρ)) := renders_state _
  apply (show X*Xᴴ = _ from r).trans
  apply mean_mat
  intro T
  induction T using tensor_induction with
  | zero => simp
  | add A B i j => rw [State.mean_add,State.mean_add,i,j]
  | tensor A B =>
    rw [r.mean,doubled_test]
    unfold X
    rw [vec_action,vec_inner,ρ.sqrt_hermitian.eq]
    rfl

def purification (ρ : State μ) := doubled ρ (StarAlgHom.id ℂ (Op μ))

lemma pure_purification (ρ : State μ) : Pure (purification ρ) := ⟨_,vec_density _⟩

lemma purification_left (ρ : State μ) (A : Op μ) :
    (purification ρ).mean (leftOp μ μ A) = ρ.mean A := by
  rw [purification,left_test,doubled_test,transpose_one,map_one,mul_one,
    trace_mul_comm,Matrix.mul_assoc,ρ.sqrt_square,trace_mul_comm]
  rfl

end Alignment
end Gibbs
