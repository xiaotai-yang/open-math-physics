import JointAreaLaws.Cells.Place

/-! Tensor embeddings of monomials. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Plane Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

def applyOn (e : Z ≃ X × Y) (p : X → X) (x : Z) := e.symm (p (e x).1,(e x).2)

theorem at_mono (e : Z ≃ X × Y) (p : X → X) (a : X → ℂ) :
    onFactor e (mono p a) =
      mono (applyOn e p) (fun x => a (e x).1) := by
  ext x y
  rw [onFactor_apply,submatrix_apply,kroneckerMap_apply,one_apply,mono_entry,mono_entry]
  have he : applyOn e p x = y ↔ p (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 := by
    rw [← e.injective.eq_iff,applyOn,apply_symm_apply,Prod.ext_iff]
  simp only [he]
  split_ifs <;> first | (simp;done) | tauto

theorem left_mono (Y : Type) [Fintype Y] [DecidableEq Y] (p : X → X) (a : X → ℂ) :
    leftOp X Y (mono p a) =
      mono (fun z => (p z.1,z.2)) (fun z => a z.1) := at_mono (Equiv.refl _) p a

theorem right_mono (X : Type) [Fintype X] [DecidableEq X] (p : Y → Y) (a : Y → ℂ) :
    rightOp X Y (mono p a) =
      mono (fun z => (z.1,p z.2)) (fun z => a z.2) := at_mono (prodComm X Y) p a

theorem left_diag (Y : Type) [Fintype Y] [DecidableEq Y] (a : X → ℂ) :
    leftOp X Y (diagonal a) = diagonal (fun z => a z.1) := left_mono _ id _

theorem right_diag (X : Type) [Fintype X] [DecidableEq X] (a : Y → ℂ) :
    rightOp X Y (diagonal a) = diagonal (fun z => a z.2) := right_mono _ id _

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem kron_adj {A : Op X} {B : Op Y} (ha : A.IsHermitian) (hb : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by rw [IsHermitian,conjTranspose_kronecker,ha.eq,hb.eq]

theorem kron_small {A : Op X} {B : Op Y} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) :
    ‖A ⊗ₖ B‖ ≤ 1 :=
  (show ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ from op_kron_le _ _).trans
    (mul_le_one₀ ha (norm_nonneg _) hb)

end JointAreaLaws.Cells
