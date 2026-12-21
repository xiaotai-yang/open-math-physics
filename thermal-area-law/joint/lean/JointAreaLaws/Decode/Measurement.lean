import JointAreaLaws.Decode.Read

/-! Data processing on the first factor, proved by keeping a coherent
copy of the classical outcome and applying strong subadditivity. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset Equiv CkgGap Plane
open scoped ComplexOrder MatrixOrder Kronecker
variable {X Y Z Q : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq Q]

def both (X Q Y Z : Type) : ((X × Q × Y) × Z) ≃ X × Q × Y × Z where
  toFun p := (p.1.1,p.1.2.1,p.1.2.2,p.2)
  invFun p := ((p.1,p.2.1,p.2.2.1),p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (f : X → Q) (ρ : State ((X × Y) × Z))

def outcome := (read f (orient ρ)).relabel (Equiv.prodAssoc _ _ _)
def record := (copy f (orient ρ)).relabel (both X Q Y Z)

theorem record_total : S (record f ρ) = S ρ := by
  simp only [record,S_relabel,copy,push_entropy,orient]

theorem record_left : (left (record f ρ)).mat = (copy f (left ρ)).mat := by
  rw [record,left_mat,State.relabel_mat]
  ext ⟨x,q,y⟩ ⟨v,r,z⟩
  simp only [matPtrace2,submatrix_apply,both,coe_fn_mk,stamp_entry,orient,State.relabel_mat,
    Equiv.prodAssoc_symm_apply,left_mat]
  by_cases h : f x = q ∧ f v = r <;> simp [h]

theorem outcome_left : (left (outcome f ρ)).mat = (read f (left ρ)).mat := by
  rw [outcome,left_mat,State.relabel_mat]
  ext ⟨q,y⟩ ⟨r,z⟩
  simp only [matPtrace2,submatrix_apply,Equiv.prodAssoc_apply,read_entry,orient,State.relabel_mat,
    Equiv.prodAssoc_symm_apply,left_mat,ite_sum_zero]
  exact sum_comm

theorem outcome_right :
    (right (orient (outcome f ρ))).mat = (right (orient ρ)).mat := by
  rw [orient,outcome,State.relabel_cancel,read_right]

theorem record_right :
    (right (orient (record f ρ))).mat = (outcome f ρ).mat := by
  rw [orient,record,right_mat,State.relabel_mat,State.relabel_mat,
    outcome,State.relabel_mat,read,right_mat]
  rfl

theorem outcome_center :
    (right (left (outcome f ρ))).mat = (right (left ρ)).mat := by
  rw [right_mat,outcome_left]
  exact (right_mat _).symm.trans (read_right f _)

theorem measure_le [Nonempty X] [Nonempty Q] [Nonempty Y] [Nonempty Z] :
    conditional (outcome f ρ) ≤ conditional ρ := by
  have hh := ssa (record f ρ)
  have hu : (right (left (record f ρ))).mat = (left (outcome f ρ)).mat := by
    rw [right_mat,record_left,outcome_left,read,right_mat]
  have ht : S (left (record f ρ)) = S (left ρ) := (S_congr (record_left f ρ)).trans
    (push_entropy _ _ _)
  rw [record_total,ht,S_congr hu,S_congr (record_right _ _)] at hh
  rw [conditional,conditional,S_congr (outcome_right f ρ),S_congr (outcome_center f ρ)]
  linarith

end JointAreaLaws.Decode
