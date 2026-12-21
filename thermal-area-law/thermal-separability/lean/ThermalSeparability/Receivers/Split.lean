import ThermalSeparability.Receivers.Panel

/-! Restricting the receiver list commutes with prediction at every
fixed rotation. The unchanged memory marginal is essential here. -/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Predict
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {R W A B C D : Type} [Fintype R] [Fintype W] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq R] [DecidableEq W] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq D]

variable (ρ : State ((R × B) × W)) (e : A × C ≃ W)

theorem part_faithful {ν : State (R × W)} (hp : ν.Faithful) (e : A × C ≃ W) :
    (part ν e).Faithful :=
  faithful_left (faithful_relabel (faithful_relabel hp _) _)

theorem rim_part :
    (rimState (part ρ e)).mat = read R e (rimState ρ).mat := by
  ext i j : 1
  simp only [rimState,left_mat,State.relabel_mat,part_mat,read,LinearMap.coe_mk,AddHom.coe_mk,
    matPtrace2,submatrix_apply,of_apply,outerEquiv,Equiv.coe_fn_symm_mk]
  exact sum_comm

theorem back_part :
    (right (ungroup (part ρ e))).mat = read B e (right (ungroup ρ)).mat := by
  ext i j : 1
  simp only [right_mat,ungroup,State.relabel_mat,part_mat,read,LinearMap.coe_mk,AddHom.coe_mk,
    matPtrace1,submatrix_apply,of_apply,Equiv.prodAssoc_symm_apply]
  exact sum_comm

omit [Fintype R] [Fintype W] [Fintype A] [DecidableEq R] [DecidableEq W] [DecidableEq A] [DecidableEq C] in
theorem read_apply (X : Op (R × W)) (i j : R × A) :
    read R e X i j = ∑ k : C, X (i.1,e (i.2,k)) (j.1,e (j.2,k)) := rfl

omit [DecidableEq C] in
theorem read_left (X : Op (R × W)) (L : Op R) :
    read R e (fstOp R W L * X) = fstOp R A L * read R e X := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  simp [read_apply,Matrix.mul_apply,fst_eq, Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply, mul_ite,ite_mul,Finset.mul_sum]
  exact sum_comm

omit [DecidableEq C] in
theorem read_right (X : Op (R × W)) (L : Op R) :
    read R e (X * fstOp R W L) = read R e X * fstOp R A L := by
  ext ⟨a,i⟩ ⟨b,j⟩ : 1
  simp [read_apply, Matrix.mul_apply,fst_eq, Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.one_apply, mul_ite,Finset.sum_mul]
  exact sum_comm

theorem cp_congr_state {σ τ : State A} (h : σ.mat = τ.mat)
    (hs : σ.Faithful) (ht : τ.Faithful) (z : ℂ) : cp σ z = cp τ z := by
  rw [cp_exp hs,cp_exp ht,σ.eval_congr τ h]

theorem choi_part {ρ : State ((R × B) × W)} (hp : ρ.Faithful) (t : ℝ) :
    choi (part ρ e) t = read B e (choi ρ t) := by
  have hm : (right (left (part ρ e))).mat = (right (left ρ)).mat := by
    rw [right_mat,part_ref,right_mat]
  have he := cp_congr_state hm (faithful_right (faithful_left (part_faithful hp e)))
    (faithful_right (faithful_left hp))
  simp only [choi,localChoi,he,←embed_star,read_right,read_left,back_part]

omit [Fintype R] [Fintype W] [Fintype A] [DecidableEq R] [DecidableEq W]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem read_send (T : Op (B × W)) (X : Op (R × B)) :
    read R e (send T X) = send (read B e T) X := by
  ext i j : 1
  simp only [read_apply,send,Matrix.of_apply,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem output_part {ρ : State ((R × B) × W)} (hp : ρ.Faithful) (t : ℝ) :
    output (part ρ e) t = read R e (output ρ t) := by
  rw [output,part_ref,choi_part e hp,output,read_send]

end ThermalSeparability.Receivers
