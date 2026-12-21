import ThermalSeparability.Recovery.Isometry

/-!
One more emission is added to the receiver history. The history stays
on the receiver side, so its mutual information with the reference is
bounded by that of the original memory.
-/
noncomputable section
namespace ThermalSeparability.Recovery
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Receivers
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {R W B Y : Type} [Fintype R] [Fintype W] [Fintype B] [Fintype Y]
  [DecidableEq R] [DecidableEq W] [DecidableEq B] [DecidableEq Y]

def reorder (R W B Y : Type) : (R × (W × Y)) × B ≃ (R × W) × (B × Y) where
  toFun i := ((i.1.1,i.1.2.1),i.2,i.1.2.2)
  invFun i := ((i.1.1,i.1.2,i.2.2),i.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def memoryOrder (W B Y : Type) : (W × Y) × B ≃ W × (B × Y) where
  toFun i := (i.1.1,i.2,i.1.2)
  invFun i := ((i.1,i.2.2),i.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def grow (τ : State ((R × W) × B)) {V : Matrix (B × Y) B ℂ} (hv : Vᴴ*V = 1) :=
  (via τ (lift_isometry (R × W) hv)).relabel (reorder R W B Y)

variable (τ : State ((R × W) × B)) {V : Matrix (B × Y) B ℂ} (hv : Vᴴ*V = 1)

theorem grow_total : mutualInfo (ungroup (grow τ hv)) = mutualInfo (ungroup τ) := by
  have e : (ungroup (grow τ hv)).mat =
      (onRight (ungroup (via τ (lift_isometry (R × W) hv))) (memoryOrder W B Y)).mat := by
    simp only [grow,ungroup,onRight,State.relabel_mat];rfl
  exact (mi_congr e).trans ((onRight_info _ _).trans (via_outer_info hv τ))

theorem grow_old :
    (pairLeft (left (grow τ hv))).mat = (left τ).mat := by
  rw [← (via_right_preserves τ hv).1]
  ext i j : 1
  rw [pairLeft_mat,left_mat,grow,State.relabel_mat,left_mat]
  simp only [matPtrace2,Fintype.sum_prod_type,submatrix_apply]
  rw [sum_comm]
  rfl

omit [Fintype Y] [DecidableEq Y] in
theorem via_rim_entry {D : Type} [Fintype D] [DecidableEq D]
    {U : Matrix D B ℂ} (h : Uᴴ * U = 1) :
    (rimState (via τ (lift_isometry (R × W) h))).mat =
      (via (rimState τ) (lift_isometry R h)).mat := by
  ext ⟨i,d⟩ ⟨j,k⟩ : 1
  simp only [rimState,left_mat,State.relabel_mat,via_mat,matPtrace2,submatrix_apply,
    spectator_entry, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  rfl

theorem grow_memory :
    (rimState (grow τ hv)).mat = (pairLeft (via (rimState τ) (lift_isometry R hv))).mat := by
  ext i j : 1
  rw [pairLeft_mat,← via_rim_entry τ hv]
  simp only [rimState,left_mat,grow,State.relabel_mat,matPtrace2,submatrix_apply,Fintype.sum_prod_type]
  rw [sum_comm]
  rfl

theorem grow_new :
    (pairRight (left (grow τ hv))).mat =
      (pairRight (via (rimState τ) (lift_isometry R hv))).mat := by
  ext i j : 1
  rw [pairRight_mat,pairRight_mat,←via_rim_entry τ hv]
  simp only [rimState,left_mat,grow,State.relabel_mat,matPtrace2,submatrix_apply]
  rw [sum_comm]
  rfl

end ThermalSeparability.Recovery
