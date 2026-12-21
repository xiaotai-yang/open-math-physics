import ThermalSeparability.Receivers.Double

/-!
# Moving one part of the receiver space into the memory

The receiver marginal of the residual problem is a marginal of the
original receivers. Its conditional information decreases by exactly
the charge assigned to the part that moved.
-/
noncomputable section
namespace ThermalSeparability.Receivers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis Predict
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder

variable {R W A B C P U : Type} [Fintype R] [Fintype W] [Fintype A] [Fintype B]
  [Fintype C] [Fintype P] [Fintype U] [DecidableEq R] [DecidableEq W] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq P] [DecidableEq U]

def expand (e : A × C ≃ W) (a : P × U ≃ A) : P × U × C ≃ W :=
  ((Equiv.prodAssoc P U C).symm.trans (a.prodCongr (Equiv.refl _))).trans e

section
omit [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R] [DecidableEq A]
  [DecidableEq P] [DecidableEq U] [DecidableEq C]

omit [Fintype A] [Fintype P] in
theorem read_expand (X : Op (R × W)) (e : A × C ≃ W) (a : P × U ≃ A) :
    read R (expand e a) X = read R a (read R e X) := by
  ext i j : 1
  simp only [read_apply,Fintype.sum_prod_type]
  rfl

omit [Fintype A] [Fintype U] in
theorem remain_first (X : Op (R × W)) (e : A × C ≃ W) (a : P × U ≃ A) :
    read R (Equiv.refl (U × C)) (read R (rev (expand e a)) X) =
      read R (rev a) (read R e X) := by
  ext i j : 1
  simp only [read_apply]
  rw [sum_comm]
  rfl

omit [Fintype C] in
theorem remain_second (X : Op (R × W)) (e : A × C ≃ W) (a : P × U ≃ A) :
    read R (rev (Equiv.refl (U × C))) (read R (rev (expand e a)) X) =
      read R (rev e) X := by
  ext i j : 1
  simp only [read_apply]
  rw [← Equiv.sum_comp a (fun k => X (i.1,rev e (i.2,k)) (j.1,rev e (j.2,k))),
    Fintype.sum_prod_type,sum_comm]
  rfl

end

theorem conditional_congr {ρ σ : State ((R × B) × W)} (he : ρ.mat = σ.mat) :
    conditional ρ = conditional σ := by
  have h : (ungroup ρ).mat = (ungroup σ).mat := by rw [ungroup,ungroup,State.relabel_mat,
    State.relabel_mat,he]
  have h' : (left ρ).mat = (left σ).mat := by rw [left_mat,left_mat,he]
  linarith [(mi_chain ρ).1,(mi_chain σ).1,mi_congr h,mi_congr h']

def shiftEquiv (R B : Type) (e : P × U ≃ W) :
    (R × (B × P)) × U ≃ (R × B) × W where
  toFun x := ((x.1.1,x.1.2.1),e (x.1.2.2,x.2))
  invFun x := ((x.1.1,x.1.2,(e.symm x.2).1),(e.symm x.2).2)
  left_inv x := by simp
  right_inv x := by simp

def shift (ρ : State ((R × B) × W)) (e : P × U ≃ W) :=
  ρ.relabel (shiftEquiv R B e)

variable (ρ : State ((R × B) × W)) (e : P × U ≃ W)

theorem shift_left : (left (shift ρ e)).mat = (ungroup (part ρ e)).mat := by
  rw [left_mat,shift,State.relabel_mat,ungroup,State.relabel_mat,part_mat];rfl

theorem shift_rim : (rimState (shift ρ e)).mat = read R (rev e) (rimState ρ).mat := by
  ext i j : 1
  simp only [rimState,left_mat,State.relabel_mat,shift,matPtrace2,submatrix_apply,
    Fintype.sum_prod_type,read_apply]
  rw [sum_comm]
  rfl

theorem shift_total : mutualInfo (ungroup (shift ρ e)) = mutualInfo (ungroup ρ) := by
  let q := (Equiv.prodAssoc B P U).trans ((Equiv.refl B).prodCongr e)
  have hh : (ungroup (shift ρ e)).mat = (onRight (ungroup ρ) q).mat := by
    simp only [ungroup,shift,onRight,State.relabel_mat];rfl
  exact (mi_congr hh).trans (onRight_info _ _)

theorem shift_cost :
    conditional (shift ρ e) + conditional (part ρ e) = conditional ρ := by
  have he := (mi_chain (shift ρ e)).1
  rw [shift_total,mi_congr (shift_left ρ e),(mi_chain (part ρ e)).1,
      mi_congr (part_ref _ _),(mi_chain ρ).1] at he
  linarith

def putUnit (W : Type) := Equiv.prodUnique W Unit

theorem cost_unit :
    conditional (part ρ (putUnit W)) = conditional ρ := by
  apply conditional_congr
  rw [part_mat]
  ext i j : 1
  rw [read_apply,Fintype.sum_unique]
  rfl

end ThermalSeparability.Receivers
