import ThermalSeparability.Bridge.Reference

/-! Discarding every extra register gives exactly the original pair,
including the order of the two ends. -/
noncomputable section
namespace ThermalSeparability.Bridge
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C G : Λ.Region} {b ε : ℝ}
  (ρ : State Λ.Config) (h : Disjoint A G) (g : C ⊆ G)

theorem joint_blocks {S T U : Λ.Region} (h : S ⊆ U) (g : T ⊆ Uᶜ) (dis : Disjoint S T) :
    (left (regroup (ρ.relabel (blocks h g)))).mat = (joint Λ ρ dis).mat := by
  apply mean_product_equality
  intro X Y
  rw [left_mean,←fst_eq,←together_id,together_mean,joint_mean,
    ←joined_blocks h g,←included h,←included g]
  exact ρ.relabel_mean _ _

theorem joint_swap (dis : Disjoint A C) :
    (flipState (joint Λ ρ dis.symm)).mat = (joint Λ ρ dis).mat := by
  apply mean_product_equality
  intro X Y
  have e := (joint Λ ρ dis.symm).relabel_mean (Equiv.prodComm _ _) (Y ⊗ₖ X)
  have k : (Y ⊗ₖ X).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) = X ⊗ₖ Y := by
    ext i j : 1
    exact mul_comm _ _
  rw [k,joint_mean] at e
  have t : Λ.Supported A (Λ.alg A X) := ⟨_,rfl⟩
  rw [flipState,e,joint_mean,(t.comm (show Λ.Supported C (Λ.alg C Y) from ⟨_,rfl⟩) dis)]

theorem sum_mirrors (G : Λ.Region) (i j : Λ.Config) :
    ∑ u, ∑ w, ρ.eval sqrt i (Λ.split G (u,w)) * star (ρ.eval sqrt j (Λ.split G (u,w))) =
    ρ.mat i j := by
  have e : ρ.eval sqrt * (ρ.eval sqrt)ᴴ = ρ.mat := by rw [root_star,root_sq]
  rw [←e,Matrix.mul_apply,←Equiv.sum_comp (Λ.split G),Fintype.sum_prod_type]
  rfl

theorem original (dis : Disjoint A C) :
    (pairLeft (memory ρ h g)).mat = (joint Λ ρ dis).mat := by
  have ha : A ⊆ Gᶜ := fun _ hi => mem_compl.mpr (disjoint_left.mp h hi)
  rw [←joint_swap ρ dis,flipState,State.relabel_mat,←joint_blocks ρ g ha dis.symm]
  ext ⟨a,c⟩ ⟨b,d⟩ : 1
  rw [pairLeft_mat,memory,onRight,State.relabel_mat]
  simp only [Fintype.sum_prod_type,submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.refl_apply,labels,Equiv.trans_apply,Equiv.prodAssoc_symm_apply,external_entry]
  rw [left_mat,regroup,State.relabel_mat,State.relabel_mat,matPtrace2,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_mirrors ρ G _ _

end ThermalSeparability.Bridge
