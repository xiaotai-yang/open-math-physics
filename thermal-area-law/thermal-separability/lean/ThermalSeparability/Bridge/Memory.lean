import ThermalSeparability.Bridge.Entries

/-! Across the cut Gᶜ : G take the canonical purification.
The physical factor C inside G comes first in the right memory.
The matrix below is the purification with these tensor indices. -/
noncomputable section
namespace ThermalSeparability.Bridge
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d R l p r : ℕ} {Λ : Box D d} {A C G : Λ.Region} {b ε : ℝ}
  (ρ : State Λ.Config) (h : Disjoint A G) (g : C ⊆ G)

def labels (g : C ⊆ G) :
    Λ.Basis C × Λ.Basis (G \ C) × Λ.Basis G ≃ Λ.Basis G × Λ.Basis G :=
  (Equiv.prodAssoc _ _ _).symm.trans ((part g).prodCongr (Equiv.refl _))

def external (ρ : State Λ.Config) (h : Disjoint A G) :=
  pairRight (wide (ends Λ ρ h))

def memory (ρ : State Λ.Config) (h : Disjoint A G) (g : C ⊆ G) :=
  onRight (external ρ h) (labels g)

def vector (ρ : State Λ.Config) (g : C ⊆ G) :
    Matrix (Λ.Basis Gᶜ × Λ.Basis Gᶜ) (Λ.Basis C × Λ.Basis (G \ C) × Λ.Basis G) ℂ :=
  Matrix.of fun x y => ρ.eval sqrt (Λ.split G (part g (y.1,y.2.1),x.1)) (Λ.split G (y.2.2,x.2))

theorem external_entry (a b : Λ.Basis A) (i j u v : Λ.Basis G) :
    (external ρ h).mat (a,i,u) (b,j,v) =
      ∑ x, ∑ w : Λ.Basis Gᶜ, ρ.eval sqrt (Λ.split G (i,ab h (a,x))) (Λ.split G (u,w)) *
        star (ρ.eval sqrt (Λ.split G (j,ab h (b,x))) (Λ.split G (v,w))) := by
  rw [external,pairRight_mat,wide_mat,ends,State.relabel_eval]
  refine sum_congr rfl fun x _ => ?_
  rw [←Equiv.sum_comp (ab h),gram,Matrix.mul_apply]
  rfl

theorem first_in (G : Λ.Region) (M : Op (Λ.Basis G)) :
    renameOp (Λ.split G) (Λ.alg G M) = fstOp _ _ M := by
  ext a b : 1
  change (M ⊗ₖ (1:Op (Λ.Basis Gᶜ))) ((Λ.split G).symm (Λ.split G a))
    ((Λ.split G).symm (Λ.split G b)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem included {S U : Λ.Region} (k : S ⊆ U) (M : Op (Λ.Basis S)) :
    Λ.alg S M = Λ.alg U (renameOp (part k).symm (fstOp _ _ M)) :=
  (Λ.lift_partition (union_sdiff_of_subset k) disjoint_sdiff_self_right M).symm

theorem external_reference :
    Reference ρ (Λ.alg G) (Λ.alg A) (flipState (external ρ h)) := by
  have sub : A ⊆ Gᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp h hx)
  have e (M : Op (Λ.Basis A)) :
      renameOp (Λ.split G) (Λ.alg A M) = sndOp _ _ (renameOp (ab h).symm (fstOp _ _ M)) := by
    rw [included sub]
    exact Strip.split_right G _
  intro i j u v a b
  rw [ref_trace ρ _ _ (Λ.split G) (ab h) (first_in G) e,flipState,State.relabel_mat]
  exact external_entry ρ h _ _ _ _ _ _

theorem purifies : (vector ρ g)ᴴ * vector ρ g = (right (memory ρ h g)).matᵀ := by
  rw [memory,onRight_right,State.relabel_mat,right_mat]
  ext ⟨c,x,u⟩ ⟨d,y,v⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,transpose_apply,submatrix_apply,matPtrace1]
  simp only [labels,Equiv.trans_apply,Equiv.prodAssoc_symm_apply,Equiv.prodCongr_apply,
    Prod.map_apply,Equiv.refl_apply,external_entry,conjTranspose_apply,vector,of_apply]
  rw [←Equiv.sum_comp (ab h),Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
  exact mul_comm _ _

end ThermalSeparability.Bridge
