import JointAreaLaws.Distill.Grid
import JointAreaLaws.Paths

/-! Every crossing edge is longitudinal and lies in a unique row. -/
noncomputable section
namespace JointAreaLaws.Distill
open Finset Real Matrix Gibbs Equiv
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536

namespace Grid
variable {D d : ℕ} (Λ : Box 1 d) (w : Fin D → ℕ)

theorem crossing (A : Λ.Region) (x y : (grid Λ w).Point) (hx : x ∈ (rows Λ w).allRows A)
    (hy : y ∉ (rows Λ w).allRows A) :
    (grid Λ w).distance x y = 1 ↔ (locate Λ w x).1 = (locate Λ w y).1 ∧
      Λ.distance (locate Λ w x).2 (locate Λ w y).2 = 1 := by
  have hu : Λ.distance (locate Λ w x).2 (locate Λ w y).2 ≠ 0 := by
    intro h
    apply hy
    rw [Tiling.mem_all] at hx ⊢
    change (locate Λ w y).2 ∈ A
    rw [← Λ.distance_zero h];exact hx
  rw [metric]
  constructor
  · intro h
    refine ⟨?_,by omega⟩
    funext i
    have he := single_le_sum (f := fun j => Nat.dist ((locate Λ w x).1 j).val
      ((locate Λ w y).1 j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp only at he
    exact Fin.ext (Nat.eq_of_dist_eq_zero (by omega))
  rintro ⟨he,h⟩
  simp [he,h]

def edges {k d : ℕ} (Λ : Box k d) (A : Λ.Region) :=
  univ.filter fun e : Λ.Point × Λ.Point => e.1 ∈ A ∧ e.2 ∉ A ∧ Λ.distance e.1 e.2 = 1

theorem mem_edges {k d : ℕ} (Λ : Box k d) (A : Λ.Region) (x y) :
    (x,y) ∈ edges Λ A ↔ x ∈ A ∧ y ∉ A ∧ Λ.distance x y = 1 := by simp [edges]

def extendEdge (p : Site w × Λ.Point × Λ.Point) : (grid Λ w).Point × (grid Λ w).Point :=
  ((locate Λ w).symm (p.1,p.2.1),(locate Λ w).symm (p.1,p.2.2))

theorem edge_injective : Function.Injective (extendEdge Λ w) := by
  rintro ⟨i,x,y⟩ ⟨j,z,u⟩ h
  simp [extendEdge] at h
  have ha := Prod.mk.inj ((locate Λ w).symm.injective h.1)
  have hb := Prod.mk.inj ((locate Λ w).symm.injective h.2)
  exact Prod.ext ha.1 (Prod.ext ha.2 hb.2)

theorem boundary (A : Λ.Region) :
    (grid Λ w).boundary ((rows Λ w).allRows A) = Fintype.card (Site w) * Λ.boundary A := by
  let B := (rows Λ w).allRows A
  have he : edges (grid Λ w) B =
      (univ ×ˢ edges Λ A).image (extendEdge Λ w) := by
    ext ⟨x,y⟩
    rw [mem_edges,mem_image]
    constructor
    · rintro ⟨hx,hy,h⟩
      obtain ⟨hi,hd⟩ := (crossing Λ w A x y hx hy).mp h
      refine ⟨((locate Λ w x).1,(locate Λ w x).2,(locate Λ w y).2),
        mem_product.mpr ⟨mem_univ _,(mem_edges _ _ _ _).mpr ⟨?_,?_,hd⟩⟩,?_⟩
      · exact (Tiling.mem_all _ _ _).mp hx
      · exact mt ((rows Λ w).mem_all A y).mpr hy
      apply Prod.ext
      · exact (locate Λ w).symm_apply_apply _
      change (locate Λ w).symm ((locate Λ w x).1,(locate Λ w y).2) = y
      rw [hi,Prod.mk.eta,symm_apply_apply]
    rintro ⟨⟨i,z,u⟩,hp,hh⟩
    obtain ⟨hz,hu,hd⟩ := (mem_edges _ _ _ _).mp (mem_product.mp hp).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    simp only [B,Tiling.mem_all,rows,metric,apply_symm_apply,Nat.dist_self,sum_const_zero,
      add_zero]
    exact ⟨hz,hu,hd⟩
  change (edges _ B).card = _ * (edges Λ A).card
  rw [he,card_image_of_injective _ (edge_injective _ _),card_product,card_univ]

theorem row_count : Fintype.card (Site w) = ∏ i,(w i+1) := by
  simp only [Site,Fintype.card_pi,Fintype.card_fin]

end Grid
end JointAreaLaws.Distill
