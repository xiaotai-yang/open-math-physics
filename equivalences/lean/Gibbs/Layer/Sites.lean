import Gibbs.Layer.Local

/-! # The physical on-site operators are unchanged by inclusion -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

def point (i : Λ.map φ ⊆ Q) (x : Λ) : Q := ⟨φ x,i (mem_map_of_mem φ x.property)⟩

lemma point_sub (i : Λ.map φ ⊆ Q) (x : Λ) (A : Op Bool) :
    put i (atSite x A) = atSite (point i x) A := by
  classical
  have b : renameOp (bits φ Λ) (atSite x A) = atSite (site φ Λ x) A := by
    change (atSite x A).submatrix _ _ = _
    ext s t : 1
    rw [submatrix_apply,atSite_apply,atSite_apply,agree,map_singleton]
    rfl
  rw [put,StarAlgHom.comp_apply,b]
  simp only [atSite,StarAlgHom.comp_apply,localOp_trans]
  rfl

lemma point_injective (i : Λ.map φ ⊆ Q) : Function.Injective (point i) :=
  fun _ _ e => Subtype.ext (φ.injective (congrArg Subtype.val e))

lemma point_mem (i : Λ.map φ ⊆ Q) (z : Q) :
    z.val ∈ Λ.map φ ↔ ∃ x, point i x = z := by
  constructor
  · intro h
    obtain ⟨x,h,e⟩ := mem_map.mp h
    exact ⟨⟨x,h⟩,Subtype.ext e⟩
  rintro ⟨x,rfl⟩
  exact mem_map_of_mem φ x.property


end Gibbs.Layer
