import Gibbs.Layer.Trim
import Gibbs.Replica.Commute

/-! # A test on the original layer, uniform over all exteriors -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

lemma source_image (H : Sample d) (φ : Site d ↪ Site n) (U : Region n) :
    (source H φ U).map φ = H.sites.map φ ∩ U := by
  ext z
  simp only [mem_map,mem_inter,in_source]
  constructor
  · rintro ⟨x,⟨i,j⟩,rfl⟩
    exact ⟨⟨x,i,rfl⟩,j⟩
  rintro ⟨⟨x,i,rfl⟩,j⟩
  exact ⟨x,⟨i,j⟩,rfl⟩

theorem pullback (h : Copy H K φ) (u : U ⊆ K.sites) (r : ℕ) (A : Op (Bits U)) :
    ∃ C : Op (Bits (source H φ U)), ‖C‖ ≤ ‖A‖ ∧
      ∀ E : Exterior K.sites (hood K.sites U r),
        E.value K.energy (localOp u A) =
          E.value K.energy (put h.incl (localOp source_sub C)) := by
  obtain ⟨B,y,w,l,e⟩ := average h u r _ (Supported.of_local u A) (Subset.refl _)
  have q : Supported ((source H φ U).map φ) B := by
    rw [source_image]
    intro i g
    have a := (mem_sdiff.mp g).2
    by_cases t : i.val ∈ U
    · exact w i (mem_sdiff.mpr ⟨t,fun v => a (mem_inter.mpr ⟨v,t⟩)⟩)
    exact y.off i t
  have i : (source H φ U).map φ ⊆ K.sites := (map_subset_map.mpr source_sub).trans h.incl
  obtain ⟨D,f⟩ := Central.support q i
  let C := renameOp (bits φ (source H φ U)).symm D
  have j : put i C = B := by
    unfold put C
    erw [StarAlgHom.comp_apply,Replica.rename_back (bits φ (source H φ U)).symm]
    exact f
  refine ⟨C,?_,?_⟩
  · rw [←norm i,j]
    exact l.trans (localOp_norm _ _)
  intro E
  rw [e E,local_put]
  exact congrArg (E.value K.energy) j.symm


end Gibbs.Layer
