import Gibbs.Rotation.First

/-! # One assignment works simultaneously on every test region -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma core_cover (Λ : Region d) (x : 0 < z) :
    Λ ⊆ (Λ.image (index z)).biUnion (box Λ z) := by
  intro y h
  exact mem_biUnion.mpr ⟨index z y,mem_image_of_mem _ h,
    box_mem.mpr ⟨h,(index_near x y).mono (by omega)⟩⟩

lemma ordering (v : Vacuum D) (Λ : Region d) (z : ℕ) (P : Region d) :
    ∃ past : Site d → Region d, ∀ I : Region d,
      ∑ p ∈ P, pick v Λ I (past p) (box Λ z p) = miss v Λ (I ∩ P.biUnion (box Λ z)) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ∅,fun I => ?_⟩
    simp [miss,pass_empty]
  | @insert p P h ih =>
    obtain ⟨prior,e⟩ := ih
    let past := fun q => if q = p then P.biUnion (box Λ z) else prior q
    refine ⟨past,fun I => ?_⟩
    have a : ∑ q ∈ P, pick v Λ I (past q) (box Λ z q) =
        ∑ q ∈ P, pick v Λ I (prior q) (box Λ z q) := by
      apply sum_congr rfl
      intro q l
      have j : q ≠ p := by rintro rfl; exact h l
      simp [past,j]
    rw [sum_insert h,a,e,pick_diff,show past p = P.biUnion (box Λ z) from if_pos rfl,
      biUnion_insert,union_comm (box Λ z p),miss,miss]
    abel

def Assigned (v : Vacuum D) (Λ : Region d) (z : ℕ) (past : Site d → Region d) :=
  ∀ I : Region d, I ⊆ Λ →
    ∑ p ∈ Λ.image (index z), pick v Λ I (past p) (box Λ z p) = miss v Λ I

lemma assign (v : Vacuum D) (Λ : Region d) (x : 0 < z) :
    ∃ past, Assigned v Λ z past := by
  obtain ⟨past,e⟩ := ordering v Λ z (Λ.image (index z))
  exact ⟨past,fun I i => by rw [e,inter_eq_left.mpr (i.trans (core_cover Λ x))]⟩

end Rotation
end Gibbs
