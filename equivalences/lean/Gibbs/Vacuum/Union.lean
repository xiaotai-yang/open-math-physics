import Gibbs.Vacuum.Sites
import Gibbs.Grid.Boxes

/-! # From small failure probabilities to agreement on all cells in a region -/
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
namespace Register
namespace Vacuum
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
variable {D : Layout d} {v : Vacuum D} {i : I ⊆ Λ} {t : T ⊆ Λ} {ω : State (D.V Λ)} {δ ε : ℝ}

open Grid

lemma split_pass (v : Vacuum D) (t : T ⊆ Λ) (a : I ⊆ T) :
    v.successOn t = v.successOn (a.trans t) *
      v.successOn ((sdiff_subset : T \ I ⊆ T).trans t) := by
  let b : T \ I ⊆ T := sdiff_subset
  have q := split_vacuum (D.apart a b sdiff_disjoint.symm) (D.factor a)
    (v.pure _) (v.pure _) (v.pure _) (v.read a) (v.read b)
  rw [successOn,successOn,successOn,q,map_mul,D.nest,D.nest]

lemma split_loss (v : Vacuum D) (ω : State (D.V Λ)) (t : T ⊆ Λ) (a : I ⊆ T) :
    v.loss ω t ≤ v.loss ω (a.trans t) + v.loss ω ((sdiff_subset : T \ I ⊆ T).trans t) := by
  rw [loss,failOn,v.split_pass t a]
  exact union_weight _ (v.passes _) (v.passes _) (D.apart _ _ sdiff_disjoint.symm _ _)

lemma cover_loss {z : ℕ} (h : 0 < z) (S : Region d) (t : T ⊆ Λ)
    (u : ∀ x ∈ T, index z x ∈ S)
    (b : ∀ ⦃I : Region d⦄ (a : I ⊆ T), Small I (2*z) → v.loss ω (a.trans t) ≤ δ) :
    v.loss ω t ≤ S.card * δ := by
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have x : T = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun y e => notMem_empty _ (u y e))
    subst T
    rw [loss_empty,card_empty,Nat.cast_zero,zero_mul]
  | @insert p P j k =>
    let I := T.filter (fun x => index z x = p)
    have a : I ⊆ T := filter_subset _ _
    have m : Small I (2*z) := by
      intro x i y l
      have e : index z x = index z y := (mem_filter.mp i).2.trans (mem_filter.mp l).2.symm
      have w := index_near h x
      rw [e] at w
      exact (w.symm.trans (index_near h y)).mono (by omega)
    have o : T \ I ⊆ T := sdiff_subset
    have g : ∀ y ∈ T \ I, index z y ∈ P := by
      intro y e
      have l := o e
      exact (mem_insert.mp (u y l)).resolve_left (fun w => (mem_sdiff.mp e).2
        (mem_filter.mpr ⟨l,w⟩))
    rw [card_insert_of_notMem j,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (v.split_loss ω t a).trans (add_le_add (b a m)
      (k (o.trans t) g (fun _ i => b (i.trans o))))

lemma index_count {M z : ℕ} (h : 0 < z) (b : Small T (M*z)) :
    (T.image (index z)).card ≤ (2*(M+2)+1)^d := by
  rcases (T.image (index z)).eq_empty_or_nonempty with a|a
  · simp [a]
  apply small_card _ a
  intro p i q j
  obtain ⟨x,u,rfl⟩ := mem_image.mp i
  obtain ⟨y,v,rfl⟩ := mem_image.mp j
  apply index_bound h
  exact (((index_near h x).trans (b x u y v)).trans (index_near h y).symm).mono
    (by rw [add_mul];omega)

end Vacuum
end Register
end Gibbs
