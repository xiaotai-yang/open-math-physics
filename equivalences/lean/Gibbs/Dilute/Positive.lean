import Gibbs.Dilute.Nonzero
import Gibbs.Feedback.Spectator

/-! # Positivity for matrix weights with commuting separated factors -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p m z : α → ℝ} {w : Finset α → Op ι}
local instance : CStarAlgebra (Op ι) where

lemma scales_op (ι : Type) [Fintype ι] [DecidableEq ι] : Scales (Op ι) := by
  intro t M a h
  simpa only [Complex.coe_smul] using (psd_real_smul a h.posSemidef).nonneg

lemma add_payment {P Q : Op ι} {z : ℝ} (h : P.IsHermitian) (v : 0 ≤ Q)
    (c : Commute P Q) (k : ‖P‖ ≤ z) : 0 ≤ P * Q + z • Q := by
  have a : IsSelfAdjoint (-P) := h.neg
  have e := a.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one,norm_neg] at e
  have i := e.trans (Scales.left (scales_op ι) k (PosSemidef.one (n := ι) (R := ℂ)).nonneg)
  have g : 0 ≤ P + z • (1 : Op ι) := neg_le_iff_add_nonneg'.mp i
  have u := (c.add_left ((Commute.one_left _).smul_left z)).mul_nonneg g v
  simpa only [Matrix.add_mul,smul_mul_assoc,Matrix.one_mul] using u

lemma Factors.commute (f : Factors G S w) (u : A ⊆ S) (v : B ⊆ S)
    (d : Remote G A B) : Commute (w A) (Z w B) := by
  unfold Z
  refine Commute.sum_right _ _ _ fun C i => ?_
  have l := mem_powerset.mp i
  have r := d.shrink (Subset.refl _) l
  exact ((f _ u _ (l.trans v) r).symm.trans (congrArg w (union_comm _ _))).trans
    (f _ (l.trans v) _ u r.symm)

theorem Reserve.positive (h : Reserve G S z p m) (f : Factors G S w) (k : Major S w z)
    (e : 0 ≤ w ∅) (a : ∀ U ⊆ S, (w U).IsHermitian) : 0 ≤ Z w S := by
  suffices g : Paid p (Z w) S from g.1
  induction S using strongInductionOn with
  | _ S ih =>
    have v : ∀ T ⊂ S, Paid p (Z w) T :=
      fun T j => ih T j (h.shrink j.1) (f.shrink j.1) (k.shrink j.1)
        (fun _ i => a _ (i.trans j.1))
    have q : Scales (Op ι) := scales_op ι
    apply h.paid (L := Z w) q (by rwa [Z_empty]) v
    intro y i
    refine h.rate q y i (v _ (erase_ssubset i)) ?_
    rw [f.peel y,add_assoc,← sum_add_distrib]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro C u
    obtain ⟨s,_,j⟩ := mem_roots.mp u
    have l : far G S C ⊂ S := ssubset_iff_exists_subset_erase.mpr ⟨y,i,far_erase j⟩
    exact add_payment (a _ s) (v _ l).1 (f.commute s far_sub far_remote) (k _ s)


end Gibbs.Dilute
