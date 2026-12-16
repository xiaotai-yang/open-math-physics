import Gibbs.Rotation.Cancel

/-! # Sum the local cancellations over the boxes touching the test -/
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

variable {past : Site d → Region d}

def pairError (v : Vacuum D) (ρ : State (D.V Λ)) (z : ℕ) (I : Region d) (η : ℝ) :=
  ∀ p ∈ touches Λ z (Λ.image (index z)) I,
    wt ρ (miss v Λ (box Λ z p) * miss v Λ (I \ wide Λ z p)) ≤ η

lemma cancel_sum (h : Off v Λ I A) (t : Assigned v Λ z past)
    (l : v.loss ρ (hood_sub : hood Λ I (6*z) ⊆ Λ) ≤ δ)
    (e : pairError v ρ z I η) (x : 0 < z) (k : Small I (M*z)) :
    ‖ρ.mean A + ∑ p ∈ Λ.image (index z),
      (v.state Λ).mean (first (field v ρ z past p) A)‖ ≤
      count d M * ((2*δ+sqrt η) * ‖A‖) := by
  let P := Λ.image (index z)
  let f := fun p => ρ.mean (A * pick v Λ I (past p) (box Λ z p)) +
    (v.state Λ).mean (first (field v ρ z past p) A)
  have u : ∑ p ∈ P, ρ.mean (A * pick v Λ I (past p) (box Λ z p)) = ρ.mean A := by
    unfold State.mean
    rw [← Matrix.trace_sum,← Finset.mul_sum,← Finset.mul_sum,t I h.inside,h.miss]
  have m : ∑ p ∈ touches Λ z P I, f p = ∑ p ∈ P, f p := by
    apply sum_subset (filter_subset _ _)
    intro p i j
    have a : Disjoint I (wide Λ z p) := by
      by_contra a
      exact j (mem_filter.mpr ⟨i,a⟩)
    have b : Local D (wide_sub : wide Λ z p ⊆ Λ) (field v ρ z past p) := Local.at _ _ _
    unfold f first
    rw [pick_zero _ _ _ _ (a.mono_right box_sub),mul_zero,(b.commutes h.loc a.symm).eq,
      sub_self,State.mean_zero,State.mean_zero,zero_add]
  have w : ∑ p ∈ P, f p = ρ.mean A + ∑ p ∈ P,
      (v.state Λ).mean (first (field v ρ z past p) A) := by
    unfold f
    rw [sum_add_distrib,u]
  change ‖ρ.mean A + ∑ p ∈ P, _‖ ≤ _
  rw [← w,← m]
  have r : wt ρ (miss v Λ (hood Λ I (6*z))) ≤ δ := by rwa [wt_loss _ _ hood_sub]
  have g : 0 ≤ δ := (wt_nonneg _ (miss_proj _ _ _)).trans r
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ ((2*δ+sqrt η)*‖A‖) ?_).trans
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (touch_card x k)) (by positivity)
  intro p a
  obtain ⟨y,b,c⟩ := not_disjoint_iff.mp (mem_filter.mp a).2
  have i : wide Λ z p ⊆ hood Λ I (6*z) := fun _ u =>
    mem_hood.mpr ⟨wide_sub u,y,b,wide_small _ c _ u⟩
  exact cancel h wide_sub _ ((wt_mono v ρ (sdiff_subset.trans i)).trans r)
    ((wt_mono v ρ (sdiff_subset.trans (sub_hood h.inside))).trans r) (e p a)

end Rotation
end Gibbs
