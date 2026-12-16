import Gibbs.Mask.Inversion

/-! # One insertion only pays for the sites that it adds -/
noncomputable section
open Finset Gibbs.Dilute
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [AddCommGroup E] [Module ℝ E]

def trail (H S : Finset α) := S.powerset.filter (fun V => H ∪ V = S)

lemma mem_trail {V H : Finset α} : V ∈ trail H S ↔ H ∪ V = S := by
  refine ⟨fun i => (mem_filter.mp i).2,?_⟩
  intro e
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_union_right.trans e.le),e⟩

lemma fiber (H : Finset α) (v : T ⊆ S) :
    trail H T = S.powerset.filter (fun V => H ∪ V = T) := by
  ext V
  rw [mem_trail,mem_filter]
  exact ⟨fun e => ⟨mem_powerset.mpr (subset_union_right.trans (e.le.trans v)),e⟩,fun a => a.2⟩

omit [Module ℝ E] in
lemma trail_id (f : Finset α → E) (H S : Finset α) :
    ∑ T ∈ S.powerset, ∑ V ∈ trail H T, f V =
      if H ⊆ S then Z f S else 0 := by
  by_cases h : H ⊆ S
  · rw [if_pos h,Z,← sum_fiberwise_of_maps_to (g := fun V => H ∪ V)
      (t := S.powerset) (fun V i => mem_powerset.mpr (union_subset h (mem_powerset.mp i))) f]
    exact sum_congr rfl fun _ i => by rw [fiber H (mem_powerset.mp i)]
  · rw [if_neg h]
    refine sum_eq_zero fun T i => sum_eq_zero fun V j => ?_
    exact (h (subset_union_left.trans
      ((mem_trail.mp j).le.trans (mem_powerset.mp i)))).elim

lemma marked (H : Finset α) (f : Finset α → E) (S : Finset α) :
    part (fun U => if H ⊆ U then f U else 0) S = ∑ V ∈ trail H S, part f V := by
  apply part_eq (g := fun T => ∑ V ∈ trail H T, part f V)
  intro T _
  rw [Z,trail_id,reconstruct]

lemma trail_count (H S : Finset α) : (trail H S).card ≤ 2^H.card := by
  have g (V : Finset α) (v : V ∈ trail H S) : S \ V ⊆ H := by
    rw [← mem_trail.mp v]
    intro x i
    exact (mem_union.mp (mem_sdiff.mp i).1).resolve_right (mem_sdiff.mp i).2
  have k (V : Finset α) (v : V ∈ trail H S) : S \ (S \ V) = V :=
    Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp v).1)
  rw [← card_powerset]
  exact card_le_card_of_injOn (fun V => S \ V)
    (fun _ v => mem_powerset.mpr (g _ v))
    (fun V i W j e => (k V i).symm.trans ((congrArg (S \ ·) e).trans (k W j)))

lemma trail_size {V H : Finset α} (h : V ∈ trail H S) {b : ℕ} (u : H.card ≤ b) :
    S.card ≤ V.card + b := by
  rw [← mem_trail.mp h,union_comm]
  exact card_union_le _ _ |>.trans (Nat.add_le_add_left u _)


end Gibbs.Mask
