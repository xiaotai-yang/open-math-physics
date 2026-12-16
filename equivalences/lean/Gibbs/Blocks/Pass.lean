import Gibbs.Blocks.Batch

/-! # Total error for an entire pass -/
noncomputable section
open Finset Real
namespace Gibbs.Blocks
open Exchange

variable {d R s : ℕ} {Λ G X Y : Region d} {K c : ℝ}
  {A B C E M N : Finset (Region d)} {β : Type} [DecidableEq β]
  {lab : Region d → β} {f : Finset (Region d) → ℂ}

lemma pay_partial (p : Prices Λ G E R K c f) (w : R ≤ s) (b : B ⊆ E) (a : M ⊆ E)
    (m : Batch Λ G s B M lab) (U : Finset β) :
    ‖f (done B M lab U)-f B‖ ≤ U.card*(K*exp (-c*s)) := by
  induction U using Finset.induction_on with
  | empty => simp [done]
  | @insert u U h ih =>
    have l := p _ _ (done_grows (subset_insert u U)) (done_sub b a _) s w (.inl (m.clear h))
    rw [norm_sub_rev] at l
    apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add l ih).trans ?_)
    rw [card_insert_of_notMem h,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

lemma pass (p : Prices Λ G E R K c f) (w : R ≤ s) (b : B ⊆ E) (a : M ⊆ E)
    (m : Batch Λ G s B M lab) {U : Finset β} (v : ∀ X ∈ M, lab X ∈ U) :
    ‖f (B∪M)-f B‖ ≤ U.card*(K*exp (-c*s)) := by
  have y := pay_partial p w b a m U
  rwa [done,filter_eq_self.mpr v] at y

lemma compl_eq (b : B ⊆ E) : E\(E\B) = B := by
  ext X
  simp only [mem_sdiff]
  exact ⟨fun h => not_not.mp (fun u => h.2 ⟨h.1,u⟩),fun h => ⟨b h,fun l => l.2 h⟩⟩

lemma reverse_price (p : Prices Λ G E R K c f) :
    Prices Λ G E R K c (fun B => f (E\B)) := by
  intro B C m l r w h
  rw [norm_sub_rev]
  apply p _ _ (sdiff_subset_sdiff (Subset.refl _) m) sdiff_subset r w
  rw [reverse_sets l m,compl_eq (m.trans l)]
  exact h.symm

end Gibbs.Blocks
