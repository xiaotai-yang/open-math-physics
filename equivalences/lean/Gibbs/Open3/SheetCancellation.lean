import Gibbs.Open3.Completions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Cancellation on an unobserved sheet

A single flip reverses the sign of a nonempty moment if the sheet meets its
path selection exactly once and no mask reads that sheet. No bound on the
number of Fourier coefficients of a local quantum operator is necessary.
-/
noncomputable section
open Finset
namespace Gibbs.Open3.Tube
variable {α ι β : Type} [DecidableEq α] {P Y : Finset α}
  {I : Finset ι} {σ : ι → α → ℂ} {w : ι → ℂ} {x : α}

structure Flip (I : Finset ι) (P : Finset α) (w : ι → ℂ) (σ : ι → α → ℂ) (x : α)
    (g : ι → ι) : Prop where
  maps : ∀ i ∈ I, g i ∈ I
  undo : ∀ i ∈ I, g (g i) = i
  fixed : ∀ i ∈ I, w (g i) = w i
  reverse : ∀ i ∈ I, σ (g i) x = -σ i x
  rest : ∀ i ∈ I, ∀ e ∈ P, e ≠ x → σ (g i) e = σ i e

lemma Flip.word_neg {g : ι → ι} (f : Flip I P w σ x g)
    (i : Y ⊆ P) (v : x ∈ Y) (j : ι) (u : j ∈ I) :
    word Y (σ (g j)) = -word Y (σ j) := by
  rw [word,word,← mul_prod_erase _ _ v,← mul_prod_erase _ (σ j) v,f.reverse _ u,neg_mul]
  refine congrArg Neg.neg (congrArg (_ * ·) (prod_congr rfl fun e h => ?_))
  exact f.rest _ u _ (i (mem_erase.mp h).2) (mem_erase.mp h).1

lemma Flip.cancel {g : ι → ι} (f : Flip I P w σ x g) (i : Y ⊆ P) (v : x ∈ Y) :
    moment I w σ Y = 0 := by
  have e : moment I w σ Y = -moment I w σ Y := by
    rw [moment,← sum_neg_distrib]
    refine sum_bij' (fun j _ => g j) (fun j _ => g j) f.maps f.maps f.undo f.undo
      (fun j u => ?_)
    rw [f.fixed _ u,f.word_neg i v _ u,mul_neg,neg_neg]
  have t : 2 * moment I w σ Y = 0 := by
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact e
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

/-- The union of sheets read by the selected masks. -/
def shadow (U : Finset β) (touch : β → Finset α) := U.biUnion touch

lemma shadow_card (U : Finset β) (touch : β → Finset α)
    {k : ℕ} (h : ∀ u ∈ U, (touch u).card ≤ k) :
    (shadow U touch).card ≤ k * U.card := by
  refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
  rw [sum_const,smul_eq_mul,mul_comm]

theorem matched {U : Finset β} {touch : β → Finset α}
    (f : ∀ x ∈ P, x ∉ shadow U touch → ∃ g, Flip I P w σ x g)
    (i : Y ⊆ P) (v : moment I w σ Y ≠ 0) :
    Y ⊆ shadow U touch := by
  intro x j
  by_contra h
  obtain ⟨_,l⟩ := f x (i j) h
  exact v (l.cancel i j)

theorem matched_card {U : Finset β} {touch : β → Finset α} {k : ℕ}
    (f : ∀ x ∈ P, x ∉ shadow U touch → ∃ g, Flip I P w σ x g)
    (h : ∀ u ∈ U, (touch u).card ≤ k) (i : Y ⊆ P) (v : moment I w σ Y ≠ 0) :
    Y.card ≤ k * U.card :=
  (card_le_card (matched f i v)).trans (shadow_card U touch h)

end Gibbs.Open3.Tube
