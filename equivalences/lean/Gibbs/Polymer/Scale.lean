import Gibbs.Polymer.Incident
import Gibbs.Polymer.Span

/-! # A uniform incident estimate for two types of atoms -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Polymer
variable {α : Type} [DecidableEq α] {d R L : ℕ} {loc : α → Site d} {x y : α}
  {S T A B C : Finset α} {P Q U : Finset (Finset α)} {X Y : Region d}

def Admissible (d R L : ℕ) (s : ℝ) : Prop :=
  ∀ {α : Type} [DecidableEq α] {loc : α → Site d} {S : Finset α},
    Sparse loc S → ∀ X : Region d,
    ∑ C ∈ chunks (grid loc R) S with hits loc L X C, weight s C ≤ X.card

theorem admissible (d R L : ℕ) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ Admissible d R L s := by
  obtain ⟨K,k,g⟩ := decay_sum d (a := 1) zero_lt_one
  let v := min (density d R) (1/(2*K))
  have u : 0 < v := lt_min (density_pos _ _) (by positivity)
  have l : v ≤ density d R := min_le_left _ _
  have z : v * (2*K) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let q := v / exp 1
  have a : 0 < q := by unfold q; positivity
  have b : q * exp 1 = v := div_mul_cancel₀ v (exp_pos _).ne'
  refine ⟨q * exp (-(L : ℝ)),by positivity,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show -(L : ℝ) ≤ 1 by have := Nat.cast_nonneg (α := ℝ) L;linarith)) a.le)
    exact b.le.trans (l.trans (density_le d R))
  intro α _ loc S h X
  rcases X.eq_empty_or_nonempty with e|n
  · subst X; simp [hits]
  apply le_trans (transfer a.le n)
  have k' := h.sum (Subset.refl _) (decay 1 n) (fun _ => (exp_pos _).le)
  calc
    _ ≤ ∑ x ∈ S, decay 1 n (loc x) * v :=
      sum_le_sum fun x i => mul_le_mul_of_nonneg_left ((h.root i a.le (b.le.trans l)).trans b.le)
        (exp_pos _).le
    _ ≤ 2 * (K * X.card) * v := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (k'.trans
        (mul_le_mul_of_nonneg_left (g n (S.image loc)) (by norm_num))) u.le
    _ = v * (2*K) * X.card := by ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) z


end Gibbs.Polymer
