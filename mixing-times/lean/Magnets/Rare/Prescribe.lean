import Magnets.Rare.Exchange

/-! # A sufficient finite pattern in each of many disjoint test boxes -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

namespace Rare
open MeasureTheory
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  {K L U : Finset α} {s : Finset ι} {l : ι → Finset α}
  {δ p a : ℝ} {w : α → ℝ}


omit [DecidableEq ι] in
lemma patch_together {f : ι → α → ℝ} (d : δ ≤ 1)
    (b : ∀ i ∈ s, ∀ x ∈ l i, |f i x|+δ ≤ 1)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j)) :
    ∃ w : α → ℝ, (∀ x, |w x| + δ ≤ 1) ∧ ∀ i ∈ s, ∀ x ∈ l i, w x = f i x := by
  let w := fun x => ∑ i ∈ s, if x ∈ l i then f i x else 0
  have e (i) (a : i ∈ s) (x) (t : x ∈ l i) : w x = f i x := by
    unfold w
    rw [sum_eq_single_of_mem i a (fun _ j u => if_neg (disjoint_left.mp (v i a _ j u.symm) t)),
      if_pos t]
  refine ⟨w,fun x => ?_,e⟩
  by_cases r : ∃ i ∈ s, x ∈ l i
  · obtain ⟨i,a,t⟩ := r
    rw [e i a x t]
    exact b i a x t
  push Not at r
  have : w x = 0 := sum_eq_zero fun i j => if_neg (r i j)
  simpa [this]

def sufficient (K L : Finset α) (δ : ℝ) (A : Finset α → (α → ℝ) → Prop) : Prop :=
  ∃ U ⊆ L, ∃ w : α → ℝ, (∀ i ∈ L, |w i|+δ ≤ 1) ∧
    ∀ F ⊆ K, ∀ j, (∀ e, |j e| ≤ 1) → F ∩ L = U →
      (∀ e ∈ L, |j e-w e| ≤ δ) → ¬ A F j

theorem prescribe {A : Finset α → (α → ℝ) → Prop}
    (hp : 0 ≤ p) (r : p ≤ 1/2) (h : 0 ≤ δ) (d : δ ≤ 1)
    (k : ∀ i ∈ s, l i ⊆ K)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j))
    (m : ∀ i ∈ s, a ≤ (p*δ)^(l i).card)
    (t : ∀ i ∈ s, sufficient K (l i) δ A) :
    joint p K A ≤ exp (-(s.card:ℝ)*a) := by
  unfold sufficient at t
  choose! U u w b g using t
  obtain ⟨y,c,e⟩ := patch_together d b v
  apply joint_misses hp r h d (fun i _ => c i) k v u m
  intro F f j q z i a r x
  exact g i a F f j q r (fun e' j' => by rw [← e i a e' j'];exact x _ j') z

end Rare
end Magnets
