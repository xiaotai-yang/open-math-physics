import Magnets.Rare.Rectangles

/-! # Simultaneously prescribing retained edges, missing edges and exchange intervals -/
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


lemma exact_draw (p δ : ℝ) (u : U ⊆ K) :
    expect p K (fun F => 1 - if F = U then δ^K.card else 0) =
      1 - mass p K U * δ^K.card := by
  rw [expect_sub,expect_const]
  simp [expect,mul_ite,mem_powerset.mpr u]

lemma probability (h : 0 ≤ p) (r : p ≤ 1/2) (u : U ⊆ K) : p^K.card ≤ mass p K U := by
  rw [← card_sdiff_add_card_eq_card u,pow_add,mass,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (by linarith) _) (by positivity)

variable {target : ι → Finset α} {A : Finset α → (α → ℝ) → Prop}

lemma joint_misses (hp : 0 ≤ p) (r : p ≤ 1/2) (h : 0 ≤ δ) (d : δ ≤ 1)
    (b : ∀ i ∈ K, |w i|+δ ≤ 1)
    (k : ∀ i ∈ s, l i ⊆ K)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j))
    (f : ∀ i ∈ s, target i ⊆ l i) (m : ∀ i ∈ s, a ≤ (p*δ)^(l i).card)
    (g : ∀ F ⊆ K, ∀ j, (∀ e, |j e| ≤ 1) → A F j →
      ∀ i ∈ s, F ∩ l i = target i → ¬ ∀ e ∈ l i, |j e-w e| ≤ δ) :
    joint p K A ≤ exp (-(s.card:ℝ)*a) := by
  have z : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
  let B (i : ι) (F : Finset α) : ℝ := 1 - if F = target i then δ^(l i).card else 0
  have y (i) (_ : i ∈ s) (F) (_ : F ⊆ l i) : 0 ≤ B i F := by
    unfold B
    split
    · exact sub_nonneg.mpr (pow_le_one₀ h d)
    · simp
  have j (i) (u : i ∈ s) : expect p (l i) (B i) ≤ 1-a := by
    unfold B
    rw [exact_draw p δ (f _ u)]
    refine sub_le_sub_left ((m i u).trans ?_) _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (probability hp r (f i u)) (by positivity)
  refine le_trans (expect_le z ?_) (independent_misses z k v y j)
  intro F t
  let I := s.filter (fun i => F ∩ l i = target i)
  have e : (∏ i ∈ s, B i (F ∩ l i)) = (draws K).real (avoid K I l w δ) := by
    rw [avoid_prob h b (fun _ q => k _ (mem_filter.mp q).1)
      (fun _ q _ m => v _ (mem_filter.mp q).1 _ (mem_filter.mp m).1)]
    rw [prod_filter]
    refine prod_congr rfl fun i _ => ?_
    unfold B
    split <;> simp
  rw [e]
  refine measureReal_mono ?_
  intro x E i q a
  obtain ⟨q,u⟩ := mem_filter.mp q
  exact g F t _ (read_bound K x) E i q u
    (fun e Y => drawn a (k i q) (fun _ j => b _ (k i q j)) Y)

end Rare
end Magnets
