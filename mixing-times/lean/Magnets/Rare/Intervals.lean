import Magnets.Chance.Exchange
import Magnets.Coins.Misses

/-! # Independent windows for continuous exchange values -/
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


def interval (δ w : ℝ) := Set.Icc ((1+w-δ)/2) ((1+w+δ)/2)

lemma interval_sub (b : |a|+δ ≤ 1) : interval δ a ⊆ Set.Icc (0:ℝ) 1 := by
  intro x h
  obtain ⟨i,j⟩ := h
  exact ⟨by linarith [neg_le_abs a],by linarith [le_abs_self a]⟩

lemma interval_prob (h : 0 ≤ δ) (b : |a|+δ ≤ 1) : uniform01.real (interval δ a) = δ := by
  rw [measureReal_def,uniform01,Measure.restrict_apply (show MeasurableSet (interval δ a) from measurableSet_Icc),
    Set.inter_eq_self_of_subset_left (interval_sub b),interval,Real.volume_Icc,
    show (1+a+δ)/2 - (1+a-δ)/2 = δ by ring,ENNReal.toReal_ofReal h]

def window (K L : Finset α) (w : α → ℝ) (δ : ℝ) : Set (K → ℝ) :=
  Set.univ.pi fun i => if (i:α) ∈ L then interval δ (w i) else Set.univ

lemma mem_window {x : K → ℝ} :
    x ∈ window K L w δ ↔ ∀ i : K, (i:α) ∈ L → x i ∈ interval δ (w i) := by
  simp only [window,Set.mem_pi,Set.mem_univ,true_implies]
  exact forall_congr' fun i => by split <;> simp_all

lemma window_measurable (K L : Finset α) (w : α → ℝ) (δ : ℝ) :
    MeasurableSet (window K L w δ) := by
  apply MeasurableSet.pi (Set.to_countable _)
  intro i _
  split
  · exact measurableSet_Icc
  · exact MeasurableSet.univ

lemma window_union (K L U : Finset α) (w : α → ℝ) (δ : ℝ) :
    window K (L ∪ U) w δ = window K L w δ ∩ window K U w δ := by
  ext x
  simp only [Set.mem_inter_iff,mem_window,mem_union]
  grind

lemma drawn {x : K → ℝ} (h : x ∈ window K L w δ) (k : L ⊆ K)
    (b : ∀ i ∈ L, |w i|+δ ≤ 1) {i : α} (u : i ∈ L) :
    |read K x i - w i| ≤ δ := by
  have v := mem_window.mp h ⟨i,k u⟩ u
  rw [read_value x (k u) (interval_sub (b i u) v)]
  obtain ⟨g,r⟩ := v
  exact abs_le.mpr ⟨by dsimp at g; linarith,by dsimp at r; linarith⟩

lemma window_prob (k : L ⊆ K) (h : 0 ≤ δ) (b : ∀ i ∈ L, |w i|+δ ≤ 1) :
    (draws K).real (window K L w δ) = δ^L.card := by
  rw [measureReal_def,draws,window,Measure.pi_pi,ENNReal.toReal_prod,
    ← prod_const]
  conv_rhs =>
    rw [← show K.filter (· ∈ L) = L from filter_mem_eq_inter.trans (inter_eq_right.mpr k),prod_filter]
  rw [prod_subtype K (p := fun a => a ∈ K) (fun _ => Iff.rfl)]
  refine prod_congr rfl fun i _ => ?_
  split
  · rename_i m
    exact interval_prob h (b i m)
  · simp

end Rare
end Magnets
