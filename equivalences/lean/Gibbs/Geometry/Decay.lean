import Gibbs.Geometry.Distance

/-!
# Summable profiles around arbitrary sets
-/
noncomputable section
open Finset Real
namespace Gibbs

theorem decay_sum (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Region d} (h : I.Nonempty) (S : Region d),
      ∑ i ∈ S, decay a h i ≤ C * I.card := by
  obtain ⟨C,hC,k⟩ := vol_series d ha
  refine ⟨C,hC,fun {I} h S => ?_⟩
  let N := S.sup (radius h) + 1
  have p : ∀ i ∈ S, radius h i ∈ range N :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to p, mul_comm C]
  apply le_trans _ (mul_le_mul_of_nonneg_left (k N) (Nat.cast_nonneg I.card))
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  let Z := S.filter (fun i => radius h i = n)
  have hz : Z ⊆ hood S I n := by
    intro i hi
    obtain ⟨hs,e⟩ := mem_filter.mp hi
    exact (radius_iff h hs).mp e.le
  have hv : (Z.card : ℝ) ≤ I.card * vol d n :=
    (Nat.cast_le.mpr (card_le_card hz)).trans (vol_hood _ _ _)
  calc
    _ = ∑ _i ∈ Z, exp (-a*n) := by
      exact sum_congr rfl fun i hi => by rw [decay, (mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hv (exp_nonneg _)

/-- The prefactor is linear in the size of the initial support. -/
theorem decay_tail (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Region d} (h : I.Nonempty) (S : Region d) (r : ℕ),
      (∀ i ∈ S, r ≤ radius h i) →
      ∑ i ∈ S, decay a h i ≤ C * I.card * exp (-(a/2)*r) := by
  obtain ⟨C,hC,k⟩ := decay_sum d (half_pos ha)
  refine ⟨C,hC,fun {I} h S r hS => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (k h S) (exp_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [decay, decay, ← exp_add, exp_le_exp]
  have u : (r : ℝ) ≤ radius h i := Nat.cast_le.mpr (hS i hi)
  linarith [mul_le_mul_of_nonneg_left u ha.le]

end Gibbs
