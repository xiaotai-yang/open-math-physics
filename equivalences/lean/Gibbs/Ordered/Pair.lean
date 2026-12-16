import Gibbs.Ordered.Travel

/-! # Comparison with the input and with its compressed copy -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

lemma Errors.copy (k : Errors x y a b δ) :
    ‖cart (fun i => ∑ j, a j i) - cart (fun i => ∑ j, b j i)‖ ≤ 2*(price*δ) := by
  rw [←wave_zero x y,←wave_zero x y,wave_pair,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (k.one.filter_bound k.nonneg x (by norm_num))
    (k.two.filter_bound k.nonneg x (by norm_num)))

lemma Errors.near (k : Errors x y a b δ) (r : |t| ≤ 1) :
    ‖wave x y a t - wave x y (combine modified x y a b) t‖ ≤ price*δ := by
  rw [wave_modified]
  exact k.one.filter_bound k.nonneg x r

theorem Errors.evolution (k : Errors x y a b δ) (r : |t| ≤ 1) :
    ‖wave x y a t - cart (fun i => ∑ j, a j i)‖ ≤ 4*(price*δ) := by
  rw [←wave_zero x y]
  let w := wave x y (combine modified x y a b)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (w t) _).trans
  apply (add_le_add (k.near r) (norm_sub_le_norm_sub_add_norm_sub _ (w 0) _)).trans
  rw [norm_sub_rev (w 0)]
  exact (add_le_add le_rfl (add_le_add (k.travel r) (k.near (by norm_num)))).trans_eq (by ring)

theorem Errors.comparison (k : Errors x y a b δ) (r : |t| ≤ 1) :
    ‖cart (fun i => ∑ j, a j i) - cart (fun i => ∑ j, b j i)‖ +
      ‖wave x y a t - cart (fun i => ∑ j, a j i)‖ ≤ 6*price*δ :=
  (add_le_add k.copy (k.evolution r)).trans_eq (by ring)

end Ordered
end Gibbs
