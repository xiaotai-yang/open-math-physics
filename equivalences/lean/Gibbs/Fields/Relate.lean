import Gibbs.Fields.Vector

/-! # The scalar and single-site specializations of the vector partition function -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
variable [Fintype ι] {v w : ι → ℂ}
lemma along (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (z : ℂ) :
    value wt b (common A z) = Z wt b A z := by
  simp only [value,charge_common,← sum_neg_distrib,Complex.exp_sum,factor,Z,term]

lemma plus_one (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (i : ι) (z u : ℂ) :
    value wt b (common A z + point i u) =
      Z wt b A z + activity u * marked wt b A i z := by
  rw [value,Z,marked,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [charge_add,neg_add,Complex.exp_add,charge_point,charge_common,← sum_neg_distrib,
    Complex.exp_sum]
  simp only [factor,term]
  ring

omit [Fintype α] [Fintype ι] in
lemma vector_small (A : Finset ι) (i : ι) {z u : ℂ}
    (h : ‖z‖ < δ) (e : ‖u‖ < δ) (j : ι) :
    ‖(common A z + point i u) j‖ ≤ 2*δ := by
  rw [Pi.add_apply,two_mul]
  have a := (norm_nonneg _).trans h.le
  apply (norm_add_le ..).trans
  apply add_le_add
  · unfold common
    split
    · exact h.le
    simpa using a
  unfold point
  split
  · exact e.le
  simpa using a

end Gibbs.Fields
