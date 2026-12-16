import Gibbs.Multiplier.Parts

/-! # A dimension-free bound using only the two sampler kernels -/
noncomputable section
open Real Finset MeasureTheory
namespace Gibbs.Multiplier
open Ordered CKG
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t u v : ℝ}

def constant := 3 + 12*cost + 4*cost^2

lemma constant_pos : 0 < constant := by
  have := cost_nonneg
  unfold constant
  positivity

lemma estimate (p : 0 ≤ δ) (h : Wide y a δ) (k : Wide y b δ) (x : ι → ℝ) :
    ‖cart (output x y a b)‖ ≤ constant*δ := by
  have m := diagonal (fun i => anchor (x i)) (signal y a 0) (fun i => anchor_bound _) (by norm_num)
  have n := diagonal (fun i => (x i:ℂ)*window (x i))
    (fun i => raw x y a (1/4) 0 i - raw x y a (-(1/4)) 0 i)
    (fun i => window_bound _) (by norm_num)
  rw [cart_sub] at n
  have v : ‖cart (signal y a 0)‖ ≤ δ := by simpa using h.narrow.base 0
  rw [parts]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (n.trans (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (shifted p h x (by norm_num))
      (shifted p h x (by norm_num)))) (by norm_num)))).trans
  apply (add_le_add (add_le_add (norm_sub_le _ _)
    (m.trans (mul_le_mul_of_nonneg_left v (by norm_num)))) le_rfl).trans
  apply (add_le_add (add_le_add (add_le_add
    ((norm_add_le _ _).trans (add_le_add (filtered p h x) (filtered p k x)))
    (differentiated p h x)) le_rfl) le_rfl).trans_eq
  rw [constant]
  ring

end Gibbs.Multiplier
