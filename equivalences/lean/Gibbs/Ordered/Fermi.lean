import Gibbs.Ordered.Split

/-! # A bounded two-frequency multiplier without any derivative estimate -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

lemma cart_piece (u v : ι → ℂ) (p : ι → Prop) [DecidablePred p] :
    ‖cart (fun i => if p i then u i else v i)‖ ≤ ‖cart u‖ + ‖cart v‖ := by
  let a := fun i => if p i then u i else (0:ℂ)
  let b := fun i => if p i then (0:ℂ) else v i
  have e : (fun i => if p i then u i else v i) = fun i => a i+b i := by
    funext i
    by_cases h : p i <;> simp [a,b,h]
  rw [e,cart_add]
  apply (norm_add_le _ _).trans
  exact add_le_add (cart_mono (fun i => by by_cases h : p i <;> simp [a,h]))
    (cart_mono (fun i => by by_cases h : p i <;> simp [b,h]))

lemma clamp (x : ι → ℝ) (u : ι → ℂ) :
    ‖cart (fun i => (exp (-|x i|/4):ℂ) * u i)‖ ≤ ‖cart u‖ := by
  apply cart_mono
  intro i
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by linarith [abs_nonneg (x i)]))

lemma split_estimate (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) (t : ℝ) :
    ‖cart (signal y (filterModes fermi x y a) t)‖ ≤ ‖cart (raw x y a (-(1/4)) t)‖ +
      (‖cart (signal y a t)‖ + ‖cart (raw x y a (1/4) t)‖) := by
  have e : signal y (filterModes fermi x y a) t =
      fun i => if 0 ≤ x i then (exp (-|x i|/4):ℂ) * raw x y a (-(1/4)) t i
      else signal y a t i - (exp (-|x i|/4):ℂ) * raw x y a (1/4) t i := by
    funext i
    rw [split_signal]
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_nonpos (le_of_not_ge h),_root_.neg_neg]
  rw [e]
  apply (cart_piece _ _ (fun i => 0 ≤ x i)).trans
  apply add_le_add (clamp _ _)
  rw [cart_sub]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (clamp _ _))

lemma weighted.base (b : weighted y a δ) (t : ℝ) :
    ‖cart (signal y a t)‖ ≤ δ*exp (π*|t|) := by
  have r : tiltModes y a 0 = a := by funext j i; simp [tiltModes]
  simpa only [r] using b 0 (by norm_num) t

lemma weighted.filtered (b : weighted y a δ) (p : 0 ≤ δ) (x : ι → ℝ) (t : ℝ) :
    ‖cart (signal y (filterModes fermi x y a) t)‖ ≤
      (1+2*cost)*(δ*exp (π*|t|)) := by
  apply (split_estimate x y a t).trans
  have j : ∀ s, |s| ≤ (1:ℝ)/4 → ‖cart (raw x y a s t)‖ ≤ cost*(δ*exp (π*|t|)) :=
    fun s k => window_kernel.bound p x (b s k) t
  exact (add_le_add (j _ (by norm_num))
    (add_le_add (b.base t) (j _ (by norm_num)))).trans_eq (by ring)

end Ordered
end Gibbs
