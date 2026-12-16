import Gibbs.Ordered.Travel

/-! # Absorb one frequency in two shifts of the same kernel -/
noncomputable section
open Real Finset MeasureTheory
namespace Gibbs.Multiplier
open Ordered CKG
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t u v : ℝ}

def Wide (y : κ → ℝ) (a : κ → ι → ℂ) (δ : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ 1 → ∀ t, ‖cart (signal y (tiltModes y a s) t)‖ ≤ δ*exp (π*|t|)

lemma Wide.narrow (h : Wide y a δ) : weighted y a δ :=
  fun s p => h s (p.trans (by norm_num))

def slope (y : κ → ℝ) (a : κ → ι → ℂ) (j : κ) (i : ι) := (y j:ℂ)*a j i

lemma slide (s u : ℝ) :
    (exp (s*u):ℂ) * u = smooth u *
      ((exp ((s+1/2)*u):ℂ) - exp ((s-1/2)*u)) := by
  have g := logistic_multiplier u
  rw [show (s+1/2)*u = s*u+u/2 by ring,show (s-1/2)*u = s*u+ -(u/2) by ring,
    exp_add,exp_add,Complex.ofReal_mul,Complex.ofReal_mul,←mul_sub,mul_left_comm]
  congr 1
  rw [sinh_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Complex.ofReal_sub] at g
  exact g.symm

omit [Fintype ι] in
lemma change (y : κ → ℝ) (a : κ → ι → ℂ) (s t : ℝ) :
    signal y (tiltModes y (slope y a) s) t =
    fun i => signal y (filterModes smooth (fun _ => 0) y (tiltModes y a (s+1/2))) t i -
      signal y (filterModes smooth (fun _ => 0) y (tiltModes y a (s-1/2))) t i := by
  funext i
  rw [signal,signal,signal,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [filterModes,tiltModes,slope,zero_add,←mul_assoc (exp _ : ℂ),slide]
  ring

lemma Wide.slope_bound (h : Wide y a δ) (p : 0 ≤ δ) :
    weighted y (slope y a) (2*cost*δ) := by
  intro s k t
  have g := abs_le.mp k
  rw [change,cart_sub]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (smooth_kernel.bound p _ (h _ (abs_le.mpr (by constructor <;> linarith))) t)
    (smooth_kernel.bound p _ (h _ (abs_le.mpr (by constructor <;> linarith))) t)).trans_eq
      (by ring)

end Gibbs.Multiplier
