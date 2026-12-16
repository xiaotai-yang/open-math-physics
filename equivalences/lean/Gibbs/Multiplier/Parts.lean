import Gibbs.Multiplier.Bounds

/-! # Finite frequency decomposition of the gradient error -/
noncomputable section
open Real Finset MeasureTheory
namespace Gibbs.Multiplier
open Ordered CKG
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t u v : ℝ}

def output (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ) (i : ι) :=
  ∑ j, effect (x i) (y j) (a j i) (b j i)

def select (g : ℝ → ℂ) (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) :=
  signal y (filterModes g x y a) 0

lemma parts (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ) :
    cart (output x y a b) =
    cart (select smooth x y a) + cart (select smooth x y b) -
      cart (select fermi x y (slope y a)) -
      cart (fun i => anchor (x i)*signal y a 0 i) +
      cart (fun i => (x i:ℂ)*window (x i)*(raw x y a (1/4) 0 i - raw x y a (-(1/4)) 0 i)) := by
  rw [←cart_add,←cart_sub,←cart_sub,←cart_add]
  apply congrArg cart
  funext i
  simp only [select,raw,signal,output,phase,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_mul,Finset.mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [effect,filterModes,slope,tiltModes]
  ring

lemma filtered (p : 0 ≤ δ) (h : Wide y a δ) (x : ι → ℝ) :
    ‖cart (select smooth x y a)‖ ≤ cost*δ := by
  simpa [select] using smooth_kernel.bound p x h.narrow.base 0

lemma differentiated (p : 0 ≤ δ) (h : Wide y a δ) (x : ι → ℝ) :
    ‖cart (select fermi x y (slope y a))‖ ≤ (1+2*cost)*(2*cost*δ) := by
  have q := cost_nonneg
  simpa [select] using (h.slope_bound p).filtered (by positivity) x 0

lemma shifted (p : 0 ≤ δ) (h : Wide y a δ) (x : ι → ℝ) (r : |s| ≤ 1) :
    ‖cart (raw x y a s 0)‖ ≤ cost*δ := by
  simpa [raw] using window_kernel.bound p x (h s r) 0

end Gibbs.Multiplier
