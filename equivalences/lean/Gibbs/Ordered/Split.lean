import Gibbs.Ordered.Bound

/-! # Split by the output frequency to avoid a singular kernel -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

def fermi (u : ℝ) : ℂ := (1 + (exp (u/2):ℂ))⁻¹

lemma fermi_left (u : ℝ) : fermi u = (exp (-u/4):ℂ) * window u := by
  have h : exp (u/4)+exp (-u/4) = exp (-u/4)*(1+exp (u/2)) := by
    rw [mul_add,mul_one,←exp_add,show -u/4+u/2=u/4 by ring,add_comm]
  rw [fermi,window,sechWeight,h]
  push_cast
  have v := Complex.ofReal_ne_zero.mpr (exp_pos (-u/4)).ne'
  field_simp

lemma fermi_right (u : ℝ) : fermi u = 1 - (exp (u/4):ℂ) * window u := by
  rw [fermi_left,window,sechWeight,eq_sub_iff_add_eq,←add_mul,add_comm]
  rw [←Complex.ofReal_add,Complex.ofReal_inv]
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))

def tiltModes (y : κ → ℝ) (a : κ → ι → ℂ) (s : ℝ) (j : κ) (i : ι) :=
  (exp (s*y j):ℂ) * a j i

def weighted (y : κ → ℝ) (a : κ → ι → ℂ) (δ : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ 1/4 → ∀ t, ‖cart (signal y (tiltModes y a s) t)‖ ≤ δ * exp (π*|t|)

def raw (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) (s t : ℝ) :=
  signal y (filterModes window x y (tiltModes y a s)) t

omit [Fintype ι] in
lemma split_signal (x : ι → ℝ) (y : κ → ℝ) (a : κ → ι → ℂ) (t : ℝ) (i : ι) :
    signal y (filterModes fermi x y a) t i =
      (if 0 ≤ x i then (exp (-x i/4):ℂ) * raw x y a (-(1/4)) t i
       else signal y a t i - (exp (x i/4):ℂ) * raw x y a (1/4) t i) := by
  unfold raw signal
  split
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [filterModes,fermi_left,filterModes,tiltModes,
      show -(x i+y j)/4 = -x i/4+ -(1/4)*y j by ring,exp_add,Complex.ofReal_mul]
    ring
  · rw [Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [filterModes,fermi_right,filterModes,tiltModes,
      show (x i+y j)/4 = x i/4+ 1/4*y j by ring,exp_add,Complex.ofReal_mul]
    ring

end Ordered
end Gibbs
