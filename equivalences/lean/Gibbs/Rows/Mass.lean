import Gibbs.Rows.Tail

/-! # Mass of the Gaussian window and an integrable tail majorant -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}

open Set

def norming := base * sqrt (π/(1/4))

lemma norming_pos : 0 < norming :=
  mul_pos base_pos (Real.sqrt_pos_of_pos (by positivity))

lemma bare_form (v : ℝ) :
    (fun u => bare u v) = fun u => base * exp (-(1/4)*(u-v)^2) := by
  funext u
  rw [bare_eq]
  ring_nf

lemma bare_finite (v : ℝ) : Integrable (fun u => bare u v) := by
  rw [bare_form]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).comp_sub_right v).const_mul _

lemma bare_mass (v : ℝ) : (∫ u, bare u v) = norming := by
  rw [bare_form,integral_const_mul,
    integral_sub_right_eq_self (fun x => exp (-(1/4)*x^2)),integral_gaussian]
  rfl

def tail (r u : ℝ) := exp (-(r/2)*|u|)
def tailCost (r : ℝ) := (norming⁻¹ * front r) * ∫ u, tail r u

lemma tail_finite (a : 0 < r) : Integrable (tail r) := by
  have h : IntegrableOn (tail r) (Iic 0) := by
    apply (integrableOn_exp_mul_Iic (half_pos a) 0).congr_fun _ measurableSet_Iic
    intro x hx
    rw [tail,abs_of_nonpos hx,neg_mul_neg]
  have k : IntegrableOn (tail r) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos a)) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    rw [tail,abs_of_pos hx]
  simpa using h.union k

lemma tail_nonneg (r u : ℝ) : 0 ≤ tail r u := exp_nonneg _

lemma tailCost_nonneg (r : ℝ) : 0 ≤ tailCost r :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr norming_pos.le) (front_pos r).le)
    (integral_nonneg (tail_nonneg r))

lemma tail_bound (h : 0 < r) (q : 0 ≤ T) (p : u ∈ (Icc (-T) T)ᶜ) :
    exp (-r*|u|) ≤ tail r T * tail r u := by
  have a : T ≤ |u| := by
    by_contra! z
    exact p (abs_le.mp z.le)
  have w : |T| ≤ |u| := by
    rwa [abs_of_nonneg q]
  rw [tail,tail,←exp_add]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left w h.le])

end Rows
end Gibbs
