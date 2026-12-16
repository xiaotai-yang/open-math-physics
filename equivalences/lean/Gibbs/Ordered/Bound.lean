import Gibbs.Ordered.Average

/-! # Average with a common time shift and no dimension factor -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
variable {g : ℝ → ℂ}

omit [Fintype ι] in
lemma Kernel.coordinate (k : Kernel g) (x : ι → ℝ) (y : κ → ℝ)
    (a : κ → ι → ℂ) (t : ℝ) (i : ι) :
    Integrable (fun z => k.output x y a t z i) onUnit ∧
      (∫ z, k.output x y a t z i ∂onUnit) = signal y (filterModes g x y a) t i := by
  simp only [k.term]
  have p (j : κ) := (k.finite (x i + y j)).mul_const (phase (y j) t*a j i)
  refine ⟨integrable_finset_sum _ (fun j _ => p j),?_⟩
  rw [integral_finset_sum _ (fun j _ => p j)]
  apply sum_congr rfl
  intro j _
  erw [integral_mul_const,k.eval,filterModes]
  ring

lemma Kernel.integral (k : Kernel g) (x : ι → ℝ) (y : κ → ℝ)
    (a : κ → ι → ℂ) (t : ℝ) :
    (∫ z, cart (k.output x y a t z) ∂onUnit) = cart (signal y (filterModes g x y a) t) := by
  rw [cart_integral (fun i => (k.coordinate x y a t i).1)]
  exact congrArg cart (funext fun i => (k.coordinate x y a t i).2)

lemma Kernel.size (k : Kernel g) (x : ι → ℝ) (y : κ → ℝ)
    (a : κ → ι → ℂ) (t z : ℝ) :
    ‖cart (k.output x y a t z)‖ = ‖k.weight z‖ * ‖cart (signal y a (t+k.time z))‖ := by
  rw [←norm_smul,←cart_mul]
  exact cart_eq fun i => by rw [output,norm_mul,norm_mul,phase_norm,mul_one,norm_mul]

def cost := ∫ z, majorant z ∂onUnit

lemma cost_nonneg : 0 ≤ cost :=
  integral_nonneg fun z => le_trans (mul_nonneg (weight_pos z).le (exp_pos _).le)
    (clock_bound z)

lemma Kernel.bound (k : Kernel g) (p : 0 ≤ δ) (x : ι → ℝ)
    (h : ∀ t, ‖cart (signal y a t)‖ ≤ δ * exp (π*|t|)) (t : ℝ) :
    ‖cart (signal y (filterModes g x y a) t)‖ ≤ cost*(δ*exp (π*|t|)) := by
  rw [←k.integral,cost,←integral_mul_const]
  apply norm_integral_le_of_norm_le (majorant_integrable.mul_const _)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with z j
  rw [k.size]
  apply (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)).trans
  have b := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le t (k.time z)) pi_pos.le)
  rw [mul_add,exp_add] at b
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b p) (norm_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (k.decay z j) (by positivity))
  exact le_of_eq (by ring)

end Ordered
end Gibbs
