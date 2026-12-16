import Gibbs.Shift.Primitive

/-! # The derivative handles both endpoint singularities -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

lemma denominator (g : 0 < d) (p : t ∈ Set.Ioo (0:ℝ) 1) :
    denom d t ^ 2 ≤ 2 * mix d t := by
  have v : (√d*√t)^2 = d*t := by rw [mul_pow,sq_sqrt g.le,sq_sqrt p.1.le]
  have u := sq_sqrt (sub_nonneg.mpr p.2.le)
  unfold denom mix
  nlinarith only [v,u,sq_nonneg (√(1-t)-√d*√t)]

lemma estimate (g : 0 < d) (p : t ∈ Set.Ioo (0:ℝ) 1)
    (h : gap t * (mix d t * a) ≤ b) (m : 0 ≤ a) : a ≤ b * speed d t := by
  have u := sqrt_pos.mpr p.1
  have v := sqrt_pos.mpr (sub_pos.mpr p.2)
  have w := denom_pos g (Set.Ioo_subset_Icc_self p)
  rw [speed,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply le_trans _ h
  calc
    _ ≤ a * (√t * √(1-t) * (2*mix d t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (denominator g p) (by positivity)) m
    _ = _ := by rw [gap];ring

lemma partial_deriv {f : ℝ → ℝ} (h : ContinuousOn f (Set.Icc 0 1))
    (p : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => ∫ z in (0:ℝ)..s, f z) (f t) t := by
  have v := h.mono Set.Ioo_subset_Icc_self
  refine intervalIntegral.integral_hasDerivAt_right ?_
    (v.stronglyMeasurableAtFilter isOpen_Ioo _ p) (v.continuousAt (isOpen_Ioo.mem_nhds p))
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le p.1.le]
  exact h.mono (Set.Icc_subset_Icc le_rfl p.2.le)

end Gibbs.Shift
