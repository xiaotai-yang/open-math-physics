import Gibbs.Copy.Criterion
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The real time coordinate for the hyperbolic secant transform -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}

open Set

def jac (x : ℝ) := (4*π*x*(1-x))⁻¹

lemma jac_pos (p : x ∈ Ioo (0:ℝ) 1) : 0 < jac x := by
  have a := p.1
  have b := sub_pos.mpr p.2
  unfold jac
  positivity

lemma clock_deriv (x : ℝ) (p : x ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt clock (jac x) (Ioo 0 1) x := by
  have a := p.1.ne'
  have b := (sub_pos.mpr p.2).ne'
  have f := hasDerivAt_log a
  have k := (((hasDerivAt_id' x).const_sub 1).log b)
  apply HasDerivAt.hasDerivWithinAt
  convert (f.sub k).div_const (4*π) using 1
  rw [jac]
  field_simp
  ring

lemma clock_exp (p : x ∈ Ioo (0:ℝ) 1) : exp (4*π*clock x) = x/(1-x) := by
  rw [clock,mul_div_cancel₀ _ (by positivity),exp_sub,exp_log p.1,exp_log (sub_pos.mpr p.2)]

lemma clock_inj : InjOn clock (Ioo (0:ℝ) 1) := by
  intro x a y b e
  have f := clock_exp a
  rw [e,clock_exp b] at f
  have g := (div_eq_div_iff (sub_pos.mpr b.2).ne' (sub_pos.mpr a.2).ne').mp f
  linarith

lemma clock_image : clock '' Ioo (0:ℝ) 1 = univ := by
  apply Set.eq_univ_of_forall
  intro t
  let z := exp (4*π*t)
  have h : 0 < z := exp_pos _
  have k : z/(1+z) ∈ Ioo (0:ℝ) 1 := ⟨by positivity,(div_lt_one (by positivity)).mpr
    (by linarith)⟩
  refine ⟨_,k,?_⟩
  apply mul_left_cancel₀ (show 4*π ≠ 0 by positivity)
  apply Real.exp_injective
  rw [clock_exp k]
  change z/(1+z)/(1-z/(1+z)) = z
  field_simp
  ring

end Rows
end Gibbs
