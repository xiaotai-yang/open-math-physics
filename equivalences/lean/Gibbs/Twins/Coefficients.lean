import Gibbs.Twins.Match

/-! # The two normalization factors cancel exactly -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

lemma scale (p : 0 < s) (q : 0 < t) (v : ℝ) :
    stretch (log s-log t+v) = (√s:ℂ) * (√t:ℂ)⁻¹ * stretch v := by
  have m (x : ℝ) (k : 0 < x) : exp (log x / 2) = √x := by
    rw [sqrt_eq_rpow x,rpow_def_of_pos k];congr 1;ring
  rw [stretch,stretch,show (log s-log t+v)/2 = log s/2 + -(log t/2) + v/2 by ring,
    exp_add,exp_add,exp_neg,m _ p,m _ q,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_inv]

lemma values (p : 0 < s) (q : 0 < t) (v : ℝ) (a b : ℂ) :
    Multiplier.effect (log s-log t) v (a - stretch v * b)
      ((√s:ℂ)⁻¹ * (b*(t:ℂ) - stretch v*((s:ℂ)*a)) * (√t:ℂ)⁻¹) =
    (log t:ℂ)*a - (log s:ℂ)*(stretch v*b) - (v:ℂ)*a -
      log (s+t)*(a - stretch v*b) := by
  have d := Multiplier.identity (log s-log t) v a ((√t:ℂ)*(√s:ℂ)⁻¹*b)
  have m : (√s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr p).ne'
  have n : (√t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr q).ne'
  have l : left (log s-log t+v) a ((√t:ℂ)*(√s:ℂ)⁻¹*b) = a - stretch v*b := by
    rw [Ordered.left,scale p q]
    field_simp
  have r : -right (log s-log t+v) a ((√t:ℂ)*(√s:ℂ)⁻¹*b) =
      (√s:ℂ)⁻¹ * (b*(t:ℂ) - stretch v*((s:ℂ)*a)) * (√t:ℂ)⁻¹ := by
    rw [Ordered.right,scale p q]
    have w (x : ℝ) (k : 0 < x) : (x:ℂ) = (√x:ℂ)^2 := by
      rw [←Complex.ofReal_pow,sq_sqrt k.le]
    rw [w s p,w t q]
    field_simp
    ring
  have k : log (1+exp (-(log s-log t))) = log (s+t) - log s := by
    rw [neg_sub,exp_sub,exp_log q,exp_log p,←log_div (by positivity) p.ne',
      add_div,div_self p.ne']
  rw [l,r,k] at d
  rw [d]
  push_cast
  ring

end Gibbs.Twins
