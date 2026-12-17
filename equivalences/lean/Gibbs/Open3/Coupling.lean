import Gibbs.Open3.ZField
import Gibbs.Open3.Scales

/-! # The path-field coordinate and its analytic common factor -/
noncomputable section
open Finset Real Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
open Bath Slab
variable {d T n : ℕ} {Λ E C : Region d} {S U : Slab d}
  {α B M N Q : ℝ} {e : Economy d} {w : ℂ}

variable {c : Scales d} {P F X Y : Region d} {Z : Code Λ}
  {A I J G : Sensor Λ} {H : Bath Λ} {x : Site d}

open Tube

namespace Scales

def coupling (c : Scales d) := strength c.t
def factor (c : Scales d) (w : ℂ) := Complex.exp (c.coupling w) / (1+fugacity c.α w)

lemma half (c : Scales d) (h : ‖w‖ ≤ 1) : ‖fugacity c.α w‖ ≤ 1/2 :=
  (fugacity_le _ h).trans (by linarith [c.field,c.activity])

lemma diff (c : Scales d) (h : ‖w‖ ≤ 1) : DifferentiableAt ℂ c.coupling w :=
  strength_diff (fugacity_lt c.large h)

lemma coupling_eq (c : Scales d) (w : ℂ) : c.coupling w =
    (Complex.log (1+fugacity c.α w) - Complex.log (1-fugacity c.α w)) / 2 := rfl

lemma coupling_bound (c : Scales d) (h : ‖w‖ ≤ 1) : ‖c.coupling w‖ ≤ 2 := by
  have j := c.half h
  have k := Complex.norm_log_one_add_half_le_self (z := -fugacity c.α w) (by rwa [norm_neg])
  rw [norm_neg,← sub_eq_add_neg] at k
  rw [c.coupling_eq,norm_div]
  norm_num
  linarith [Complex.norm_log_one_add_half_le_self j,
    norm_sub_le (Complex.log (1+fugacity c.α w)) (Complex.log (1-fugacity c.α w))]

lemma coupling_real (c : Scales d) : IsSelfAdjoint (c.coupling 0) := by
  rw [c.coupling_eq,fugacity_zero]
  change IsSelfAdjoint ((Complex.log (1+(c.t:ℂ)) - Complex.log (1-(c.t:ℂ)))/2)
  have a : (1:ℂ)+c.t = ((1+c.t:ℝ):ℂ) := by push_cast;rfl
  have b : (1:ℂ)-c.t = ((1-c.t:ℝ):ℂ) := by push_cast;rfl
  rw [a,b,← Complex.ofReal_log (by linarith [c.t_pos] : 0 ≤ 1+c.t),
    ← Complex.ofReal_log (sub_nonneg.mpr c.t_lt.le)]
  simp [IsSelfAdjoint]

lemma plus_ne (c : Scales d) (h : ‖w‖ ≤ 1) : 1+fugacity c.α w ≠ 0 :=
  norm_pos_iff.mp (away_plus (c.half h))

lemma minus_ne (c : Scales d) (h : ‖w‖ ≤ 1) : 1-fugacity c.α w ≠ 0 :=
  norm_pos_iff.mp (away_minus (c.half h))

lemma factor_ne (c : Scales d) (h : ‖w‖ ≤ 1) : c.factor w ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) (c.plus_ne h)

lemma factor_diff (c : Scales d) (h : ‖w‖ ≤ 1) : DifferentiableAt ℂ c.factor w :=
  (c.diff h).cexp.div ((fugacity_diff c.α w).const_add 1) (c.plus_ne h)

lemma exp_pair (c : Scales d) (h : ‖w‖ ≤ 1) :
    Complex.exp (c.coupling w + c.coupling w) =
      (1+fugacity c.α w)/(1-fugacity c.α w) := by
  rw [c.coupling_eq,add_halves,Complex.exp_sub,Complex.exp_log (c.plus_ne h),
    Complex.exp_log (c.minus_ne h)]

lemma single (c : Scales d) (h : ‖w‖ ≤ 1) (s : Bits Λ) (x : Site d) :
    Complex.exp (c.coupling w * phase s x) =
      c.factor w * (1+fugacity c.α w * phase s x) := by
  rcases sq_eq_one_iff.mp (phase_sq s x) with e|e
  · rw [e,mul_one,mul_one,factor,div_mul_cancel₀ _ (c.plus_ne h)]
  have l := c.exp_pair h
  rw [Complex.exp_add,eq_div_iff (c.minus_ne h)] at l
  rw [e,mul_neg_one,mul_neg_one,← sub_eq_add_neg,factor,Complex.exp_neg]
  have j := c.plus_ne h
  have k := Complex.exp_ne_zero (c.coupling w)
  field_simp
  first | exact l.symm | linear_combination -l

lemma path (c : Scales d) (h : ‖w‖ ≤ 1) (P : Region d) (s : Bits Λ) :
    Complex.exp (c.coupling w * moment P s) =
      c.factor w ^ P.card * product P (fugacity c.α w) (phase s) := by
  rw [moment,mul_sum,Complex.exp_sum]
  simp_rw [c.single h,prod_mul_distrib,prod_const]
  rfl

end Scales
end Gibbs.Open3
