import Gibbs.Endpoint.Disk
import Gibbs.Endpoint.Arc

/-! # The logarithm inverts the coordinate along the real diameter -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

lemma inverse_upper (e : w + I ≠ 0) :
    upper ((w-I)/(w+I)) = w := by
  have g : 1-(w-I)/(w+I) ≠ 0 := by
    intro a
    have b := (div_eq_iff e).mp (sub_eq_zero.mp a).symm
    rw [one_mul] at b
    have r := congrArg Complex.im b
    simp only [Complex.add_im,Complex.sub_im,Complex.I_im] at r
    linarith only [r]
  rw [upper]
  field_simp
  ring

lemma inverse (h : 0 < x) (k : x < 1) : strip (disk x) = (x:ℂ) := by
  have v := sine h k
  have e : arc x + I ≠ 0 := Complex.normSq_pos.mp ((lengths x).2.symm ▸
    (show 0 < 2*(1+sin (π*x)) by positivity))
  have z : ((↑(π*x):ℂ)*I).im = π*x := by simp
  have a : -π < π*x := lt_trans (neg_lt_zero.mpr pi_pos) (mul_pos pi_pos h)
  have b : π*x < π := mul_lt_of_lt_one_right pi_pos k
  rw [strip,disk,inverse_upper e,arc,Complex.log_exp (by rwa [z]) (by rw [z];exact b.le),
    mul_div_cancel_right₀ _ Complex.I_ne_zero,Complex.ofReal_mul,mul_comm,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr pi_pos.ne')]

end Gibbs.Endpoint
