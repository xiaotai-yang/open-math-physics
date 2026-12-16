import Gibbs.GramLine.Shift

/-! # Analytic continuation in the real-time parameter -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}


def wave (x : ℝ) (z : ℂ) := Complex.exp ((x:ℂ)*z*Complex.I)

lemma wave_real (x t : ℝ) : wave x t = phase x t := rfl

lemma evaluate (x : ℝ) (z : ℂ) :
    wave x z = (exp (-x*z.im):ℂ) * phase x z.re := by
  rw [wave,phase,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  rw [Complex.ofReal_mul,Complex.ofReal_neg]
  calc
    _ = (x:ℂ)*((z.re:ℂ)+(z.im:ℂ)*Complex.I)*Complex.I := by rw [Complex.re_add_im]
    _ = _ := by linear_combination (x:ℂ)*z.im*Complex.I_sq

lemma product (ν ω u : ℝ) (z : ℂ) :
    (integrand ν ω u:ℂ) * wave (ω-ν) z =
    (toll z.im u:ℂ) *
    (star ((amplitude (u+2*z.im) ν:ℂ) * phase ν z.re) *
      ((amplitude (u-2*z.im) ω:ℂ)*phase ω z.re)) := by
  rw [evaluate,←mul_assoc,←Complex.ofReal_mul,shift_product,
    Complex.ofReal_mul,Complex.ofReal_mul,star_mul',phase_star,
    show star (amplitude (u+2*z.im) ν:ℂ) = (amplitude (u+2*z.im) ν:ℂ)
    from Complex.conj_ofReal _,sub_eq_add_neg ω ν,Ordered.phase_plus]
  ring

end Gibbs.GramLine
