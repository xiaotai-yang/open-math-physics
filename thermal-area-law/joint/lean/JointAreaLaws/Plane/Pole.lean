import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-! Imaginary-frequency expansion of the thermal multiplier. We
retain one of the two lowest poles separately and pair the rest. -/
noncomputable section
namespace JointAreaLaws.Plane
open Real

def frequency (k : ℕ) : ℝ := (2*k+1)*π
def shift (x : ℝ) : ℂ := (1/2:ℂ) - Complex.I * (x/(2*π) : ℝ)
def pole (r x : ℝ) : ℂ := 1 / ((x:ℂ) - Complex.I * (r:ℂ))
def fermion (x : ℝ) : ℝ := 2/(1+exp x)

theorem shift_ok (x : ℝ) : shift x ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨i,hi⟩
  have h := congrArg Complex.re hi
  simp only [shift,Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im] at h
  norm_num at h
  have he : (2:ℝ)*i = 1 := by linarith
  have : (2:ℤ)*i = 1 := by exact_mod_cast he
  omega

theorem shift_exp (x : ℝ) :
    2*(π:ℂ)*Complex.I*shift x = π*Complex.I + x := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [shift]
  push_cast
  field_simp
  linear_combination -(x:ℂ) * Complex.I_sq

theorem thermal_cot (x : ℝ) :
    (π:ℂ) * Complex.cot (π * shift x) / ((π:ℂ)*Complex.I) = 1 - (fermion x:ℂ) := by
  rw [Complex.cot_pi_eq_exp_ratio,shift_exp,Complex.exp_add,Complex.exp_pi_mul_I,
    ← Complex.ofReal_exp,fermion]
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : (1+(exp x:ℂ)) ≠ 0 := by exact_mod_cast (show 1+exp x ≠ 0 by positivity)
  simp only [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [neg_one_mul,sub_neg_eq_add]
  field_simp
  rw [Complex.I_sq];ring

theorem off_pole (z : ℂ) (x r : ℝ)
    (hz : 2*(π:ℂ)*Complex.I*z = (x:ℂ) - Complex.I * (r:ℂ)) :
    1/z / ((π:ℂ)*Complex.I) = 2*pole r x := by
  rw [pole,← hz,← div_mul_eq_div_div,← mul_div_assoc]
  have ht : (2:ℂ)*π*Complex.I*z = 2*(z*((π:ℂ)*Complex.I)) := by ring
  rw [ht,mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]

def pairedPole (x : ℝ) (k : ℕ) := 2*pole (frequency k) x + 2*pole (-frequency (k+1)) x

theorem paired_eq (x : ℝ) (k : ℕ) :
    cotTerm (shift x) k / ((π:ℂ)*Complex.I) = pairedPole x k := by
  rw [cotTerm,add_div,pairedPole]
  congr 1
  · apply off_pole
    rw [mul_sub,shift_exp,frequency]
    push_cast;ring
  · apply off_pole
    rw [mul_add,shift_exp,frequency]
    push_cast;ring

theorem fermi_series (x : ℝ) :
    HasSum (pairedPole x) (1-(fermion x:ℂ)-2*pole (-π) x) := by
  have h : HasSum (cotTerm (shift x)) ((π:ℂ)*Complex.cot (π*shift x) - 1/shift x) := by
    rw [cot_series_rep' (shift_ok x)]
    exact (summable_cotTerm (shift_ok x)).hasSum
  have ht := h.div_const ((π:ℂ)*Complex.I)
  have e : 1/shift x / ((π:ℂ)*Complex.I) = 2*pole (-π) x := by
    apply off_pole;rw [shift_exp];push_cast;ring
  simp only [sub_div,thermal_cot,e,paired_eq] at ht
  exact ht

end JointAreaLaws.Plane
