import ThermalSeparability.Analysis.Center

/-! A holomorphic cutoff on a vertical strip. Its modulus is small
at large heights and uniformly bounded below on the central interval. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

def damping (γ : ℝ) (z : ℂ) := Complex.exp (-(γ:ℂ)*Complex.cos z)

variable {γ T : ℝ} {z : ℂ}

theorem damping_diff (γ : ℝ) : Differentiable ℂ (damping γ) := by unfold damping;fun_prop

theorem damping_norm (γ : ℝ) (z : ℂ) :
    ‖damping γ z‖ = exp (-γ*(cos z.re * cosh z.im)) := by
  rw [damping,Complex.norm_exp,←Complex.ofReal_neg,Complex.re_ofReal_mul]
  congr 2
  conv_lhs => rw [←Complex.re_add_im z]
  rw [Complex.cos_add_mul_I,Complex.sub_re]
  simp [Complex.cos_ofReal_re]

theorem cos_min (h : 0 ≤ z.re) (k : z.re ≤ 1/2) : 1/2 ≤ cos z.re :=
  (cos_pi_div_three.symm.le).trans (cos_le_cos_of_nonneg_of_le_pi h
    (by linarith [pi_pos]) (by linarith [two_le_pi]))

theorem cosh_lower (x : ℝ) : exp |x| / 2 ≤ cosh x := by
  rw [cosh_eq]
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e];linarith [exp_pos (-x)]
  rw [abs_of_nonpos e];linarith [exp_pos x]

theorem cosh_upper {x y : ℝ} (h : |x| ≤ y) : cosh x ≤ exp y := by
  rw [cosh_eq]
  obtain ⟨l,r⟩ := abs_le.mp h
  linarith [exp_le_exp.mpr r,exp_le_exp.mpr (show -x ≤ y by linarith)]

theorem damping_decay (hg : 0 ≤ γ) (h : 0 ≤ z.re) (k : z.re ≤ 1/2) (ht : T ≤ |z.im|) :
    ‖damping γ z‖ ≤ exp (-γ*exp T/4) := by
  rw [damping_norm,exp_le_exp]
  have he := (div_le_div_of_nonneg_right (exp_le_exp.mpr ht)
    (by norm_num : (0:ℝ) ≤ 2)).trans (cosh_lower z.im)
  have hf := mul_le_mul_of_nonneg_left
    (mul_le_mul (cos_min h k) he (by positivity) ((by norm_num : (0:ℝ) ≤ 1/2).trans (cos_min h k))) hg
  linarith only [hf]

theorem damping_one (hg : 0 ≤ γ) (h : 0 ≤ z.re) (k : z.re ≤ 1/2) :
    ‖damping γ z‖ ≤ 1 := by
  rw [damping_norm,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg)
    (mul_nonneg ((by norm_num : (0:ℝ)≤1/2).trans (cos_min h k)) (cosh_pos _).le)

theorem damping_min (hg : 0 ≤ γ) (hg' : γ ≤ 1) (ht : |z.im| ≤ 1) :
    exp (-(exp 1)) ≤ ‖damping γ z‖ := by
  rw [damping_norm,exp_le_exp,neg_mul,neg_le_neg_iff]
  apply (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (cosh_pos z.im).le
    (cos_le_one _)).trans (cosh_upper ht)) hg).trans
  exact mul_le_of_le_one_left (exp_pos _).le hg'

@[simp] theorem damping_zero (γ : ℝ) : damping γ 0 = (exp (-γ):ℂ) := by simp [damping]

theorem damping_even (γ : ℝ) : Function.Even (damping γ) :=
  fun _ => by simp [damping]

end ThermalSeparability.Analysis
