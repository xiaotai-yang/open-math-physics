import Gibbs.Fourier.DriftIntegral

/-!
# A positive averaging kernel for the relative logarithm

If u is uniform on (0,1), t = log(u/(1-u))/(2π) has density
π/(2 cosh²(π t)). In particular the two-frequency multiplier below is
a probability average. We use the multiplied identity even at b = 0.
-/
noncomputable section
open Real Complex MeasureTheory Set
namespace Gibbs
open CKG

def logistic (x : ℝ) := 2 * clock x
def argLog (b : ℝ) : ℂ := ((b:ℂ) / (2 * ↑Real.pi)) * Complex.I

def betaLog (b x : ℝ) : ℂ :=
  (x:ℂ) ^ ((argLog b + 1) - 1) * (1 - (x:ℂ)) ^ ((1 - argLog b) - 1)

lemma logistic_phase (b x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    phase b (logistic x) = betaLog b x := by
  have p := hx.1
  have q := sub_pos.mpr hx.2
  rw [phase, betaLog, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_one,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr p.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr q.ne'),
    ← Complex.ofReal_log p.le, ← Complex.ofReal_log q.le, ← Complex.exp_add]
  congr 1
  unfold argLog logistic clock
  push_cast
  ring

lemma betaLog_strip (b : ℝ) : 0 < (argLog b + 1).re ∧ 0 < (1 - argLog b).re := by
  have h : (b:ℂ) / (2 * ↑Real.pi) = ((b / (2*Real.pi):ℝ):ℂ) := by push_cast; rfl
  simp only [argLog, h]
  simp [-Complex.ofReal_div]

lemma logistic_integrable (b : ℝ) : Integrable (fun x => phase b (logistic x)) onUnit := by
  have p : IntegrableOn (betaLog b) (Ioo (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent (betaLog_strip b).1 (betaLog_strip b).2)
  exact p.congr_fun (fun x hx => (logistic_phase b x hx).symm) measurableSet_Ioo

theorem logistic_multiplier (b : ℝ) :
    (∫ x, phase b (logistic x) ∂onUnit) * ((2 * Real.sinh (b/2) : ℝ) : ℂ) = b := by
  by_cases hz : b = 0
  · simp [hz]
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb := Complex.ofReal_ne_zero.mpr hz
  have hz' : argLog b ≠ 0 :=
    mul_ne_zero (div_ne_zero hb (mul_ne_zero two_ne_zero hπ)) Complex.I_ne_zero
  have hs : Complex.sinh ((b:ℂ)/2) ≠ 0 := by
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_div, ← Complex.ofReal_sinh]
    apply Complex.ofReal_ne_zero.mpr
    rw [Real.sinh_eq]
    exact div_ne_zero (sub_ne_zero.mpr fun e => hz (by linarith [Real.exp_injective e])) two_ne_zero
  have hΓ : Complex.Gamma (argLog b + 1 + (1 - argLog b)) = 1 := by
    rw [show argLog b + 1 + (1 - argLog b) = 1 + 1 from by ring,
      Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one, mul_one]
  have m : (Real.pi:ℂ) * argLog b = (b:ℂ)/2 * Complex.I := by
    unfold argLog
    field_simp
  have p : (∫ x in Ioo (0:ℝ) 1, betaLog b x) =
      Complex.betaIntegral (argLog b + 1) (1 - argLog b) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rfl
  unfold onUnit
  rw [setIntegral_congr_fun measurableSet_Ioo (g := betaLog b)
    (fun x hx => logistic_phase b x hx), p, Complex.betaIntegral_eq_Gamma_mul_div _ _
      (betaLog_strip b).1 (betaLog_strip b).2, hΓ, div_one, Complex.Gamma_add_one _ hz',
    mul_assoc (argLog b), Complex.Gamma_mul_Gamma_one_sub, m, Complex.sin_mul_I]
  push_cast
  unfold argLog
  field_simp

end Gibbs
