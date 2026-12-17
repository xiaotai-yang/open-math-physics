import Gibbs.Open3.Interpolation

/-!
# Interpolation back to a weak real side field

The strip map is a rescaled Joukowski map. We choose the scale so the point
mapping to the full reversal has strip coordinate log (2 m K).
-/
noncomputable section
open Real
namespace Gibbs.Open3
variable {m K u A L Γ : ℝ} {z : ℂ} {f : ℂ → ℂ}

def side (u K : ℝ) (z : ℂ) : ℂ :=
  K * (Complex.exp z + (Complex.exp z)⁻¹) / ((u + u⁻¹ : ℝ) : ℂ)

lemma side_diff (u K : ℝ) : Differentiable ℂ (side u K) := by
  intro z
  unfold side
  exact ((differentiableAt_const _).mul (Complex.differentiableAt_exp.add
    (Complex.differentiableAt_exp.inv (Complex.exp_ne_zero z)))).div_const _

lemma side_reversal (p : 0 < u) (K : ℝ) : side u K (log u) = K := by
  have h : 0 < u + u⁻¹ := by positivity
  rw [side,← Complex.ofReal_exp,exp_log p,← Complex.ofReal_inv,← Complex.ofReal_add,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr h.ne')]

lemma side_real (h : 1 ≤ u) (k : 0 < K) (e : z.re = 0) :
    ∃ b : ℝ, |b| ≤ 2*K/u ∧ side u K z = b := by
  have p : 0 < u := zero_lt_one.trans_le h
  have v : ‖Complex.exp z‖ = 1 := by rw [Complex.norm_exp,e,exp_zero]
  refine ⟨K * (2 * (Complex.exp z).re) / (u + u⁻¹),?_,?_⟩
  · rw [abs_div,abs_mul,abs_mul,abs_of_pos k,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by positivity : 0 < u + u⁻¹)]
    have a := (Complex.abs_re_le_norm (Complex.exp z)).trans v.le
    calc
      _ ≤ K * (2 * 1) / u := by gcongr; exact le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  rw [side,Complex.inv_eq_conj v,Complex.add_conj,← Complex.ofReal_mul,← Complex.ofReal_div]

lemma side_bound (h : 1 ≤ u) (k : 0 < K) (a : 0 ≤ z.re) (b : z.re ≤ log (2*u)) :
    ‖side u K z‖ ≤ 3*K := by
  have p : 0 < u := zero_lt_one.trans_le h
  have x : ‖Complex.exp z‖ ≤ 2*u := by
    rw [Complex.norm_exp]
    exact (exp_le_exp.mpr b).trans_eq (exp_log (by positivity))
  have y : ‖(Complex.exp z)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_exp,← exp_neg,exp_le_one_iff]
    exact neg_nonpos.mpr a
  rw [side,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg k.le,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ u + u⁻¹)]
  apply (div_le_iff₀ (by positivity : 0 < u + u⁻¹)).mpr
  calc
    _ ≤ K * (2*u + 1) := mul_le_mul_of_nonneg_left
      ((norm_add_le ..).trans (add_le_add x y)) k.le
    _ ≤ 3*K * (u + u⁻¹) := by nlinarith [mul_nonneg k.le (inv_nonneg.mpr p.le)]

/-- Transfer a lower bound through the side-field interpolation.
The small side coefficient produced by this lemma is real. -/
theorem interpolate_real (h : 1 ≤ u) (k : 0 < K) (l : 0 ≤ L)
    (gap : 2*L*log (2*u) < (Γ-A)*log 2)
    (d : ∀ z : ℂ, ‖z‖ ≤ 3*K → DifferentiableAt ℂ f z)
    (upper : ∀ z : ℂ, ‖z‖ ≤ 3*K → ‖f z‖ ≤ exp (Γ + L))
    (lower : exp (Γ-L) ≤ ‖f K‖) :
    ∃ b : ℝ, |b| ≤ 2*K/u ∧ exp A ≤ ‖f b‖ := by
  by_contra! bad
  have p : 0 < u := zero_lt_one.trans_le h
  have a : 0 ≤ log u := log_nonneg h
  have b : 0 < log (2*u) := log_pos (by linarith)
  have c : log u ≤ log (2*u) := log_le_log p (by linarith)
  have e := on_strip (f := f ∘ side u K) (a := A) (b := Γ+L) b a c
    (fun z i j => (d _ (side_bound h k i j)).comp z (side_diff u K z))
    (fun z i => by
      obtain ⟨v,t,y⟩ := side_real h k i
      rw [Function.comp_apply,y]
      exact (bad v t).le)
    (fun z i j => upper _ (side_bound h k i j))
  rw [Function.comp_apply,side_reversal p] at e
  have t := exp_le_exp.mp (lower.trans e)
  have w : (Γ-L) * log (2*u) ≤ A * (log (2*u) - log u) + (Γ+L)*log u := by
    convert mul_le_mul_of_nonneg_right t b.le using 1
    field_simp
  rw [log_mul (by norm_num) p.ne'] at w gap
  nlinarith [mul_nonneg l (log_pos (by norm_num : (1:ℝ)<2)).le]

theorem interpolate_side (h : 1 ≤ 2*m*K) (k : 0 < K) (p : 0 < m) (l : 0 ≤ L)
    (gap : 2*L*log (4*m*K) < (Γ-A)*log 2)
    (d : ∀ z : ℂ, ‖z‖ ≤ 3*K → DifferentiableAt ℂ f z)
    (upper : ∀ z : ℂ, ‖z‖ ≤ 3*K → ‖f z‖ ≤ exp (Γ + L))
    (lower : exp (Γ-L) ≤ ‖f K‖) :
    ∃ b : ℝ, |b| ≤ 1/m ∧ exp A ≤ ‖f b‖ := by
  rw [show 4*m*K = 2*(2*m*K) by ring] at gap
  simpa only [show 2*K/(2*m*K) = 1/m by field_simp] using
    interpolate_real h k l gap d upper lower

end Gibbs.Open3
