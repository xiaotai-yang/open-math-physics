import ThermalSeparability.Analysis.Signal

/-! The small conditional information hypothesis is needed separately
for each receiver. The forecast is simultaneous for the entire list. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Filter
open Complex (I)
open scoped Topology

variable {g f : ℂ → ℂ}

theorem perturb_estimate (g f : ℂ → ℂ) {q : ℝ} (hq : 0 ≤ q) (h : ℝ)
    (z : ℂ) {m : ℝ} (he : ‖f z - (m:ℂ)‖^2 ≤ 2*(1-(g z).re)) :
    (perturb g f q h z).re ≤
      2*q*z.re*(m-h) + q^2/2*(2*z.re^2-3*z.re) := by
  have hr : (2*(q:ℂ)*z*(f z-m)).re ≤ 2*q*‖z‖*‖f z-(m:ℂ)‖ := by
    apply (Complex.re_le_norm _).trans_eq
    rw [norm_mul,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hq]
  have h1 : (2*(q:ℂ)*z*(f z-h)).re =
      2*q*z.re*(m-h)+(2*(q:ℂ)*z*(f z-m)).re := by
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  have h2 : (((q:ℂ)^2/2)*(z*z-3*z)).re = q^2/2*(2*z.re^2-‖z‖^2-3*z.re) := by
    rw [Complex.sq_norm,Complex.normSq_apply,←Complex.ofReal_pow]
    simp [Complex.mul_re,Complex.mul_im,sq]
    ring_nf
    exact Or.inl trivial
  have h3 : ((4:ℂ)*(g z-1)).re = 4*((g z).re-1) := by simp
  rw [perturb, Complex.add_re,Complex.add_re,h1,h2,h3]
  nlinarith [sq_nonneg (q*‖z‖-2*‖f z-(m:ℂ)‖)]

def Predicts (g f : ℂ → ℂ) (m : ℝ → ℝ) : Prop :=
  Differentiable ℂ f ∧ Uniform f ∧
  (∀ t, ∃ x : ℝ, ‖f (axis t) - (x:ℂ)‖^2 ≤ 2*(1-(g (axis t)).re)) ∧
  ∀ t, ‖f (edge t) - (m t:ℂ)‖^2 ≤ 2*(1-(g (edge t)).re)

variable {δ : ℝ} {m : ℝ → ℝ}

theorem forecast_weighted (hg : Profile g δ) (hp : Predicts g f m)
    (q h : ℝ) (hq : 0 ≤ q) :
    Signal (-4*δ + 2*q*((f 0).re-h) - 3*q^2/2)
      (fun t => 2*q*(m t-h)-q^2) := by
  obtain ⟨hf,hb,hl,hr⟩ := hp
  refine ⟨perturb g f q h, perturb_diff hg.diff hf _ _,by simp [perturb,hg.origin],
    (perturb_slope hg hf q h).ge,perturb_upper hg.bounded hb _ _,?_,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := hl t
    exact (perturb_estimate _ _ hq h _ hx).trans (by rw [axis_re];simp)
  · intro t
    exact (perturb_estimate _ _ hq h _ (hr t)).trans_eq (by rw [edge_re];ring)

theorem forecast (hg : Profile g δ) (hp : Predicts g f m) (h : ℝ)
    (hc : 16 * δ ≤ squareGain (f 0).re h) :
    Signal (squareGain (f 0).re h / 4) (fun t => squareGain (m t) h) := by
  have hq : 0 ≤ advantage (f 0).re h := le_max_left _ _
  refine (forecast_weighted hg hp _ h hq).mono ?_ fun t => gain_pair _ _ _ hq
  have he := gain_exact (f 0).re h
  unfold squareGain at *
  linarith

end ThermalSeparability.Analysis
