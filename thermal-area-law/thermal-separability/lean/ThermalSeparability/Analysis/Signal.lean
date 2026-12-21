import ThermalSeparability.Information.Slope

/-!
# One rotation for many simultaneous scores

A quadratic correction absorbs the squared edge errors. It also bounds
the real part at large imaginary times. This makes it possible to add
the analytic functions before applying three-lines, without integrating
a family of channels.
-/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Filter
open Complex (I)
open scoped Topology

/-- An analytic certificate that a is at most the supremum of b.
The common imaginary argument matters when certificates are added. -/
def Signal (a : ℝ) (b : ℝ → ℝ) : Prop :=
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 0 ∧ a ≤ (deriv g 0).re ∧
    (∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → (g z).re ≤ C) ∧
    (∀ t, (g (axis t)).re ≤ 0) ∧
    (∀ t, (g (edge t)).re ≤ b t/2)

namespace Signal

variable {a a' : ℝ} {b b' : ℝ → ℝ}

theorem zero : Signal 0 (fun _ => 0) :=
  ⟨fun _ => 0, differentiable_const _, rfl, by simp, ⟨0, by simp⟩,by simp,by simp⟩

theorem mono (h : Signal a b) (hl : a' ≤ a) (hr : ∀ t, b t ≤ b' t) :
    Signal a' b' := by
  obtain ⟨g,hg,h0,hd,hc,hu,hv⟩ := h
  exact ⟨g,hg,h0,hl.trans hd,hc,hu,fun t => (hv t).trans (by gcongr; exact hr _)⟩

theorem add (h : Signal a b) (h' : Signal a' b') :
    Signal (a+a') (fun t => b t + b' t) := by
  obtain ⟨g,hg,h0,hd,⟨C,hc⟩,hu,hv⟩ := h
  obtain ⟨f,hf,h0',hd',⟨D,hc'⟩,hu',hv'⟩ := h'
  refine ⟨g+f,hg.add hf,by simp [h0,h0'],?_,⟨C+D,?_⟩,?_,?_⟩
  · rw [deriv_add (hg 0) (hf 0),Complex.add_re]
    exact add_le_add hd hd'
  · exact fun z hl hr => add_le_add (hc z hl hr) (hc' z hl hr)
  · exact fun t => add_nonpos (hu t) (hu' t)
  · intro t
    rw [add_div]
    exact add_le_add (hv t) (hv' t)

theorem bound (h : Signal a b) {M : ℝ} (hu : ∀ t, b t ≤ M) : a ≤ M := by
  obtain ⟨g,hg,h0,hd,⟨C,hc⟩,hl,hr⟩ := h
  have he := (hg 0).hasDerivAt.cexp
  rw [h0,Complex.exp_zero,one_mul] at he
  refine hd.trans (Transfer.slope_cap (f := fun z => Complex.exp (g z)) hg.cexp
    ⟨exp C,(exp_pos _).le,?_⟩ (by simp [h0]) he ?_ ?_)
  · intro z hx hy
    rw [Complex.norm_exp]
    exact exp_le_exp.mpr (hc z hx hy)
  · intro t
    rw [Complex.norm_exp,exp_le_one_iff]
    exact hl _
  · intro z hz
    have e : z = edge z.im := by simpa [edge,line,hz] using (Complex.re_add_im z).symm
    rw [Complex.norm_exp,sq,←exp_add,exp_le_exp]
    have h := hr z.im
    rw [←e] at h
    linarith [hu z.im]

end Signal

/-- The constants in the receiver argument are independent of every
matrix dimension. -/
def advantage (s h : ℝ) := max 0 (s-h)
def squareGain (s h : ℝ) := advantage s h ^ 2

theorem gain_pair (x h q : ℝ) (hq : 0 ≤ q) : 2*q*(x-h)-q^2 ≤ squareGain x h := by
  have hh : x-h ≤ advantage x h := le_max_right _ _
  unfold squareGain
  nlinarith [sq_nonneg (q-advantage x h)]

theorem gain_exact (s h : ℝ) :
    advantage s h * (s-h) = squareGain s h := by
  unfold squareGain advantage
  rcases le_total 0 (s-h) with h'|h'
  · rw [max_eq_right h',sq]
  · rw [max_eq_left h',zero_mul];norm_num

/-- Perturb the overlap g by a tested overlap f. The score on the
imaginary edge is real up to the vector error. On the other edge it
is close to the new score m. -/
def perturb (g f : ℂ → ℂ) (q h : ℝ) (z : ℂ) :=
  4*(g z - 1) + 2*(q:ℂ)*z*(f z - h) + (q:ℂ)^2/2*(z*z-3*z)

theorem perturb_diff {g f : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hf : Differentiable ℂ f) (q h : ℝ) :
    Differentiable ℂ (perturb g f q h) := by unfold perturb; fun_prop

theorem perturb_slope {g f : ℂ → ℂ} {δ : ℝ} (hg : Profile g δ)
    (hf : Differentiable ℂ f) (q h : ℝ) :
    (deriv (perturb g f q h) 0).re = -4*δ + 2*q*((f 0).re-h) - 3*q^2/2 := by
  have i := hasDerivAt_id' (0:ℂ)
  have a := (hg.slope.sub_const 1).const_mul 4
  have b := (i.const_mul (2*(q:ℂ))).fun_mul ((hf 0).hasDerivAt.sub_const (h:ℂ))
  have c := ((i.fun_mul i).sub (i.const_mul 3)).const_mul ((q:ℂ)^2/2)
  have e : HasDerivAt (perturb g f q h) _ 0 := (a.add b).add c
  rw [e.deriv]
  simp [Complex.mul_re,Complex.mul_im,sq]
  ring

theorem perturb_upper {g f : ℂ → ℂ} (hg : Uniform g) (hf : Uniform f) (q h : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 → (perturb g f q h z).re ≤ C := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨D,hD,hf⟩ := hf
  refine ⟨4*C + 2*(D+|h|)^2+q^2, ?_⟩
  intro z hl hr
  have he : (2*(q:ℂ)*z*(f z-h)).re ≤ 2*|q| * ‖z‖*(D+|h|) := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hf _ hl hr) (by rw [Complex.norm_real,Real.norm_eq_abs]))) (by positivity)
  have h₁ : 2*|q| * ‖z‖*(D+|h|) ≤ q^2*‖z‖^2/2 + 2*(D+|h|)^2 := by
    have hm := sq_nonneg (|q| * ‖z‖-2*(D+|h|))
    rw [sub_sq,mul_pow, sq_abs] at hm
    nlinarith
  have h₂ : (((q:ℂ)^2/2)*(z*z-3*z)).re = q^2/2*(2*z.re^2-‖z‖^2-3*z.re) := by
    rw [Complex.sq_norm,Complex.normSq_apply,←Complex.ofReal_pow]
    simp [Complex.mul_re,Complex.mul_im,sq]
    ring_nf
    exact Or.inl trivial
  rw [perturb,Complex.add_re,Complex.add_re,h₂]
  have hh := (Complex.re_le_norm _).trans (hg _ hl hr)
  have ha : ((4:ℂ)*(g z-1)).re ≤ 4*C := by simp [Complex.mul_re]; linarith
  have hb : 2*z.re^2-3*z.re ≤ 0 := by nlinarith
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) hb,sq_nonneg q]

end ThermalSeparability.Analysis
