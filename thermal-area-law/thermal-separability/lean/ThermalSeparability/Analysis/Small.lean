import ThermalSeparability.Analysis.Boundary
import ThermalSeparability.Analysis.Damping

/-! A single half strip suffices for small references. A logarithm
of the crude test norm enters the damping parameter. The estimate
also works for a subnormalized output of arbitrarily small mass. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval


variable {f : ℂ → ℂ} {T L m E γ : ℝ}

def guard (T L : ℝ) := 4*(L+2)*exp (-T/2)
def surcharge (T L : ℝ) := exp 1*(guard T L + 11*exp (-T))

theorem guard_pos (T : ℝ) (h : 0 ≤ L) : 0 < guard T L := by unfold guard;positivity
theorem surcharge_pos (T : ℝ) (h : 0 ≤ L) : 0 < surcharge T L := by
  have := guard_pos T h
  unfold surcharge;positivity

theorem axis_real (γ t : ℝ) : damping γ (axis t) = (exp (-γ*cosh t):ℂ) := by
  simp [damping,axis,Complex.cos_mul_I]

theorem guarded (hL : 0 ≤ L) (ht : 1 ≤ T) {z : ℂ} (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2)
    (hs : T ≤ |z.im|) {x : ℂ} (hx : ‖x‖ ≤ exp L) :
    ‖damping (guard T L) z*x‖ ≤ exp (-T) := by
  rw [norm_mul]
  apply (mul_le_mul (damping_decay (guard_pos _ hL).le hl hr hs) hx (norm_nonneg _) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp,guard,neg_mul,mul_assoc _ (exp _),← exp_add,
    show -T/2 + T = T/2 by ring]
  have a := add_one_le_exp (T/2)
  nlinarith [mul_nonneg hL (by linarith : 0 ≤ T)]

theorem remove_guard (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hm : m ≤ 1) (ht : 0 ≤ E)
    {x : ℝ} (h : exp (-γ)*x ≤ m + E) :
    x ≤ m + exp 1*(γ+E) := by
  have k : (1-exp (-γ))*m ≤ γ := (mul_le_of_le_one_right (sub_nonneg.mpr
    (exp_le_one_iff.mpr (by linarith))) hm).trans (by linarith [add_one_le_exp (-γ)])
  have v : exp (-γ)*(x-m) ≤ γ+E := by linarith
  have a := mul_le_mul_of_nonneg_left v (exp_pos γ).le
  rw [←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul] at a
  exact sub_le_iff_le_add'.mp (a.trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hg') (by positivity)))

theorem small_test (d : Differentiable ℂ f) (b : Uniform f)
    (ht : 1 ≤ T) (hL : 0 ≤ L) (hg : guard T L ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (h₁ : ∀ t, ‖f (axis t)‖ ≤ exp L) (h₂ : ∀ t, ‖f (edge t)‖ ≤ exp L)
    (ha : ∀ t, |t| ≤ T → |(f (axis t)).im| ≤ exp (-T)*|t|)
    (hr : ∀ t, |t| ≤ T → ‖f (edge t)‖ ≤ m+exp (-T)) :
    (f 0).re ≤ m + surcharge T L := by
  let γ := guard T L
  let g := fun z => damping γ z*f z
  have p : 0 ≤ γ := (guard_pos _ hL).le
  have dg : Differentiable ℂ g := (damping_diff _).mul d
  have bg : Uniform g := by
    obtain ⟨C,hC,k⟩ := b
    exact ⟨C,hC,fun z u v => by rw [show g z = _ from rfl,norm_mul]
                                exact (mul_le_of_le_one_left (norm_nonneg _)
                                  (damping_one p u v)).trans (k _ u v)⟩
  have e (t : ℝ) (h : |t| ≤ T) : |(g (axis t)).im| ≤ exp (-T)*|t| := by
    unfold g
    rw [axis_real,Complex.im_ofReal_mul,abs_mul,abs_of_pos (exp_pos _)]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (ha _ h)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (cosh_pos _).le)
  have h0 : (g 0).im = 0 := by
    have k := e 0 (by simpa using (show 0 ≤ T by linarith))
    simpa [show axis 0=0 by simp [axis] ] using k
  have k : (g 0).re ≤ m+exp (-T)+2*(exp (-T)+4*exp (-T)) := by
    apply strip_test dg bg (exp_pos _).le ht
    · intro t h;rw [h0,sub_zero];exact e t h
    · intro t h
      rw [h0,sub_zero]
      exact (Complex.abs_im_le_norm _).trans
        ((guarded (z:=axis t) hL ht (by simp) (by simp) (by simpa) (h₁ t)).trans
          ((exp_le_one_iff.mpr (by linarith)).trans (by norm_num)))
    · intro t
      apply (Complex.re_le_norm _).trans
      rcases le_total |t| T with h|h
      · unfold g
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (damping_one p (by simp) (by simp))).trans (hr _ h)
      exact (guarded (z:=edge t) hL ht (by simp) (by simp) (by simpa) (h₂ t)).trans (le_add_of_nonneg_left hm)
  unfold g at k
  rw [damping_zero,Complex.re_ofReal_mul] at k
  exact remove_guard p hg hm' (by positivity : 0 ≤ 11*exp (-T)) (by linarith only [k])

end ThermalSeparability.Analysis
