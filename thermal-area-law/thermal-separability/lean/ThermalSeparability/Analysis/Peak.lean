import ThermalSeparability.Analysis.Damping

/-! Quantitative near equality in a strip. Symmetrizing about the
midpoint and damping before applying the Poisson formula turns a
lower bound at the middle into bounds on both boundary deficits. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

variable {f : ℂ → ℂ} {γ t R U B T : ℝ}

theorem damping_error (hg : 0 ≤ γ) (hq : γ ≤ 1/2) (ht : |t| ≤ 1/2) :
    ‖damping γ (edge t) - 1‖ ≤ 4*γ := by
  have he : ‖edge t‖ ≤ 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [edge_re,edge_im,abs_of_pos (by norm_num : (0:ℝ)<1/2)];linarith
  have h : ‖Complex.cos (edge t)‖ ≤ 2 := by
    have a := (norm_sub_norm_le (Complex.cos (edge t)) _).trans (Complex.cos_bound he)
    have b := norm_sub_le (1:ℂ) (edge t ^ 2 / 2)
    rw [norm_one,norm_div,norm_pow,Complex.norm_ofNat] at b
    linarith [pow_le_one₀ (norm_nonneg _) he (n:=4),pow_le_one₀ (norm_nonneg _) he (n:=2)]
  have hb : ‖-(γ:ℂ)*Complex.cos (edge t)‖ ≤ 2*γ := by
    rw [norm_mul,norm_neg,Complex.norm_real,norm_of_nonneg hg,mul_comm]
    exact mul_le_mul_of_nonneg_right h hg
  exact (Complex.norm_exp_sub_one_le (hb.trans (by linarith))).trans (by linarith)

def both (γ : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  damping γ z * (f (1/4-z/2)+f (1/4+z/2))

theorem both_diff (d : Differentiable ℂ f) (γ : ℝ) : Differentiable ℂ (both γ f) := by
  unfold both
  exact (damping_diff _).mul (by fun_prop)

theorem both_even (γ : ℝ) (f : ℂ → ℂ) : Function.Even (both γ f) := by
  intro z
  rw [both,both,damping_even γ z,neg_div,sub_neg_eq_add,←sub_eq_add_neg,add_comm (f _) (f _)]

theorem both_uniform (b : Uniform f) (hg : 0 ≤ γ) : Uniform (both γ f) := by
  obtain ⟨C,hC,k⟩ := b
  refine ⟨C+C,by positivity,fun z hl hr => ?_⟩
  rw [both,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (damping_one hg hl hr)).trans
  exact (norm_add_le _ _).trans (add_le_add
    (k _ (by simp;linarith) (by simp;linarith)) (k _ (by simp;linarith) (by simp;linarith)))

theorem both_edge (γ : ℝ) (f : ℂ → ℂ) (t : ℝ) :
    both γ f (edge t) = damping γ (edge t) * (f (axis (-(t/2))) + f (edge (t/2))) := by
  rw [both]
  congr 3 <;> simp only [axis,edge,line] <;> push_cast <;> ring

structure Peak (f : ℂ → ℂ) (γ T R B : ℝ) : Prop where
  diff : Differentiable ℂ f
  bound : Uniform f
  pos : 0 ≤ γ
  small : γ ≤ 1/2
  radius : 1 ≤ T
  level : 0 ≤ R
  cap : 0 ≤ B
  allEdge : ∀ t, ‖f (axis t)‖ ≤ B ∧ ‖f (edge t)‖ ≤ B
  localEdge : ∀ t, |t| ≤ T/2 → ‖f (axis t)‖ ≤ R ∧ ‖f (edge t)‖ ≤ R
  high : exp (-γ*exp T/4)*B ≤ R

theorem Peak.edge (h : Peak f γ T R B) (t : ℝ) : (both γ f (Analysis.edge t)).re ≤ 2*R := by
  apply (Complex.re_le_norm _).trans
  rw [both_edge,norm_mul]
  rcases le_total |t| T with ht|ht
  · have a := h.localEdge (-(t/2)) (by rw [abs_neg,abs_div];norm_num;linarith)
    have b := h.localEdge (t/2) (by rw [abs_div];norm_num;linarith)
    apply (mul_le_of_le_one_left (norm_nonneg _) (damping_one h.pos (by simp) (by simp))).trans
    exact (norm_add_le _ _).trans ((add_le_add a.1 b.2).trans_eq (two_mul _).symm)
  have k := damping_decay (z:=Analysis.edge t) h.pos (by simp) (by simp)
    (show T ≤ |(Analysis.edge t).im| by simpa)
  apply (mul_le_mul k ((norm_add_le _ _).trans
    (add_le_add (h.allEdge _).1 (h.allEdge _).2)) (norm_nonneg _) (exp_pos _).le).trans
  linarith only [h.high]

def low (f : ℂ → ℂ) (R : ℝ) (t : ℝ) :=
  R-(f (axis (-t))).re + (R-(f (edge t)).re)

theorem low_cont (d : Differentiable ℂ f) (R : ℝ) : Continuous (low f R) := by
  unfold low axis edge line
  have h := d.continuous
  fun_prop

theorem Peak.near (h : Peak f γ T R B) (ht : |t| ≤ 1/2) :
    low f R (t/2) ≤ exp π * (sech t * (2*R-(both γ f (Analysis.edge t)).re)) + 8*γ*R := by
  have k := ht.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hc : 2*R - (both γ f (Analysis.edge t)).re ≤
      exp π * (sech t * (2*R - (both γ f (Analysis.edge t)).re)) := by
    rw [←mul_assoc,sech,←div_eq_mul_inv]
    exact le_mul_of_one_le_left (sub_nonneg.mpr (h.edge t))
      ((one_le_div (cosh_pos _)).mpr (cosh_cap k))
  have p : |t/2| ≤ T/2 := by rw [abs_div];norm_num;linarith [h.radius]
  have ha := (h.localEdge (-(t/2)) (by rwa [abs_neg])).1
  have hb := (h.localEdge _ p).2
  have g := damping_error h.pos h.small ht
  have e := mul_le_mul g ((norm_add_le _ _).trans (add_le_add ha hb)) (norm_nonneg _)
    (by have := h.pos;positivity)
  rw [←norm_mul,sub_mul,one_mul,←both_edge] at e
  have r := (Complex.re_le_norm _).trans e
  rw [Complex.sub_re,Complex.add_re] at r
  unfold low
  linarith only [hc,r]

end ThermalSeparability.Analysis
