import ThermalSeparability.Analysis.Amplitude
import ThermalSeparability.Analysis.Gaussian

/-! Shift a finite Gaussian integral within a half-strip. The two
vertical sides and the two shifted endpoints are uniformly small. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

open Matrix CkgGap JointAreaLaws
open scoped Matrix.Norms.L2Operator

def edgeTail (δ T : ℝ) := exp (-((T/2/δ)^2) + ((1/2)/δ)^2) / δ

variable {δ T : ℝ} {z : ℂ}

theorem tail_pos (hd : 0 < δ) (T : ℝ) : 0 < edgeTail δ T := div_pos (exp_pos _) hd

theorem kernel_tail (hd : 0 < δ) (ht : 0 ≤ T) (hz : 0 ≤ z.im)
    (hb : z.im ≤ 1/2) (h : T/2 ≤ |z.re|) : ‖kernel δ z‖ ≤ edgeTail δ T := by
  rw [kernel_size hd,smooth,weightG,div_mul_eq_mul_div,←exp_add,edgeTail]
  apply div_le_div_of_nonneg_right _ hd.le
  apply exp_le_exp.mpr
  have e := sq_le_sq.mpr (show |T/2/δ| ≤ |z.re/δ| by
    rw [abs_of_nonneg (by positivity : 0 ≤ T/2/δ),abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right h hd.le)
  exact add_le_add (neg_le_neg e) (by gcongr)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
  {F : ℂ → Matrix A B ℂ} {a b c : ℝ}

omit [Fintype A] [Fintype B] [DecidableEq B] in
theorem entire_cont (h : Entire F) : Continuous F :=
  continuous_matrix fun i j => (h i j).continuous

theorem vector_rectangle (h : Entire F) (a b c : ℝ) :
    (∫ t in a..b, F (line t c)) - (∫ t in a..b, F t) =
    I • (∫ t in (0:ℝ)..c, F (line b t)) - I • (∫ t in (0:ℝ)..c, F (line a t)) := by
  have c₁ := (entire_cont h).comp Complex.continuous_ofReal
  have c₂ : Continuous fun t => F (line t c) := (entire_cont h).comp (by unfold line;fun_prop)
  have c₃ (x : ℝ) : Continuous fun t => F (line x t) := (entire_cont h).comp (by unfold line;fun_prop)
  ext i j : 1
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,
    entry_integral c₂,entry_integral (show Continuous fun t : ℝ => F t from c₁),
    entry_integral (c₃ _),entry_integral (c₃ _),smul_eq_mul,smul_eq_mul]
  have k := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun z => F z i j)
    (line a 0) (line b c) (h i j).differentiableOn
  simp only [line_re,line_im,Complex.ofReal_zero,zero_mul,add_zero,smul_eq_mul] at k
  unfold line
  linear_combination -k

theorem shifted_ends {G : ℝ → Matrix A B ℂ} (hc : Continuous G)
    (a b s : ℝ) :
    (∫ t in a-s..b-s, G t) - (∫ t in a..b, G t) =
      (∫ t in a-s..a, G t) - (∫ t in b-s..b, G t) := by
  rw [sub_eq_sub_iff_add_eq_add, intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

theorem slide_raw (h : Entire F) (ht : 0 ≤ T) {M : ℝ} (hm : 0 ≤ M)
    (bnd : ∀ w : ℂ, 0 ≤ w.im → w.im ≤ 1/2 → T/2 ≤ |w.re| → matHsNorm (F w) ≤ M)
    (hl : 0 ≤ z.re) (hr : z.re ≤ 1/2) (hi : |z.im| ≤ T/2) :
    matHsNorm ((∫ t in -T..T, F (t+z*I)) - ∫ t in -T..T, F t) ≤ (T+1)*M := by
  let a := -T-z.im
  let b := T-z.im
  have h₀ : Continuous (fun t : ℝ => F t) := (entire_cont h).comp Complex.continuous_ofReal
  have h₁ (x : ℝ) : Continuous fun t => F (line x t) := (entire_cont h).comp (by unfold line;fun_prop)
  have v (x : ℝ) (hx : T/2 ≤ |x|) :
      matHsNorm (∫ t in (0:ℝ)..z.re, F (line x t)) ≤ M*(1/2) := by
    apply (hs_integral_const (h₁ x) M _).trans
    · rw [sub_zero,abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left hr hm
    intro t ht'
    rw [uIcc_of_le hl] at ht'
    exact bnd _ (by rw [line_im];exact ht'.1) (by rw [line_im]; exact ht'.2.trans hr) (by rwa [line_re])
  have side (x : ℝ) (hx : |x| = T) :
      matHsNorm (∫ t in x-z.im..x, F t) ≤ M*(T/2) := by
    apply (hs_integral_const h₀ M _).trans
    · rw [sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left hi hm
    intro t ht'
    apply bnd _ (by simp) (by simp)
    rw [Complex.ofReal_re]
    have e : |x-t| ≤ |z.im| := by
      rcases le_total 0 z.im with h|h
      · rw [uIcc_of_le (by linarith)] at ht'
        rw [abs_of_nonneg h,abs_of_nonneg (by linarith [ht'.2] : 0 ≤ x-t)];linarith [ht'.1]
      · rw [uIcc_of_ge (by linarith)] at ht'
        rw [abs_of_nonpos h,abs_of_nonpos (by linarith [ht'.1] : x-t ≤ 0)];linarith [ht'.2]
    linarith [abs_sub_abs_le_abs_sub x t]
  have hh : ∀ t : ℝ, (t:ℂ) + z*I = line (t-z.im) z.re := by
    intro t;apply Complex.ext <;>simp [sub_eq_add_neg]
  simp_rw [hh]
  rw [intervalIntegral.integral_comp_sub_right (fun t => F (line t z.re))]
  let D := ∫ t in a..b, F t
  have id : ∀ X Y : Matrix A B ℂ, X-Y = (X-D)+(D-Y) := fun _ _ => by abel
  rw [id]
  apply (hs_add _ _).trans
  unfold D a b
  rw [vector_rectangle h,shifted_ends h₀]
  refine (add_le_add (hs_sub _ _) (hs_sub _ _)).trans ?_
  rw [hs_scale,hs_scale,Complex.norm_I,one_mul,one_mul]
  have va := v a (by unfold a; linarith [(abs_le.mp hi).1,neg_le_abs (-T-z.im)])
  have vb := v b (by unfold b; linarith [(abs_le.mp hi).2,le_abs_self (T-z.im)])
  exact (add_le_add (add_le_add vb va) (add_le_add (side (-T) (by simp [ht]))
    (side T (abs_of_nonneg ht)))).trans_eq (by ring)

end ThermalSeparability.Analysis
