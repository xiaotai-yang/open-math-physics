import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith

/-!
# Removing one zero with multiplicity

Use a circle strictly between the counting radius 9/2 and the analyticity
radius 5. Dividing out one Blaschke factor preserves the outer bound,
increases the value at zero, and costs at most a constant on the small disk.
-/
noncomputable section
open Real Metric Filter
open scoped ComplexConjugate Classical Topology
namespace Gibbs.Open3.Zeros
variable {f g : ℂ → ℂ} {x z : ℂ} {A B C K L T : ℝ} {M : Multiset ℂ}

def rim : ℝ := 19/4

lemma rim_pos : 0 < rim := by norm_num [rim]

def reflect (x z : ℂ) : ℂ := ((rim:ℂ)^2 - conj x * z) / rim

lemma square (x z : ℂ) :
    ‖(rim:ℂ)^2 - conj x * z‖^2 =
      (rim^2 - ‖x‖^2)*(rim^2 - ‖z‖^2) + (‖z-x‖*rim)^2 := by
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply, sq (rim:ℂ), Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma reflect_rim (i : ‖z‖ = rim) (x : ℂ) : ‖reflect x z‖ = ‖z-x‖ := by
  have h := square x z
  rw [i,sub_self,mul_zero,zero_add] at h
  rw [reflect,norm_div,Complex.norm_of_nonneg rim_pos.le,div_eq_iff rim_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) rim_pos.le)).mp h

lemma reflect_gt (i : ‖x‖ < 9/2) (j : ‖z‖ < rim) : ‖z-x‖ < ‖reflect x z‖ := by
  have t : ‖x‖ < rim := i.trans (by norm_num [rim])
  have l : 0 < rim^2-‖x‖^2 := sub_pos.mpr (by gcongr)
  have r : 0 < rim^2-‖z‖^2 := sub_pos.mpr (by gcongr)
  rw [reflect,norm_div,Complex.norm_of_nonneg rim_pos.le,lt_div_iff₀ rim_pos,
    ← sq_lt_sq₀ (mul_nonneg (norm_nonneg _) rim_pos.le) (norm_nonneg _),square]
  exact lt_add_of_pos_left _ (mul_pos l r)

lemma reflect_zero (x : ℂ) : ‖reflect x 0‖ = rim := by
  rw [reflect,mul_zero,sub_zero,sq,mul_div_cancel_right₀ _ (by exact_mod_cast rim_pos.ne'),
    Complex.norm_of_nonneg rim_pos.le]

lemma reflect_small (i : ‖x‖ < 9/2) (j : ‖z‖ < 1/2) : ‖reflect x z‖ ≤ 6 := by
  rw [reflect,norm_div,Complex.norm_of_nonneg rim_pos.le,div_le_iff₀ rim_pos]
  apply (norm_sub_le ..).trans
  rw [norm_pow,Complex.norm_of_nonneg rim_pos.le,norm_mul,Complex.norm_conj]
  unfold rim
  linarith [mul_le_mul i.le j.le (norm_nonneg _) (by norm_num)]

def peel (x : ℂ) (f : ℂ → ℂ) (z : ℂ) := reflect x z * dslope f x z

lemma peel_eq (h : f x = 0) (z : ℂ) : (z-x)*peel x f z = reflect x z*f z := by
  have u := sub_smul_dslope f x z
  rw [h,sub_zero,smul_eq_mul] at u
  rw [peel,mul_left_comm,u]

lemma peel_norm (h : f x = 0) (z : ℂ) :
    ‖z-x‖ * ‖peel x f z‖ = ‖reflect x z‖ * ‖f z‖ := by
  rw [← norm_mul,peel_eq h,norm_mul]

lemma peel_diff (i : ‖x‖ < 9/2) (a : DifferentiableOn ℂ f (ball 0 5)) :
    DifferentiableOn ℂ (peel x f) (ball 0 5) := by
  have u : x ∈ ball (0:ℂ) 5 := mem_ball_zero_iff.mpr (by linarith)
  exact (show DifferentiableOn ℂ (reflect x) (ball 0 5) by unfold reflect;fun_prop).mul
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds u)).mpr a)

end Gibbs.Open3.Zeros
