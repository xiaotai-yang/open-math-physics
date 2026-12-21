import ThermalSeparability.Canonical.Bills

/-! A single scale x controls all smoothing errors. We use integer
powers to keep the two small windows and the damping comparable. -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box JointAreaLaws.Box.Window CkgGap Real Finset
open Columns Locality Strip
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d l p R r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

open Analysis
variable {x T : ℝ}

def widthAt (x : ℝ) := 1/x^2
def smallRate (x T : ℝ) := exp (-(x^20)) / T

theorem width_pos (hx : 100 ≤ x) : 0 < widthAt x := by unfold widthAt;positivity
theorem width_half (hx : 100 ≤ x) : widthAt x ≤ 1/2 := by
  unfold widthAt;gcongr;nlinarith
theorem width_sq (x : ℝ) : widthAt x ^ 2 = 1/x^4 := by simp [widthAt,←pow_mul]
theorem width_four (x : ℝ) : widthAt x ^ 4 = 1/x^8 := by simp [widthAt,←pow_mul]
theorem width_six (x : ℝ) : widthAt x ^ 6 = 1/x^12 := by simp [widthAt,←pow_mul]

theorem rate_small (_hx : 0 ≤ x) (ht : 1 ≤ T) : smallRate x T ≤ 1 := by
  rw [smallRate,div_le_one (by linarith : 0 < T)]
  exact (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans ht

theorem invert_den (a b : ℝ) : a/(1/b)=a*b := by simp

theorem growth (hx : 100 ≤ x) :
    4*costG (widthAt x ^ 4) * exp (-(x^20)) ≤ (widthAt x ^ 6)/2 := by
  rw [width_four,width_six,costG,invert_den,mul_assoc,←exp_add,
    show ((1/2:ℝ)*x^8)^2 + -(x^20) = -(x^20-x^16/4) by ring,exp_neg]
  have hh : 1 ≤ x := by linarith
  have e : x^12 ≤ x^16 := pow_le_pow_right₀ hh (by decide)
  have v : 10*x^16 ≤ x^20 := by
    rw [show (20:ℕ)=4+16 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right ((by linarith : (10:ℝ) ≤ x).trans
      (le_self_pow₀ hh (by decide : (4:ℕ) ≠ 0))) (by positivity)
  have g := add_one_le_exp (x^20-x^16/4)
  generalize exp (x^20-x^16/4) = Y at g ⊢
  have hy : 0 < Y := by linarith [show 0 ≤ x^16 by positivity]
  field_simp
  linarith only [g,v,e,show 0 ≤ x^16 by positivity]

theorem high_exponent (hx : 100 ≤ x) (ht : x^40 ≤ exp T) :
    exp (-(widthAt x^6)*exp T/4)*(4*costG (widthAt x^4)) ≤ widthAt x^6 := by
  have h₁ : 1 ≤ x := by linarith
  have hv : 4*x^20*x^12 ≤ x^40 := by
    have h : 4 ≤ x^8 := (by linarith : (4:ℝ) ≤ x).trans (le_self_pow₀ h₁ (by decide))
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ x^20*x^12)]
  have e : -(widthAt x^6)*exp T/4 ≤ -(x^20) := by
    rw [width_six]
    have g := hv.trans ht
    field_simp
    linarith
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e)
    (mul_nonneg (by norm_num) (costG_pos _).le)).trans
      ((growth hx).trans (by have g := pow_pos (width_pos hx) 6;linarith))

theorem exponential_square {z : ℝ} (h : 0 ≤ z) : z^2/4 ≤ exp z := by
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ z/2) (by linarith [add_one_le_exp (z/2)] :
    z/2 ≤ exp (z/2)) 2
  rwa [sq (exp _),←exp_add,add_halves,div_pow,show (2:ℝ)^2=4 by norm_num] at e

theorem end_exponent (hx : 100 ≤ x) (ht : 2 ≤ T) :
    (T+1)*edgeTail (widthAt x^4) T ≤ (widthAt x^6)/2 := by
  let z := (T^2-1)*x^16/4
  have h : (T+1)*x^16/4 ≤ z := by
    unfold z
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by nlinarith) (by positivity)) (by norm_num)
  have hz : 0 ≤ z := (by positivity : 0 ≤ (T+1)*x^16/4).trans h
  have he : 2*(T+1)*x^8*x^12 ≤ exp z := by
    apply le_trans _ (exponential_square hz)
    apply le_trans _ (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
      (by norm_num : (0:ℝ)≤4))
    have v : 128 ≤ (T+1)*x^12 := by
      have q : x ≤ x^12 := le_self_pow₀ (by linarith) (by decide)
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (T+1)*x^20)]
  rw [edgeTail,width_four,width_six,invert_den,invert_den,invert_den,
    show -(T/2*x^8)^2+((1/2:ℝ)*x^8)^2 = -z by unfold z;ring,exp_neg]
  field_simp
  linarith only [he]

theorem precision (hx : 100 ≤ x) (ht : 2 ≤ T) (hc : x^40 ≤ exp T) :
    Precision (widthAt x^4) T (smallRate x T) (widthAt x^6) (widthAt x^6) := by
  have k := width_pos hx
  have r := width_half hx
  have a := r.trans (show (1:ℝ)/2 ≤ 1 by norm_num)
  refine ⟨by positivity, (pow_le_of_le_one k.le a (by decide)).trans r,
    by linarith,?_,pow_le_one₀ k.le a,by positivity,
    (pow_le_of_le_one k.le a (by decide)).trans r,le_rfl,high_exponent hx hc⟩
  rw [tolerance,smallRate,div_mul_cancel₀ _ (by linarith : T ≠ 0)]
  exact (add_le_add (growth hx) (end_exponent hx ht)).trans_eq (add_halves _)

end ThermalSeparability.Canonical
