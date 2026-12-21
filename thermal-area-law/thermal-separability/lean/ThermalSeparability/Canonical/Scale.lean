import ThermalSeparability.Canonical.Precision

/-! Numerical conditions for the intermediate-temperature regime.
Distances in the short window may be smaller by x⁴. Both locality
errors still have room for the cost of the Gaussian contour shift. -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box JointAreaLaws.Box.Window CkgGap Real Finset
open Columns Locality Strip
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d l p R r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

variable {x T : ℝ}

structure Scale (D d R l p : ℕ) (b x T : ℝ) : Prop where
  dim : 1 ≤ d
  range : 1 ≤ R
  minX : 100 ≤ x
  rate : Canonical.rate D d R ≤ x
  radius : (R:ℝ) ≤ x
  width : (p:ℝ) ≤ x
  temp : 1 ≤ b
  large : x^64 ≤ b
  length : 8*b ≤ l
  time : 2 ≤ T
  cutoff : x^40 ≤ exp T
  upper : T ≤ l
  travel : 32 * R * (speed D d R * b * T) ≤ l

namespace Scale

variable (s : Scale D d R l p b x T)
include s

theorem x1 : 1 ≤ x := by linarith [s.minX]
theorem x0 : 0 < x := zero_lt_one.trans_le s.x1
theorem temp_pos : 0 < b := zero_lt_one.trans_le s.temp
theorem b_le : b ≤ l := by linarith [s.temp,s.length]
theorem long : x^64 ≤ l := s.large.trans s.b_le
theorem x_le : x ≤ l := (le_self_pow₀ s.x1 (by decide : (64:ℕ)≠0)).trans s.long
theorem many : 64*R ≤ l := by
  have e : 64*(R:ℝ) ≤ x^2 := by nlinarith [s.minX,s.radius]
  have g := e.trans ((pow_le_pow_right₀ s.x1 (by decide : 2 ≤ (64:ℕ))).trans s.long)
  exact_mod_cast g

theorem room : x^32 ≤ √(l:ℝ) := le_sqrt_of_sq_le (by rw [←pow_mul];exact s.long)

theorem high : 3072 ≤ √(l:ℝ) := by
  have he := pow_le_pow_right₀ s.x1 (by decide : 2 ≤ (32:ℕ))
  exact (show 3072 ≤ x^32 by nlinarith [s.minX]).trans s.room

theorem margin : 32*x^4*R ≤ √(l:ℝ) := by
  apply le_trans _ s.room
  calc
    _ ≤ x*x^4*x := by have hx := s.x0;gcongr;linarith [s.minX];exact s.radius
    _ = x^6 := by ring
    _ ≤ _ := pow_le_pow_right₀ s.x1 (by decide)

theorem light {r : ℕ} (e : (l:ℝ) ≤ 32*x^4*r) : √(l:ℝ) ≤ r/(R:ℝ) := by
  have hr : (0:ℝ)<R := by exact_mod_cast s.range
  rw [le_div_iff₀ hr]
  apply (mul_le_mul_iff_right₀ (by have := s.x0;positivity : 0 < 32*x^4)).mp
  calc
    _ = (32*x^4*R)*√(l:ℝ) := by ring
    _ ≤ √(l:ℝ)*√(l:ℝ) := mul_le_mul_of_nonneg_right s.margin (sqrt_nonneg _)
    _ = _ := mul_self_sqrt (Nat.cast_nonneg l)
    _ ≤ _ := e

theorem past {r : ℕ} (e : (l:ℝ) ≤ 32*x^4*r) : R < r := by
  have hr : (0:ℝ)<R := by exact_mod_cast s.range
  have hi : 1 < (r:ℝ)/R := by linarith [s.high,s.light e]
  exact_mod_cast ((one_lt_div hr).mp hi)

theorem volume : (l:ℝ)^4 ≤ exp (√(l:ℝ)/2) := by
  have hv : (l:ℝ) ≤ exp (√(l:ℝ)/8) := by
    have g := pow_div_factorial_le_exp (√(l:ℝ)/8) (by positivity) 3
    norm_num [Nat.factorial] at g
    rw [show (√(l:ℝ)/8)^3 = l*√(l:ℝ)/512 by
      rw [div_pow,pow_succ,sq_sqrt (Nat.cast_nonneg l)];ring] at g
    linarith only [g,mul_le_mul_of_nonneg_left s.high (Nat.cast_nonneg l)]
  refine (pow_le_pow_left₀ (by positivity) hv 4).trans_eq ?_
  rw [←exp_nat_mul];congr 1;push_cast;ring

theorem decay {r : ℕ} (e : (l:ℝ) ≤ 32*x^4*r) :
    Canonical.rate D d R * p*b*exp (-(r:ℝ)/R) ≤ smallRate x T := by
  have ht := s.time
  have hb := s.temp_pos
  have ha := rate_pos D R s.dim
  have hn : 2*x^20 ≤ √(l:ℝ) := by
    refine le_trans ?_ s.room
    have h : 2 ≤ x^12 := (by linarith [s.minX] : (2:ℝ) ≤ x).trans
      (le_self_pow₀ s.x1 (by decide))
    exact (mul_le_mul_of_nonneg_right h (by have := s.x0;positivity : 0 ≤ x^20)).trans_eq (by ring)
  have k : Canonical.rate D d R * p*b*T ≤ (l:ℝ)^4 := by
    rw [show (l:ℝ)^4 = l*l*l*(l:ℝ) by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul (s.rate.trans s.x_le) (s.width.trans s.x_le)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)) s.b_le hb.le (by positivity))
      s.upper (by linarith) (by positivity)
  rw [smallRate,le_div_iff₀ (by linarith : 0 < T),mul_right_comm _ (exp _) T]
  apply (mul_le_mul_of_nonneg_right (k.trans s.volume) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp,neg_div]
  linarith [s.light e]

theorem speed_short (e : (l:ℝ) ≤ 32*x^4*r) :
    speed D d R*b*widthAt x^2 ≤ (r:ℝ)/R := by
  have hr : (0:ℝ)<R := by exact_mod_cast s.range
  have hx := s.x0
  have hb := s.temp_pos
  have ha := speed_pos D R s.dim
  rw [width_sq,le_div_iff₀ hr]
  have k := s.travel.trans e
  have v := mul_le_mul_of_nonneg_left (show 1 ≤ T by linarith [s.time])
    (by positivity : 0 ≤ (32:ℝ)*R*(speed D d R*b))
  field_simp
  linarith only [k,v]

theorem speed_long (e : l ≤ 2*r) : speed D d R*b*T ≤ (r:ℝ)/R := by
  have hr : (0:ℝ)<R := by exact_mod_cast s.range
  have q : (l:ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast e
  rw [le_div_iff₀ hr]
  linarith [s.travel,Nat.cast_nonneg (α:=ℝ) r]

theorem bands_room : 16*⌈x^4⌉₊ ≤ l ∧ (⌈x^4⌉₊:ℝ) ≤ 2*x^4 := by
  have h := one_le_pow₀ s.x1 (n:=4)
  have e := Nat.ceil_lt_add_one (show 0 ≤ x^4 by positivity)
  have k : (⌈x^4⌉₊:ℝ) ≤ 2*x^4 := by linarith
  refine ⟨?_,k⟩
  have h₁ : 32*x^4 ≤ x^5 := by
    rw [show x^5=x*x^4 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [s.minX]) (by positivity)
  have hv := h₁.trans ((pow_le_pow_right₀ s.x1 (by decide : 5 ≤ (64:ℕ))).trans s.long)
  exact_mod_cast (show (16:ℝ)*⌈x^4⌉₊ ≤ (l:ℝ) by linarith)

end Scale
end ThermalSeparability.Canonical
