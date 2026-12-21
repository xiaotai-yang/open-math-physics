import ThermalSeparability.Canonical.Medium

/-! Choosing physical times after fixing all constants. The time
window is a fixed fraction of l/b. -/
noncomputable section
namespace ThermalSeparability.Canonical
open Matrix hiding col
open Gibbs JointAreaLaws JointAreaLaws.Box JointAreaLaws.Box.Window CkgGap Real Finset
open Columns Locality Strip
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {D d l p R r : ℕ} {Λ : Box D d} {A C Z : Λ.Region} {b : ℝ}
  (P : Strip Λ A C l p)

variable {c L x : ℝ}

def windowScale (D d R : ℕ) := 8 + 32*R*speed D d R

theorem window_lower (D R : ℕ) (hd : 1 ≤ d) : 8 ≤ windowScale D d R := by
  have := speed_pos D R hd
  unfold windowScale
  exact le_add_of_nonneg_right (by positivity)

def exponent (D d R : ℕ) (L : ℝ) := 1/(40*windowScale D d R+128*L)
theorem exponent_pos (D R : ℕ) (hd : 1 ≤ d) (hL : 0 < L) : 0 < exponent D d R L := by
  have e : 0 < windowScale D d R := by linarith [window_lower D R hd]
  unfold exponent;positivity

theorem scale_of_log {s κ T : ℝ} (hs : 0 ≤ s) (hκ : 8 ≤ κ) (hL : 0 < L)
    (hi : s ≤ L * log (2+b)) (hb : 1 ≤ b)
    (e : x = exp ((1/(40*κ+128*L))*s)) (hx : 100 ≤ x) (k : T = s/κ) :
    x^64 ≤ b ∧ x^40 ≤ exp T ∧ 2 ≤ T := by
  have hk : 0 < κ := by linarith
  have ht : 0 < 40*κ+128*L := by positivity
  have hv : 1 ≤ x := by linarith
  have h0 : x^128 ≤ 2+b := by
    have m : (128:ℝ)*(1/(40*κ+128*L)*s) ≤ log (2+b) := by
      have l : 0 ≤ log (2+b) := nonneg_of_mul_nonneg_right (hs.trans hi) hL
      field_simp
      linarith [mul_nonneg hk.le l]
    rw [e,←exp_nat_mul,Nat.cast_ofNat]
    apply (exp_le_exp.mpr m).trans_eq
    exact exp_log (by linarith)
  have hw : x^40 ≤ exp T := by
    rw [e,k,←exp_nat_mul,Nat.cast_ofNat,exp_le_exp]
    field_simp
    linarith [mul_nonneg hs hL.le]
  have ht' : exp 2 ≤ 16 := by
    have e' := exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    have h : exp 2 = exp (1/2)^4 := by rw [←exp_nat_mul];norm_num
    rw [h]
    exact (pow_le_pow_left₀ (exp_pos _).le e' 4).trans_eq (by norm_num)
  have h₁ := le_self_pow₀ hv (by decide : (64:ℕ) ≠ 0)
  have h₂ := le_self_pow₀ hv (by decide : (40:ℕ) ≠ 0)
  rw [show (128:ℕ)=64*2 by decide,pow_mul] at h0
  exact ⟨by nlinarith,hw,exp_le_exp.mp (by linarith)⟩

theorem realize (hd : 1 ≤ d) (hR : 1 ≤ R) (hb : 1 ≤ b)
    (hL : 0 < L) (hi : (l:ℝ)/b ≤ L*log (2+b))
    (e : x = exp (exponent D d R L * ((l:ℝ)/b)))
    (hx : 100 ≤ x) (hr : rate D d R ≤ x) (hk : (R:ℝ) ≤ x) (hp : (p:ℝ) ≤ x) :
    Scale D d R l p b x ((l:ℝ)/b/windowScale D d R) := by
  have hb' := zero_lt_one.trans_le hb
  have hs : 0 ≤ (l:ℝ)/b := by positivity
  have hκ := window_lower D R hd
  have hκ' : 0 < windowScale D d R := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := scale_of_log hs hκ hL hi hb e hx rfl
  have h₄ := (le_div_iff₀ hκ').mp h₃
  refine ⟨hd,hR,hx,hr,hk,hp,hb,h₁,?_,h₃,h₂,?_,?_⟩
  · exact (le_div_iff₀ hb').mp (by linarith)
  · exact (div_le_self hs (by linarith)).trans (div_le_self (Nat.cast_nonneg _) hb)
  rw [show 32*R*(speed D d R*b*((l:ℝ)/b/windowScale D d R)) =
      (32*R*speed D d R)*(l:ℝ)/windowScale D d R by field_simp]
  rw [div_le_iff₀ hκ']
  unfold windowScale
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

def threshold (D d R : ℕ) := 100+rate D d R+R

theorem threshold_ge (D R : ℕ) (hd : 1 ≤ d) : 100 ≤ threshold D d R := by
  unfold threshold
  linarith [rate_pos D R hd,Nat.cast_nonneg (α:=ℝ) R]

def factor (D d R : ℕ) (K : ℝ) :=
  2*threshold D d R + √(finalConstant*allowance D d R K)

theorem factor_two (D R : ℕ) (hd : 1 ≤ d) (K : ℝ) : 2 ≤ factor D d R K := by
  unfold factor;linarith [threshold_ge D R hd,sqrt_nonneg (finalConstant*allowance D d R K)]

include P in
theorem strip_rate (hR : 1 ≤ R) (hb : 1 ≤ b) (hL : 0 < L)
    (hi : (l:ℝ)/b ≤ L*log (2+b)) (H : Λ.Local R b) (ha : A.Nonempty) (hc : C.Nonempty)
    (dis : Disjoint A C) {K : ℝ} (hK : 0 < K) (en : EntropyBound Λ H.σ (K*b)) :
    kms (ends Λ H.σ dis) ≤ factor D d R K*(1+p)*exp (-exponent D d R L*l/b) := by
  let x := exp (exponent D d R L * ((l:ℝ)/b))
  have hx : 0 < x := exp_pos _
  have hd := Λ.size_pos
  have hu := factor_two D R hd K
  have hw := threshold_ge D R hd
  have he : exp (-exponent D d R L*l/b) = x⁻¹ := by
    unfold x;rw [←exp_neg];congr 1;ring
  rw [he,←div_eq_mul_inv]
  rcases le_or_gt x (threshold D d R) with h|h
  · apply (kms_two _).trans
    rw [le_div_iff₀ hx]
    unfold factor
    nlinarith [sqrt_nonneg (finalConstant*allowance D d R K),Nat.cast_nonneg (α:=ℝ) p]
  rcases le_or_gt (p:ℝ) x with h'|h'
  · have hr := rate_pos D R hd
    have s := realize (x:=x) hd hR hb hL hi rfl (hw.trans h.le)
      (by unfold threshold at h; linarith [Nat.cast_nonneg (α:=ℝ) R])
      (by unfold threshold at h;linarith) h'
    apply (medium P H s ha hc dis hK en).trans
    apply div_le_div_of_nonneg_right _ hx.le
    have h₀ := (allowance_aux D d R hK.le).1
    rw [←mul_assoc,sqrt_mul (mul_nonneg final_pos.le (zero_le_one.trans h₀))]
    have v : √(1+(p:ℝ)) ≤ 1+p :=
      sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) p]⟩
    exact mul_le_mul (le_add_of_nonneg_left (by linarith : 0 ≤ 2*threshold D d R)) v
      (sqrt_nonneg _) (by linarith)
  · apply (kms_two _).trans
    rw [le_div_iff₀ hx]
    exact mul_le_mul hu (by linarith) hx.le (by linarith)

end ThermalSeparability.Canonical
