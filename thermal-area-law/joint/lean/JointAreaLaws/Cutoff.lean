import JointAreaLaws.Statements
import Mathlib.Algebra.Order.Ring.Pow

/-!
The cutoff and last, possibly short, block in the proof of Theorem 2.
Discarding that block would lose the first power of b at high temperature.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs Real

def steps (R r : ℕ) : ℕ := ⌈(r : ℝ) / R⌉₊
def cutoff (K R r : ℕ) (b : ℝ) : ℝ :=
  steps R r * log (1 + 1 / (K*b))
def rate (K R : ℕ) : ℝ := 1 / ((K : ℝ)*R)

theorem cutoff_exp {K : ℕ} (hk : 0 < K) (R r : ℕ) {b : ℝ} (hb : 0 < b) :
    exp (-cutoff K R r b) = (K*b/(1+K*b)) ^ steps R r := by
  rw [cutoff, exp_neg, exp_nat_mul, exp_log (by positivity), ← inv_pow]
  congr 1
  field_simp; ring

theorem cutoff_time {K : ℕ} (hk : 0 < K) (R r : ℕ) {b : ℝ} (hb : 0 < b) :
    K*b * cutoff K R r b ≤ steps R r := by
  have hl := log_le_sub_one_of_pos (by positivity : 0 < 1+1/((K:ℝ)*b))
  rw [add_sub_cancel_left] at hl
  unfold cutoff
  calc
    _ ≤ (K:ℝ)*b * (steps R r * (1/(K*b))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by field_simp

theorem full_block {K : ℕ} (hk : 0 < K) {b : ℝ} (hb : 0 < b) :
    ((K:ℝ)*b/(1+K*b))^K ≤ b/(1+b) := by
  have he : (K:ℝ)*b/(1+K*b) = (1 + 1/(K*b))⁻¹ := by field_simp; ring
  have he' : b/(1+b) = (1+1/b)⁻¹ := by field_simp; ring
  rw [he, he', inv_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have h := one_add_mul_le_pow (by linarith [show 0 < 1/((K:ℝ)*b) by positivity] :
    (-2:ℝ) ≤ 1/(K*b)) K
  rwa [show (K:ℝ)*(1/(K*b)) = 1/b by field_simp] at h

theorem cutoff_decay {K R : ℕ} (hk : 0 < K) (hR : 0 < R) (r : ℕ) {b : ℝ} (hb : 0 < b) :
    exp (-cutoff K R r b) ≤ K * decay b (rate K R) r := by
  rw [cutoff_exp hk R r hb, decay]
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hq : (K:ℝ)*b/(1+K*b) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hp : 0 ≤ (K:ℝ)*b/(1+K*b) := by positivity
  cases he : ⌈rate K R * r⌉₊ with
  | zero => rw [pow_zero,mul_one]; exact (pow_le_one₀ hp hq).trans hk'
  | succ j =>
    have hl := Nat.ceil_lt_add_one (show 0 ≤ rate K R * r by unfold rate; positivity)
    rw [he, Nat.cast_succ] at hl
    have hn : K*j < steps R r := by
      have h : (j:ℝ) < (r:ℝ) / R / K := by
        rw [show (r:ℝ) / R / K = rate K R * r by unfold rate; field_simp]
        linarith
      have h' := ((lt_div_iff₀ (by positivity : (0:ℝ)<K)).mp h).trans_le (Nat.le_ceil _)
      rw [mul_comm] at h'
      unfold steps
      exact_mod_cast h'
    have hu : (K:ℝ)*b/(1+K*b) ≤ K*(b/(1+b)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    refine (pow_le_pow_of_le_one hp hq (show K*j+1 ≤ steps R r from hn)).trans ?_
    rw [pow_succ, pow_mul, pow_succ (b/(1+b)), mul_left_comm (K:ℝ) ((b/(1+b))^j)]
    exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg hp _) (full_block hk hb) _) hu hp
      (by positivity)

theorem decay_low {b c : ℝ} (hb : 1 ≤ b) (_hc : 0 < c) (r : ℕ) :
    decay b c r ≤ exp (-(c/2) * r / b) := by
  have bp : 0 < b := by linarith
  have hq : 0 < b/(1+b) := by positivity
  have hl : log (b/(1+b)) ≤ -(1/(2*b)) := by
    apply (log_le_sub_one_of_pos hq).trans
    field_simp
    linarith
  rw [decay, ← exp_log (pow_pos hq _), log_pow]
  apply exp_le_exp.mpr
  calc
    _ ≤ (⌈c*r⌉₊ : ℝ) * -(1/(2*b)) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    _ ≤ c*r * -(1/(2*b)) := mul_le_mul_of_nonpos_right (Nat.le_ceil _) (by
      exact neg_nonpos.mpr (by positivity))
    _ = _ := by ring

theorem equilibrium_cmi (h : ConditionalInformationLaw) (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d)
      (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ), Disjoint A C → Λ.Gap A C r →
      Λ.cmi H.σ A C ≤ M * Λ.boundary A * √b * exp (-c*r/b) := by
  obtain ⟨M,c,hm,hc,bound⟩ := h D d R hR
  refine ⟨M*√2,c/2,by positivity,by positivity,?_⟩
  intro b hb Λ H A C r dis gap
  have bp : 0 < b := by linarith
  have he := bound b bp Λ H A C r dis gap H.σ
  rw [State.entropy_self, zero_add] at he
  apply he.trans
  apply mul_le_mul _ (decay_low hb hc r) (by unfold decay; positivity) (by positivity)
  calc
    _ ≤ M * Λ.boundary A * √(2*b) :=
      mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) (by positivity)
    _ = _ := by rw [sqrt_mul (by norm_num)]; ring

end JointAreaLaws
