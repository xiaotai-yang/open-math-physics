import JointAreaLaws.Plan.Outcome
import JointAreaLaws.Plane.Far

/-! Numerical scale separation for the planar construction. The variable K will be rounded to a power of two. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def amplitude (K : ℝ) := 1/K^40
def accuracy (K : ℝ) := K^60
def price (K : ℝ) := K^4
def clock (K : ℝ) := K^2000
def chance (K : ℝ) := 2/K^30
def reserve (K : ℝ) := 1/K^3500
def activity (K : ℝ) := K^6006
def thermal (K : ℝ) := 1/K^900
def readError (K : ℝ) := 1/K

def copies (m : ℕ) : ℝ := N m
def pairCount (m : ℕ) := copies m ^ 2

structure Parameters (m n : ℕ) (K t : ℝ) : Prop where
  big : 1000000000 ≤ K
  lanes : (laneCount:ℝ)+1 ≤ K
  channels : (Cells.width siteDim:ℝ)+1 ≤ K
  digits : (m:ℝ)+1 ≤ K
  many : K^40 ≤ copies m
  volume : amount n = copies m * K^30
  integral : ∃ j : ℕ,n+1 = 2^j
  lower : pairCount m * K^10000 ≤ t
  upper : t ≤ 4*pairCount m * K^10000

variable {m n : ℕ} {K t : ℝ}

theorem copies_eq (m : ℕ) : copies m = (2:ℝ)^m := by simp [copies,N]
theorem copies_card (m : ℕ) : (Fintype.card (Copies m):ℝ) = copies m := by
  rw [key_card,copies,N]
theorem copies_one (m : ℕ) : 1 ≤ copies m := by rw [copies_eq];exact one_le_pow₀ (by norm_num)
theorem copies_pos (m : ℕ) : 0 < copies m := zero_lt_one.trans_le (copies_one _)
theorem count_pos (m : ℕ) : 0 < pairCount m := pow_pos (copies_pos _) _

theorem log_copies (m : ℕ) : log (copies m) ≤ m := by
  rw [copies_eq,log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

theorem log_half : 1/2 ≤ log (2:ℝ) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at h;linarith

theorem scaled {x : ℝ} (hy : 1 ≤ K) {i j : ℕ} (hx : x ≤ K) (h : i+1 ≤ j) :
    x * K^i ≤ K^j := by
  have hp : 0 ≤ K := zero_le_one.trans hy
  calc
    _ ≤ K * K^i := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = K^(i+1) := (pow_succ' _ _).symm
    _ ≤ K^j := pow_le_pow_right₀ hy h

theorem log_times {x : ℝ} (hx : 1 ≤ x) :
    log (x+1) ≤ 1 + log x := by
  have hp : 0 < x := by linarith
  have ht := log_le_log (by positivity : (0:ℝ)<x+1) (by linarith : x+1 ≤ 2*x)
  rw [log_mul (by norm_num) hp.ne'] at ht
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

namespace Parameters
variable (H : Parameters m n K t)
include H

theorem one : 1 ≤ K := by linarith [H.big]
theorem pos : 0 < K := zero_lt_one.trans_le H.one
theorem sq : 2 ≤ K := by linarith [H.big]
theorem pow (i j : ℕ) (h : i ≤ j) : K^i ≤ K^j := pow_le_pow_right₀ H.one h
theorem pow_ge (i : ℕ) (hi : 1 ≤ i) : K ≤ K^i := le_self_pow₀ H.one (by omega)
theorem large : 2^m < n+1 := by
  have h₁ : copies m < amount n := by
    rw [H.volume]
    exact lt_mul_of_one_lt_right (copies_pos _) (by linarith [H.big,H.pow_ge 30 (by decide)])
  rw [copies_eq,amount] at h₁
  exact_mod_cast h₁

theorem cold : 0 < t :=
  lt_of_lt_of_le (mul_pos (count_pos _) (pow_pos H.pos _)) H.lower

theorem wide : N m * (m+1) ≤ n+1 := by
  have he : copies m * ((m:ℝ)+1) ≤ amount n := by
    rw [H.volume]
    exact mul_le_mul_of_nonneg_left (H.digits.trans (H.pow_ge 30 (by decide))) (copies_pos _).le
  unfold copies amount at he
  exact_mod_cast he

theorem price_one : 1 ≤ price K := one_le_pow₀ H.one
theorem long : price K ≤ clock K := H.pow _ _ (by decide)

theorem spare : (amount n)^2 ≤ t := by
  apply le_trans _ H.lower
  rw [H.volume,mul_pow,← pow_mul,pairCount]
  exact mul_le_mul_of_nonneg_left (H.pow _ _ (by decide)) (sq_nonneg _)

theorem amount_le : amount n ≤ t := (amount_sq _).trans H.spare

theorem room : 1000*(m+1:ℝ)*clock K*amount n^2 ≤ t := by
  apply le_trans _ H.lower
  rw [H.volume,clock,mul_pow,← pow_mul,pairCount]
  have hk := H.pos
  calc
    _ ≤ K*K*K^2000*(copies m^2*K^(30*2)) := by
      gcongr
      · linarith [H.big]
      exact H.digits
    _ = (copies m)^2*K^2062 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.pow _ _ (by decide)) (sq_nonneg _)

end Parameters

end JointAreaLaws.Scales
