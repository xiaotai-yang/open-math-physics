import JointAreaLaws.Scales.Threshold

/-! The multi-channel planar bound through a fixed positive multiple of B log B. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {B K : ℝ} {r a : ℕ}

def power := ((10001:ℕ):ℝ)
def coefficient := 1/(24*factor*(2*overhead)^10001)
def exponent := power*slope

theorem power_pos : 0 < power := by unfold power;positivity
theorem coefficient_pos : 0 < coefficient := by
  have := factor_pos;have := overhead_pos;unfold coefficient;positivity
theorem exponent_pos : 0 < exponent := mul_pos power_pos slope_pos

theorem area_simple (hB : 0 < B) (ha : (a:ℝ) ≤ 6*√B) :
    (a:ℝ)*√B ≤ 6*B :=
  (mul_le_mul_of_nonneg_right ha (sqrt_nonneg _)).trans_eq
    (by rw [mul_assoc,mul_self_sqrt hB.le])

theorem normalize {n : ℕ} {L J M : ℝ} (hJ : 0 < J) (hM : 0 < M) (hL : 0 < L) (x : ℝ) :
    1/(24*J*M^n) * (6*B) / L^n * exp (-(n*x)) =
      B/J/(4*(M*L*exp x)^n) := by
  rw [exp_neg,exp_nat_mul,mul_pow,mul_pow]
  field_simp;ring

theorem price_bound (hb : limit ≤ B) (ha : (a:ℝ) ≤ 6*√B)
    (hk : 0 < K) (hr : K ≤ 2*threshold B r) :
    planeRate B coefficient exponent power a r ≤ B/factor/(4*K^10001) := by
  have hB := limit_pos.trans_le hb
  have hL := zero_lt_one.trans_le (log_floor hb)
  have hJ := factor_pos
  have hM := overhead_pos
  have hC := coefficient_pos
  rw [planeRate,mul_assoc coefficient,exponent,power,Real.rpow_natCast,
    show -(((10001:ℕ):ℝ)*slope)*r/B = -(((10001:ℕ):ℝ)*(slope*r/B)) by ring]
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (area_simple hB ha) hC.le) (by positivity)) (exp_pos _).le)
  rw [coefficient,normalize hJ (by positivity) hL]
  have he : K ≤ 2*overhead*log (2+B)*exp (slope*r/B) := by
    apply hr.trans_eq;unfold threshold;ring
  gcongr

def side (B : ℝ) := ⌊√B⌋₊+1

theorem sides (hb : limit ≤ B) :
    √B ≤ (↑(2*(side B+1):ℕ):ℝ) ∧ (↑(2*(side B+1):ℕ):ℝ) ≤ 6*√B := by
  have h := Nat.lt_floor_add_one (√B)
  have he := Nat.floor_le (sqrt_nonneg B)
  have ht := one_le_sqrt.mpr (by linarith [limit_two hb] : (1:ℝ) ≤ B)
  unfold side;push_cast
  constructor <;> linarith

theorem fits {n : ℕ} (hb : limit ≤ B) (h : amount n ^ 2 ≤ B/factor) : n+1 ≤ side B := by
  have hg := h.trans (div_le_self (limit_pos.trans_le hb).le factor_one)
  have he := le_sqrt_of_sq_le hg
  have hh : n+1 ≤ ⌊√B⌋₊ := Nat.le_floor (by push_cast;exact he)
  unfold side;omega

theorem near_plane (hb : limit ≤ B) (hr : 1 ≤ r) (h : (r:ℝ) ≤ cutoff*B*log B) :
    PlaneExample dimension B coefficient exponent power 1 6 r := by
  obtain ⟨m,n,K,H,hl,hu⟩ := rounding hb h
  have hs := signal_ok (log_floor hb) (limit_pos.trans_le hb) hr H.pos hl
  have hf : multiplier laneCount*(B/factor) ≤ B := (mul_div_cancel₀ B factor_pos.ne').le
  obtain ⟨Λ,E,A,Z,ha,hd,hg,hv⟩ := H.witness (fits hb H.spare) hr hs hf
  have he : √B ≤ (Λ.boundary A:ℝ) ∧ (Λ.boundary A:ℝ) ≤ 6*√B := by
    rw [hd];exact sides hb
  exact ⟨Λ,E,A,Z,ha,by simpa using he.1,he.2,hg.disjoint hr,hg,
    (price_bound hb he.2 H.pos hu).trans hv⟩


end JointAreaLaws.Scales
