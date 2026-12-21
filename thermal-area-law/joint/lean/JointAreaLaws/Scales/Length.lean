import JointAreaLaws.Scales.Settings

/-! Traffic and wire lengths in units of the thermal coupling. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n j : ℕ} {K t : ℝ}

structure Load (m : ℕ) (K p : ℝ) (j : ℕ) : Prop where
  one : 1 ≤ p
  lower : pairCount m ≤ ((j:ℝ)+1)*p
  upper : ((j:ℝ)+1)*p ≤ pairCount m * K^40

namespace Parameters
variable (H : Parameters m n K t)
include H

theorem rate : Floor.mulRate m (clock K) ≤ K^2002 := by
  have hk := H.pos
  rw [Floor.mulRate,clock]
  calc
    _ ≤ K*K*K^2000 := by gcongr;linarith [H.big];exact H.digits
    _ = _ := by ring

theorem rate_pos : 0 < Floor.mulRate m (clock K) := by
  rw [Floor.mulRate,clock];have := H.pos;positivity

theorem band_scale : (scaleX m:ℝ) ≤ K^3 := by
  have hk := H.pos
  rw [scaleX]
  push_cast
  calc
    _ ≤ K*K*K := by
      gcongr
      · linarith [H.big]
      · exact H.digits
      exact H.channels
    _ = _ := by ring

theorem load (s : ℕ) (e : Trace m) : Load m K (traffic n e.1) (duration n s e) := by
  have hk := H.pos
  have hc := copies_pos m
  have hh := product_bounds n s e
  rw [H.volume,← copies] at hh
  have hn : 1 ≤ K^30 := one_le_pow₀ H.one
  constructor
  · apply le_trans _ (traffic_floor n e)
    rw [← copies,H.volume,le_div_iff₀ hc,one_mul]
    exact le_mul_of_one_le_right hc.le hn
  · apply le_trans _ hh.1
    rw [pairCount,pow_two,← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hn
  apply hh.2.trans
  calc
    _ ≤ K*K^3*(copies m*(copies m*K^30)) := by
      gcongr;linarith [H.big];exact H.band_scale
    _ = pairCount m*K^34 := by rw [pairCount];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (H.pow _ _ (by decide)) (count_pos m).le

variable {p : ℝ} (L : Load m K p j)
include L

omit H in
theorem length_max : (j:ℝ)+1 ≤ pairCount m*K^40 :=
  (le_mul_of_one_le_right (by positivity) L.one).trans L.upper

theorem ratio_big : K^9960*((j:ℝ)+1) ≤ t := by
  have hk := H.pos
  calc
    _ ≤ K^9960*(pairCount m*K^40) :=
      mul_le_mul_of_nonneg_left (length_max L) (by positivity)
    _ = pairCount m*K^10000 := by ring
    _ ≤ _ := H.lower

theorem pressure_cutoff : K^3 ≤ t*reserve K/2/((j:ℝ)+1) := by
  have hk := H.pos
  rw [reserve,le_div_iff₀ (by positivity),le_div_iff₀ (by norm_num),mul_one_div,le_div_iff₀ (by positivity)]
  calc
    _ = (2*K^3503)*((j:ℝ)+1) := by ring
    _ ≤ K^9960*((j:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (scaled H.one H.sq (by decide)) (by positivity)
    _ ≤ _ := H.ratio_big L

theorem pressure :
    Wire.pathTax j (reserve K) t ≤ thermal K * p := by
  have hk := H.pos
  have hc := copies_pos m
  have hr : log ((j:ℝ)+1) ≤ 42*K := by
    have hu := log_le_log (by positivity) (length_max L)
    rw [pairCount,log_mul (by positivity) (by positivity),log_pow,log_pow] at hu
    push_cast at hu;linarith [H.clog,H.Klog]
  have he : log (2*((j:ℝ)+1)) + log (K^900) ≤ K^3 := by
    rw [log_mul (by norm_num) (by positivity),log_pow];push_cast
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),H.big,H.Klog,H.pow 2 3 (by decide)]
  exact (exp_tiny (by positivity) (by positivity) (he.trans (H.pressure_cutoff L))).trans
    (le_mul_of_one_le_right (by positivity) L.one)

end Parameters

end JointAreaLaws.Scales
