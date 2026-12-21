import JointAreaLaws.Scales.Length

/-! The two end couplings and the low-energy pressure fit simultaneously on every level. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Wire
variable {m n j : ℕ} {K t p v : ℝ}

namespace Parameters
variable (H : Parameters m n K t) (L : Load m K p j)
  (hv : t*|v| ≤ Floor.mulRate m (clock K) * p)
include H L hv

theorem tuning : Line.error j v ≤ reserve K := by
  have hk := H.pos
  have ht := H.cold
  have hp : 0 < p := zero_lt_one.trans_le L.one
  have hm := count_pos m
  rw [reserve,← sq_le_sq₀ (Line.error_nn _ _) (by positivity),Line.error,mul_pow,
    sq_sqrt (by positivity),div_pow,one_pow,← pow_mul,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_one]
  calc
    _ = 4*((j:ℝ)+1)*(t*|v|)*K^(3500*2) := by ring
    _ ≤ 4*((j:ℝ)+1)*(K^2002*p)*K^(3500*2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hv.trans (mul_le_mul_of_nonneg_right H.rate hp.le)) (by positivity)) (by positivity)
    _ = 4*K^9002*(((j:ℝ)+1)*p) := by ring
    _ ≤ 4*K^9002*(pairCount m*K^40) := mul_le_mul_of_nonneg_left L.upper (by positivity)
    _ = 4*K^9042*pairCount m := by ring
    _ ≤ K^10000*pairCount m := mul_le_mul_of_nonneg_right
      (scaled H.one (by linarith [H.big]) (by decide)) hm.le
    _ ≤ t := by rw [mul_comm];exact H.lower

theorem end_cost :
    t*Line.coupling j v ≤ 2*K^6001*p := by
  have hk := H.pos
  have ht := H.cold
  have hp : 0 < p := zero_lt_one.trans_le L.one
  have hm := count_pos m
  have hc := Line.coupling_nn j v
  rw [← sq_le_sq₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
  calc
    _ = t*(t*|v|) := by
      rw [mul_pow,mul_left_comm,Line.coupling_sq];ring
    _ ≤ (4*pairCount m*K^10000)*(K^2002*p) :=
      mul_le_mul H.upper (hv.trans (mul_le_mul_of_nonneg_right H.rate hp.le)) (by positivity)
        (by positivity)
    _ ≤ (4*(((j:ℝ)+1)*p)*K^10000)*(K^2002*p) := by gcongr;exact L.lower
    _ = _ := by ring

theorem active :
    t*(|v|+2*Line.coupling j v) ≤ activity K*p := by
  have hk := H.pos
  have hp : 0 < p := zero_lt_one.trans_le L.one
  have hs := hv.trans (mul_le_mul_of_nonneg_right (H.rate.trans (H.pow 2002 6001 (by decide))) hp.le)
  unfold activity
  calc
    _ ≤ 5*K^6001*p := by linarith [H.end_cost L hv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (scaled H.one (by linarith [H.big]) (by decide)) hp.le

omit L hv in
theorem admissible (s : ℕ) (i : Trace m) :
    Cells.Board.admissible t (reserve K) (activity K) (thermal K) (duration n s i)
      (Floor.mulRate m (clock K) * traffic n i.1) (traffic n i.1) :=
  ⟨fun _ h => ⟨H.tuning (H.load s i) h,H.active (H.load s i) h⟩,H.pressure (H.load s i)⟩

end Parameters

end JointAreaLaws.Scales
