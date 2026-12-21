import JointAreaLaws.Scales.Settings

/-! Uniform bounds on entropy loss, thermal dilution and the variational trial cost. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def small (m : ℕ) (K : ℝ) := pairCount m/K^20

variable {m n : ℕ} {K t : ℝ}

theorem outside (m : ℕ) : outsideCount (Copies m) m = 2*pairCount m := by
  rw [outsideCount,copies_card,pairCount,copies_eq,pow_succ];ring

theorem pay {c : ℝ} {i : ℕ} (hk : 1 ≤ K) (hc : c ≤ K) (hi : 21 ≤ i) (m : ℕ) :
    c * pairCount m / K^i ≤ small m K := by
  have hp : 0 < K := zero_lt_one.trans_le hk
  rw [small,div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm c]
  rw [mul_comm (pairCount m)]
  exact mul_le_mul_of_nonneg_right (scaled hk hc hi) (count_pos _).le

namespace Parameters
variable (H : Parameters m n K t)
include H

theorem toll_tax : Device.tax (Copies m) m n (price K) ≤ small m K := by
  have hk := H.pos
  exact H.tax_tiny.trans (div_le_div_of_nonneg_right (one_le_pow₀ (copies_one _)) (by positivity))

theorem minority : copies m ≤ small m K := by
  rw [small,pairCount,le_div_iff₀ (pow_pos H.pos _),pow_two]
  exact mul_le_mul_of_nonneg_left ((H.pow 20 40 (by decide)).trans H.many) (copies_pos _).le

theorem tiny : 0 ≤ small m K := div_nonneg (count_pos _).le (pow_pos H.pos _).le

theorem diluted : dilution (Copies m) m n (accuracy K) ≤ small m K := by
  have hk := H.pos
  have hn := copies_pos m
  have h : 6+4*(m:ℝ) ≤ 10*K := by linarith [H.digits]
  rw [dilution,copies_card,H.volume,accuracy]
  calc
    _ ≤ copies m*(10*K)*(copies m*K^30)/K^60 := by gcongr
    _ = 10*pairCount m/K^29 := by rw [pairCount];field_simp
    _ ≤ _ := pay H.one (by linarith [H.big]) (by decide) _

theorem prefix_cost :
    Device.overheadFee (Copies m) m n (accuracy K) (price K) ≤ 3 * small m K := by
  have hk := H.pos
  rw [Device.overheadFee,copies_card,mul_add,mul_one,H.volume,accuracy]
  have he : copies m*(15*(copies m*K^30)/K^60) = 15*pairCount m/K^30 := by
    rw [pairCount];field_simp
  rw [he]
  linarith [H.minority,H.toll_tax,pay H.one (by linarith [H.big] : 15 ≤ K) (i := 30) (by decide) m]

theorem moving {c : ℝ} (_hc : 0 ≤ c) (hu : c ≤ 1200*K) :
    c * price K * leakage m (amplitude K) * Device.width (Copies m) m n ≤ small m K := by
  have hk := H.pos
  have hn := copies_pos m
  have he : 0 ≤ leakage m (amplitude K) := by unfold leakage;positivity
  have hv : (m:ℝ)+3 ≤ 3*K := by linarith [H.digits]
  rw [Device.width,price,copies_card,H.volume]
  calc
    _ ≤ 1200*K*K^4*(6*K/K^80)*(copies m*(3*K)*(copies m*K^30)) := by
      gcongr;exact H.leak
    _ = 21600*pairCount m/K^43 := by rw [pairCount];field_simp;ring
    _ ≤ _ := pay H.one (by linarith [H.big]) (by decide) _

theorem residual :
    Device.residual (Copies m) m n (amplitude K) (accuracy K) (price K) ≤ 2*small m K := by
  rw [Device.residual]
  linarith [H.diluted,H.moving (by norm_num : (0:ℝ) ≤ 144) (by linarith [H.big])]

theorem branch_size :
    branchSum (Copies m) m n ≤ 2 * pairCount m * K^31 := by
  have hk := H.pos
  have hn := copies_pos m
  rw [branchSum,copies_card,H.volume]
  calc
    _ ≤ copies m * (2*K*(copies m*K^30)) := by gcongr;linarith [H.digits]
    _ = _ := by rw [pairCount];ring

theorem jam :
    4*branchSum (Copies m) m n*(chance K)^2 ≤ small m K := by
  have hk := H.pos
  rw [chance]
  calc
    _ ≤ 4*(2*pairCount m*K^31)*(2/K^30)^2 := by gcongr;exact H.branch_size
    _ = 32*pairCount m/K^29 := by field_simp;ring
    _ ≤ _ := pay H.one (by linarith [H.big]) (by decide) _

theorem fringe :
    (24*price K+1)*outsideCount (Copies m) m*chance K ≤ small m K := by
  have hk := H.pos
  have hp := count_pos m
  rw [outside,price,chance]
  calc
    _ ≤ (25*K^4)*(2*pairCount m)*(2/K^30) := by
      gcongr;linarith [one_le_pow₀ (n := 4) H.one]
    _ = 100*pairCount m/K^26 := by field_simp;ring
    _ ≤ _ := pay H.one (by linarith [H.big]) (by decide) _

theorem trial :
    Device.trialRate (Copies m) m n (amplitude K) (accuracy K) (price K) (chance K) ≤
      4 * small m K := by
  have h := H.moving (by positivity : (0:ℝ) ≤ 1200*(m+1:ℝ))
    (by linarith [H.digits])
  rw [Device.trialRate]
  linarith [H.fringe,H.jam,H.diluted]

theorem comparison :
    Device.error (Copies m) m n (amplitude K) (accuracy K) (price K) (chance K) +
      Device.tax (Copies m) m n (price K) ≤ 10 * small m K := by
  rw [Device.error];linarith [H.prefix_cost,H.residual,H.trial,H.toll_tax]

end Parameters

end JointAreaLaws.Scales
