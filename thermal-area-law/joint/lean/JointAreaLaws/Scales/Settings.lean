import JointAreaLaws.Scales.Counts

/-! Clock amplitudes, energy scales and the number of free storage positions. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {m n : ℕ} {K t : ℝ}

namespace Parameters
variable (H : Parameters m n K t)
include H

theorem amplitude_pos : 0 < amplitude K := by unfold amplitude;have := H.pos;positivity
theorem amplitude_small : |amplitude K| ≤ 1 := by
  rw [abs_of_pos H.amplitude_pos,amplitude]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ H.one) |>.trans_eq (by norm_num)

theorem cubic : Clock.expense m ≤ 25*K^3 := by
  rw [Clock.expense,stages,Clock.length]
  push_cast
  have he := pow_le_pow_left₀ (by positivity) H.digits 3
  linarith [one_le_pow₀ (n := 3) H.one]

theorem leak : leakage m (amplitude K) ≤ 6*K/K^80 := by
  have hk := H.pos
  rw [leakage,amplitude,stages,div_pow,one_pow,← pow_mul,mul_one_div]
  push_cast
  exact div_le_div_of_nonneg_right (by linarith [H.digits]) (by positivity)

theorem thin : leakage m (amplitude K) ≤ 1 := by
  apply H.leak.trans
  rw [div_le_iff₀ (pow_pos H.pos 80),one_mul]
  exact scaled H.one (by linarith [H.big] : (6:ℝ) ≤ K) (i := 1) (j := 80) (by decide) |>.trans' (by simp)

theorem overhead :
    Device.overheadRate m (amplitude K) (accuracy K) (price K) ≤ clock K := by
  have hk := H.pos
  have hs : 5*K^60+K^4+1 ≤ 7*K^60 := by
    linarith [H.pow 4 60 (by decide),one_le_pow₀ (n := 60) H.one]
  have hc : Clock.expense m ≥ 0 := zero_le_one.trans (expense_one _)
  rw [Device.overheadRate,accuracy,price,amplitude,clock,div_pow,one_pow,← pow_mul,div_div_eq_mul_div,div_one]
  calc
    _ ≤ (7*K^60*1680000*(25*K^3))*K^(40*2) + 144*K^4*(25*K^3) := by
      gcongr <;> exact H.cubic
    _ = 294000000*K^143 + 3600*K^7 := by ring
    _ ≤ 300000000*K^143 := by linarith [H.pow 7 143 (by decide),pow_pos hk 143]
    _ ≤ _ := scaled H.one (by linarith [H.big]) (by decide)

theorem available : (2:ℝ)^m ≤ ((n+1-2^m:ℕ):ℝ)*chance K := by
  rw [Nat.cast_sub H.large.le,Nat.cast_pow,Nat.cast_ofNat,← copies_eq,Nat.cast_add,Nat.cast_one,
    ← amount,H.volume,chance,← mul_div_assoc,le_div_iff₀ (pow_pos H.pos _)]
  have ht : 2 ≤ K^30 := H.sq.trans (H.pow_ge _ (by decide))
  linarith [mul_le_mul_of_nonneg_left ht (copies_pos m).le]

theorem scale :
    Device.Scale m n (amplitude K) (accuracy K) (price K) (clock K) (chance K) :=
  ⟨H.integral,H.large,H.amplitude_pos,H.amplitude_small,H.thin,pow_pos H.pos _,
    H.price_one,H.alphabet_fee,div_nonneg (by norm_num) (pow_pos H.pos _).le,H.available,H.overhead⟩

theorem ready {B : ℝ} (hb : multiplier laneCount*t ≤ B) :
    Ready m n laneCount B t (amplitude K) (accuracy K) (price K) (clock K)
      (chance K) (reserve K) (activity K) (thermal K) (readError K) := by
  have hk := H.pos
  refine ⟨H.scale,H.amount_le,H.long,H.room,hb,?_,?_,?_,?_⟩
  · unfold reserve;positivity
  · exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4)
      ((show 4 ≤ K by linarith [H.big]).trans (H.pow_ge _ (by decide)))
  · unfold readError;positivity
  rw [readError,div_le_iff₀ hk,one_mul];exact H.one

end Parameters

end JointAreaLaws.Scales
