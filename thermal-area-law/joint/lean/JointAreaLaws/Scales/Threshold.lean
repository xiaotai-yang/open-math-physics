import JointAreaLaws.Scales.Signal

/-! A uniform threshold for real temperatures. A logarithmic reserve accommodates the integer choices of all lengths. -/
noncomputable section
namespace JointAreaLaws.Scales
open Real Finset Tree Clock Router Plan
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def limit := exp (1000000000000*(overhead+factor+1))

theorem limit_pos : 0 < limit := exp_pos _

variable {B K t : ℝ} {r m : ℕ}

theorem limit_log (hb : limit ≤ B) : 1000000000000*(overhead+factor+1) ≤ log B :=
  (le_log_iff_exp_le (limit_pos.trans_le hb)).mpr hb

theorem limit_two (hb : limit ≤ B) : 2 ≤ B := by
  linarith [limit_log hb,factor_pos,overhead_pos,log_le_sub_one_of_pos (limit_pos.trans_le hb)]

theorem limit_raw (hb : limit ≤ B) : 1 ≤ log B := by
  linarith [limit_log hb,factor_pos,overhead_pos]

theorem log_floor (hb : limit ≤ B) : 1 ≤ log (2+B) :=
  (limit_raw hb).trans (log_le_log (limit_pos.trans_le hb) (by linarith))

theorem log_ceiling (hb : limit ≤ B) : log (2+B) ≤ 2*log B := by
  have he := limit_two hb
  have hl := log_le_log (by linarith : 0 < 2+B) (by nlinarith : 2+B ≤ B^2)
  rw [log_pow] at hl;push_cast at hl;exact hl

theorem log_short (x : ℝ) (h : 1 ≤ x) : log x ≤ 1000000+x/1000000 := by
  have hp : 0 < x := by linarith
  have he := log_le_sub_one_of_pos (by positivity : (0:ℝ)<x/1000000)
  rw [log_div hp.ne' (by norm_num)] at he
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000000)]

theorem lower_threshold (hb : limit ≤ B) (r : ℕ) : overhead ≤ threshold B r :=
  (le_mul_of_one_le_right overhead_pos.le (log_floor hb)).trans
    (threshold_ge (log_floor hb) (limit_pos.trans_le hb) _)

theorem upper_threshold (hb : limit ≤ B) (hr : (r:ℝ) ≤ cutoff*B*log B) :
    (2 * threshold B r)^10100 ≤ B/factor := by
  have hf := factor_pos
  have hs := slope_pos
  have hc := overhead_pos
  have hB := limit_pos.trans_le hb
  have hl := log_floor hb
  have hL : 0 < log (2+B) := by linarith
  have ht := hc.trans_le (lower_threshold hb r)
  have hx : slope*r/B ≤ log B/100000 := by
    calc
      _ ≤ slope*(cutoff*B*log B)/B := by gcongr
      _ = _ := by rw [cutoff];field_simp
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
    log_div hB.ne' hf.ne',log_mul (by norm_num) ht.ne',threshold,
    log_mul (mul_pos hc hL).ne' (exp_pos _).ne',log_exp,log_mul hc.ne' hL.ne']
  push_cast
  linarith [log_short _ hl,log_ceiling hb,limit_log hb,log_le_sub_one_of_pos hf,
    log_le_sub_one_of_pos hc,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem dyadic_above {x : ℝ} (h : 1 ≤ x) :
    ∃ i : ℕ,x ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 2*x := by
  have he : ∃ j : ℕ,x ≤ (2:ℝ)^j := by
    obtain ⟨k,hk⟩ := exists_nat_gt x
    exact ⟨k,hk.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)⟩
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  cases h₁ : Nat.find he with
  | zero => rw [pow_zero];linarith
  | succ i =>
    have hi := le_of_not_ge (Nat.find_min he (by omega : i < Nat.find he))
    rw [pow_succ'];exact mul_le_mul_of_nonneg_left hi (by norm_num)

theorem dyadic_below (hK : 1 ≤ K) (ht : K^10100 ≤ t) :
    ∃ m,pairCount m * K^10000 ≤ t ∧ t ≤ 4*pairCount m*K^10000 := by
  have h₁ : 1 ≤ K^10000 := one_le_pow₀ hK
  have h₂ := zero_le_one.trans hK
  have he : ∃ m,t < pairCount m*K^10000 := by
    obtain ⟨m,hm⟩ := exists_nat_gt t
    have hc : (m:ℝ) ≤ copies m := by rw [copies_eq];exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    exact ⟨m,hm.trans_le ((hc.trans (le_self_pow₀ (copies_one _) (by decide : 2 ≠ 0))).trans
      (le_mul_of_one_le_right (by positivity) h₁))⟩
  have hm := Nat.find_spec he
  have hn : Nat.find he ≠ 0 := by
    intro hd
    rw [hd,pairCount,copies_eq,pow_zero,one_pow,one_mul] at hm
    exact hm.not_ge ((pow_le_pow_right₀ hK (by decide : 10000 ≤ 10100)).trans ht)
  let m := Nat.find he - 1
  refine ⟨m,le_of_not_gt (Nat.find_min he (by unfold m;omega)),?_⟩
  have ha : pairCount (Nat.find he) = 4 * pairCount m := by
    rw [show Nat.find he = m+1 by unfold m;omega,pairCount,pairCount,copies_eq,copies_eq,pow_succ]
    ring
  rw [ha] at hm;exact hm.le

theorem rounding (hb : limit ≤ B) (hr : (r:ℝ) ≤ cutoff*B*log B) :
    ∃ m n K,Parameters m n K (B/factor) ∧ threshold B r ≤ K ∧ K ≤ 2*threshold B r := by
  have ht := lower_threshold hb r
  obtain ⟨j,hj,hj'⟩ := dyadic_above (by linarith [overhead_lb.1] : 1 ≤ threshold B r)
  let K := (2:ℝ)^j
  have h0 : overhead ≤ K := ht.trans hj
  have hk : 1000000000 ≤ K := overhead_lb.1.trans h0
  have hK : 1 ≤ K := by linarith
  have hp : 0 < K := by linarith
  have hu : K^10100 ≤ B/factor := (pow_le_pow_left₀ hp.le hj' _).trans (upper_threshold hb hr)
  obtain ⟨m,hm,hm'⟩ := dyadic_below hK hu
  have many : K^40 ≤ copies m := by
    rw [← sq_le_sq₀ (by positivity) (copies_pos _).le]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*K^10000)
    calc
      _ = 4*K^10080 := by ring
      _ ≤ K^10100 := scaled hK (by linarith) (by decide)
      _ ≤ B/factor := hu
      _ ≤ _ := hm'.trans_eq (by rw [pairCount];ring)
  have digits : (m:ℝ)+1 ≤ K := by
    have hB := limit_pos.trans_le hb
    have hn : copies m ≤ B := by
      have he := le_self_pow₀ (copies_one m) (by decide : (2:ℕ) ≠ 0)
      exact he.trans ((le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hK)).trans
        (hm.trans (div_le_self hB.le factor_one)))
    have hl := log_le_log (copies_pos _) (by linarith : copies m ≤ 2+B)
    rw [copies_eq,log_pow] at hl
    have hv := (threshold_ge (log_floor hb) hB r).trans hj
    have hh := mul_le_mul_of_nonneg_left log_half (Nat.cast_nonneg (α := ℝ) m)
    have he := mul_le_mul_of_nonneg_right overhead_lb.1 (zero_le_one.trans (log_floor hb))
    change overhead*log (2+B) ≤ K at hv
    linarith [log_floor hb]
  let n := 2^(m+j*30)-1
  have hv : n+1 = 2^(m+j*30) := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  have hv' : amount n = copies m * K^30 := by
    rw [amount,← Nat.cast_one (R := ℝ),← Nat.cast_add,hv,copies_eq,Nat.cast_pow,Nat.cast_ofNat,
      pow_add,pow_mul]
  exact ⟨m,n,K,⟨hk,overhead_lb.2.1.trans h0,overhead_lb.2.2.1.trans h0,digits,many,hv',
    ⟨_,hv⟩,hm,hm'⟩,hj,hj'⟩


end JointAreaLaws.Scales
