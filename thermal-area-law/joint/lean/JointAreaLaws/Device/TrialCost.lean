import JointAreaLaws.Device.Lift

/-! An explicit upper form on the range of the trial isometry. -/
noncomputable section
namespace JointAreaLaws.Device
open Matrix Gibbs Finset Real Equiv Tree Clock
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {R Y : Type} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    {m n : ℕ} {q b h s : ℝ} (u : Input R m × Y → ℂ)

theorem trial_norm (q : ℝ) (hn : 2^m ≤ n+1) :
    Lower.mass (trial q n u) = Lower.mass u := by
  apply Complex.ofReal_injective
  rw [← Wire.mass_c,← Wire.mass_c,trial,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    spread_iso _ _ q hn,one_mulVec]

theorem trial_extra (q : ℝ) (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s) (hn : 2^m < n+1) :
    average (trial q n u) (fun z => extra (alphabet m) z.2.1) ≤
      outsideCount R m*s * Lower.mass u := by
  rw [← trial_norm u q hn.le,← slice_mass,average,split,mul_sum]
  apply sum_le_sum;intro j _
  change spill (alphabet m) (slice (trial q n u) j) ≤ _
  rw [slice_trial]
  exact spill_bound _ _ hs hr hn

theorem trial_blocked (q : ℝ) (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s) (hn : 2^m < n+1) :
    average (trial q n u) (fun z => blocked z.2.1) ≤
      branchSum R m n*s^2 * Lower.mass u := by
  rw [← total_jam,← trial_norm u q hn.le,← slice_mass,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [slice_trial];exact blockage_bound _ _ hs hr hn

theorem trial_quiet (hq : |q| ≤ 1) (hn : 2^m ≤ n+1) :
    average (trial q n u) overhead ≤ 6*leakage m q*width R m n*Lower.mass u := by
  have he := price_overhead (trial q n u) hq
  rwa [trial_zero _ _ hq,mul_zero,zero_add,trial_norm _ _ hn] at he

theorem trial_no_jobs (hq : |q| ≤ 1) (h₀ : 0 < q) (hℓ : leakage m q ≤ 1) (n : ℕ) :
    dataCost (trial q n u) ≤ 0 := by
  have he := data_pay (trial q n u) hq hℓ
  rw [trial_zero _ _ hq,mul_zero] at he
  exact nonpos_of_mul_nonpos_right he (by positivity)

theorem trial_soft (q : ℝ) (hn : 2^m ≤ n+1) (hh : 1 ≤ h) :
    let v := trial q n u
    average v (fun z => soft (24*h) (coded z)) + average v faultTotal ≤
      24*h*average v (fun z => extra (alphabet m) z.2.1) +
        2*average v (fun z => blocked z.2.1) + 200*h*(m+1:ℝ)*average v overhead := by
  intro v
  simp only [average,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  by_cases he : wave v z = 0
  · simp [he]
  have ht := (trial_clean u n q z he).1
  linarith [mul_le_mul_of_nonneg_right (soft_trial z hn hh ht) (sq_nonneg ‖wave v z‖)]

def trialRate (R : Type) [Fintype R] (m n : ℕ) (q b h s : ℝ) :=
  (24*h+1)*outsideCount R m*s + 4*branchSum R m n*s^2 + dilution R m n b +
  1200*h*(m+1:ℝ)*leakage m q*width R m n

theorem upper (O : Address R m → Tree.Test (Waves Y))
    (hq : |q| ≤ 1) (h₀ : 0 < q) (hℓ : leakage m q ≤ 1)
    (hb : 0 < b) (hh : 1 ≤ h) (hs : 0 ≤ s) (hr : 2^m ≤ ((n+1-2^m:ℕ):ℝ)*s)
    (hn : 2^m < n+1) :
    let v := trial q n u
    output O v + average v (fun z => soft (24*h) (coded z)) ≤
      message O v (content (alphabet m)) + trialRate R m n q b h s * Lower.mass u := by
  intro v
  have h₁ := (abs_le.mp (delivered_exact O v hb (trial_clean _ _ _))).1
  rw [show Lower.mass v = _ from trial_norm u q hn.le] at h₁
  have h₂ := trial_soft u q hn.le hh
  have h₃ := trial_blocked u q hs hr hn
  have h₄ := mul_le_mul_of_nonneg_left (trial_extra u q hs hr hn)
    (show 0 ≤ 24*h+1 by linarith)
  have h₅ := mul_le_mul_of_nonneg_left (trial_quiet u hq hn.le)
    (show 0 ≤ 200*h*(m+1:ℝ) by positivity)
  have h₆ := mul_nonpos_of_nonneg_of_nonpos hb.le (trial_no_jobs u hq h₀ hℓ n)
  unfold trialRate
  unfold v at *
  linarith

end JointAreaLaws.Device
