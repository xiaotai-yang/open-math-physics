import JointAreaLaws.Input.AllTimes

/-!
The inverse-polynomial accuracy consequences following Corollary 3.
These bounds concern every step count satisfying the uniform fast budget,
including the constant overhead in the all-accuracy version.
-/
noncomputable section
namespace JointAreaLaws
namespace GrowthRates
open Real Filter
open scoped Topology

variable {C b K A ε L u : ℝ} {n m : ℕ}

theorem accuracy (hn : 1 ≤ (n:ℝ)) (he : 0 < ε) (h : (n:ℝ)^(-C) ≤ ε) :
    accuracyScale n ε ≤ (1+C)*log n := by
  have hp : 0 < (n:ℝ) := by linarith
  have ht := log_le_log (Real.rpow_pos_of_pos hp (-C)) h
  rw [Real.log_rpow hp] at ht
  rw [accuracyScale,log_div hp.ne' he.ne'];linarith

theorem cube {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ≤ t^3) :
    x^(1/3:ℝ) ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) ht
  rw [← Real.rpow_mul_natCast hx,show (1:ℝ)/3*(↑(3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  exact h

theorem scale {x : ℝ} (ht : 0 < u) (hl : 1 ≤ L) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (ha : 0 ≤ A) (hp : b ≤ A*L^2) (he : x ≤ C*L)
    (h₁ : 1 ≤ u*L) (h₂ : C ≤ u^2*L) (h₃ : A ≤ u^2) (h₄ : A*C ≤ u^3) :
    1 + fastScale b x ≤ 4*u*L := by
  have hl' : 0 < L := by linarith
  have h₅ : √b ≤ u*L := sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow];exact hp.trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))⟩
  have h₆ : √x ≤ u*L := sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow];linarith [mul_le_mul_of_nonneg_right h₂ hl'.le]⟩
  have h₇ : (b*x)^(1/3:ℝ) ≤ u*L := by
    apply cube (by positivity) (by positivity)
    rw [mul_pow]
    exact (mul_le_mul hp he hx (by positivity)).trans (by
      linarith [mul_le_mul_of_nonneg_right h₄ (pow_nonneg hl'.le 3)])
  unfold fastScale;linarith

theorem exponent (hn : 0 < (n:ℝ)) {v : ℝ} (h : BitBudget n m v) (he : v ≤ u * log n) :
    (m:ℝ) ≤ (n:ℝ)^(1+u) := by
  rw [Real.rpow_def_of_pos hn,show log n*(1+u)=log n+u*log n by ring,exp_add,exp_log hn]
  exact Input.budget_mono h he

theorem power_bound (hK : 0 < K) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hL : 1 ≤ log n) (hb : 0 ≤ b) (hp : b ≤ A*(log n)^2)
    (he : 0 < ε) (hu : ε < 1) (hx : (n:ℝ)^(-C) ≤ ε)
    (h : BitBudget n m (K*(1+fastScale b (accuracyScale n ε)))) :
    (m:ℝ) ≤ (n:ℝ)^(1+4*K*(2+A+C)) := by
  have hn : 1 ≤ (n:ℝ) := by
    have h : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun e => by norm_num [e] at hL
    exact_mod_cast h
  have hz : 0 ≤ accuracyScale n ε := log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  let u := 2+A+C
  have hl : 1 ≤ u := by unfold u;linarith
  have h₁ : A ≤ u := by unfold u;linarith
  have h₂ : 1+C ≤ u := by unfold u;linarith
  have h₃ : u ≤ u^2 := le_self_pow₀ hl (by decide)
  have h₄ : A*(1+C) ≤ u^3 := by
    apply le_trans (b := u^2)
    · rw [sq];exact mul_le_mul h₁ h₂ (by linarith) (by linarith)
    exact pow_le_pow_right₀ hl (by decide)
  have hs := scale (zero_lt_one.trans_le hl) hL hb hz ha hp
    (accuracy hn he hx) (one_le_mul_of_one_le_of_one_le hl hL)
    (h₂.trans (h₃.trans (le_mul_of_one_le_right (sq_nonneg _) hL))) (h₁.trans h₃) h₄
  exact exponent (by linarith) h ((mul_le_mul_of_nonneg_left hs hK.le).trans_eq (by unfold u;ring))

theorem almost_linear {b ε : ℕ → ℝ} {T : ℕ → ℕ}
    (hK : 0 < K) (hc : 0 ≤ C)
    (ht : Tendsto (fun n : ℕ => b n / (log n)^2) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 ≤ b n ∧ 0 < ε n ∧ ε n < 1 ∧ (n:ℝ)^(-C) ≤ ε n ∧
      BitBudget n (T n) (K*(1+fastScale (b n) (accuracyScale n (ε n))))) :
    ∀ η : ℝ,0 < η → ∀ᶠ n : ℕ in atTop,(T n:ℝ) ≤ (n:ℝ)^(1+η) := by
  intro η hη
  let u := η/(4*K)
  have hu : 0 < u := by unfold u;positivity
  let a := min (u^2) (u^3/(1+C))
  have ha : 0 < a := by unfold a;exact lt_min (by positivity) (by positivity)
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,ht.eventually (gt_mem_nhds ha),hl.eventually (eventually_ge_atTop 1),
    hl.eventually (eventually_ge_atTop (1/u)),hl.eventually (eventually_ge_atTop ((1+C)/u^2)),
    eventually_ge_atTop (1:ℕ)] with n hn hp hl₁ hl₂ hl₃ hn₁
  obtain ⟨hb,he,hε,hx,hT⟩ := hn
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hz : 0 ≤ accuracyScale n (ε n) := log_nonneg ((le_div_iff₀ he).mpr (by linarith))
  have h₁ : 1 ≤ u*log n := (div_le_iff₀' hu).mp hl₂
  have h₂ : 1+C ≤ u^2*log n := (div_le_iff₀' (by positivity)).mp hl₃
  have h₃ : a*(1+C) ≤ u^3 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₄ : b n ≤ a*(log n)^2 :=
    (div_le_iff₀ (pow_pos (by linarith : 0 < log n) 2)).mp (le_of_lt hp)
  have hs := scale hu hl₁ hb hz ha.le h₄
    (accuracy hr he hx) h₁ h₂ (min_le_left _ _) h₃
  apply exponent (by linarith) hT
  apply (mul_le_mul_of_nonneg_left hs hK.le).trans
  exact le_of_eq (by unfold u;field_simp)
end GrowthRates
end JointAreaLaws
