import JointAreaLaws.Input.Bridge

/-! Access to the full interval of requested accuracies. Halving the internal tolerance costs exactly one additional fractional bit. The user-facing accuracy field retains its original value. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {b τ ε : ℝ} {a n : ℕ}

theorem half_tolerance (hn : 1 ≤ n) (he : 0 < ε) (hu : ε < 1) :
    Tolerance n (ε/2) := by
  refine ⟨by linarith,by linarith,(le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

theorem extra_digit {x : ℝ} (he : 0 < ε) (hu : ε < 1) (hx : 1 ≤ x) :
    ⌈log (x/(ε/2))/log 2⌉₊ = ⌈log (x/ε)/log 2⌉₊ + 1 := by
  have ht : 0 < log 2 := by positivity
  have hl : 1 ≤ x/ε := (le_div_iff₀ he).mpr (by linarith)
  rw [show x/(ε/2)=x/ε*2 by ring,log_mul (by linarith : x/ε ≠ 0) (by norm_num),
    add_div,div_self ht.ne',Nat.ceil_add_one (div_nonneg (log_nonneg hl) ht.le)]

theorem full_bits (a : ℕ) (hn : 1 ≤ n) (hb : 0 < b) (τ : ℝ)
    (he : 0 < ε) (hu : ε < 1) :
    precision a n b τ (ε/2) = precision (a+1) n b τ ε := by
  have hx : 1 ≤ (n:ℝ)*(2+b+|τ|) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (by linarith [abs_nonneg τ])
  unfold precision;rw [extra_digit he hu hx];omega

theorem full_accuracy (he : 0 < ε) (hu : ε < 1) : accuracy (ε/2)-1 = accuracy ε := by
  unfold accuracy;rw [extra_digit he hu le_rfl,Nat.add_sub_cancel]

theorem full_scale (hn : 1 ≤ n) (he : 0 < ε) (hu : ε < 1) :
    0 ≤ accuracyScale n ε ∧ accuracyScale n (ε/2) ≤ accuracyScale n ε + 1 := by
  have hv : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 1 ≤ (n:ℝ)/ε := (le_div_iff₀ he).mpr (by linarith)
  refine ⟨log_nonneg hh,?_⟩
  unfold accuracyScale
  rw [show (n:ℝ)/(ε/2)=n/ε*2 by ring,log_mul (by linarith) (by norm_num)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem fast_shift {x y : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y ≤ x+1) :
    fastScale b y ≤ 2*(1+fastScale b x) := by
  have h₁ : √y ≤ √x+1 := by
    apply (sqrt_le_sqrt hs).trans
    rw [sqrt_eq_rpow,sqrt_eq_rpow]
    simpa using Real.rpow_add_le_add_rpow hx zero_le_one
      (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have h₂ : (b*y)^(1/3:ℝ) ≤ (b*x)^(1/3:ℝ)+b^(1/3:ℝ) := by
    apply (Real.rpow_le_rpow (mul_nonneg hb.le hy)
      (show b*y ≤ b*x+b by nlinarith) (by norm_num : (0:ℝ)≤1/3)).trans
    exact Real.rpow_add_le_add_rpow (by positivity) hb.le (by norm_num) (by norm_num)
  have h₃ : b^(1/3:ℝ) ≤ √b+1 := by
    rcases le_total b 1 with h|h
    · linarith [Real.rpow_le_one hb.le h (by norm_num : (0:ℝ)≤1/3),sqrt_nonneg b]
    rw [sqrt_eq_rpow]
    linarith [Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/3:ℝ)≤1/2)]
  unfold fastScale;linarith [sqrt_nonneg x,show 0 ≤ (b*x)^(1/3:ℝ) by positivity]

theorem all_fast (hb : 0 < b) (hn : 1 ≤ n) (he : 0 < ε) (hu : ε < 1) :
    fastScale b (accuracyScale n (ε/2)) ≤ 2*(1+fastScale b (accuracyScale n ε)) :=
  fast_shift hb (full_scale hn he hu).1
    (log_nonneg (one_le_two.trans (half_tolerance hn he hu).2.2)) (full_scale hn he hu).2

theorem budget_mono {t : ℕ} {x y : ℝ} (h : BitBudget n t x) (he : x ≤ y) :
    BitBudget n t y := h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity))


end JointAreaLaws.Input
