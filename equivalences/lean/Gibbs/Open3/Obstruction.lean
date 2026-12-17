import Gibbs.Open3.Side
import Gibbs.Open3.Path

/-!
# A finite-volume criterion for a shrinking onsite zero

Here L bounds the error in the logarithm, A is a lower bound for half
the pressure gain, and C bounds the ratio of the disk growth to A.
The sufficient separation A > Q m L is deliberately polynomial in m.
-/

noncomputable section
open Real Metric
namespace Gibbs.Open3
variable {C K A L Γ m : ℝ} {F : ℂ → ℂ → ℂ}

structure Pressure (F : ℂ → ℂ → ℂ) (m K L A C Γ : ℝ) : Prop where
  error_pos : 0 < L
  gain : 2*A ≤ Γ
  side_diff : ∀ b : ℂ, ‖b‖ ≤ 3*K → DifferentiableAt ℂ (F turn) b
  side_upper : ∀ b : ℂ, ‖b‖ ≤ 3*K → ‖F turn b‖ ≤ exp (Γ+L)
  flip : exp (Γ-L) ≤ ‖F turn K‖
  path_diff : ∀ b : ℝ, |b| ≤ 1 → DifferentiableOn ℂ (fun z => F z b) (ball 0 5)
  base : ∀ b : ℝ, |b| ≤ 1 → exp (-L) ≤ ‖F 0 b‖
  small : ∀ b : ℝ, |b| ≤ 1 → ∀ z ∈ ball (0 : ℂ) (1/2), ‖F z b‖ ≤ exp L
  large : ∀ b : ℝ, |b| ≤ 1 → ∀ z ∈ ball (0 : ℂ) 5, ‖F z b‖ ≤ exp (C*A)

/-- The constants only depend on the two uniform bounds in the estimates. -/
def cost (K C : ℝ) : ℝ :=
  max (max 2 (8*K / log 2))
    (exp ((log 4 * (1-outerWeight) + log (16*C) * outerWeight + log 2) /
      (1-outerWeight)))

lemma cost_two (K C : ℝ) : 2 ≤ cost K C :=
  (le_max_left _ _).trans (le_max_left _ _)

lemma path_gap (c : 1 ≤ C) (k : 1 ≤ m) (p : 0 < L)
    (s : cost K C * m * L < A) :
    L + exp (log (4*L) * (1-outerWeight) + log (16*(C*A)) * outerWeight) < A := by
  have j := cost_two K C
  have v : cost K C * L < A := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) k) p.le) s
  have u : 2*L < A := (mul_le_mul_of_nonneg_right j p.le).trans_lt v
  have a : 0 < A := by linarith
  have b : 0 < C := by linarith
  have w := sub_pos.mpr outerWeight_lt
  have n : (log 4 * (1-outerWeight) + log (16*C) * outerWeight + log 2) /
      (1-outerWeight) < log (A/L) :=
    (lt_log_iff_exp_lt (by positivity)).mpr
      (lt_of_le_of_lt (le_max_right _ _) ((lt_div_iff₀ p).mpr v))
  rw [div_lt_iff₀ w,log_div a.ne' p.ne'] at n
  have t : exp (log (4*L) * (1-outerWeight) + log (16*(C*A)) * outerWeight) < A/2 := by
    rw [← mul_assoc (16:ℝ),log_mul (by norm_num) p.ne',log_mul (by positivity) a.ne',
      ← lt_log_iff_exp_lt (by positivity),log_div a.ne' (by norm_num)]
    linarith
  linarith

lemma side_gap (h : 1 ≤ K) (k : 1 ≤ m) (p : 0 < L)
    (s : cost K C * m * L < A) (g : 2*A ≤ Γ) :
    2*L*log (4*m*K) < (Γ-A)*log 2 := by
  have q := log_pos (by norm_num : (1:ℝ)<2)
  have r : 8*K / log 2 ≤ cost K C := (le_max_right _ _).trans (le_max_left _ _)
  have y := (div_le_iff₀ q).mp r
  have v := log_le_sub_one_of_pos (show 0 < 4*m*K by
    have := zero_lt_one.trans_le h
    have := zero_lt_one.trans_le k
    positivity)
  calc
    _ ≤ 2 * L * (4*m*K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 8*K * m * L := by ring
    _ ≤ cost K C * log 2 * m * L := by gcongr
    _ = cost K C * m * L * log 2 := by ring
    _ < (Γ-A)*log 2 := mul_lt_mul_of_pos_right (s.trans_le (by linarith)) q

theorem Pressure.zero (t : Pressure F m K L A C Γ) (h : 1 ≤ K) (c : 1 ≤ C)
    (k : 1 ≤ m) (s : cost K C * m * L < A) :
    ∃ (b : ℝ) (z : ℂ), |b| ≤ 1/m ∧ ‖z‖ < 5 ∧ F z b = 0 := by
  have p := t.error_pos
  have l : 1 ≤ 2*m*K := one_le_mul_of_one_le_of_one_le (by linarith) h
  obtain ⟨b,i,j⟩ := interpolate_side l (by linarith) (by linarith) p.le
    (side_gap h k p s t.gain) t.side_diff t.side_upper t.flip
  have a : L ≤ A := by
    apply le_trans _ s.le
    exact le_mul_of_one_le_left p.le
      (one_le_mul_of_one_le_of_one_le (by linarith [cost_two K C]) k)
  have u : L ≤ C*A := a.trans (le_mul_of_one_le_left (p.le.trans a) c)
  have i₁ : |b| ≤ 1 := i.trans (one_div_le_one_div_of_le zero_lt_one k |>.trans (by norm_num))
  obtain ⟨z,r,v⟩ := path_zero (f := fun z => F z b) p u (path_gap c k p s)
    (t.path_diff b i₁) (t.base b i₁) (t.small b i₁) (t.large b i₁) j
  exact ⟨b,z,i,r,v⟩

end Gibbs.Open3
