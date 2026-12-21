import JointAreaLaws.Train.Precision

/-! Explicit constants for the two regimes, uniform over chains, temperatures and accuracies. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {d R k n : ℕ} {Λ : Box 1 d} {b x ε c s : ℝ}

def cost (c : ℝ) := 2+√(1+c^2)+√20 + ((1+c^2)*20)^(1/3:ℝ)
def sharpConstant (d R k : ℕ) (c : ℝ) := 46*Sharp.base 1 d R * cost c + 2*(d:ℝ)^(2*k)
def longConstant (d R k : ℕ) := 2*(2*Box.quarterRate 1 d R + (d:ℝ)^(2*k) + 20)

theorem cost_pos (c : ℝ) : 0 < cost c := by unfold cost;positivity
theorem sharp_pos (d R k : ℕ) (c : ℝ) : 0 < sharpConstant d R k c := by
  have := cost_pos c;have := Sharp.base_pos 1 d R
  unfold sharpConstant;positivity
theorem long_pos (d R k : ℕ) : 0 < longConstant d R k := by
  have := Box.quarterRate_pos 1 d R;unfold longConstant;positivity

theorem half_scale (hb : 0 ≤ b) (hx : 1/2 ≤ x) : 1/2 ≤ fastScale b x := by
  have ht : 0 < x := by linarith
  have he : 1/2 ≤ √x := le_sqrt_of_sq_le (by linarith)
  unfold fastScale
  exact he.trans ((le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_add_of_nonneg_right (by positivity)))

theorem fast_width (hb : 0 ≤ b) (hx : 1/2 ≤ x) (c : ℝ) :
    (⌈Sharp.width ((1+c^2)*b) (20*x)⌉₊:ℝ) ≤ cost c * fastScale b x := by
  have hx' : 0 < x := by linarith
  have hp : 0 ≤ Sharp.width ((1+c^2)*b) (20*x) := by unfold Sharp.width;positivity
  apply (Nat.ceil_lt_add_one hp).le.trans
  rw [Sharp.width,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity : (0:ℝ) ≤ 20),
    show (1+c^2)*b*(20*x) = ((1+c^2)*20)*(b*x) by ring,Real.mul_rpow (by positivity) (by positivity)]
  have h₀ := half_scale hb hx
  have h₁ : √b ≤ fastScale b x := by
    unfold fastScale
    exact (le_add_of_nonneg_right (sqrt_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have h₂ : √x ≤ fastScale b x := by
    unfold fastScale
    exact (le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have h₃ : (b*x)^(1/3:ℝ) ≤ fastScale b x := le_add_of_nonneg_left (by positivity)
  unfold cost
  linarith [mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg (1+c^2)),
    mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg 20),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ ((1+c^2)*20)^(1/3:ℝ) by positivity)]

theorem fast_budget (hb : 0 ≤ b) (hx : 1/2 ≤ x) (d R k : ℕ) (c : ℝ) :
    exp (46 * Sharp.base 1 d R * (⌈Sharp.width ((1+c^2)*b) (20*x)⌉₊:ℝ)) * (d:ℝ)^(2*k) ≤
      exp (sharpConstant d R k c * fastScale b x) := by
  have h₁ := mul_le_mul_of_nonneg_left (fast_width hb hx c)
    (show 0 ≤ 46*Sharp.base 1 d R by have := Sharp.base_pos 1 d R;positivity)
  have h₂ := mul_le_mul_of_nonneg_left (half_scale hb hx)
    (show 0 ≤ (d:ℝ)^(2*k) by positivity)
  refine (mul_le_mul_of_nonneg_left (le_trans (by linarith) (add_one_le_exp ((d:ℝ)^(2*k))))
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,sharpConstant]
  linarith

def Fits (M : Op Λ.Config) (ε B : ℝ) :=
  ∃ T : Train Λ,log T.bond ≤ B ∧ grid (needed d B (accuracyScale Λ.length ε)) T ∧
    matHsNorm (T.amplitude-M) ≤ ε/64

variable (H : Λ.Local R b) {P : Op Λ.Config}

theorem fast (hr : 1 ≤ R) (hb : 0 < b) (hε : Tolerance Λ.length ε)
    (hp : Λ.Probe k P) (hs : |s| ≤ c) :
    Fits (H.probeWord s P) ε (sharpConstant d R k c * fastScale b (accuracyScale Λ.length ε)) := by
  have hx := log_ge_half hε
  have hx' := half_scale hb.le hx
  have ha : 0 ≤ accuracyScale Λ.length ε := by linarith
  apply produce (H.word_hs hp.1 s) hε (mul_nonneg (sharp_pos _ _ _ _).le (by linarith))
  intro i hi hl
  obtain ⟨Y,hy,he⟩ := Sharp.two_sides H (Λ.initial_boundary hi hl).le hr hb hs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 20) ha) (Nat.le_ceil _) hp
  exact ⟨Y,hy.trans (fast_budget hb.le hx d R k c),he⟩

theorem arbitrary_time (hr : 1 ≤ R) (hb : 0 < b) (hε : Tolerance Λ.length ε)
    (hp : Λ.Probe k P) (s : ℝ) :
    Fits (H.probeWord s P) ε (longConstant d R k * (timeScale b s + accuracyScale Λ.length ε)) := by
  let x := accuracyScale Λ.length ε
  let δ := exp (-(20*x))
  let a := 2*Box.quarterRate 1 d R + (d:ℝ)^(2*k)
  have hx : 0 ≤ x := le_trans (by norm_num) (log_ge_half hε)
  have ht := timeScale_nonneg hb.le s
  have ha : 0 ≤ a := by unfold a;have := Box.quarterRate_pos 1 d R;positivity
  apply produce (H.word_hs hp.1 s) hε (mul_nonneg (long_pos _ _ _).le (add_nonneg ht hx))
  intro i hi hl
  have hh := H.probe_sum (Λ.initial i) hr hb s P hp
  rw [Λ.initial_boundary hi hl,Nat.cast_one,mul_one] at hh
  have hδ : 0 < δ := exp_pos _
  have hd := log_approxRank_le _ (mul_nonneg ha ht) hh hδ
    (exp_le_one_iff.mpr (by linarith : -(20*x) ≤ 0))
  obtain ⟨hr',Y,hy,he⟩ := approxRank_spec (Λ.across (Λ.initial i) (H.probeWord s P)) hδ.le
  refine ⟨Y,(Nat.cast_le.mpr hy).trans ?_,he.trans (by unfold δ x;linarith)⟩
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [show log (1/δ) = 20*x by rw [one_div,log_inv];unfold δ;rw [log_exp,neg_neg]] at hd
  change _ ≤ 2*(a+20)*(timeScale b s+x)
  linarith [mul_nonneg ha hx]


end JointAreaLaws.Trains
