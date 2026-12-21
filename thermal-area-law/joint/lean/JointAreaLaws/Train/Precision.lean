import JointAreaLaws.Train.Round

/-! Choosing one rank cap and one binary grid for all cuts of a chain. -/
noncomputable section
namespace JointAreaLaws.Trains
open Real Finset Gibbs Matrix CkgGap
open scoped Matrix.Norms.L2Operator Kronecker
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {d n D : ℕ} {B x ε : ℝ} {Λ : Box 1 d}
def needed (d : ℕ) (B x : ℝ) := ⌈(log (2*(d:ℝ))+B+20*x)/log 2⌉₊
def cap (B : ℝ) := ⌊exp B⌋₊

theorem cap_pos (hb : 0 ≤ B) : 1 ≤ cap B := Nat.le_floor (by simp [hb])
theorem cap_log (hb : 0 ≤ B) : log (cap B) ≤ B := by
  have hd := cap_pos hb
  exact (log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (exp_pos _).le)

theorem grid_loss (hd : 1 ≤ d) (_hB : 0 ≤ B) (x : ℝ) :
    loss d (cap B) (needed d B x) ≤ exp (-(20*x)) := by
  have hd' : (0:ℝ) < d := by positivity
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hk : log (2*(d:ℝ))+B+20*x ≤ needed d B x * log 2 :=
    (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hs : 2*(d:ℝ)*exp B * exp (20*x) ≤ 2^(needed d B x) := by
    have h := exp_le_exp.mpr hk
    rw [exp_add,exp_add,exp_log (by positivity),exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at h
    exact h
  rw [loss,exp_neg,← one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ hs
  rw [mul_comm _ (2:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (by positivity)) (by positivity)

theorem log_ge_half (h : Tolerance n ε) : 1/2 ≤ accuracyScale n ε := by
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at ht
  exact le_trans (by linarith) (log_le_log (by norm_num : (0:ℝ)<2) h.2.2)

theorem tiny (h : Tolerance n ε) :
    n * (5 * exp (-(20*accuracyScale n ε))) ≤ ε/64 := by
  have hn : 0 < (n:ℝ)/ε := by linarith [h.2.2]
  have he : 320 ≤ ((n:ℝ)/ε)^19 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.2.2 19)
  have hh : ε * ((n:ℝ)/ε) = n := mul_div_cancel₀ _ h.1.ne'
  rw [accuracyScale,exp_neg,show (20:ℝ) = (↑(20:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log hn,
    ← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  conv_rhs => rw [show (20:ℕ) = 19+1 from rfl,pow_succ,mul_left_comm,hh]
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

theorem produce {M : Op Λ.Config} (hm : matHsNorm M ≤ 1) (h : Tolerance Λ.length ε)
    (hB : 0 ≤ B) (hM : ∀ i : ℕ,0 < i → i < Λ.length →
       ∃ Y,(osr Y:ℝ) ≤ exp B ∧ matHsNorm (Λ.across (Λ.initial i) M-Y) ≤
        3*exp (-(20*accuracyScale Λ.length ε))) :
    ∃ T : Train Λ, log T.bond ≤ B ∧ grid (needed d B (accuracyScale Λ.length ε)) T ∧
      matHsNorm (T.amplitude-M) ≤ ε/64 := by
  let x := accuracyScale Λ.length ε
  have hx : 0 ≤ x := le_trans (by norm_num) (log_ge_half h)
  have he : Accessible Λ M (cap B) (3*exp (-(20*x))) := by
    intro i hi hl
    obtain ⟨Y,hy,hδ⟩ := hM i hi hl
    exact ⟨Y,Nat.le_floor hy,hδ⟩
  have hp := grid_loss Λ.size_pos hB x
  have hh := hp.trans (exp_le_one_iff.mpr (by linarith))
  obtain ⟨T,ht,hg,he⟩ := finite_train hm he (cap_pos hB) (by positivity) hh
  refine ⟨T,by rw [ht];exact cap_log hB,hg,he.trans ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith :
    3*exp (-(20*x))+2*loss d (cap B) (needed d B x) ≤ 5*exp (-(20*x))) (by positivity)) (tiny h)


end JointAreaLaws.Trains
