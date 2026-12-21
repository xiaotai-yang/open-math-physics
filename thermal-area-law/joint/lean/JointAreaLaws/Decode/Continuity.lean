import JointAreaLaws.Decode.Rows

/-! The continuity cost concerns one classical input bit at a time.
Neither the buffer length nor the number of levels enters the bound. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs CkgGap Real Plane Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem small_xlog {x : ℝ} (hx : 0 < x) : -xlogx x ≤ 2*√x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr (sqrt_pos.mpr hx))
  rw [log_inv,log_sqrt hx.le] at h
  have he : x * (√x)⁻¹ = √x := by
    conv_lhs => lhs; rw [← mul_self_sqrt hx.le]
    rw [mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr hx).ne',mul_one]
  rw [xlogx,if_neg hx.not_ge]
  linarith [mul_le_mul_of_nonneg_left h hx.le]

theorem small_binary {x : ℝ} (hx : 0 < x) (hu : x < 1) : binEntropy x ≤ 2*√x + x := by
  have h : 0 < 1-x := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at he
  have ht := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub,mul_inv_cancel₀ h.ne'] at ht
  rw [binEntropy,neg_add]
  apply add_le_add (small_xlog hx)
  rw [xlogx,if_neg h.not_ge]
  linarith

theorem winter_factor {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    2*a^2 * log (Fintype.card Bool) +
    (1+a^2) * binEntropy (a^2/(1+a^2)) ≤ 8*a := by
  let x := a^2/(1+a^2)
  have ht : 0 < x := by unfold x; positivity
  have hu : x < 1 := by exact (div_lt_one (by positivity)).mpr (by linarith)
  have h₁ : x ≤ a^2 := div_le_self (by positivity) (by nlinarith)
  have h₂ : √x ≤ a := (sqrt_le_iff.mpr ⟨ha.le,h₁⟩)
  have hl : log (Fintype.card Bool) ≤ 1 := by
    norm_num;linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₃ : binEntropy x ≤ 3*a := by nlinarith [small_binary ht hu]
  have hk := mul_le_mul_of_nonneg_left (show a^2 ≤ 1 by nlinarith) ha.le
  exact (add_le_add (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*a^2))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+a^2))).trans (by nlinarith)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem trace_close [Nonempty X] {ρ σ : State X} (hσ : σ.Faithful) {a : ℝ} (ha : 0 < a)
    (hd : ρ.entropy σ ≤ a^4) : trNorm (ρ.mat-σ.mat) / 2 ≤ a^2 := by
  rw [div_le_iff₀ (by norm_num)]
  apply trNorm_le_of_forall_unitary
  intro U hU
  have h := ρ.pinsker_sharp σ hσ U
  rw [show ‖U‖ = 1 from opNorm_unitary hU,one_pow,mul_one] at h
  rw [trace_mul_comm,Matrix.sub_mul,trace_sub,← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  change ‖ρ.mean U-σ.mean U‖^2 ≤ _
  nlinarith [sq_nonneg (a^2)]

theorem conditional_vn (ρ : State (X × Y)) :
    S ρ - S (right ρ) = condEntropy ρ.psd := by
  rw [S_eq_vn ρ,S_vn_of_mat (right ρ) (posSemidef_matPtrace1 ρ.psd) (right_mat ρ)]
  rfl

theorem bit_stability [Nonempty X] {ρ σ : State (Bool × X)}
    (hσ : σ.Faithful) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    |(S ρ - S (right ρ)) - (S σ - S (right σ))| ≤ 8*a + 2*ρ.entropy σ/a^4 := by
  rw [conditional_vn,conditional_vn]
  by_cases hd : ρ.entropy σ ≤ a^4
  · exact (winter_condEntropy_continuity ρ.psd σ.psd ρ.trace_mat σ.trace_mat
      (trace_close hσ ha hd)).trans ((winter_factor ha ha').trans (le_add_of_nonneg_right
        (by have := ρ.entropy_nonneg σ hσ;positivity)))
  have h₁ := abs_condEntropy_le_log_card ρ.psd ρ.trace_mat
  have h₂ := abs_condEntropy_le_log_card σ.psd σ.trace_mat
  have ht : 2 ≤ 2*ρ.entropy σ / a^4 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hl : log (Fintype.card Bool) ≤ 1 := by
    norm_num;linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (abs_sub _ _).trans (by linarith)

theorem bit_cmi [Nonempty X] [Nonempty Y] {ρ σ : State ((Bool × X) × Y)}
    (hp : ρ.Faithful) (hq : σ.Faithful) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    conditional σ - (16*a + 4*ρ.entropy σ/a^4) ≤ conditional ρ := by
  have h₁ := bit_stability (ρ := left ρ) (faithful_left hq) ha ha'
  have h₂ := bit_stability (ρ := orient ρ) (orient_faithful hq) ha ha'
  have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (entropy_dpi hp hq) (by norm_num : (0:ℝ) ≤ 2)) (show 0 ≤ a^4 by positivity)
  simp only [orient,State.relabel_entropy,S_relabel] at h₂
  unfold conditional orient
  rw [show 4*ρ.entropy σ/a^4 = 2*(2*ρ.entropy σ/a^4) by ring]
  linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

end JointAreaLaws.Decode
