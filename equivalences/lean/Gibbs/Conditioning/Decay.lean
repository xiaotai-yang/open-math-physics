import Gibbs.Conditioning.Region

/-! # Uniform constants for the measurement bound -/
noncomputable section
open Real
namespace Gibbs
open CKG

theorem buffer_decay (d R : ℕ) {J C : ℝ} (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ N s : ℝ, 1 ≤ N → 0 ≤ s →
      bufferError d R J C N s ≤ L * N^3 * exp (-c*s) := by
  let a := Modes.reduced (hamSpeed d R J)
  let P := (1/8)*sechCost*sechCost
  have hp : 0 ≤ P := by unfold P; have := sechCost_nonneg; positivity
  have ha : 0 < a := Modes.reduced_pos (hamSpeed_pos d R J).le
  have hl := logCost_nonneg
  refine ⟨P*(C*J+2)*(2*J)+(logCost*(C*J+2)+2),a/2,by positivity,by positivity,?_⟩
  intro N s hN hs
  have n : 0 < N := zero_lt_one.trans_le hN
  have n₂ : 1 ≤ N^2 := one_le_pow₀ hN
  have n₃ : 1 ≤ N^3 := one_le_pow₀ hN
  have b : C*J*N^2 + 2 ≤ (C*J+2)*N^2 := by nlinarith
  have b' : C*J*N^2 + 2 ≤ (C*J+2)*N^3 :=
    b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by decide : 2 ≤ 3)) (by positivity))
  have e : exp (-a*s) ≤ exp (-(a/2)*s) := exp_le_exp.mpr (by nlinarith)
  change P*(C*J*N^2+2)*exp (-a*s)*(2*(J*N)) +
    (logCost*(C*J*N^2+2)+2)*exp (-(a/2)*s) ≤ _
  calc
    _ ≤ P*((C*J+2)*N^2)*exp (-(a/2)*s)*(2*(J*N)) +
          (logCost*((C*J+2)*N^3)+2*N^3)*exp (-(a/2)*s) := by
      have : 2 ≤ 2*N^3 := by linarith
      gcongr
    _ = _ := by ring

end Gibbs
