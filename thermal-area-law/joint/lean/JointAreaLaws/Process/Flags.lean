import JointAreaLaws.Process.Scores
import JointAreaLaws.Process.Aggregate

/-! Relative accuracy for the total weight of all removal patterns, also when the query forces a particular removal. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    {G : I → Energy X} {E : Finset I → Energy (I → X)}
    {A : Op (I → X)} {z : ℂ} {n : ℕ} {x η a d ε : ℝ}
    {R : Finset (Finset I)} {V : I → Op (Fin n → X)}

def total (d : ℝ) (E : Finset I → Energy X) (R : Finset (Finset I)) :=
  ∑ F ∈ R,(d^F.card)^2 * (E F).Z

def estimate (d : ℝ) (T : Finset I → Op X) (R : Finset (Finset I)) :=
  ∑ F ∈ R,(d^F.card)^2 * matHsNorm (T F)^2

omit [Fintype I] [DecidableEq I] in
theorem total_pos (hd : 0 < d) (E : Finset I → Energy X) (hne : R.Nonempty) :
    0 < total d E R := sum_pos (fun _ _ => mul_pos (by positivity) (Energy.Z_pos _)) hne

theorem Circuit.flag_weight (h : Circuit A G E z n x η) (ht : n*z.re = 1/2)
    (hR : Upward R) (hd : 0 < d) (ha : 0 ≤ a) (he : overhead (Fintype.card I) a (n*η) d ≤ ε)
    (hv : ∀ F ∈ R, ∀ i ∉ F, Bound history (V i - trajectory (Fin n) (G i) z) a) :
    |estimate d (branch A V) R - total d E R| ≤ (ε^2+2*ε)*total d E R := by
  let W F := volume (E F) (1/2)
  let U F := matHsNorm (branch A V F)
  let e F := matHsNorm (branch A V F - heat (E F) (n*z))
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ((stepLoss_nonneg _).trans h.budget)
  have hp := overhead_nonneg (m := Fintype.card I) ha hm hd
  have hu : ∑ F ∈ R,(weighted d e F)^2 ≤ ε^2 * ∑ F ∈ R,(weighted d W F)^2 := by
    apply (aggregate hR ha hm hd W e (fun _ _ => matHsNorm_nonneg _) ?_).trans
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp he _) (sum_nonneg fun _ _ => sq_nonneg _)
    · intro F hF
      have hh := h.approximate F V ha (hv F hF)
      rw [ht,sx_half] at hh;exact hh
  have hh := square_stability R (weighted d U) (weighted d W) (weighted d e)
    (fun F _ => mul_nonneg (pow_nonneg hd.le _) (matHsNorm_nonneg _))
    (fun F _ => mul_nonneg (pow_nonneg hd.le _) (exp_pos _).le) (by
      intro F _
      have ht' : ((n:ℂ)*z).re = 1/2 := by simpa [Complex.mul_re] using ht
      rw [weighted,weighted,weighted,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hd.le _)]
      unfold W
      rw [← thermal_hs _ ht']
      exact mul_le_mul_of_nonneg_left (hs_dist _ _) (pow_nonneg hd.le _)) (hp.trans he) hu
  simpa only [weighted,U,W,mul_pow,thermal_sq,estimate,total] using hh

theorem Circuit.log_estimate (h : Circuit A G E z n x η) (ht : n*z.re = 1/2)
    (hR : Upward R) (hne : R.Nonempty) (hd : 0 < d) (ha : 0 ≤ a)
    (he : overhead (Fintype.card I) a (n*η) d ≤ ε) (he' : ε ≤ 1/6)
    (hv : ∀ F ∈ R, ∀ i ∉ F, Bound history (V i - trajectory (Fin n) (G i) z) a) :
    0 < estimate d (branch A V) R ∧
      |log (estimate d (branch A V) R) - log (total d E R)| ≤ 6*ε := by
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ((stepLoss_nonneg _).trans h.budget)
  have hp := (overhead_nonneg ha hm hd).trans he
  have hb := total_pos hd E hne
  have hu := (h.flag_weight ht hR hd ha he hv).trans
    (mul_le_mul_of_nonneg_right (by nlinarith : ε^2+2*ε ≤ 3*ε) hb.le)
  simpa only [show 2*(3*ε)=6*ε by ring] using log_stability hb (by positivity) (by linarith) hu


end JointAreaLaws.Process
