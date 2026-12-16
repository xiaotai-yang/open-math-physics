import Gibbs.Quantum.TestBound

/-!
# Pressure and real perturbations

No simultaneous diagonalization is used. The estimate for a perturbation is in
total operator norm. The later family stability question is in a local norm.
-/
noncomputable section
open Matrix Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace Energy
variable (D K : Energy ι)

lemma log_matrix :
    D.gibbs.eval log = -D.mat - (log D.Z : ℂ) • (1 : Op ι) := by
  have h : (fun i => (log (D.gibbs.p i) : ℂ)) =
      (fun i => -(D.E i : ℂ) - (log D.Z : ℂ)) := by
    funext i
    rw [log_gibbs, Complex.ofReal_sub, Complex.ofReal_neg]
  rw [State.eval, h]
  have k : (diagonal fun _ : ι => (log D.Z : ℂ)) = (log D.Z : ℂ) • (1 : Op ι) := by
    rw [← diagonal_one, ← diagonal_smul]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← diagonal_sub, k, ← diagonal_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul]
  change -D.mat - (log D.Z : ℂ) • (D.U * D.Uᴴ) = _
  rw [D.U_mul_star]

lemma entropy_difference (ρ : State ι) :
    ρ.entropy K.gibbs - ρ.entropy D.gibbs =
      (ρ.mean (K.mat - D.mat)).re + log K.Z - log D.Z := by
  simp only [State.entropy, log_matrix, State.mean_diff, State.mean_neg, State.mean_smul,
    State.mean_one, mul_one, Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  ring

lemma entropy_gibbs :
    D.gibbs.entropy K.gibbs =
      (D.gibbs.mean (K.mat - D.mat)).re + log K.Z - log D.Z := by
  have h := D.entropy_difference K D.gibbs
  have hz : D.gibbs.entropy D.gibbs = 0 := by simp [State.entropy]
  rwa [hz, sub_zero] at h

lemma symmetrized :
    D.gibbs.entropy K.gibbs + K.gibbs.entropy D.gibbs =
      (D.gibbs.mean (K.mat - D.mat) - K.gibbs.mean (K.mat - D.mat)).re := by
  simp only [entropy_gibbs, State.mean_diff, Complex.sub_re]
  ring

lemma pressure_one_side : log D.Z - log K.Z ≤ ‖K.mat - D.mat‖ := by
  have h := D.gibbs.entropy_nonneg _ K.faithful
  rw [entropy_gibbs] at h
  linarith [(Complex.re_le_norm _).trans (D.gibbs.mean_bound (K.mat - D.mat))]

theorem pressure_lipschitz : |log K.Z - log D.Z| ≤ ‖K.mat - D.mat‖ := by
  apply abs_sub_le_iff.mpr
  exact ⟨by rw [norm_sub_rev]; exact K.pressure_one_side D, D.pressure_one_side K⟩

lemma both_tests (A : Op ι) :
    ‖D.gibbs.mean A - K.gibbs.mean A‖ ^ 2 ≤
      (D.gibbs.entropy K.gibbs + K.gibbs.entropy D.gibbs) * ‖A‖ ^ 2 := by
  have h := D.gibbs.pinsker_sharp _ K.faithful A
  have k := K.gibbs.pinsker_sharp _ D.faithful A
  rw [norm_sub_rev] at k
  linarith

theorem entropy_stability :
    D.gibbs.entropy K.gibbs + K.gibbs.entropy D.gibbs ≤ ‖K.mat - D.mat‖ ^ 2 := by
  have h := D.both_tests K (K.mat - D.mat)
  have e := D.symmetrized K
  have n := e.le.trans (Complex.re_le_norm _)
  have p := add_nonneg (D.gibbs.entropy_nonneg _ K.faithful) (K.gibbs.entropy_nonneg _ D.faithful)
  have u := (pow_le_pow_left₀ p n 2).trans h
  rcases p.eq_or_lt with a|a
  · rw [← a]
    exact sq_nonneg _
  rw [sq] at u
  exact le_of_mul_le_mul_left u a

/-- Trace distance in dual form is 1-Lipschitz in total operator norm. -/
theorem test_lipschitz (A : Op ι) :
    ‖D.gibbs.mean A - K.gibbs.mean A‖ ≤ ‖K.mat - D.mat‖ * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (D.both_tests K A).trans (mul_le_mul_of_nonneg_right (D.entropy_stability K) (sq_nonneg _))

end Energy
end Gibbs
