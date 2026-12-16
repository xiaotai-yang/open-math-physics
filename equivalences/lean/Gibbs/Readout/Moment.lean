import Gibbs.Readout.Average
import Gibbs.Detector.Selection

/-! # A physical square has small expectation without any bound on the modular spectrum -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open Detector Rotation

lemma second [Nonempty μ] (D : Energy μ) (X : Op μ) :
    amp D.gibbs (smooth D X)^2 ≤ 2 * ‖D.form (smooth D X) X‖ := by
  let A := smooth D X
  have h := congrArg Complex.re (identity D Aᴴ X)
  change (D.gibbs.mean (A * Aᴴ) + D.gibbs.mean (Aᴴ * A)).re =
    (2 * D.form Aᴴᴴ X).re at h
  rw [Complex.add_re,conjTranspose_conjTranspose,two_mul, Complex.add_re,←two_mul] at h
  have p := sq_nonneg (amp D.gibbs Aᴴ)
  rw [amp_sq,conjTranspose_conjTranspose,wt] at p
  rw [amp_sq,wt]
  exact (le_add_of_nonneg_left p).trans (h.le.trans
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two))

lemma kms (g : GapAt H.sampler H.target γ)
    (ht : 0 ≤ t) (u : exp (-γ*t) ≤ ε) {X P : Op H.Space}
    (k : ‖X‖ ≤ 1) (b : ‖P - flow H.sampler t (H.energy.center X)‖ ≤ ε) (m : ‖P‖ ≤ 10) :
    amp H.target (smooth H.energy P)^2 ≤ 100*ε := by
  let A := smooth H.energy P
  have a : ‖A‖ ≤ 10 := (bound H.energy _).trans m
  let Q := flow H.sampler t (H.energy.center X)
  have n := H.energy.form_bound A (P-Q)
  rw [H.energy.form_sub] at n
  have y := GapAt.long_time (S:=H) g ht A X
  have e : H.energy.form A Q = H.energy.form A (flow H.sampler t X) -
      conj (H.target.mean A)*H.target.mean X := by
    rw [Sample.target,← H.energy.centered_time H.unital H.stationary A X,Energy.center_form]
    exact (flow_stationary _ H.stationary t _).trans (H.energy.center_mean _)
  rw [←e] at y
  have p : 0 ≤ ε := (exp_pos _).le.trans u
  apply (second H.energy _).trans
  have j := (norm_le_norm_sub_add (H.energy.form A P) (H.energy.form A Q)).trans
    (add_le_add (n.trans (mul_le_mul a b (norm_nonneg _) (by norm_num)))
      (y.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 4))
        a (norm_nonneg _) (by positivity)) k (norm_nonneg _) (by positivity))))
  linarith only [j]

end Gibbs.Readout
