import Magnets.Barrier.Drift
import Gibbs.Rows.Single

/-!
# From static commutators to the full Pauli orbit
Only the right multiplication needs a frequency cutoff. The Gibbs
square root can then be passed through that factor at bounded cost.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {x y : Site d}

open CkgGap Gibbs.Deflection
namespace Barrier
variable {μ : Type} [Fintype μ] [DecidableEq μ] [Nonempty μ] {D : Energy μ} {A B P : Op μ}
  {b c v w ε T a C : ℝ} {F : Family d} {Q : Region d} {U : Op S.Space}

omit [Nonempty μ] in
lemma rotate_diff (D : Energy μ) (t : ℝ) (A B : Op μ) :
    D.rotate t (A-B) = D.rotate t A - D.rotate t B := map_sub (flow _ _) _ _

lemma near (b₁ : ‖B‖ ≤ 1) (p : ‖P‖ = 1) (k : size D (brack D.mat B) ≤ ε)
    (j : size D (brack B P) ≤ ε) (q : 0 ≤ T) (w : ‖Rows.cut D P T - P‖ ≤ c) :
    Gradient D P B (D.gibbs.eval sqrt) (Rows.single T * ε + 2*c) := by
  intro t
  let X := B - D.rotate t B
  let R := D.rotate t P
  let A := D.rotate t (Rows.cut D P T)
  have m : size D X ≤ ε*exp |t| := drift k t
  have o : 0 ≤ ε := (size_nn _ _).trans k
  have u : 0 ≤ c := (norm_nonneg _).trans w
  have h : ‖X‖ ≤ 2 := (norm_sub_le _ _).trans
    ((add_le_add b₁ ((D.rotate_norm t _).trans b₁)).trans (by norm_num))
  have f : size D (X * (R-A)) ≤ 2*c := by
    have i : ‖R-A‖ ≤ c := by
      dsimp [R,A]; rw [norm_sub_rev,←rotate_diff]
      exact (D.rotate_norm _ _).trans w
    exact (size_le _ _).trans ((norm_mul_le _ _).trans (mul_le_mul h i (norm_nonneg _) zero_le_two))
  have l : size D (X * A) ≤ ε*exp |t| * Rows.moveCost T := by
    apply (size_right _ _ _).trans
    apply mul_le_mul m _ (norm_nonneg _) (by positivity)
    dsimp [A]
    rw [Wave.slide_real]
    exact Rows.cut_norm D p q (by norm_num) t
  have y : size D (R * X) ≤ ε*exp |t| :=
    (size_left _ _ _).trans ((mul_le_of_le_one_left (size_nn _ _)
      ((D.rotate_norm _ _).trans_eq p)).trans m)
  have i : size D (D.rotate t (brack B P)) ≤ ε := (invariant D _ t).le.trans j
  have e : brack B R = D.rotate t (brack B P) + (X * A + X * (R-A) - R * X) := by
    rw [brack_apply,brack_apply,rotate_diff,Wave.rotate_prod,Wave.rotate_prod]
    dsimp [X,R]
    noncomm_ring
  change size D (brack B R) ≤ _
  rw [e]
  apply (size_add _ _ _).trans
  apply (add_le_add i ((size_sub _ _ _).trans
    (add_le_add ((size_add _ _ _).trans (add_le_add l f)) y))).trans
  unfold Rows.single
  have r := one_le_exp (abs_nonneg t)
  linarith only [le_mul_of_one_le_right o r,le_mul_of_one_le_right u r,
    mul_nonneg (mul_nonneg o (exp_nonneg |t|)) (Rows.moveCost_nonneg q)]

end Barrier
end Magnets
