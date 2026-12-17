import Magnets.Planar.Threshold
import Magnets.Dilution.Combine

/-! # The explicit subcritical interval for the random-exchange model -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

theorem planar_uniform (h : 0 ≤ p) (t : p < 1/2) (a : 0 < A) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ log (volume 2 n) →
      chance p (axial (box 2 n)) (fun F => ∃ j, (∀ e, |j e| ≤ 1) ∧
        ¬Upper (squareSample n β F j) (stretch n C)) ≤ (volume 2 n)^(-A) :=
  square_uniform ⟨h,by linarith⟩
    (finite_criterion h (t.trans_le Planar.half_le_pc)) a β

theorem planar_random_upper (h : 0 ≤ p) (t : p < 1/2) (a : 0 < A) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ log (volume 2 n) →
      joint p (axial (box 2 n))
        (fun F j => ¬Upper (squareSample n β F j) (stretch n C)) ≤
        (volume 2 n)^(-A) :=
  square_upper h (t.trans_le Planar.half_le_pc) a β

theorem random_of_lower {B : ℝ} (b : 0 < B)
    (s : ∀ p : ℝ, 0 < p → p < 1/2 → ∀ β : ℝ, B ≤ β → SquareLower p β) :
    SubcriticalHeisenberg :=
  ⟨B,b,fun p h t β y => (s p h t β y).regime h.le (t.trans_le Planar.half_le_pc)⟩

end Magnets
