import Magnets.Four.Reduce

/-!
# Two evaluations suffice for the required four-point error

B bounds every correlation from the far site, while δ² bounds those
from the central site to the two cut endpoints. Testing at (δ, ±B)
retains a full factor B. There is no optimization over pulse size.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee

variable {H a b c d B δ : ℝ}

lemma absProduct {x y u v : ℝ} (p : |x| ≤ u) (q : |y| ≤ v) : |x*y| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul p q (abs_nonneg _) ((abs_nonneg _).trans p)

theorem CrossBound.adjacent (h : CrossBound H a b c d)
    (p : |a| ≤ δ^2) (q : |b| ≤ δ^2) (r : |c| ≤ B) (t : |d| ≤ B) :
    |H| ≤ 4*δ^2*B := by
  have f := abs_le.mp (absProduct p r)
  have g := abs_le.mp (absProduct q t)
  have k := abs_le.mp (absProduct p t)
  have l := abs_le.mp (absProduct q r)
  rw [abs_le]
  constructor <;> linarith only [f,g,k,l,h 1 1,h 1 (-1)]

theorem CrossBound.separated (h : CrossBound H a b c d)
    (v : 0 < δ) (w : δ ≤ 1) (u : 0 < B)
    (p : |a| ≤ B) (q : |b| ≤ δ^2) (r : |c| ≤ B) (t : |d| ≤ 1) :
    |H-a*d| ≤ 3*δ*B := by
  have f := abs_le.mp (absProduct (absProduct p r) (le_of_eq (abs_of_nonneg (sq_nonneg δ))))
  have g := abs_le.mp (absProduct (absProduct q t) (le_of_eq (abs_of_nonneg (sq_nonneg B))))
  have e : |b| ≤ δ := q.trans (by nlinarith)
  have k := abs_le.mp (absProduct (absProduct e r)
    (le_of_eq (abs_of_nonneg (mul_pos v u).le)))
  apply le_of_mul_le_mul_left _ (mul_pos v u)
  rw [← abs_of_pos (mul_pos v u),← abs_mul,abs_le,abs_of_pos (mul_pos v u)]
  constructor <;> linarith only [f,g,k,h δ B,h δ (-B)]

end Magnets.Lee
