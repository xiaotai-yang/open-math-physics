import Gibbs.GramLine.Strip

/-! # Interpolation from the physical jump on one edge -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


open Complex.HadamardThreeLines

lemma midpoint {M : ℝ} (h : ∀ s, innerCost f Y s ≤ M) (t : ℝ) :
    innerCost f Y t ≤ √(cap t * innerCost f Y 0) * √(cap t * M) := by
  let z : ℂ := ((1/2:ℝ):ℂ)
  have hz : z.re = 1/2 := Complex.ofReal_re _
  have v : z ∈ verticalClosedStrip 0 1 := by
    change 0 ≤ z.re ∧ z.re ≤ 1
    norm_num [hz]
  have b (w : ℂ) (p : w ∈ verticalClosedStrip 0 1) :
      ‖path f Y t w‖ ≤ cap t * M :=
    (path_bound f Y t w p).trans (mul_le_mul_of_nonneg_left (h _) (cap_pos _).le)
  have bdd : BddAbove ((norm ∘ path f Y t) '' verticalClosedStrip 0 1) := by
    refine ⟨cap t * M,?_⟩
    rintro _ ⟨w,p,rfl⟩
    exact b w p
  have left (w : ℂ) (p : w ∈ Complex.re ⁻¹' {0}) :
      ‖path f Y t w‖ ≤ cap t * innerCost f Y 0 := by
    change w.re = 0 at p
    simpa only [p,mul_zero] using path_bound f Y t w
      (show 0 ≤ w.re ∧ w.re ≤ 1 by simp [p])
  have right (w : ℂ) (p : w ∈ Complex.re ⁻¹' {1}) : ‖path f Y t w‖ ≤ cap t * M := by
    change w.re = 1 at p
    exact b w (show 0 ≤ w.re ∧ w.re ≤ 1 by simp [p])
  have e : ((2*t:ℝ):ℂ)*z = t := by
    unfold z
    rw [←Complex.ofReal_mul]
    congr 1
    ring
  have q := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ v
    (path_diff f Y t).diffContOnCl bdd left right
  rw [path,e,hz,show (1:ℝ)-1/2=1/2 by norm_num,←sqrt_eq_rpow,←sqrt_eq_rpow] at q
  exact (lower _ _ _).trans q

end Gibbs.GramLine
