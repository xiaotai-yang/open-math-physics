import Gibbs.Ordered.Transport

/-! # Ordered comparison for a general compression -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

def controlled (D : Energy μ) (F : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (δ : ℝ) :=
  ∀ s, |s| ≤ (1:ℝ)/4 → ∀ t,
    matHsNorm (F (D.rotate t (D.slide s A))) ≤ δ * exp (π * |t|)

lemma control_columns (X : Energy μ) {F : Op μ →ₗ[ℂ] Op μ} (h : controlled D F A δ) :
    weighted D.freq (columns X D F A) δ := by
  intro s hs t
  rw [column_tilt, coeff_norm]
  exact h s hs t

lemma back (X : Energy μ) (t : ℝ) (A : Op μ) : X.rotate t (X.rotate (-t) A) = A := by
  apply X.toBasis_injective
  ext i j : 1
  rw [Energy.rotate_coord,Energy.rotate_coord,←mul_assoc,←phase_add,add_neg_cancel]
  simp [phase]

lemma back_dist (X : Energy μ) (t : ℝ) (A B : Op μ) :
    matHsNorm (X.rotate t A - B) = matHsNorm (A - X.rotate (-t) B) := by
  rw [←hs_rotate (A := A-X.rotate (-t) B) X t]
  have h : X.rotate t (A-X.rotate (-t) B) = X.rotate t A - X.rotate t (X.rotate (-t) B) :=
    map_sub _ _ _
  rw [h,back]

def pairCost (X D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (t : ℝ) :=
  matHsNorm (A*X.power (1/2) - T A*X.power (1/2)) +
    matHsNorm (D.rotate t A*X.power (1/2) - X.rotate (-t) (A*X.power (1/2)))

theorem pair (h : 0 ≤ δ) (p : controlled D (defectL X D T) A δ)
    (q : controlled D (defectR X D T) A δ) (r : |t| ≤ 1) :
    pairCost X D T A t ≤ 6*price*δ := by
  have w : Errors X.freq D.freq (columns X D (attach X) A)
      (columns X D ((attach X).comp T) A) δ :=
    ⟨h,by rw [col_L]; exact control_columns X p,by rw [col_R]; exact control_columns X q⟩
  have m := w.comparison r
  rw [column_sum,column_sum,column_wave,coeff_dist,coeff_dist,back_dist] at m
  exact m

end Ordered
end Gibbs
