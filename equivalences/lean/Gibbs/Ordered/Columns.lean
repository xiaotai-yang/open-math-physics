import Gibbs.Ordered.Hilbert

/-! # The two ordered spectral resolutions -/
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

def columns (X D : Energy μ) (F : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (j : μ × μ) :=
  coeff X (F (D.piece j A))

variable (X D) (F : Op μ →ₗ[ℂ] Op μ) (A)

lemma column_sum :
    (fun i => ∑ j, columns X D F A j i) = coeff X (F A) := by
  funext i
  unfold columns coeff
  rw [←Matrix.sum_apply,←Energy.toBasis_sum,←map_sum,D.pieces]

lemma column_time (t : ℝ) :
    signal D.freq (columns X D F A) t = coeff X (F (D.rotate t A)) := by
  funext i
  have h := congrArg (fun B => coeff X (F (D.rotate t B)) i) (D.pieces A)
  dsimp only at h
  rw [←h,D.rotate_sum,map_sum,coeff,Energy.toBasis_sum,Matrix.sum_apply]
  simp only [signal,columns,coeff,Energy.rotate_piece,map_smul,Energy.toBasis_smul,
    Matrix.smul_apply,smul_eq_mul]

lemma column_tilt (s t : ℝ) :
    signal D.freq (tiltModes D.freq (columns X D F A) s) t =
      coeff X (F (D.rotate t (D.slide s A))) := by
  funext i
  have h := congrArg (fun B => coeff X (F (D.rotate t (D.slide s B))) i) (D.pieces A)
  dsimp only at h
  rw [←h,D.slide_sum,D.rotate_sum,map_sum,coeff,Energy.toBasis_sum,Matrix.sum_apply]
  simp only [signal,tiltModes,columns,coeff,Energy.slide,Energy.power_piece,
    Energy.rotate_scalar,Energy.rotate_piece,map_smul,Energy.toBasis_smul,
    Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma column_wave (t : ℝ) :
    wave X.freq D.freq (columns X D F A) t =
      cart (coeff X (X.rotate t (F (D.rotate t A)))) := by
  rw [wave_at, column_time]
  congr 1
  funext i
  rw [coeff,coeff,Energy.rotate_coord]
  rfl

lemma hs_rotate (t : ℝ) : matHsNorm (X.rotate t A) = matHsNorm A := by
  rw [←coeff_norm X,←coeff_norm X A]
  apply cart_eq
  intro i
  rw [coeff,coeff,Energy.rotate_coord,norm_mul,phase_norm,one_mul]

end Ordered
end Gibbs
