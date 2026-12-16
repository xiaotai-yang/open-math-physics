import Gibbs.Ordered.Columns

/-! # Move the two half-powers through different eigenbases -/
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

def attach (X : Energy μ) := LinearMap.mulRight ℂ (X.power (1/2))
def shift (D : Energy μ) := (LinearMap.mulRight ℂ (D.power (-(1/2)))).comp
  (LinearMap.mulLeft ℂ (D.power (1/2)))

def shifted (X D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) :=
  (LinearMap.mulLeft ℂ (X.power (1/2))).comp (T.comp (shift D))

lemma shift_piece (D : Energy μ) (j : μ × μ) (A : Op μ) :
    shift D (D.piece j A) = stretch (D.freq j) • D.piece j A := by
  simp only [shift,LinearMap.comp_apply,LinearMap.mulRight_apply,LinearMap.mulLeft_apply,
    Energy.power_piece,stretch,one_div,inv_mul_eq_div]

lemma attach_coord (X : Energy μ) (A : Op μ) (i : μ × μ) :
    coeff X (X.power (1/2)*A) i = stretch (X.freq i) * coeff X (attach X A) i := by
  simp only [coeff,attach,LinearMap.mulRight_apply,Energy.toBasis_mul,Energy.power,
    Energy.to_from,diagonal_mul,mul_diagonal,stretch,Energy.freq]
  rw [mul_left_comm,←Complex.ofReal_mul,←Real.exp_add]
  ring_nf

lemma shifted_coord (X D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (i j : μ × μ) :
    columns X D (shifted X D T) A j i =
      stretch (X.freq i + D.freq j) * columns X D ((attach X).comp T) A j i := by
  simp only [columns,shifted,LinearMap.comp_apply,LinearMap.mulLeft_apply,shift_piece,
    map_smul]
  have h := attach_coord X (T (D.piece j A)) i
  rw [coeff] at h
  rw [coeff,Energy.toBasis_smul,Matrix.smul_apply,smul_eq_mul,h]
  rw [show stretch (X.freq i + D.freq j) = stretch (X.freq i) * stretch (D.freq j)
    by rw [stretch,stretch,stretch,add_div,Real.exp_add,Complex.ofReal_mul]]
  ring

def defectL (X D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) :=
  attach X - shifted X D T
def defectR (X D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) :=
  shifted X D LinearMap.id - (attach X).comp T

lemma col_sub (X D : Energy μ) (S T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (i j : μ × μ) :
    columns X D (S-T) A j i = columns X D S A j i - columns X D T A j i := by
  rw [columns,LinearMap.sub_apply,coeff,Energy.toBasis_sub]
  rfl

lemma col_L (X D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    combine left X.freq D.freq (columns X D (attach X) A)
      (columns X D ((attach X).comp T) A) = columns X D (defectL X D T) A := by
  funext j i
  rw [defectL,col_sub,shifted_coord]
  rfl

lemma col_R (X D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    combine right X.freq D.freq (columns X D (attach X) A)
      (columns X D ((attach X).comp T) A) = columns X D (defectR X D T) A := by
  funext j i
  rw [defectR,col_sub,shifted_coord]
  rfl

end Ordered
end Gibbs
