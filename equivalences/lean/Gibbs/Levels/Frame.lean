import Gibbs.Loewner.Metric
import Gibbs.Hamiltonian.Evolution

/-! # Two spectral frames for a rectangular matrix -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Levels
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}
variable {L : Energy μ} {P : Energy κ} {F : Matrix μ κ ℂ}


def read (L : Energy μ) (P : Energy κ) (F : Matrix μ κ ℂ) := L.Uᴴ * F * P.U
def put (L : Energy μ) (P : Energy κ) (F : Matrix μ κ ℂ) := L.U * F * P.Uᴴ

lemma unframe (L : Energy μ) (P : Energy κ) (F : Matrix μ κ ℂ) : put L P (read L P F) = F := by
  simp only [read,put,←Matrix.mul_assoc,Energy.U_mul_star,Matrix.one_mul]
  rw [Matrix.mul_assoc,Energy.U_mul_star,Matrix.mul_one]

lemma frame (L : Energy μ) (P : Energy κ) (F : Matrix μ κ ℂ) : read L P (put L P F) = F := by
  simp only [read,put,←Matrix.mul_assoc,Energy.star_mul_U,Matrix.one_mul]
  rw [Matrix.mul_assoc,Energy.star_mul_U,Matrix.mul_one]

lemma injective (L : Energy μ) (P : Energy κ) : Function.Injective (read L P) :=
  Function.LeftInverse.injective (unframe L P)

lemma sides (L : Energy μ) (P : Energy κ) (A : Op μ) (F : Matrix μ κ ℂ) (Z : Op κ) :
    read L P (A * F * Z) = L.toBasis A * read L P F * P.toBasis Z := by
  simp only [read,Energy.toBasis,←Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ L.U L.Uᴴ,Energy.U_mul_star,Matrix.mul_one,
    Matrix.mul_assoc _ P.U P.Uᴴ,Energy.U_mul_star,Matrix.mul_one]

lemma real_pos (p : L.mat.PosDef) (i : μ) : 0 < L.E i := by
  have j : Function.Injective L.U.mulVec := by
    have h : Function.LeftInverse L.Uᴴ.mulVec L.U.mulVec := fun v => by
      rw [mulVec_mulVec,Energy.star_mul_U,one_mulVec]
    exact h.injective
  have u : (L.toBasis L.mat).PosDef := p.conjTranspose_mul_mul_same j
  rw [Energy.toBasis_mat] at u
  have g := posDef_diagonal_iff.mp u i
  exact_mod_cast g

end Gibbs.Levels
