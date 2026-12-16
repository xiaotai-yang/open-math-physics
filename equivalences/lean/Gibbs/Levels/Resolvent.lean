import Gibbs.Levels.Frame

/-! # Resolvents in a spectral frame -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Levels
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}
variable {L : Energy μ} {P : Energy κ} {F : Matrix μ κ ℂ}


lemma pencil (L : Energy μ) (t : ℝ) :
    L.toBasis (line L.mat t) = Matrix.diagonal (fun i => (mix (L.E i) t:ℂ)) := by
  rw [line,Energy.toBasis_add,Energy.toBasis_smul,Energy.toBasis_smul,
    Energy.toBasis_one,Energy.toBasis_mat]
  ext i j : 1
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [mix]
  simp [h]

lemma inverse (p : L.mat.PosDef) (h : t ∈ Set.Icc (0:ℝ) 1) :
    L.toBasis (Loewner.resolvent L.mat t) = Matrix.diagonal (fun i => (↑((mix (L.E i) t)⁻¹):ℂ)) := by
  have e := congrArg L.toBasis (right p h)
  rw [Energy.toBasis_mul,Energy.toBasis_one,pencil] at e
  ext i j : 1
  have k := congrArg (fun X : Op μ => X i j) e
  dsimp only at k
  rw [diagonal_mul] at k
  have g : (mix (L.E i) t:ℂ) ≠ 0 := by exact_mod_cast (mix_pos (real_pos p i) h).ne'
  apply mul_left_cancel₀ g
  rw [k]
  by_cases l : i = j
  · subst j
    simp [g]
  simp [l]

lemma entry_formula (p : L.mat.PosDef) (q : P.mat.PosDef)
    (F : Matrix μ κ ℂ) (i : μ) (j : κ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    read L P (integrand L.mat P.mat F t) i j =
      (↑((mix (L.E i) t)⁻¹ * (mix (P.E j) t)⁻¹):ℂ) * read L P F i j := by
  rw [integrand,sides,inverse p h,inverse q h,mul_diagonal,diagonal_mul,
    Complex.ofReal_mul,mul_right_comm]

end Gibbs.Levels
