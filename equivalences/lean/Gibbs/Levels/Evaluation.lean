import Gibbs.Levels.Resolvent

/-! # The two-denominator logarithmic multiplier -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Levels
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}
variable {L : Energy μ} {P : Energy κ} {F : Matrix μ κ ℂ}


def element (L : Energy μ) (P : Energy κ) (i : μ) (j : κ) :
    Matrix μ κ ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => read L P A i j
      map_add' := fun A B => by rw [read,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]; rfl
      map_smul' := fun v A => by rw [read,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply]; rfl }

theorem coeff (p : L.mat.PosDef) (q : P.mat.PosDef) (F : Matrix μ κ ℂ) (i : μ) (j : κ) :
    read L P (K L.mat P.mat F) i j =
      (Loewner.slope (L.E i) (P.E j):ℂ) * read L P F i j := by
  rw [K,←Loewner.coeff (real_pos p i) (real_pos q j),←intervalIntegral.integral_ofReal]
  erw [←intervalIntegral.integral_mul_const (read L P F i j)
      (fun t : ℝ => (↑((mix (L.E i) t)⁻¹ * (mix (P.E j) t)⁻¹):ℂ))]
  refine ((element L P i j).intervalIntegral_comp_comm (finite p q F)).symm.trans ?_
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun _ h => entry_formula p q F i j h

theorem radial (p : L.mat.PosDef) : K L.mat L.mat L.mat = 1 := by
  apply L.toBasis_injective
  ext i j : 1
  have e := coeff p p L.mat i j
  change L.toBasis (K L.mat L.mat L.mat) i j = _ * L.toBasis L.mat i j at e
  rw [e,Energy.toBasis_mat,Energy.toBasis_one]
  by_cases h : i=j
  · subst j
    have a : (L.E i:ℂ) ≠ 0 := by exact_mod_cast (real_pos p i).ne'
    simp [Loewner.slope,a]
  simp [h]

theorem normalize (p : X.PosDef) : K X X X = 1 := by
  let L := Energy.ofHermitian X p.isHermitian
  have e : L.mat = X := Energy.ofHermitian_mat _ _
  rw [←e]
  exact radial (e.symm ▸ p)

end Gibbs.Levels
