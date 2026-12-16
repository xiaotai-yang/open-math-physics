import Gibbs.Levels.Evaluation

/-! # The integral formula agrees with the spectral logarithm -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Levels
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}
variable {L : Energy μ} {P : Energy κ} {F : Matrix μ κ ℂ}


def identity (L : Energy μ) : Energy μ := ⟨L.U,L.unit,fun _ => 1⟩

lemma eye (L : Energy μ) : (identity L).mat = 1 := by
  rw [Energy.mat,identity]
  simp [Energy.U_mul_star]

lemma scalar (x : ℝ) : Loewner.slope x 1 * (x-1) = log x := by
  by_cases e : x=1
  · simp [e]
  rw [Loewner.slope,if_neg e,log_one,sub_zero,div_mul_cancel₀ _ (sub_ne_zero.mpr e)]

lemma logarithm (p : L.mat.PosDef) :
    L.toBasis (lg L.mat) = Matrix.diagonal (fun i => (log (L.E i):ℂ)) := by
  have q : (identity L).mat.PosDef := by rw [eye];exact PosDef.one
  ext i j : 1
  have e := coeff p q (L.mat-1) i j
  rw [eye] at e
  change L.toBasis (lg L.mat) i j = (Loewner.slope (L.E i) 1:ℂ) * L.toBasis (L.mat-1) i j at e
  rw [e,Energy.toBasis_sub,Energy.toBasis_mat,Energy.toBasis_one,Matrix.sub_apply]
  by_cases h : i=j
  · subst j
    rw [diagonal_apply_eq,diagonal_apply_eq,one_apply_eq]
    exact_mod_cast scalar (L.E i)
  simp [h]

lemma herm (p : X.PosDef) : (lg X).IsHermitian := by
  let L := Energy.ofHermitian X p.isHermitian
  have e : L.mat = X := Energy.ofHermitian_mat _ _
  have k : L.mat.PosDef := e.symm ▸ p
  apply L.toBasis_injective
  rw [Energy.toBasis_star,←e,logarithm k]
  ext i j : 1
  by_cases h : i=j
  · subst j; simp
  simp [h,Ne.symm h]

end Gibbs.Levels
