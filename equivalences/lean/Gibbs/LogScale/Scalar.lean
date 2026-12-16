import Gibbs.Start.Uniform

/-! # A scalar dilation shifts the logarithm by a multiple of the identity -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogScale
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def times (a : ℝ) (L : Energy μ) : Energy μ := ⟨L.U,L.unit,fun i => a*L.E i⟩

lemma times_mat (a : ℝ) (L : Energy μ) :
    (times a L).mat = (a:ℂ) • L.mat := by
  unfold times Energy.mat
  simp only [Complex.ofReal_mul]
  rw [←Matrix.smul_mul,←Matrix.mul_smul,←Matrix.diagonal_smul]
  rfl

lemma shift {L : Energy μ} (p : L.mat.PosDef) (s : 0 < a) :
    lg ((a:ℂ) • L.mat)-lg L.mat = (log a:ℂ) • (1:Op μ) := by
  have q := posDef_smul_real p s
  rw [←times_mat] at q
  have t := Levels.logarithm q
  change L.toBasis _ = _ at t
  apply L.toBasis_injective
  rw [←times_mat,Energy.toBasis_sub,t,Levels.logarithm p,Energy.toBasis_smul,Energy.toBasis_one]
  ext i j : 1
  by_cases h : i=j
  · subst j
    simp [times,Real.log_mul s.ne' (Levels.real_pos p i).ne']
  simp [h]

theorem scaled (p : D.PosDef) (s : 0 < a) :
    lg ((a:ℂ) • D)-lg D = (log a:ℂ) • (1:Op μ) := by
  let L := Energy.ofHermitian D p.isHermitian
  have e : L.mat = D := Energy.ofHermitian_mat _ _
  rw [←e]
  exact shift (e.symm ▸ p) s

end Gibbs.LogScale
