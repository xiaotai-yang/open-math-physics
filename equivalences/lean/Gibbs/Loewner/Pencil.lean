import Gibbs.Reference.Entropy
import Gibbs.CKG.IntegralGram
import Gibbs.Equilibrium.Logarithm

/-! # A positive matrix pencil over the unit interval -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


def line (X : Op μ) (t : ℝ) : Op μ := ((1-t:ℝ):ℂ) • (1 : Op μ) + (t:ℂ) • X
def resolvent (X : Op μ) (t : ℝ) := (line X t)⁻¹

lemma good (p : X.PosDef) (h : t ∈ Set.Icc (0:ℝ) 1) : (line X t).PosDef := by
  rcases h.2.eq_or_lt with e | l
  · simp [line,e,p]
  exact (CkgGap.posDef_smul_real PosDef.one (sub_pos.mpr l)).add_posSemidef
    (CkgGap.posSemidef_smul_nonneg p.posSemidef h.1)

lemma floor_pos (p : X.PosDef) (h : t ∈ Set.Icc (0:ℝ) 1) : (resolvent X t).PosDef :=
  (good p h).inv

lemma right (p : X.PosDef) (h : t ∈ Set.Icc (0:ℝ) 1) :
    line X t * resolvent X t = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (good p h).isUnit)

lemma left (p : X.PosDef) (h : t ∈ Set.Icc (0:ℝ) 1) :
    resolvent X t * line X t = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (good p h).isUnit)

lemma continuous (p : X.PosDef) :
    ContinuousOn (resolvent X) (Set.uIcc (0:ℝ) 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  intro t h
  have q := (isUnit_iff_isUnit_det _).mp (good p h).isUnit
  have m : ContinuousAt Ring.inverse (line X t).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ q.ne_zero
  exact ((continuousAt_matrix_inv _ m).comp
    (show ContinuousAt (line X) t by unfold line;fun_prop)).continuousWithinAt

end Gibbs.Loewner
