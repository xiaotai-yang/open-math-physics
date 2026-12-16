import Gibbs.Trial.Filter
import Gibbs.Information.Upper

/-! # Changing a logarithmic denominator costs only the trace of the correction -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ChangeLevel
open Information Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

omit [DecidableEq μ] in
lemma scale (a : ℝ) (A B : Op μ) :
    pair ((a:ℂ) • A) B = a * pair A B := by
  rw [Skew.symm,Skew.symm A,pair,pair,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul]

lemma extra (p : D.PosDef) (g : 0 ≤ G) (m : X ≤ (a:ℂ) • D)
    (k : 0 ≤ a) :
    pair X (lg (D+G)-lg D) ≤ a * Envelope.mass G := by
  have h := sub_nonneg.mpr (logarithm_mono
    (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)) p (le_add_of_nonneg_right g))
  rw [Skew.symm]
  refine (mono_pair h m).trans ?_
  rw [Skew.symm,scale]
  exact mul_le_mul_of_nonneg_left (excess p g) k

theorem swap (p : D.PosDef) (q : A.PosDef) (g : 0 ≤ G) (h : A ≤ D+G)
    (z : 0 ≤ X) (m : X ≤ (a:ℂ) • D) (k : 0 ≤ a) :
    pair X (lg A - lg D) ≤ a * Envelope.mass G := by
  have i := logarithm_mono (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)) q h
  exact (mono_pair z (sub_le_sub_right i _)).trans (extra p g m k)


end Gibbs.ChangeLevel
