import Gibbs.GramLine.Bulk

/-! # A dimension-free bound on every real slice -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


open Parent
variable [DecidableEq μ] {D : Energy μ} {P X : Op μ} {r : ℝ}
  {ρ : State (μ × μ)}

def ceiling (r : ℝ) := 2*front r * ∫ u, envelopeR r u

lemma ceiling_nonneg (r : ℝ) : 0 ≤ ceiling r :=
  mul_nonneg (mul_nonneg zero_le_two (front_pos _).le) (integral_nonneg (envelopeR_nonneg _))

lemma env_le (h : 0 < r) (u : ℝ) : envelopeR r u ≤ 2*front r := by
  have e (x : ℝ) : tail r x ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [e u, e (u+1)]) (front_pos _).le

lemma uniform (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (t : ℝ) :
    ‖bulk D.freq (channel D P) t‖ ≤ ceiling r := by
  rw [bulk, ceiling,←integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono (block_int _ _ _).norm ((envelopeR_int p).const_mul _) fun u => ?_
  rw [block]
  apply (norm_mul_le _ _).trans
  rw [l2_opNorm_conjTranspose]
  have m := a.row_bound p h t u
  exact mul_le_mul (m.trans (env_le p _)) m (norm_nonneg _)
    (mul_nonneg zero_le_two (front_pos _).le)

lemma bounded (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian)
    (v : Recovery.VectorState (idOp μ) (idOp μ) X ρ) (t : ℝ) :
    innerCost D.freq (modes D P X) t ≤ ceiling r := by
  rw [←bulk_mean D P v]
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((ρ.mean_bound _).trans (uniform a p h t)))

end Gibbs.GramLine
