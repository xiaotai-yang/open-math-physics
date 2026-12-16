import Gibbs.Axes.Recover
import Gibbs.FinitePatch.Choice

/-! # The unweighted filter is uniformly local at every frequency -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Direct Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}

lemma origin (D : Energy μ) (P : Op μ) : D.rotate 0 P = P := by
  apply D.toBasis_injective
  ext i j : 1
  simp [Energy.rotate_coord,phase]

lemma unfiltered (k : Orbit f D P G Q b) : ‖f P-Q‖ ≤ b := by
  simpa only [origin,abs_zero,exp_zero,mul_one] using k 0

lemma uniform (k : Orbit f D P G Q b) (h : 0 ≤ b) (u : ℝ) :
    ‖f (band D P u)-band G Q u‖ ≤ Parent.multiplier * b := by
  have l (s : ℝ) : ‖f (integrandBand D P u s)-integrandBand G Q u s‖ ≤ b * gauss s := by
    simpa only [Parent.path,origin,abs_zero,exp_zero,mul_one] using k.path_close h 0 u s
  rw [band_formula,band_formula,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg base_pos.le]
  refine (mul_le_mul_of_nonneg_left (compare_integrals f (band_int D P u) (band_int G Q u)
    gauss_int l) base_pos.le).trans_eq ?_
  unfold Parent.multiplier
  ring

end Gibbs.Trim
