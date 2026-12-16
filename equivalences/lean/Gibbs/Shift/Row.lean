import Gibbs.Shift.Lower

/-! # The new eigenvalue controls one row of the integrand -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

omit [DecidableEq κ] in
lemma probe_sides (L : Energy μ) (i : μ) (T : Op κ) (t : ℝ) (Z : Matrix μ κ ℂ) :
    probe L i * sides L.mat T t Z =
      (mix (L.E i) t:ℂ) • (probe L i * Z) + (t:ℂ) • (probe L i * Z * T) := by
  rw [sides,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_add,
    ←Matrix.mul_assoc,eigen,Matrix.smul_mul,←Matrix.mul_assoc,smul_add,smul_smul,
    ←add_assoc,←add_smul,mix,Complex.ofReal_add,Complex.ofReal_mul]

lemma row (p : L.mat.PosDef) (k : T.PosSemidef) (z : t ∈ Set.Ioo (0:ℝ) 1)
    (h : gap t * ‖W‖ ≤ b) (G : Op μ) (i : μ) :
    gap t * (mix (L.E i) t * ‖probe L i * solve L.mat T t (G*W)‖) ≤
      ‖probe L i * G‖ * b := by
  have y := Set.Ioo_subset_Icc_self z
  have l := lower k (mix_pos (Levels.real_pos p i) y).le z.1.le
    (probe L i * solve L.mat T t (G*W))
  rw [←probe_sides,solves (sum_pd p k) y,←Matrix.mul_assoc] at l
  apply (mul_le_mul_of_nonneg_left (l.trans (opNorm_mul_le _ _)) (gap_pos z).le).trans
  change gap t * (‖probe L i * G‖*‖W‖) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end Gibbs.Shift
