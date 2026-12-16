import Gibbs.Shift.Square

/-! # Uniform control of the resolvent on one factored input -/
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

def gap (t : ℝ) := 2 * √t * √(1-t)

lemma gap_pos (h : t ∈ Set.Ioo (0:ℝ) 1) : 0 < gap t := by
  have p := h.1
  have q := sub_pos.mpr h.2
  unfold gap
  positivity

lemma gap_sq (h : t ∈ Set.Ioo (0:ℝ) 1) : gap t ^ 2 = 2*t*(2*(1-t)) := by
  rw [gap,mul_pow,mul_pow,sq_sqrt h.1.le,sq_sqrt (sub_nonneg.mpr h.2.le)]
  ring

lemma factored (p : S.PosSemidef) (h : t ∈ Set.Ioo (0:ℝ) 1)
    (w : sides S (Yᴴ*Y) t W = A*Y) : gap t * ‖W‖ ≤ ‖A‖ := by
  apply action_bound p (gap_pos h) (b := 2*t*t) (by nlinarith [sq_nonneg t])
  rw [←sub_nonneg,gap_sq h]
  have z := (posSemidef_self_mul_conjTranspose (A-((2*t:ℝ):ℂ) • (W*Yᴴ))).nonneg
  rw [expand_square,←w,polarized p.isHermitian (posSemidef_conjTranspose_mul_self Y).isHermitian,
    smul_add,smul_add,smul_smul,smul_smul,smul_smul,←Complex.ofReal_mul,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,←sq] at z
  exact z.trans_eq (by abel)

end Gibbs.Shift
