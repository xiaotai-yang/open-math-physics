import Gibbs.Shift.Charge

/-! # The inverse in the row estimate exactly cancels the spectral weight -/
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

lemma weighted (p : L.mat.PosDef) (k : 0 ≤ G) (u : G ≤ L.mat) :
    ∑ i, (L.E i)⁻¹ * ‖probe L i * G‖ ^ 2 ≤ Envelope.mass G := by
  have z := Envelope.nonneg (sub_nonneg.mpr (compressed p k u))
  rw [Envelope.sub,sub_nonneg] at z
  refine le_trans (le_of_eq ?_) z
  have v : trace (G*L.mat⁻¹*G) = trace (L.mat⁻¹*(G*Gᴴ)) := by
    rw [(Matrix.nonneg_iff_posSemidef.mp k).isHermitian.eq,Matrix.mul_assoc,
      trace_mul_comm G,Matrix.mul_assoc]
  rw [Envelope.mass,v,←L.trace_toBasis,Energy.toBasis_mul,inverse p,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [norm_row,diag_apply,diagonal_mul,Complex.re_ofReal_mul]

lemma combine (p : L.mat.PosDef) (k : 0 ≤ G) (u : G ≤ L.mat) (y : 0 ≤ b)
    (e : ∀ i, ‖probe L i * Z‖ ≤ (‖probe L i * G‖ * b) * (2 / √(L.E i))) :
    matHsNorm Z ≤ 2*b*√(Envelope.mass G) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Envelope.nonneg k),←rows L]
  apply le_trans _ (mul_le_mul_of_nonneg_left (weighted p k u) (sq_nonneg (2*b)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (e i) 2).trans_eq ?_
  rw [mul_pow,div_pow,sq_sqrt (Levels.real_pos p i).le,div_eq_mul_inv]
  ring

end Gibbs.Shift
