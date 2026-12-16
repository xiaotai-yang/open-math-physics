import Gibbs.Shift.Split

/-! # Changing noncommuting logarithmic levels by a single integral -/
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

lemma change_input (S G : Op μ) (T H : Op κ) :
    LogBound.sum (S+G) (T+H) - LogBound.sum S T = leftOp μ κ G + rightOp μ κ Hᵀ := by
  rw [LogBound.sum,LogBound.sum,transpose_add,map_add,map_add]
  abel

theorem level (p : (S+G).PosDef) (q : (T+H).PosDef) (s : S.PosSemidef)
    (c : T.PosSemidef) (u : (LogBound.sum S T).PosDef) (g : 0 ≤ G) (h : 0 ≤ H) (v : 0 ≤ b)
    (e : ∀ t ∈ Set.Ioo (0:ℝ) 1, gap t * ‖solve S T t Z‖ ≤ b) :
    matHsNorm (act (lg (LogBound.sum (S+G) (T+H)) - lg (LogBound.sum S T)) Z) ≤
      2*b*(√(Envelope.mass G)+√(Envelope.mass H)) := by
  have y := sum_pd p q.posSemidef
  rw [←Loewner.difference y u,change_input,Loewner.add y u,act_add,mul_add]
  exact (Ordered.hs_add _ _).trans
    (add_le_add (one_side p q u g (le_add_of_nonneg_left s.nonneg) v e)
      (other_side p q u h (le_add_of_nonneg_left c.nonneg) v e))

lemma half_sub (X Y : Op (μ × κ)) (Z : Matrix μ κ ℂ) :
    act (LogBound.half X-LogBound.half Y) Z =
      ((1/2:ℝ):ℂ) • act (lg X-lg Y) Z := by
  rw [LogBound.half,LogBound.half,←smul_sub]
  exact map_smul (applyTo Z) _ _

end Gibbs.Shift
