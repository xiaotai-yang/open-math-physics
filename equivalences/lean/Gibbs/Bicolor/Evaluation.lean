import Gibbs.Bicolor.Discount
import Gibbs.Bicolor.Average

/-! # Identifying Gibbs means for independent mask and defect activities -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}
open Marked Mask
variable {D W : Interaction d} {g : ℝ}
lemma masked_eval (a : Base Λ D k g) (h : coded Z (total Λ D) p)
    (e : Expansion Λ D W k (p*(c*c)) F) (v : HermitianOn Λ W) (Q : Op (Bits Λ)) :
    Dilute.Z (read Z p (pay c (columns (total Λ D) F)) Q) (flagset Z) * multiplicity Z =
    ((1+p*(c*c))^Λ.card : ℝ) • trace (NormedSpace.exp (-(total Λ D + total Λ W)) * Q) := by
  rw [read,h.sum,paid_probe,shadow_trace a.herm.total (e.pos v),e.formula]
  erw [Matrix.mul_smul,trace_smul,recover]
  rfl

lemma masked_named (a : Base Λ D k g) (h : coded Z (total Λ D) p)
    (e : Expansion Λ D W k (p*(c*c)) F) (v : HermitianOn Λ W)
    (T : Energy (Bits Λ)) (b : T.mat = total Λ D + total Λ W) (Q : Op (Bits Λ)) :
    Dilute.Z (read Z p (pay c (columns (total Λ D) F)) Q) (flagset Z) =
      T.gibbs.mean Q * Dilute.Z (read Z p (pay c (columns (total Λ D) F)) 1) (flagset Z) := by
  have n : (multiplicity Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplicity_pos Z).ne'
  apply mul_right_cancel₀ n
  rw [mul_assoc (T.gibbs.mean Q),masked_eval a h e v,masked_eval a h e v,← b,← T.boltzmann,
    Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,Matrix.mul_one]
  rw [T.gibbs.trace_mat,smul_eq_mul,smul_eq_mul,mul_one,State.mean,
    mul_comm (T.Z : ℂ),mul_smul_comm]

lemma masked_means (a : Base Λ D k g) (n : 0 < p) (h : coded Z (total Λ D) p)
    (e : Expansion Λ D W k (p*(c*c)) F) (v : HermitianOn Λ W)
    (T : Energy (Bits Λ)) (b : T.mat = total Λ D + total Λ W) (Q : Op (Bits Λ)) :
    Dilute.Z (read Z p (pay c (columns (total Λ D) F)) Q) (flagset Z) =
      T.gibbs.mean Q * ((Dilute.Z (mass Z p (pay c (columns (total Λ D) F))) (flagset Z) : ℝ) : ℂ) := by
  rw [masked_named a h e v T b Q,← Z_cx,cx_mass Z n]

end Gibbs.Bicolor
