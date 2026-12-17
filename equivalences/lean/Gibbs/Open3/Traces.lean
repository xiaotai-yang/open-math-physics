import Gibbs.Open3.MaskLocal
import Gibbs.Bicolor.Evaluation
import Gibbs.Bicolor.Partition

/-! # Converting the finite weighted spin sums to traces -/
noncomputable section
open Finset Matrix Gibbs.Dilute Gibbs.Bicolor Gibbs.Mask Gibbs.Marked
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Open3
variable {d k n : ℕ} {Λ X Y A B : Region d} {s t : Bits Λ}
  {V D : Interaction d} {p q b J : ℝ} {w : ℂ} {M N : Op (Bits Λ)}
  {F G : Region d → Op (Bits Λ)} {v : Bits Λ → ℂ} {box : Region d → Region d}

def measured (p : ℝ) (F : Region d → Op (Bits Λ)) (A : Region d) (s : Bits Λ) :=
  pay p F A s s

def weighted (v : Bits Λ → ℂ) (p : ℝ) (F : Region d → Op (Bits Λ)) :=
  ∑ s, ∑ A ∈ Λ.powerset, Complex.exp (-v s) * measured p F A s

def multiplier (Λ : Region d) (p : ℝ) : ℂ := ((1+p)^Λ.card : ℝ)

lemma multiplier_ne (Λ : Region d) (h : 0 < p) : multiplier Λ p ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

lemma measured_eq (p : ℝ) (F : Region d → Op (Bits Λ)) (A : Region d) (s : Bits Λ) :
    measured p F A s = (p:ℂ)^A.card * F A s s := by
  erw [measured,pay,Matrix.smul_apply,← Complex.coe_smul,smul_eq_mul,Complex.ofReal_pow]

lemma weighted_eq (h : M = diagonal v) (p : ℝ) (F : Region d → Op (Bits Λ)) :
    weighted v p F = trace (NormedSpace.exp (-M) * Dilute.Z (pay p F) Λ) := by
  rw [h,exp_diagonal_eq,trace,weighted,Dilute.Z]
  apply sum_congr rfl
  intro s _
  simp only [diag_apply,diagonal_mul,Matrix.sum_apply,mul_sum,measured]

lemma Masked.evaluate (a : Masked Λ D V k p F) (h : total Λ D = diagonal v) :
    weighted v p F = multiplier Λ p * partition (total Λ D + total Λ V) := by
  rw [weighted_eq h,a.formula]
  erw [Matrix.mul_smul,trace_smul,cancel_trace,← Complex.coe_smul,smul_eq_mul]
  rfl

theorem measured_probe (a : Base Λ D k J) (h : total Λ D = diagonal v)
    (e : Expansion Λ D V k (p*(b*b)) F) (u : HermitianOn Λ V) (M : Op (Bits Λ)) :
    weighted v p (probe (pay b (columns (total Λ D) F)) M) =
      ((1+p*(b*b))^Λ.card : ℝ) • trace (NormedSpace.exp (-(total Λ D + total Λ V)) * M) := by
  rw [weighted_eq h,paid_probe,shadow_trace a.herm.total (e.pos u),e.formula]
  erw [Matrix.mul_smul,trace_smul,recover]
  rfl

theorem measured_mean (a : Base Λ D k J) (h : total Λ D = diagonal v)
    (e : Expansion Λ D V k (p*(b*b)) F) (u : HermitianOn Λ V)
    (T : Energy (Bits Λ)) (z : T.mat = total Λ D + total Λ V) (M : Op (Bits Λ)) :
    weighted v p (probe (pay b (columns (total Λ D) F)) M) =
      T.gibbs.mean M * weighted v p (probe (pay b (columns (total Λ D) F)) 1) := by
  rw [measured_probe a h e u,measured_probe a h e u,← z,← T.boltzmann,
    Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,Matrix.mul_one]
  rw [T.gibbs.trace_mat,smul_eq_mul,smul_eq_mul,mul_one,State.mean,
    mul_comm (T.Z : ℂ),mul_smul_comm]

end Gibbs.Open3
