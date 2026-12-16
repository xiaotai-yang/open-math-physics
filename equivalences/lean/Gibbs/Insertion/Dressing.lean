import Gibbs.Insertion.Series
import Gibbs.Rows.Strip

/-! # The commutator estimate in the interaction picture -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


variable {z : ℂ}

def run (P : Op μ) (z : ℂ) := Rows.exponential (z • brack P)

lemma sum_bound (L : Generator μ) (A : Op μ) (F : Op μ →L[ℂ] ℂ)
    (b : 0 ≤ K) (v : 0 ≤ M) (t : ‖z‖*K ≤ 1/2)
    (h : ∀ k : ℕ, ‖F ((L^k) A)‖ ≤ M*K^k*k.factorial) :
    ‖F (Rows.exponential (z • L) A)‖ ≤ M*2 := by
  have p := F.hasSum (exp_apply_hasSum (z • L) A)
  have g := hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  rw [show (2:ℝ) = (1-1/2)⁻¹ by norm_num]
  apply p.norm_le_of_bounded (g.mul_left M)
  intro k
  have w : 0 < (k.factorial:ℝ) := by positivity
  rw [smul_pow,ContinuousLinearMap.smul_apply,map_smul,map_smul,norm_smul,norm_smul,
    norm_inv,Complex.norm_natCast,norm_pow,inv_mul_le_iff₀ w]
  apply (mul_le_mul_of_nonneg_left (h k) (by positivity : 0 ≤ ‖z‖^k)).trans
  calc
    _ = k.factorial*(M*(‖z‖*K)^k) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t k) v) w.le

lemma Residual.run_bound (v : Residual Λ X V R J ε) (p : Detects (X ∪ Y) F M)
    (r : RangeOn Λ D R) (i : Incident Λ D J) (t : ‖z‖*speed d R J ≤ 1/2) :
    ‖F (run (total Λ D) z (total Λ V))‖ ≤
      M*multiplier d R*(ε*X.card+J*Y.card)*2 := by
  have a := v.globalRate
  have b := v.localRate
  have y := multiplier_pos d R
  have g := p.pos
  exact sum_bound _ _ _ (speed_nonneg _ _ a) (by positivity) t (v.series p r i)

end Gibbs.Insertion

