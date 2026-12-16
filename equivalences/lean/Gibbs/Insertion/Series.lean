import Gibbs.Insertion.Balance

/-! # A geometric majorant for the dressed residual -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


def multiplier (d R : ℕ) := exp (3*vol d R)

def speed (d R : ℕ) (J : ℝ) :=
  multiplier d R * Ordered.scale d R J * (2*exp (2*(R:ℝ)*d))

lemma multiplier_pos (d R : ℕ) : 0 < multiplier d R := exp_pos _

lemma speed_nonneg (d R : ℕ) (j : 0 ≤ J) : 0 ≤ speed d R J :=
  mul_nonneg (mul_nonneg (multiplier_pos _ _).le (Ordered.scale_nonneg _ _ j)) (by positivity)

lemma scales (d R k : ℕ) (J : ℝ) :
    growth d R k J * (2*exp (2*(R:ℝ)*d))^k =
      multiplier d R * speed d R J^k * k.factorial := by
  unfold growth speed multiplier
  rw [Nat.cast_add,Nat.cast_one,show 3*(1+(k:ℝ))*vol d R =
    3*vol d R + k*(3*vol d R) by ring,exp_add,exp_nat_mul,mul_pow,mul_pow]
  ring

lemma Detects.sum (q : Detects S F M) (r : RangeOn Λ D R)
    (i : Incident Λ D J) (j : 0 ≤ J) (v : RangeOn Λ V R) (k : ℕ) :
    ‖F ((brack (total Λ D)^k) (total Λ V))‖ ≤ M * growth d R k J * mass Λ V (hood Λ S (k*R)) := by
  rw [show total Λ V = ∑ Z ∈ supports Λ, term Λ V Z from rfl,map_sum,map_sum,mass,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun _ z => q.term_bound r i j v z k

lemma Residual.series (v : Residual Λ X V R J ε) (p : Detects (X ∪ Y) F M)
    (r : RangeOn Λ D R) (i : Incident Λ D J) (k : ℕ) :
    ‖F ((brack (total Λ D)^k) (total Λ V))‖ ≤
      M * multiplier d R * (ε*X.card+J*Y.card) * speed d R J^k * k.factorial := by
  apply (p.sum r i v.globalRate v.range k).trans
  apply (mul_le_mul_of_nonneg_left (v.mass_bound Y k)
    (mul_nonneg p.pos (growth_nonneg d R k v.globalRate))).trans
  rw [← mul_assoc, mul_assoc M, scales]
  exact le_of_eq (by ring)

end Gibbs.Insertion

