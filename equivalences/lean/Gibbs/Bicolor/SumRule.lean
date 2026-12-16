import Gibbs.Bicolor.Criterion
import Gibbs.Sheet.Diagonal

/-! # A matrix insertion grouped by the occupied syndrome -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
variable {Z : Code Λ} {p q c : ℝ} {H J E : Op (Bits Λ)} {F : Region d → Op (Bits Λ)}

def coded (Z : Code Λ) (H : Op (Bits Λ)) (p : ℝ) :=
  NormedSpace.exp (-H) = diagonal fun s => (p:ℂ) ^ (Z.read s).card

lemma cost_coded {K : ℝ} (h : H = diagonal (fun s => ((K * (Z.read s).card : ℝ) : ℂ))) :
    coded Z H (Real.exp (-K)) := by
  rw [coded,h,exp_diagonal_eq]
  congr 1
  funext s
  rw [← Complex.ofReal_pow,← Real.exp_nat_mul,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma coded.trace (h : coded Z H p) (M : Op (Bits Λ)) :
    (∑ D ∈ Z.cells.powerset, (p:ℂ)^D.card * view Z D M) * multiplicity Z =
    Matrix.trace (NormedSpace.exp (-H) * M) := by
  have n : (multiplicity Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (multiplicity_pos Z).ne'
  rw [h,Matrix.trace,sum_mul,← sum_fiberwise_of_maps_to (g := Z.read)
    (t := Z.cells.powerset) (fun s _ => mem_powerset.mpr (Z.sub s))]
  refine sum_congr rfl fun D _ => ?_
  rw [mul_assoc,view,avg,div_mul_cancel₀ _ n,tally,mul_sum]
  exact sum_congr rfl fun s i => by
    rw [Matrix.diag_apply,diagonal_mul,(mem_filter.mp i).2]

def weight (Z : Code Λ) (p : ℝ) (F : Region d → Op (Bits Λ)) (U : Flags d) :=
  (p : ℂ)^U.card * view Z (defects U) (F (mask U))

lemma join_weight (Z : Code Λ) (p : ℝ) (F : Region d → Op (Bits Λ)) (D S : Region d) :
    weight Z p F (join D S) = (p:ℂ)^S.card * ((p:ℂ)^D.card * view Z D (F S)) := by
  rw [weight,join_count,pick_left,pick_right,pow_add,mul_comm ((p:ℂ)^D.card),mul_assoc]

lemma coded.sum (h : coded Z H p) (F : Region d → Op (Bits Λ)) :
    Dilute.Z (weight Z p F) (flagset Z) * multiplicity Z =
      Matrix.trace (NormedSpace.exp (-H) * Dilute.Z (Mask.pay p F) Λ) := by
  rw [flagset,joint_sum,sum_comm,sum_mul,Dilute.Z,Finset.mul_sum,trace_sum]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [join_weight]
  rw [← mul_sum,mul_assoc,h.trace,Mask.pay,Matrix.mul_smul,trace_smul]
  erw [← Complex.coe_smul,smul_eq_mul,Complex.ofReal_pow]


end Gibbs.Bicolor
