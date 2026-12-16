import Gibbs.LocalAverage.Block
import Gibbs.SpatialGradient.Average

/-! # Only overlapping probes can contribute to a commutator -/
noncomputable section
open Finset Real Filter
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalAverage
open CkgGap Rotation Detector Response
variable {d r s t w n : ℕ} {Λ I S Q T : Region d} {x y z : Site d}
  {f g : Site d → ℝ} {a b c ε : ℝ}
variable {μ : Type} [Fintype μ] [DecidableEq μ] {H : Sample d} {η : ℝ}
  {F : Site d → Op H.Space} {ρ : State μ}

lemma nested (Λ : Region d) (m : y ∈ ball x r) (h : r+s ≤ t) :
    patch Λ s y ⊆ patch Λ t x := by
  intro z i
  obtain ⟨l,j⟩ := near_patch.mp i
  exact near_patch.mpr ⟨l, ((mem_ball.mp m).trans j).mono h⟩

lemma Probe.locality (p : Probe H s η F) (x : Site d) (h : r+s ≤ t) :
    Supported (patch H.sites t x) (block r F x) := by
  have a (y) (m : y ∈ ball x r) : Supported (patch H.sites t x) (F y) :=
    (p.support y).weaken (nested _ m h)
  intro i j
  exact ⟨(Commute.sum_left _ _ _ fun y m => (a y m i j).1).smul_left _,
    (Commute.sum_left _ _ _ fun y m => (a y m i j).2).smul_left _⟩

lemma Probe.far (p : Probe H s η F) (m : y ∉ ball z (s+s)) :
    brack (F y) (F z) = 0 := by
  apply Insertion.brack_zero hood_sub (p.support z) (p.support y)
  refine disjoint_left.mpr fun x h i => m ?_
  exact mem_ball.mpr ((near_patch.mp h).2.trans (near_patch.mp i).2.symm)

lemma Probe.overlap (p : Probe H s η F) (r : ℕ) (x z : Site d) :
    ‖brack (block r F x) (F z)‖ ≤ (2*vol d (s+s))/vol d r := by
  rw [left]
  apply (norm_block _ _ _).trans
  apply div_le_div_of_nonneg_right _ (vol_pos _ _).le
  calc
    _ ≤ ∑ y ∈ ball x r, if y ∈ ball z (s+s) then (2:ℝ) else 0 := by
      refine sum_le_sum fun y _ => ?_
      split
      · exact (SpatialGradient.simple (p.small y) _).trans
          (mul_le_of_le_one_right zero_le_two (p.small z))
      · next h => rw [p.far h,norm_zero]
    _ ≤ _ := by
      rw [←sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
        (card_le_card inter_subset_right)).trans_eq (volume _ _)) zero_le_two

lemma Probe.cross (p : Probe H s η F) (r t : ℕ) (x y : Site d) :
    ‖brack (block r F x) (block t F y)‖ ≤ (2*vol d (s+s))/vol d r := by
  rw [right]
  exact (norm_block _ _ _).trans (LocalAverage.bound fun z _ => p.overlap _ _ z)

end Gibbs.LocalAverage
