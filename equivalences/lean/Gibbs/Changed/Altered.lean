import Gibbs.Changed.Source
import Gibbs.Detector.Defect

/-! # Measure the changed Gibbs state in the original doubled algebra -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Changed
open Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Direct Remote Detector Parent
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op μ →⋆ₐ[ℂ] Op κ}
  {ρ σ : State μ} {A B P : Op μ} {Q : Op κ} {D : Energy μ} {H : Energy κ}
  {a b c C L u v r T : ℝ}
  {d R s n m : ℕ} {Λ I W S : Region d} {Z : Sample d} {J : ℝ} {F : Family d}

omit [Fintype ι] in
lemma sum_estimate (ρ : State μ) (W : Finset ι) (A : ι → Op μ)
    (l : ∀ x ∈ W, amp ρ (A x) ≤ C) :
    amp ρ (∑ x ∈ W, A x) ≤ W.card * C := by
  induction W using Finset.induction_on with
  | empty =>
    simpa only [sum_empty,card_empty,Nat.cast_zero,zero_mul,norm_zero]
      using Detector.bound ρ 0
  | @insert i W k ih =>
    rw [sum_insert k,card_insert_of_notMem k,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * C)]
    exact (Detector.add _ _ _).trans (add_le_add (l i (mem_insert_self _ _))
      (ih fun x y => l x (mem_insert_of_mem y)))

def altered (Z : Sample d) (E : Exterior Z.sites W) :=
  doubled (E.energy Z.energy).gibbs (leftOp Z.Space (Bath E.m))

lemma left (Z : Sample d) (E : Exterior Z.sites W) (A : Op Z.Space) :
    (altered Z E).mean (leftOp _ _ A) = E.value Z.energy A := by
  rw [altered,←RealForm.left.both_mean,left_test,both,tensor_test,map_one,
    ←left_test,purification_left]
  rfl

end Gibbs.Changed
