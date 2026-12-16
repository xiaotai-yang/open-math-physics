import Gibbs.Reach.Uniform
import Gibbs.Weight.Volume

/-! # Two bounds for a bracket -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DecaySpace
open Alignment Double CKG Register Direct Sandwich Weight Reach
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {A B : Op (G.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma sub (h : Tiny G x p a A) (k : Tiny G x p b B) :
    Tiny G x p (a+b) (A-B) := by
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul,sub_eq_add_neg]
    using Moment.add h (Moment.scale k (-1))

lemma coarse (h : Tiny G x p a A) (k : Tiny G y p b B) :
    Tiny G x p (6*a*b*Weight.width x y^p) (Lift.bracket A B) := by
  have l := Moment.move k (Weight.near x y)
  exact Moment.mono (sub (Moment.product h l) (Moment.product l h))
    (le_of_eq (by unfold Weight.width;ring))

lemma basic {U V : Op μ} (h : ‖U‖ ≤ a) (k : ‖V‖ ≤ b) :
    ‖Lift.bracket U V‖ ≤ 2*a*b := by
  have t := (norm_nonneg _).trans h
  have s := (norm_nonneg _).trans k
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h k (norm_nonneg _) t)) ((norm_mul_le _ _).trans
    (mul_le_mul k h (norm_nonneg _) s))).trans_eq ?_)
  ring

lemma disjoint (m : 4*n < sep x y) :
    Disjoint (each Λ (2*n) x) (each Λ (2*n) y) := by
  refine Finset.disjoint_left.mpr ?_
  intro z l t
  have a := Weight.short ((in_each.mp l).2.trans (in_each.mp t).2.symm)
  omega


end Gibbs.DecaySpace
