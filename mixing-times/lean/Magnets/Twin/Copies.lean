import Magnets.Twin.Jump

/-! # Translated Pauli operators before and after exchange -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

variable {d R : ℕ} {Λ I L W : Region d} {H : Energy (Bits Λ)} {M N : Op (Bits Λ)}

open Gibbs.Copy
variable {V : Interaction d} {J : ℝ}

open Gibbs.Exchange
variable {E : Finset (Edge d)} {e : Edge d} {w : Coupling d} {h : ℝ}

lemma local_site (i : I ⊆ Λ) (j : I) (a : Axis) :
    localOp i (onsite I (j,a)) = onsite Λ (⟨j.val,i j.property⟩,a) := by
  simp only [onsite,atSite,StarAlgHom.comp_apply,localOp_trans]

lemma move_left (i : I ⊆ Λ) (X : Op (Bits I)) :
    leftOp _ _ (localOp i X) = Purity.sites i (leftOp _ _ X) := by
  rw [left_test,left_test]
  change _ = tensorOp (localOp i) (localOp i) _
  rw [tensor_test,map_one]

lemma move_right (i : I ⊆ Λ) (X : Op (Bits I)) :
    rightOp _ _ (localOp i X) = Purity.sites i (rightOp _ _ X) := by
  rw [right_test,right_test]
  change _ = tensorOp (localOp i) (localOp i) _
  rw [tensor_test,map_one]

def SmallSlide (D : Energy μ) (s : ℝ) (A : Op μ) :=
  ‖D.slide s A‖ ≤ 2

lemma left_small (D : Energy μ) [Nonempty μ] (b : SmallSlide D s A) :
    SmallSlide (D.pair D) s (leftOp _ _ A) := by
  rw [SmallSlide,left_test,pair_slide,Rows.slide_one,← left_test]
  exact (embed_norm _ _).trans b

lemma right_small (D : Energy μ) [Nonempty μ] (b : SmallSlide D s A) :
    SmallSlide (D.pair D) s (rightOp _ _ A) := by
  rw [SmallSlide,right_test,pair_slide,Rows.slide_one,← right_test]
  exact (embed_norm _ _).trans b

lemma local_flip (i : I ⊆ Λ) (f : I ⊆ W ∨ Disjoint I W) (X : Op (Bits I))
    (q : SmallSlide H s (localOp i X)) :
    SmallSlide (H.pair H) s (Patch.flip Λ W (leftOp _ _ (localOp i X))) ∧
    SmallSlide (H.pair H) s (Patch.flip Λ W (rightOp _ _ (localOp i X))) := by
  rw [move_left,move_right,Patch.exchange_sites,Patch.exchange_sites]
  rcases f with l|l
  · rw [forward l,backward l,← move_right,← move_left]
    exact ⟨right_small _ q,left_small _ q⟩
  rw [Patch.exchange_off l,Patch.exchange_off l,← move_left,← move_right]
  exact ⟨left_small _ q,right_small _ q⟩

lemma site_flip (i : Λ) (a : Axis) (W : Region d) (q : SmallSlide H s (onsite Λ (i,a))) :
    SmallSlide (H.pair H) s (Patch.flip Λ W (leftOp _ _ (onsite Λ (i,a)))) ∧
    SmallSlide (H.pair H) s (Patch.flip Λ W (rightOp _ _ (onsite Λ (i,a)))) := by
  have k : ({i.val} : Region d) ⊆ W ∨ Disjoint {i.val} W := by
    simp only [singleton_subset_iff,disjoint_singleton_left]
    exact Classical.em _
  exact local_flip (singleton_subset_iff.mpr i.property) k
    (renameOp (readBit i.val) (pauli a)) q

end Magnets.Twin
