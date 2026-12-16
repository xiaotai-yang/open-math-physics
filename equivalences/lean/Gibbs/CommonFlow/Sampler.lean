import Gibbs.CommonFlow.Jumps

/-! # The common contraction applies directly to the exact CKG sampler with memory -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.CommonFlow
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}

omit [DecidableEq ι] in
lemma Good.sum {L : ι → Generator μ} (h : ∀ i, Good (L i)) : Good (∑ i, L i) := by
  choose B m using fun i => (h i).loss
  refine ⟨⟨_,HasLoss.sum m⟩,Square.sum (fun i => (h i).square),?_⟩
  intro X
  rw [ContinuousLinearMap.sum_apply,conjTranspose_sum,ContinuousLinearMap.sum_apply]
  exact sum_congr rfl fun i _ => (h i).star X

lemma seed (D : Energy μ) (P : Op μ) :
    Good (amplify (CKG.single D P) κ) := by
  obtain ⟨B,V,j⟩ := CKG.single_kraus D P
  exact generator (show Jumps _ B V from j).extend (amp_unit (CKG.single_unital _ _)).le

omit [DecidableEq ι] in
theorem sampler (D : Energy μ) (P : ι → Op μ) :
    Good (amplify (CKG.generator D P) κ) := by
  rw [CKG.generator,amplify_sum]
  exact Good.sum (fun i => seed _ _)

lemma drift_dual (B X : Op μ) : dual (drift B) X = -(B*X+X*Bᴴ) := by
  apply Recovery.trace_identifies
  intro A
  rw [TraceDual.read,drift_apply,Matrix.neg_mul,Matrix.neg_mul,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_neg,trace_neg,trace_sub,trace_neg,trace_add]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]
  ring

end Gibbs.CommonFlow
