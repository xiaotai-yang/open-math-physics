import Gibbs.Feedback.Witness
import Gibbs.Remote.Decouple
import Gibbs.Entropy.Channels

/-! # The channel that replaces one subsystem independently -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
lemma _root_.Gibbs.Feedback.CP.positive (h : CP T) : Positive T := by
  intro Y y
  obtain ⟨V,v⟩ := h
  rw [v,Kraus.apply]
  exact posSemidef_sum _ fun i _ => y.conjTranspose_mul_mul_same _

lemma _root_.Gibbs.Feedback.UCP.process (h : UCP T) : Processes T :=
  Processes.of_schwarz h.cp.positive h.one h.schwarz

lemma push_eq : Push T ρ σ ↔ TraceDual.dual T ρ.mat = σ.mat := by
  constructor
  · intro g
    apply trace_identifies
    intro Y
    rw [TraceDual.read]
    exact (g Y).symm
  · intro u Y
    rw [State.mean,State.mean,←TraceDual.read,u]

def replace (e : Op ι →⋆ₐ[ℂ] Op μ) (β : State ι) : Generator μ :=
  ∑ i, sandwich (e (element β i))

lemma replace_apply (X : Op μ) : replace e β X = reset e β X := by
  rw [replace,ContinuousLinearMap.sum_apply]
  rfl

lemma unital (e : Op ι →⋆ₐ[ℂ] Op μ) (β : State ι) : UCP (replace e β) :=
  ⟨.mk (fun i => e (element β i)) replace_apply,
   (replace_apply _).trans (reset_one _ _)⟩

lemma fixed (x : ∀ Y, Commute X (e Y)) : replace e β X = X := by
  rw [replace_apply,← one_mul X,reset_right _ _ x,reset_one,one_mul]

lemma central (e : Op ι →⋆ₐ[ℂ] Op μ) (β : State ι) (X : Op μ) (A : Op ι) :
    Commute (replace e β X) (e A) := by
  rw [entries e X,map_sum]
  apply Commute.sum_left
  intro i _
  rw [map_sum]
  apply Commute.sum_left
  intro j _
  rw [replace_apply,reset_product _ _ _ (entry_commutes _ _ _ _)]
  exact (entry_commutes _ _ _ _ _).smul_left _

lemma replacement (g : Push (replace e β) ρ σ) : Feedback.Reset ρ.mat σ.mat (replace e β) := by
  refine ⟨unital _ _,push_eq.mp g,push_eq.mp ?_⟩
  intro X
  rw [g X,g (replace e β X),fixed (central _ _ X)]

end Gibbs.Pieces
