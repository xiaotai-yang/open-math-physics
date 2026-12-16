import Gibbs.Pieces.Faithful
import Gibbs.Remote.Tensor

/-! # Replacements of disjoint factors commute -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {γ : State κ}

lemma pair_sandwich (V W : Op μ) (c : Commute V W) :
    Commute (sandwich V) (sandwich W) := by
  apply ContinuousLinearMap.ext
  intro X
  have a := congrArg Matrix.conjTranspose c.eq
  rw [conjTranspose_mul,conjTranspose_mul] at a
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  simp only [sandwich_apply,← Matrix.mul_assoc, a]
  rw [Matrix.mul_assoc _ W V,c.symm.eq]
  simp only [Matrix.mul_assoc]

lemma commute (h : Together e f) : Commute (replace e β) (replace f γ) := by
  rw [replace,replace]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact pair_sandwich _ _ (h _ _)

lemma visible (g : Push (replace e β) ρ σ) (Y : Op ι) :
    σ.mean (e Y) = β.mean Y := by
  rw [g,replace_apply,reset_test,State.mean_smul,State.mean_one,mul_one]

lemma marginal (g : Push (replace e β) ρ σ) (r : ∀ Y, Commute X (e Y)) :
    σ.mean X = ρ.mean X := by
  rw [g,fixed r]

lemma comparison (h : Push P ρ τ) (u : UCP P) (v : Push (replace e β) τ ν)
    (c : Commute P (replace e β)) (a : 0 ≤ δ)
    (w : ∀ Y, Y.IsHermitian → ProductTest ρ e β δ (P Y)) :
    CkgGap.trNorm (τ.mat - ν.mat) ≤ δ := by
  letI := ρ.has_index
  apply distance_tests
  intro Y y b
  have j := w Y y
  rw [ProductTest,← replace_apply,← ContinuousLinearMap.mul_apply _ _,
    c.symm.eq,ContinuousLinearMap.mul_apply] at j
  rw [v,h Y,h (replace e β Y)]
  exact j.trans (mul_le_of_le_one_right a ((u.bound _).trans b))

end Gibbs.Pieces
