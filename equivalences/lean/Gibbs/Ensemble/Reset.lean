import Gibbs.Ensemble.Twirl
import Gibbs.Entropy.Product

/-! # Reset losses can only decrease after a commuting operation -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Ensemble
open Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

variable {ρ σ τ υ : State μ} {P Q : Generator μ}

lemma after (m : Processes P) (n : Reset Q) (c : Commute P Q)
    (f : Push P ρ σ) (g : Push Q ρ τ) (h : Push Q σ υ) :
    σ.negEntropy - υ.negEntropy ≤ ρ.negEntropy - τ.negEntropy := by
  rw [←n.loss h,←n.loss g]
  exact (m.dpi (n.retained.covered g) f (f.swap h g c)).2

structure Product (E : ι → Generator μ) (s : Finset ι) (P : Generator μ) : Prop where
  valid : Reset P
  comm : ∀ i, Commute P (E i)
  fixes : ∀ i ∈ s, P * E i = P
  stationary : ∀ σ, (∀ i ∈ s, Push (E i) σ σ) → Push P σ σ
  loss : ∀ (ρ : State μ) (τ : ι → State μ), (∀ i, Push (E i) ρ (τ i)) →
    ∃ σ, Push P ρ σ ∧
      ρ.negEntropy - σ.negEntropy ≤ ∑ i ∈ s, (ρ.negEntropy - (τ i).negEntropy)

omit [DecidableEq ι] [Fintype ι] in
lemma Product.identity (E : ι → Generator μ) : Product E ∅ 1 where
  valid := Reset.identity
  comm _ := Commute.one_left _
  fixes := by simp
  stationary σ _ := Push.ident σ
  loss ρ _ _ := ⟨ρ,Push.ident _,by simp⟩

end Gibbs.Ensemble
