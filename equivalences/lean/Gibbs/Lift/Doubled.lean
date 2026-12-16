import Gibbs.Lift.Flow

/-! # A doubled evolution that fixes the purification and realizes the original dynamics -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

variable [Nonempty μ]
variable {T : Generator (μ × μ)}

structure Doubled (D : Energy μ) (L : Generator μ) (T : Generator (μ × μ)) : Prop where
  unit : T 1 = 0
  fixes : Stationary T (purification D.gibbs)
  physical : ∀ X, T (row X) = row (L X)
  loss : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∃ B, HasLoss (amplify T κ) B

lemma builds (h : Implements D L Z) (v : Jumps L G V) (z : L 1 = 0)
    (c : Stationary L D.gibbs) :
    Doubled D L (evolution D Z V) where
  unit := unital h v z c
  fixes := stationary h v z c
  physical := restrict h v z c
  loss κ _ _ := ⟨_,amplify_kraus (κ:=κ) _ (jumps D Z V)⟩

theorem Doubled.exists_output (h : Doubled D L T) (ρ : State ((μ × μ) × κ))
    {t : ℝ} (m : 0 ≤ t) :
    ∃ σ, Evolves (amplify T κ) t ρ σ := by
  obtain ⟨_,k⟩ := h.loss κ
  exact positive_unital_output (k.flow m) (flow_unital _ (amp_unit h.unit) t) ρ

def physical (ρ : State ((μ × μ) × κ)) :=
  ρ.onAlgebra (FirstOrder.extend (leftOp μ μ) κ)

theorem Doubled.output (h : Doubled D L T) {ρ σ : State ((μ × μ) × κ)}
    {t : ℝ} (e : Evolves (amplify T κ) t ρ σ) :
    Evolves (amplify L κ) t (Lift.physical ρ) (Lift.physical σ) :=
  transported (f:=leftOp μ μ) h.physical e

end Gibbs.Lift
