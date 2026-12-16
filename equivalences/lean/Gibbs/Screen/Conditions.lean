import Gibbs.Screen.Plan

/-! # Local hypotheses for a protected cut -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
open Pieces Transport
variable {A L N : ℕ}

/-- A nonexceptional crossing must sit in a small region whose information
loss stays below the tolerance for both states. -/
def Protects (Λ U Z : Region d) (R : ℕ) (ρ ν : State (Bits Λ))
    (l : List (Region d)) (η : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ Λ, y ∉ U → Near R x y → x ∉ Z →
    ∃ P ∈ l, ∃ X Y : Region d, hood U {x} R ⊆ X ∧ X ⊆ Y ∧ Y ⊆ P ∧
      Marginals.missed ρ X Y U ≤ η ∧ Marginals.missed ν X Y U ≤ η

def Layout (H : Sample d) (E : Exterior H.sites S) (U V Z : Region d)
    (R A b N L : ℕ) (η δ : ℝ) :=
  Edge H.sites U R V ∧ V ⊆ H.sites ∧ Z ⊆ H.sites ∧
  hood H.sites U (radius A b L) ⊆ S ∧
  ∃ l : List (Region d), cover l ⊆ U ∧
    Separated A b N L (good H E (radius A b L) δ) l ∧
    Protects H.sites U Z R H.target (changed H E) l η

def Criterion (F : Family d) (R : ℕ) (J τ η δ : ℝ) (A b N : ℕ) :=
  ∀ {H : Sample d} {U V Z S : Region d} {L : ℕ} {E : Exterior H.sites S}, H ∈ F →
    ∀ (i : U ⊆ S) (w : S ⊆ H.sites), Layout H E U V Z R A b N L η δ →
    ∃ σ : State H.Space, Extends H E (i.trans w) σ ∧
      σ.entropy H.target ≤ 2 * Transport.price d R J τ V Z

end Gibbs.Screen
