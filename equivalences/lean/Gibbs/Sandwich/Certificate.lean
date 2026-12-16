import Gibbs.Sandwich.One

/-! # An exact coefficient for the identity plus the buffered patch energy -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Sandwich
open Register Purity Alignment Double Remote Refinement Register.Vacuum
open Rotation

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {A B K R : Op μ} {P Q : Op κ} {ω : State κ}
  {X Y : Op (μ × κ)} {a b c C ε δ : ℝ}
variable {d n r s m l : ℕ} {Λ I S T : Region d} {D G : Layout d}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {x : Site d} {v : Vacuum G}
  {L M : Op (D.V Λ × G.V Λ)} {O : Op (D.V Λ)}
open Interchange CompactChange
variable {w : Vacuum (D.pair G)} {ψ : State (D.V Λ)} {τ : State (G.V Λ)}


variable {W : Op (D.V Λ × G.V Λ)}

open Direct Filter
variable {R k p : ℕ} {J C₀ e t : ℝ} {F : Family d} {H : Sample d}
  {w₀ : Vacuum ((Layout.data d).pair G)} {T₀ : State (G.V H.sites)}
  {W₀ : Op (Block H × G.V H.sites)} {O₀ : Op (Block H)}


/-- The equation is an identity of operators on the entire input
subspace. It can be tensored with an arbitrary spectator. -/
structure Splits (w : Vacuum ((Layout.data d).pair G)) (H : Sample d)
    (W : Op (Block H × G.V H.sites)) (x : Site d) (s p : ℕ) (t ε : ℝ)
    (E : Joint (Layout.data d) G H.sites) : Prop where
  small : Tiny ((Layout.data d).pair ((Layout.data d).pair G)) x p ε E
  vacuum : E * source w (reference H).mat = 0
  action : ∀ Y : Op (Block H), test w W x * source w Y =
    E * source w ((1+(t:ℂ) • Resolvent.energy H x s)*Y)

lemma split_at (f : Direct.Frame w₀ W₀ (reference H) T₀ C c) (j : x ∈ H.sites)
    (l : 0 ≤ t)
    (k : Tiny ((Layout.data d).pair ((Layout.data d).pair G)) x p ε (remAt w₀ H W₀ x s t)) :
    Splits w₀ H W₀ x s p t ε (remAt w₀ H W₀ x s t) := by
  have z := Parent.region_psd H.energy (boxAt H.sites x s)
  exact ⟨k,error_zero f j s z l (Resolvent.unaltered _ _ _),single w₀ W₀ x s z l⟩

end Gibbs.Sandwich
