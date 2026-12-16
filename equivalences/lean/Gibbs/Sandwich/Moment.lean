import Gibbs.Sandwich.Truncation
import Gibbs.Sandwich.Late

/-! # A small error measured in a prescribed spatial moment -/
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


def Tiny (D : Layout d) {Λ : Region d} (x : Site d) (p : ℕ) (ε : ℝ)
    (Z : Op (D.V Λ)) : Prop :=
  ‖Z‖ ≤ ε ∧ ∀ r : ℕ, 1 ≤ r → ∃ A, Local D (hood_sub : each Λ (2*r) x ⊆ Λ) A ∧
    ‖A-Z‖ * (r:ℝ)^p ≤ ε

lemma tiny {Z : Op (D.V Λ)} (v : 1 ≤ n)
    (q : ‖Z‖*(n:ℝ)^p ≤ ε)
    (g : ∀ r ≥ n, ∃ A, Local D (hood_sub : each Λ (2*r) x ⊆ Λ) A ∧
      ‖A-Z‖ * (r:ℝ)^p ≤ ε) :
    Tiny D x p ε Z := by
  refine ⟨(le_mul_of_one_le_right (norm_nonneg Z)
    (one_le_pow₀ (Nat.one_le_cast.mpr v))).trans q,?_⟩
  intro r _
  rcases le_total n r with h|h
  · exact g _ h
  refine ⟨0,Local.zero _ _,?_⟩
  rw [zero_sub,norm_neg]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) p) (norm_nonneg Z)).trans q

def remAt (w : Vacuum ((Layout.data d).pair G)) (H : Sample d)
    (W : Op (Block H × G.V H.sites)) (x : Site d) (s : ℕ) (t : ℝ) :
    Joint (Layout.data d) G H.sites :=
  error w W x s (Resolvent.low (Resolvent.energy H x s) t)

lemma fit {d k r s : ℕ} (o : Wide d k) (j : 7 ≤ s) (y : s^k ≤ r) : 7*s ≤ r := by
  have := o.large j
  omega

end Gibbs.Sandwich
