import Gibbs.Layer.Boundary
import Gibbs.Layer.Production
import Gibbs.Rotated.Pointwise
import Gibbs.Decay.Complete

/-! # From one exchange per cube to complete MLSI on the original family -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
variable {D : Energy μ} {E : Energy κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {P : Op μ}
variable {ρ τ : State (H.Space × κ)} {σ : State κ}
open CompactChange Weight
variable {p q : ℕ} {c time : ℝ}

def Applies (h : Copy H K φ) (u : Rotated.Exchange K p q a b c time) :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : State (H.Space × κ)} {σ : State κ},
    ρ.Marginal σ → ∀ {Ξ : ℝ → State (Block K × κ)},
    Transit.Run K (input h.incl ρ) Ξ → Rotated.Observes u Ξ σ

def Exchanges (F : Family d) (n p q : ℕ) (a b c time : ℝ) :=
  ∀ H ∈ F, ∃ K ∈ family F n, ∃ (φ : Site d ↪ Site n) (h : Copy H K φ)
    (u : Rotated.Exchange K p q a b c time), Applies h u

theorem complete (h : Qualitative F) (v : Regular F) (l : Exchanges F n p q a b c time)
    (i : step n ≤ p+p) (s : step n ≤ q)
    (e : 0 ≤ a) (g : 0 ≤ b) (w : 0 ≤ c) (t : 0 ≤ time) : CompleteMLSI F := by
  obtain ⟨α,z,k⟩ := Rotated.pointwise (qualitative h n) (regular v n) i s e g w t
  refine ⟨α,z,?_⟩
  intro H y
  obtain ⟨K,x,φ,j,u,r⟩ := l H y
  apply Decay.complete
  intro m σ ρ o f d
  letI := σ.has_index
  obtain ⟨Ξ,b⟩ := (Synthesis.doubled K).run (Lift.initial (input j.incl ρ))
  have c := k x u (faithful _ f) o (marginal _ d) b (r d b)
  rw [j.entropy f o,j.production f o] at c
  exact c


end Gibbs.Layer
