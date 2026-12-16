import Gibbs.Pieces.Extend

/-! # Exact transport to a common product for two initial states -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pieces
open Feedback Remote Recovery
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {β : State ι} {X Y Z : Op μ}
  {T S L M P Q : Generator μ} {a b c t δ ε : ℝ} {n k d : ℕ}
  {e : Op ι →⋆ₐ[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {Λ I J R U F W : Region d} {l : List (Region d)} {i : I ⊆ Λ} {r : R ⊆ Λ}
  {η ζ ω ξ θ ψ : State (Bits Λ)} {G H : Op (Bits Λ)} {c₀ c₁ : Region d → ℝ}
  {D E K N : Generator (Bits Λ)}
def Extract (η ζ ξ : State (Bits Λ)) (l : List (Region d)) (c : Region d → ℝ) (k : ℕ) :=
  (∀ {I}, I ∈ l → ∀ {G}, Supported I G → ξ.mean G = ζ.mean G) ∧
  ∃ K N, Link η.mat ξ.mat K N ∧
    ∀ {I}, I ∈ l → ∀ {G}, Supported I G → ‖G‖ ≤ 1 →
      Cost η.mat ξ.mat N G k (Feedback.price k (c I))

lemma extract (h : Cleared (cover l) D) (g : Push D η ω)
    (q : ω.Faithful) (s : Route ω ζ ξ l c₀ k) :
    Extract η ζ ξ l c₀ k := by
  obtain ⟨w,K,N,f,u⟩ := s
  obtain ⟨E,e⟩ := petz (Flux.faithful q) h.ucp (push_eq.mp g) η.psd
  refine ⟨w.inside,_,_,e.chain f,?_⟩
  intro I i G y z
  have t := Cost.fixed e (h.fixed (y.weaken (subset_cover i))) k
  exact (t.chain (u.inside i y z) e.rev (Nat.cast_nonneg k)).mono (zero_add _).le

theorem product (p : Plan η ζ c₀ l) (q : Plan ζ ζ c₁ l) (u : 0 < k)
    (a : η.Faithful) (b : ζ.Faithful) :
    ∃ ξ, ξ.Faithful ∧ Extract η ζ ξ l c₀ k ∧ Extract ζ ζ ξ l c₁ k := by
  have h := initial ζ (cover l)
  obtain ⟨ω,g⟩ := h.ucp.process.output η
  obtain ⟨θ,e⟩ := h.ucp.process.output ζ
  have j := keeps_positive a (State.onAlgebra_faithful b _) g
  have s := keeps_positive b (State.onAlgebra_faithful b _) e
  obtain ⟨ξ,f,r,t⟩ := together p q b u h g e j s
  exact ⟨ξ,f,extract h g j r,extract h e s t⟩

end Gibbs.Pieces
