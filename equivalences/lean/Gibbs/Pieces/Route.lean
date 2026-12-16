import Gibbs.Pieces.Plan

/-! # A common final state for all local tests -/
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
/-- On each selected piece, ξ agrees with ζ. A region missed by the list
retains its initial state. -/
structure Margins (ω ζ ξ : State (Bits Λ)) (l : List (Region d)) : Prop where
  inside : ∀ {I}, I ∈ l → ∀ {G}, Supported I G → ξ.mean G = ζ.mean G
  outside : ∀ {R}, Disjoint R (cover l) → ∀ {G}, Supported R G → ξ.mean G = ω.mean G

structure Bounds (ω ξ : State (Bits Λ)) (l : List (Region d))
    (c : Region d → ℝ) (k : ℕ) (N : Generator (Bits Λ)) : Prop where
  inside : ∀ {I}, I ∈ l → ∀ {G}, Supported I G → ‖G‖ ≤ 1 →
    Cost ω.mat ξ.mat N G k (Feedback.price k (c I))
  outside : ∀ {R}, Disjoint R (cover l) → ∀ {G}, Supported R G →
    Cost ω.mat ξ.mat N G k 0

def Route (ω ζ ξ : State (Bits Λ)) (l : List (Region d)) (c : Region d → ℝ)
    (k : ℕ) := Margins ω ζ ξ l ∧ ∃ K N, Link ω.mat ξ.mat K N ∧ Bounds ω ξ l c k N

lemma empty (e : ω.mat = ξ.mat) : Route ω ζ ξ [] c₀ k := by
  have h : Link ω.mat ξ.mat 1 1 := e ▸ Link.id _
  refine ⟨⟨by simp,?_⟩,_,_,h,⟨by simp,?_⟩⟩
  · intro R _ X _
    rw [State.mean,State.mean,e]
  · intro R _ X _
    rw [e]
    exact Cost.id _ _ _

lemma Margins.add (w : Margins θ ζ ξ l) (s : Push (clear ζ i) ω θ)
    (v : Disjoint I (cover l)) : Margins ω ζ ξ (I::l) := by
  constructor
  · intro J j G g
    rcases List.mem_cons.mp j with rfl | j
    · exact (w.outside v g).trans (clear_agree s g)
    · exact w.inside j g
  · intro R r G g
    rw [cover,disjoint_union_right] at r
    exact (w.outside r.2 g).trans (marginal s (central_off g i r.1.symm))

lemma price_mono (a : δ ≤ ε) (k : ℕ) : Feedback.price k δ ≤ Feedback.price k ε := by
  unfold Feedback.price
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt a) (by positivity))

end Gibbs.Pieces
