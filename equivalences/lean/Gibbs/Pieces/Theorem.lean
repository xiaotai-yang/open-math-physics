import Gibbs.Pieces.Marginal

/-! # Two channels exchange the interiors while controlling all selected tests -/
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
def budget (k δ b : ℝ) := risk k (b + 2*√δ) (Feedback.price k δ)

def error (k u v x y : ℝ) := 2*(budget k u x + budget k v y)

theorem swap (p : Plan η ζ c₀ l) (q : Plan ζ ζ c₁ l) (u : 0 < k)
    (a : η.Faithful) (b : ζ.Faithful) :
    ∃ K N, Link η.mat ζ.mat K N ∧
      ∀ I ∈ l, ∀ F : Region d, F ⊆ I → ∀ w : F ⊆ Λ, ∀ Y : Op (Bits F),
        Y.IsHermitian → ‖Y‖ ≤ 1 →
        Accurate η.mat ζ.mat K N (localOp w Y) k
          (error k (c₀ I) (c₁ I) (shortfall η (localOp w) Y) (shortfall ζ (localOp w) Y)) := by
  obtain ⟨ξ,z,⟨s,D,E,g,h⟩,⟨t,K,N,f,j⟩⟩ := product p q u a b
  refine ⟨_,_,g.chain f.flip,?_⟩
  intro I i F r w Y y v
  have m := (Supported.of_local w Y).weaken r
  have d := (embed_norm (localOp w) Y).trans v
  have x := Nat.cast_nonneg (α := ℝ) k
  exact Feedback.exchange g f x
    (g.accurate x d (h i m d) (last_increment p i r w (s i) z y v))
    (f.accurate x d (j i m d) (last_increment q i r w (t i) z y v))

end Gibbs.Pieces
