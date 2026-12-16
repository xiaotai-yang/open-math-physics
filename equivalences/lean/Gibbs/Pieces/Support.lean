import Gibbs.Pieces.Commute
import Gibbs.Locality.Supported

/-! # Supports before and after replacing a physical piece -/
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
def clear (ζ : State (Bits Λ)) (i : I ⊆ Λ) :=
  replace (localOp i) (ζ.onAlgebra (localOp i))

lemma clear_ucp (ζ : State (Bits Λ)) (i : I ⊆ Λ) : UCP (clear ζ i) := unital _ _

lemma clear_commute (ζ θ : State (Bits Λ)) (i : I ⊆ Λ) (r : R ⊆ Λ)
    (v : Disjoint I R) : Commute (clear ζ i) (clear θ r) :=
  commute (localOp_disjoint i r v)

lemma central_off (g : Supported R G) (i : I ⊆ Λ) (v : Disjoint I R)
    (X : Op (Bits I)) : Commute G (localOp i X) := by
  refine Central.commutes ?_ i X
  exact fun x hx => g.off x (Finset.disjoint_left.mp v hx)

lemma clear_fixed (ζ : State (Bits Λ)) (i : I ⊆ Λ) (v : Disjoint I R)
    (u : Supported R G) : clear ζ i G = G := fixed (central_off u i v)

lemma in_piece (i : I ⊆ Λ) (a : Supported I G)
    (b : ∀ X, Commute H (localOp i X)) : Commute H G := by
  obtain ⟨X,rfl⟩ := Central.support a i
  exact b _

lemma clear_central (ζ : State (Bits Λ)) (i : I ⊆ Λ) (G : Op (Bits Λ))
    (x : Λ) (v : x.val ∈ I) : CentralAt x (clear ζ i G) :=
  ⟨in_piece i (Supported.onsite x v 0) (central _ _ _),
   in_piece i (Supported.onsite x v 2) (central _ _ _)⟩

lemma clear_support (ζ : State (Bits Λ)) (R : Region d) (G : Op (Bits Λ)) :
    Supported R (clear ζ (sdiff_subset : Λ \ R ⊆ Λ) G) :=
  fun x hx => clear_central _ _ _ x hx

lemma clear_agree (h : Push (clear ζ i) η ω) (g : Supported I G) :
    ω.mean G = ζ.mean G := by
  obtain ⟨X,rfl⟩ := Central.support g i
  exact (visible h _).trans (ζ.onAlgebra_mean _ _)

end Gibbs.Pieces
