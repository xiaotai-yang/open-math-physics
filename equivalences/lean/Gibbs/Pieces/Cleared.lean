import Gibbs.Pieces.Support

/-! # The information still available after earlier replacements -/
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
/-- The range of D only uses R. Inside R the map is idle and commutes with later replacements. -/
structure Cleared (R : Region d) (D : Generator (Bits Λ)) : Prop where
  ucp : UCP D
  small : ∀ G, Supported R (D G)
  fixed : ∀ {G}, Supported R G → D G = G
  commute : ∀ {I : Region d} (i : I ⊆ Λ), I ⊆ R →
    ∀ ζ, Commute D (clear ζ i)

lemma initial (ζ : State (Bits Λ)) (R : Region d) :
    Cleared R (clear ζ (sdiff_subset : Λ \ R ⊆ Λ)) :=
  ⟨clear_ucp _ _,clear_support _ _,fun u => clear_fixed _ _ sdiff_disjoint u,
    fun i v θ => clear_commute ζ θ _ i (sdiff_disjoint.mono_right v)⟩

lemma Cleared.advance (h : Cleared (I ∪ R) D) (i : I ⊆ Λ) (v : Disjoint I R)
    (ζ : State (Bits Λ)) : Cleared R (D * clear ζ i) := by
  refine ⟨h.ucp.mul (clear_ucp _ _),?_,?_,?_⟩
  · intro G x w
    have y := (mem_sdiff.mp w).2
    by_cases z : x.val ∈ I
    · rw [(h.commute i subset_union_left ζ).eq,ContinuousLinearMap.mul_apply]
      exact clear_central _ _ _ _ z
    · exact (h.small (clear ζ i G)).off x (fun s => (mem_union.mp s).elim z y)
  · intro G u
    rw [ContinuousLinearMap.mul_apply,clear_fixed _ _ v u,h.fixed (u.weaken subset_union_right)]
  · intro J j s θ
    exact (h.commute j (s.trans subset_union_right) θ).mul_left
      (clear_commute _ _ i j (v.mono_right s))

lemma Cleared.empty (h : Cleared (∅ : Region d) D)
    (p : Push D η ω) (q : Push D ζ θ) : ω.mat = θ.mat := by
  apply State.mat_ext
  intro X
  obtain ⟨a,e⟩ := (h.small X).scalar
  rw [p X,q X,e,State.mean_smul,State.mean_smul,State.mean_one,State.mean_one]

end Gibbs.Pieces
