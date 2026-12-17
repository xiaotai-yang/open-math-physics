import Magnets.Routes.Below

/-! # Both exchange bonds used in a split are contacts of the intermediate graph -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

variable {U₀ U₁ : Λ → Finset Λ} {L₁ H₁ P₁ : Λ → Op (Bits Λ)}
  {v₁ : Λ → Gate (Bits Λ)} {i₁ j₁ : Λ}

variable {R₀ Y₀ : Λ → Finset Λ}

namespace Refinement
variable (p : Refinement c S U₀ G n U₁ R₀)
include p

lemma contact (a : i ∈ S) (t : j ∈ U₁ i) (u : k₀ ∈ U₁ i) (e : j ≠ k₀)
    (v : allows (stub i (R₀ i)) G j k₀) :
    middle (expand S U₁) (children S R₀) G j k₀ := by
  refine ⟨expanded a t,expanded a u,e,?_⟩
  rw [allows,p.piece a t,p.piece a u]
  exact v

lemma sprout (t : i ∈ S) :
    ∃ L, Sprout i (U₁ i) L ∧
      Bonds (middle (expand S U₁) (children S R₀) G) (names (U₁ i)) 2 L := by
  rcases (p.splits _ t).form with h|⟨a,b,m,k,l,w,e,g,j⟩
  · exact ⟨0,Or.inl ⟨h,rfl⟩,Bonds.zero (by norm_num)⟩
  have u : i ∈ U₁ i := p.top.root _ t
  have v : a ∈ U₁ i := by simp [e]
  have y : b ∈ U₁ i := by simp [e]
  refine ⟨rod i a b m,Or.inr ⟨a,b,m,k,l,w,e,rfl⟩,rod_bonds (named u) (named v)
    (named y) (p.contact t u v k g) (p.contact t ?_ y ?_ j)⟩ <;> split <;> assumption

lemma penalty (g : ∀ x ∈ Q, (c.part x).card ≤ M) (r : ℕ) :
    ∃ L : Λ → Op (Bits Λ), (∀ i ∈ S, Sprout i (U₁ i) (L i)) ∧
      Stock c (middle (expand S U₁) (children S R₀) G) r (M*2) (∑ i ∈ S, L i) := by
  have v (i) (t : i ∈ S) := p.sprout t
  choose! L h t using v
  exact ⟨L,h,(p.cap g).stock p.maps (by norm_num) fun _ k =>
    (t _ k).widen (p.top.inside k (center (p.maps _ k)))⟩

end Refinement
end Chiral
end Magnets
