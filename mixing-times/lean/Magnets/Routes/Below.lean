import Magnets.Routes.Refine

/-! # Connectivity, disjointness and reachability pass to the smaller groups -/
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

lemma parts (t : j ∈ expand S U₁) :
    Tract G j (children S R₀ j) ∧ (children S R₀ j).card ≤ n+1 := by
  obtain ⟨i,a,h⟩ := mem_biUnion.mp t
  rw [p.piece a h,stub]
  split
  · subst j;exact ⟨(p.splits _ a).tract,(p.splits _ a).small⟩
  exact ⟨.single,by simp⟩

lemma two (t : i ∈ S) (a : j ∈ U₁ i) (b : k₀ ∈ U₁ i) (u : j ≠ k₀) :
    Disjoint (children S R₀ j) (children S R₀ k₀) := by
  rw [p.piece t a,p.piece t b,stub,stub]
  split_ifs with l m
  · exact False.elim (u (l.trans m.symm))
  · exact disjoint_singleton_right.mpr fun h => m ((p.splits _ t).overlap _ b h)
  · exact disjoint_singleton_left.mpr fun h => l ((p.splits _ t).overlap _ a h)
  exact disjoint_singleton.mpr u

lemma below : Bundles c (expand S U₁) (children S R₀) := by
  refine ⟨by rw [p.union];exact p.placed, fun _ t => (p.parts t).1.root,?_,?_⟩
  · intro j k l s t
    obtain ⟨i,a,b⟩ := mem_biUnion.mp k
    obtain ⟨h,z,d⟩ := mem_biUnion.mp s
    by_cases e : i=h
    · subst h;exact p.two a b d t
    exact (p.separate _ a _ z e).mono (p.in_part a b) (p.in_part z d)
  intro j k y z
  obtain ⟨i,a,b⟩ := mem_biUnion.mp k
  exact (p.same i a y (p.in_part a b z)).trans (p.top.same _ a _ b).symm

lemma reaches (g : Respects S G₀) (t : Reaches U₀ G₀ G) :
    Reaches U₁ G₀ (middle (expand S U₁) (children S R₀) G) := by
  intro i j h
  obtain ⟨a,b,d⟩ := g i j h
  obtain ⟨x,k,y,l,v⟩ := t i j h
  obtain ⟨m,s,u⟩ := p.found a k
  obtain ⟨n,w,z⟩ := p.found b l
  have e : m ≠ n := fun t => disjoint_left.mp (p.top.separate i a j b d) s (t.symm ▸ w)
  exact ⟨_,s,_,w,expanded a s,expanded b w,e,_,u,_,z,v⟩

end Refinement
end Chiral
end Magnets
