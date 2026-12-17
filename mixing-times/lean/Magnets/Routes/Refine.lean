import Magnets.Load.Transform
import Magnets.Routes.Split

/-! # Regrouping the children of disjoint rooted sets -/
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

def children (S : Finset Λ) (R : Λ → Finset Λ) (i : Λ) :=
  if i ∈ S then R i else {i}

def middle (S : Finset Λ) (Y : Λ → Finset Λ) (G : Λ → Λ → Prop)
    (i j : Λ) := i ∈ S ∧ j ∈ S ∧ i ≠ j ∧ allows Y G i j

lemma middle_edges : Respects S (middle S Y₀ G) :=
  fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩

lemma middle_reaches : Reaches Y₀ (middle S Y₀ G) G :=
  fun _ _ h => h.2.2.2

structure Refinement (c : Cells Λ Q) (S : Finset Λ) (U : Λ → Finset Λ)
    (G : Λ → Λ → Prop) (n : ℕ) (V R : Λ → Finset Λ) : Prop extends Bundles c S U where
  splits : ∀ i ∈ S, Split G i (U i) n (V i) (R i)

namespace Refinement
variable (p : Refinement c S U₀ G n U₁ R₀)
include p

lemma top : Bundles c S U₁ := by
  have h : expand S U₁ ⊆ expand S U₀ :=
    biUnion_subset.mpr fun _ k => (p.splits _ k).sub.trans (expanded k)
  exact ⟨p.placed.sub h,fun _ i => (p.splits _ i).root,fun _ k _ j t =>
    (p.separate _ k _ j t).mono (p.splits _ k).sub (p.splits _ j).sub,
    fun _ k _ i => p.same _ k _ ((p.splits _ k).sub i)⟩

lemma piece (a : i ∈ S) (t : j ∈ U₁ i) :
    children S R₀ j = stub i (R₀ i) j := by
  by_cases d : j=i
  · subst j;simp [children,stub,a]
  have b : j ∉ S := fun h => disjoint_left.mp (p.top.separate _ h _ a d) (p.top.root _ h) t
  simp [children,b,stub,d]

lemma in_part (a : i ∈ S) (t : j ∈ U₁ i) : children S R₀ j ⊆ U₀ i := by
  rw [p.piece a t,stub]
  split
  · exact (p.splits _ a).rest
  exact singleton_subset_iff.mpr ((p.splits _ a).sub t)

lemma found (a : i ∈ S) (t : j ∈ U₀ i) : ∃ k ∈ U₁ i, j ∈ children S R₀ k := by
  have q := p.splits _ a
  rcases mem_union.mp (q.cover t) with h|h
  · by_cases d : j = i
    · subst j; exact ⟨_,h,by simp [children,a,q.tract.root]⟩
    exact ⟨_,h,by rw [p.piece a h];simp [stub,d]⟩
  exact ⟨_,q.root,by simp [children,a,h]⟩

lemma union : expand (expand S U₁) (children S R₀) = expand S U₀ := by
  ext k
  constructor
  · intro a
    obtain ⟨j,h,t⟩ := mem_biUnion.mp a
    obtain ⟨i,b,d⟩ := mem_biUnion.mp h
    exact expanded b (p.in_part b d t)
  intro a
  obtain ⟨i,b,t⟩ := mem_biUnion.mp a
  obtain ⟨j,k,r⟩ := p.found b t
  exact mem_biUnion.mpr ⟨j,expanded b k,r⟩

end Refinement
end Chiral
end Magnets
