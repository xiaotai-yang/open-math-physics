import Magnets.Tile.Replace

/-! # Labelling each wire by its first physical site -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

variable {G G₀ G₁ : Λ → Λ → Prop} {i j k₀ : Λ} {w m δ : ℝ}

open Remote Double Tiny
variable {S T₀ J₀' : Finset Λ} {p₀ : Site d → Two → Λ}
  {F₀ : Site d → Embed Λ Four}

open Purity
variable {P D₀ L₀ : Op (Bits Λ)} {m₀ : Bool}

namespace Tile
variable {ι : Type} {T : Finset ι} {l l' : ι}

variable {z : Sites Λ} {Z : ι → Sites Λ} {x₀ y₀ : Slot} {t₀ : Bool} {a₁' : ℝ}

def head (Z : ι → Sites Λ) (q : ι × Bool) := Z q.1 (q.2,0)
def lines (T : Finset ι) := T ×ˢ (univ : Finset Bool)
def run (Z : ι → Sites Λ) (q : ι × Bool) := traceSet (Z q.1) q.2

lemma lines_mem {q : ι × Bool} : q ∈ lines T ↔ q.1 ∈ T := by simp [lines]

lemma get_root (t : i ∈ roots T Z) :
    ∃ l ∈ T, ∃ b, Z l (b,0)=i := by
  obtain ⟨⟨l,b⟩,k,rfl⟩ := mem_image.mp t
  exact ⟨l,(mem_product.mp k).1,b,rfl⟩

def Covers (T : Finset ι) (Z : ι → Sites Λ) (G₀ G : Λ → Λ → Prop) :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ b u, G₀ (Z i (b,0)) (Z j (u,0)) →
    ∃ x ∈ traceSet (Z i) b, ∃ y ∈ traceSet (Z j) u, G x y

namespace Weave
variable (p : Weave c T Z r)
include p

lemma head_inj : Set.InjOn (head Z) (lines T) := by
  intro i t j u h
  obtain ⟨a,b⟩ := p.unique _ (lines_mem.mp t) _ (lines_mem.mp u) (i.2,0) (j.2,0) h
  exact Prod.ext a (Prod.mk.inj b).1

lemma disjoint (i : l ∈ T) (j : l' ∈ T) {b₀ b₁ : Bool}
    (e : Z l (b₀,0) ≠ Z l' (b₁,0)) :
    Disjoint (traceSet (Z l) b₀) (traceSet (Z l') b₁) := by
  refine disjoint_left.mpr fun k g h => ?_
  obtain ⟨a,_,rfl⟩ := trace_iff.mp g
  obtain ⟨b,_,q⟩ := trace_iff.mp h
  obtain ⟨rfl,w⟩ := p.unique _ i _ j _ _ q
  exact e (by rw [(Prod.mk.inj w).1])

lemma label {α : Type} [Nonempty α] (f : ι × Bool → α) :
    ∃ u : Λ → α, ∀ l ∈ T, ∀ b, u (Z l (b,0)) = f (l,b) := by
  classical
  let s (i : Λ) := ∃ q ∈ lines T, head Z q = i
  refine ⟨fun i => if k : s i then f k.choose else Classical.arbitrary _,fun l t b => ?_⟩
  have a : (l,b) ∈ lines T := lines_mem.mpr t
  have k : s (Z l (b,0)) := ⟨(l,b),a,rfl⟩
  dsimp only
  rw [dif_pos k]
  exact congrArg f (p.head_inj k.choose_spec.1 a k.choose_spec.2)

end Weave
end Tile
end Chiral
end Magnets
