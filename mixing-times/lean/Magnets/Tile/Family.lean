import Magnets.Tile.Slots
import Magnets.Second.Background

/-! # Separation and size assumptions for parallel tiles -/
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

lemma pad (z : Sites Λ) (x : Slot) : z x ∈ pads z := mem_image_of_mem _ (mem_univ _)
lemma used (i : l ∈ T) (x : Slot) : Z l x ∈ all T Z :=
  mem_biUnion.mpr ⟨_,i,pad _ _⟩
lemma input (i : l ∈ T) (b : Bool) : Z l (b,0) ∈ roots T Z :=
  mem_image.mpr ⟨(l,b),mem_product.mpr ⟨i,mem_univ _⟩,rfl⟩
lemma tap_in (i : l ∈ T) (b : Bool) : traceSet (Z l) b ⊆ six T Z :=
  fun _ j => mem_biUnion.mpr ⟨(l,b),mem_product.mpr ⟨i,mem_univ b⟩,j⟩

lemma trace_iff : i ∈ traceSet z t₀ ↔ ∃ k : Fin 4, k ≠ 3 ∧ i = z (t₀,k) := by
  simp [traceSet]
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    exact ⟨2,by decide,rfl⟩
  rintro ⟨k,n,rfl⟩
  fin_cases k <;> simp_all

lemma six_sub : six T Z ⊆ all T Z := by
  intro i k
  obtain ⟨⟨l,b⟩,v,h⟩ := mem_biUnion.mp k
  obtain ⟨a,_,rfl⟩ := trace_iff.mp h
  exact used (mem_product.mp v).1 _

def centerOf (c : Cells Λ Q) (Z : ι → Sites Λ) (i : ι) := home c (Z i pivot)

structure Weave (c : Cells Λ Q) (T : Finset ι) (Z : ι → Sites Λ) (r : ℕ) : Prop where
  placed : Placed c (all T Z)
  unique : ∀ i ∈ T, ∀ j ∈ T, ∀ x y, Z i x = Z j y → i=j ∧ x=y
  along : ∀ i ∈ T, ∀ b (k : Fin 4), k ≠ 3 → home c (Z i (b,k)) = home c (Z i (b,0))
  pair : ∀ i ∈ T, home c (Z i mate) = centerOf c Z i
  short : ∀ i ∈ T, ∀ x, Near r (centerOf c Z i) (home c (Z i x))

namespace Weave
variable (p : Weave c T Z r)
include p

lemma inject (i : l ∈ T) : Function.Injective (Z l) :=
  fun x y h => (p.unique _ i _ i x y h).2
lemma maps (i : l ∈ T) : centerOf c Z l ∈ Q :=
  home_in (Subset.refl _) (p.placed.inside _ (used i _))

lemma fits (i : l ∈ T) (x : Slot) :
    (Z l x).val ∈ c.blocks (patch Q r (centerOf c Z l)) := by
  have y := p.placed.inside _ (used i x)
  exact c.of_mem (mem_patch.mpr ⟨home_in (Subset.refl _) y,p.short _ i x⟩) (home_part y)

lemma cap (g : ∀ x ∈ Q, (c.part x).card ≤ M) : Capacity T (centerOf c Z) Q M := by
  refine capacity_of (point:=fun i => (Z i pivot).val) g
    (fun _ h => home_part (p.placed.inside _ (used h _))) ?_
  exact fun _ t _ u h => (p.unique _ t _ u _ _ (Subtype.ext h)).1

end Weave
end Tile
end Chiral
end Magnets
