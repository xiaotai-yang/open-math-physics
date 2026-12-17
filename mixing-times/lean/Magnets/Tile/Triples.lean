import Magnets.Tile.Traces

/-! # The two triples in a tile can be installed in the same layer -/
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

variable {Tr : Λ → Finset Λ} {L₁ : Λ → Op (Bits Λ)}

lemma expand_traces (t : ∀ l ∈ T, ∀ b, Tr (Z l (b,0)) = traceSet (Z l) b) :
    expand (roots T Z) Tr = six T Z := by
  ext i
  constructor
  · intro h
    obtain ⟨k,v,j⟩ := mem_biUnion.mp h
    obtain ⟨l,u,b,rfl⟩ := get_root v
    rw [t _ u _] at j
    exact tap_in u b j
  intro h
  obtain ⟨⟨l,b⟩,w,k⟩ := mem_biUnion.mp h
  have v : l ∈ T := (mem_product.mp w).1
  exact expanded (input v b) (by rw [t _ v b];exact k)

lemma contacts (t : ∀ l ∈ T, ∀ b, Tr (Z l (b,0)) = traceSet (Z l) b)
    (u : Respects (roots T Z) G₀) (v : Covers T Z G₀ G) :
    Reaches Tr G₀ G := by
  intro x y h
  obtain ⟨a,b,_⟩ := u x y h
  obtain ⟨i,t₀,z,rfl⟩ := get_root a
  obtain ⟨j,u₀,w,rfl⟩ := get_root b
  rw [t i t₀,t j u₀]
  exact v _ t₀ _ u₀ _ _ h

namespace Weave
variable (p : Weave c T Z r)
include p

lemma bundles (t : ∀ l ∈ T, ∀ b, Tr (Z l (b,0)) = traceSet (Z l) b) :
    Bundles c (roots T Z) Tr := by
  refine ⟨by rw [expand_traces t];exact p.placed.sub six_sub,?_,?_,?_⟩
  · intro i s
    obtain ⟨l,u,b,rfl⟩ := get_root s
    rw [t _ u];apply mem_insert_self
  · intro i s j y w
    obtain ⟨l,u,b,rfl⟩ := get_root s
    obtain ⟨l',u',b',rfl⟩ := get_root y
    rw [t _ u,t _ u']
    exact p.disjoint u u' w
  intro i s j y
  obtain ⟨l,u,b,rfl⟩ := get_root s
  rw [t _ u] at y
  obtain ⟨k,a,rfl⟩ := trace_iff.mp y
  exact p.along _ u _ _ a

lemma sprout (t : ∀ l ∈ T, ∀ b, Tr (Z l (b,0)) = traceSet (Z l) b)
    (u : ∀ l ∈ T, ∀ b, L₁ (Z l (b,0)) = axisRod (Z l) b) :
    ∀ i ∈ roots T Z, Sprout i (Tr i) (L₁ i) := by
  intro i s
  obtain ⟨l,v,b,rfl⟩ := get_root s
  rw [t _ v,u _ v]
  exact Or.inr ⟨Z l (b,1),Z l (b,2),false,(p.inject v).ne (by simp),
    (p.inject v).ne (by simp),(p.inject v).ne (by simp),rfl,rfl⟩

lemma price (u : ∀ l ∈ T, ∀ b, L₁ (Z l (b,0)) = axisRod (Z l) b) :
    ∑ i ∈ roots T Z, L₁ i = ∑ l ∈ T, rods (Z l) := by
  change ∑ i ∈ (lines T).image (head Z), L₁ i = _
  rw [sum_image p.head_inj,lines,sum_product]
  exact sum_congr rfl fun l t => by
    simp only [head,u _ t,Fintype.sum_bool,rods]
    rw [add_comm]

end Weave
end Tile
end Chiral
end Magnets
