import Magnets.Load.Collect
import Magnets.Spur.Install

/-! # Disjoint groups of physical spins contained in single cells -/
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

def home (c : Cells Λ Q) (i : Λ) : Site d := by
  classical
  exact if h : ∃ x ∈ Q, i.val ∈ c.part x then h.choose else 0

lemma home_eq (u : x ∈ Q) (y : i.val ∈ c.part x) : home c i = x := by
  have h : ∃ x ∈ Q, i.val ∈ c.part x := ⟨_,u,y⟩
  rw [home,dif_pos h]
  exact c.owner h.choose_spec.1 u (not_disjoint_iff.mpr ⟨_,h.choose_spec.2,y⟩)

lemma home_in (t : I ⊆ Q) (k : i.val ∈ c.blocks I) : home c i ∈ I := by
  obtain ⟨x,h,u⟩ := mem_biUnion.mp k
  rwa [home_eq (t h) u]

lemma home_part (k : i.val ∈ c.blocks Q) : i.val ∈ c.part (home c i) := by
  obtain ⟨x,h,u⟩ := mem_biUnion.mp k
  rwa [home_eq h u]

lemma Placed.sub (p : Placed c S) (l : T₀ ⊆ S) : Placed c T₀ :=
  ⟨fun _ i => p.free _ (l i),fun _ i => p.inside _ (l i)⟩

def expand (S : Finset Λ) (U : Λ → Finset Λ) := S.biUnion U
lemma expanded (t : i ∈ S) : U₀ i ⊆ expand S U₀ := subset_biUnion_of_mem _ t

structure Bundles (c : Cells Λ Q) (S : Finset Λ) (U : Λ → Finset Λ) : Prop where
  placed : Placed c (expand S U)
  root : ∀ i ∈ S, i ∈ U i
  separate : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (U i) (U j)
  same : ∀ i ∈ S, ∀ k ∈ U i, home c k = home c i

namespace Bundles
variable (p : Bundles c S U₀)
include p
lemma sub : S ⊆ expand S U₀ := fun _ i => expanded i (p.root _ i)
lemma old : Placed c S := p.placed.sub p.sub
lemma maps : ∀ i ∈ S, home c i ∈ Q := fun _ j => home_in (Subset.refl _) (p.old.inside _ j)
lemma apart : Apart S (fun i => names (U₀ i)) :=
  fun _ i _ j k => names_disjoint (p.separate _ i _ j k)
lemma grouped (t : i ∈ S) : names (U₀ i) ⊆ c.part (home c i) := by
  refine names_subset fun j h => ?_
  rw [← p.same _ t _ h]
  exact home_part (p.placed.inside _ (expanded t h))
lemma inside (t : i ∈ S) (u : home c i ∈ I) : names (U₀ i) ⊆ c.blocks I :=
  (p.grouped t).trans (c.of_mem u)
lemma cap (g : ∀ x ∈ Q, (c.part x).card ≤ M) : Capacity S (home c) Q M :=
  capacity_of g (point:=Subtype.val) (fun _ i => home_part (p.old.inside _ i))
    Subtype.val_injective.injOn
lemma unused (t : i ∈ S) :
    names (U₀ i) \ {i.val} ⊆ live c (expand S U₀) \ live c S := by
  intro y h
  obtain ⟨u,v⟩ := mem_sdiff.mp h
  obtain ⟨k,a,rfl⟩ := mem_image.mp u
  have m := expanded t a
  refine mem_sdiff.mpr ⟨live_in _ m,fun e => ?_⟩
  have b := mem_names.mp ((mem_union.mp e).resolve_left (p.placed.free _ m))
  exact disjoint_left.mp (p.separate _ t _ b (fun r => v (by rw [r];simp))) a (p.root _ b)

end Bundles
end Chiral
end Magnets
