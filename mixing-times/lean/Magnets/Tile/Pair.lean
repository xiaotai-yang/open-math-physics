import Magnets.Tile.Family

/-! # The two ancillary spins in a tile are fresh -/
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

namespace Weave
variable (p : Weave c T Z r)
include p

lemma fresh (i : l ∈ T) :
    Cross.ends (med (Z l)) ⊆ c.part (centerOf c Z l) ∩ (live c (all T Z) \ live c (six T Z)) := by
  have u (b : Bool) : (Z l (b,3)).val ∈ c.part (centerOf c Z l) ∩
      (live c (all T Z) \ live c (six T Z)) := by
    have m := used (Z:=Z) i (b,3)
    have e : home c (Z l (b,3)) = centerOf c Z l := by
      cases b
      · rfl
      exact p.pair _ i
    refine mem_inter.mpr ⟨e ▸ home_part (p.placed.inside _ m),
      mem_sdiff.mpr ⟨live_in _ m,fun v => ?_⟩⟩
    have g := mem_names.mp ((mem_union.mp v).resolve_left (p.placed.free _ m))
    obtain ⟨⟨a,k⟩,t,d⟩ := mem_biUnion.mp g
    obtain ⟨s,w,y⟩ := trace_iff.mp d
    exact w (Prod.mk.inj (p.unique _ i _ (mem_product.mp t).1 _ _ y).2).2.symm
  exact insert_subset (u false) (singleton_subset_iff.mpr (u true))

lemma singlets (i : l ∈ T) : Cross.Pair (med (Z l)) (core (Z l)) :=
  Cross.singlet (fun _ _ h => (Prod.mk.inj (p.inject i h)).1)

lemma far (i : l ∈ T) (x : Two) : Cross.far (med (Z l)) (outer (Z l) x) := by
  rcases x with ⟨_|_,_|_⟩ <;>
    simp [Cross.far,Cross.ends,med,outer,(p.inject i).eq_iff]

lemma separate : Apart T (fun l => names (pads (Z l))) := by
  intro a t b u n
  apply names_disjoint
  refine disjoint_left.mpr fun k y w => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp y
  obtain ⟨j,_,g⟩ := mem_image.mp w
  exact n (p.unique a t b u x j g.symm).1

lemma parts (i : l ∈ T) : names (pads (Z l)) ⊆ c.blocks (patch Q r (centerOf c Z l)) := by
  apply names_subset
  intro j h
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact p.fits i _

end Weave
end Tile
end Chiral
end Magnets
