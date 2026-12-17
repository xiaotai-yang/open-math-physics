import Magnets.Device.Layer

/-! # A locality bound for a parallel layer -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}

variable {u v : Gate (Bits Λ)} {N L : ℕ} {J₀ : ℝ}

variable {c : Cells Λ Q} {K ε η : ℝ} {h R f g : Site d → Op (Bits Λ)}
  {V₀ : Op (Bits Λ)} {k l t : ℕ} {Y Z : Region d}

open Purity
variable {ι : Type} {S T₀ : Finset ι} {D₀ : ι → Region d}
  {P A₀ B₀ H₀ : ι → Op (Bits Λ)} {v₀ : ι → Gate (Bits Λ)} {i : ι}


namespace Layer
variable (p : Layer S D₀ v₀)
include p

lemma single_inv (i : ι) (m : i ∈ S) (h : Supported (D₀ i) A) :
    turn p.gate⁻¹ A = turn (v₀ i)⁻¹ A := by
  apply (turn p.gate).injective
  change turn p.gate _ = turn p.gate _
  rw [turn_undo,p.single i m (preserves_of_support (p.supp i m) h),turn_undo]

lemma outside (h : Supported I A) (k : ∀ i ∈ S, Disjoint (D₀ i) I) :
    turn p.gate A = A := turn_away p.all h ((disjoint_biUnion_left ..).mpr k)

lemma circuit (t : X ⊆ c.blocks Q) (s : ∀ i ∈ S, D₀ i ⊆ X)
    (h : ∀ i ∈ S, ∀ x ∈ Q, ¬Disjoint (D₀ i) (c.part x) →
      D₀ i ⊆ c.blocks (patch Q r x)) : Circuit c X r p.gate := by
  refine ⟨p.plain,t,p.supports s,?_⟩
  intro x k a m j
  by_cases y : a.val ∈ S.biUnion D₀
  · obtain ⟨i,z,u⟩ := mem_biUnion.mp y
    have q := Supported.onsite a u j
    rw [p.single_inv i z q]
    exact (preserves_of_support (p.supp i z) q).weaken
      (h i z x k (not_disjoint_iff.mpr ⟨_,u,m⟩))
  rw [fixed_inv (turn_away p.all (Supported.onsite a (mem_singleton_self _) j)
    (disjoint_singleton_right.mpr y))]
  exact Supported.onsite _ (c.of_mem (center k) m) _

end Layer

lemma Cells.owner (h : x ∈ Q) (j : y ∈ Q) (t : ¬Disjoint (c.part x) (c.part y)) : x = y :=
  Classical.byContradiction fun e => t (c.disjoint _ h _ j e)

lemma Cells.spread (i : I ⊆ Q) (s : Small I r) (a : X ⊆ c.blocks I)
    (m : x ∈ Q) (h : ¬Disjoint X (c.part x)) : X ⊆ c.blocks (patch Q r x) := by
  obtain ⟨u,k,l⟩ := not_disjoint_iff.mp h
  obtain ⟨y,t,j⟩ := mem_biUnion.mp (a k)
  have e := c.owner (i t) m (not_disjoint_iff.mpr ⟨u,j,l⟩)
  subst x
  exact a.trans (c.mono fun z w => mem_patch.mpr ⟨i w,s y t z w⟩)

lemma Cells.apart_sets (p : ∀ i ∈ S, D₀ i ⊆ Q) (h : Apart S D₀) :
    Apart S (fun i => c.blocks (D₀ i)) :=
  fun i a j b e => (subset_sdiff.mp (c.outside (p _ a) (p _ b) (h i a j b e))).2

end Chiral
end Magnets
