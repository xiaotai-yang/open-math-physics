import Magnets.Spin.Geometry

/-! # Disjoint finite blocks, with one sign measurement per block -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V X Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

variable {M r s n : ℕ} {E W : Finset (Edge d)} {e : Edge d} {a₀ : Site d} {τ₀ : Site d → Bool}


structure Cells (Λ Q : Region d) where
  part : Site d → Region d
  sub : ∀ x ∈ Q, part x ⊆ Λ
  disjoint : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (part x) (part y)
  key : Site d → Site d
  loc : ∀ x ∈ Q, key x ∈ part x

namespace Cells
variable (c : Cells Λ Q)

def blocks (I : Region d) := I.biUnion c.part

lemma of_mem (k : x ∈ I) : c.part x ⊆ c.blocks I :=
  subset_biUnion_of_mem _ k

lemma mono (i : I ⊆ J) : c.blocks I ⊆ c.blocks J :=
  biUnion_subset_biUnion_of_subset_left _ i

lemma inside (i : I ⊆ Q) : c.blocks I ⊆ Λ :=
  biUnion_subset.mpr fun _ h => c.sub _ (i h)

lemma size (g : ∀ x ∈ Q, (c.part x).card ≤ M) (i : I ⊆ Q) :
    (c.blocks I).card ≤ I.card*M :=
  card_biUnion_le_card_mul _ _ _ fun x h => g x (i h)

lemma outside (i : I ⊆ Q) (j : J ⊆ Q) (f : Disjoint I J) :
    c.blocks I ⊆ Λ \ c.blocks J := by
  refine subset_sdiff.mpr ⟨c.inside i,?_⟩
  rw [blocks,disjoint_biUnion_left]
  intro x k
  rw [blocks,disjoint_biUnion_right]
  exact fun y t => c.disjoint _ (i k) _ (j t) (fun e => disjoint_left.mp f k (e.symm ▸ t))

lemma away (i : I ⊆ Q) (k : x ∈ Q) (v : x ∉ I) : c.part x ⊆ Λ \ c.blocks I :=
  (c.of_mem (mem_singleton_self x)).trans
    (c.outside (singleton_subset_iff.mpr k) i (disjoint_singleton_left.mpr v))

lemma key_in (k : x ∈ Q) : c.key x ∈ Λ := c.sub _ k (c.loc _ k)

lemma inj : Set.InjOn c.key Q := by
  intro x i y j e
  by_contra d
  exact disjoint_left.mp (c.disjoint _ i _ j d) (c.loc _ i) (e.symm ▸ c.loc _ j)

def pins := Q.image c.key

lemma pins_sub : c.pins ⊆ c.blocks Q := by
  intro k h
  obtain ⟨x,t,rfl⟩ := mem_image.mp h
  exact c.of_mem t (c.loc _ t)

lemma count : c.pins.card = Q.card := card_image_of_injOn c.inj

end Cells

def patch (Q : Region d) (r : ℕ) (x : Site d) := hood Q {x} r

lemma mem_patch : y ∈ patch Q r x ↔ y ∈ Q ∧ Near r x y := by simp [patch,mem_hood]
lemma patch_sub : patch Q r x ⊆ Q := hood_sub
lemma center (h : x ∈ Q) : x ∈ patch Q r x := mem_patch.mpr ⟨h,near_self _ _⟩

lemma misses_patch (g : x ∉ hood Q I r) (k : x ∈ Q) :
    Disjoint (patch Q r x) I := by
  exact disjoint_left.mpr fun y m i =>
    g (mem_hood.mpr ⟨k,y,i,(mem_patch.mp m).2.symm⟩)

def zone (Q : Region d) (W : Finset (Edge d)) (r : ℕ) :=
  hood Q (W.biUnion ends) r

lemma misses_zone (g : x ∉ zone Q W r) (k : x ∈ Q) (h : e ∈ W) :
    Disjoint (patch Q r x) (ends e) :=
  Disjoint.mono_right (subset_biUnion_of_mem ends h) (misses_patch g k)

end Chiral
end Magnets
