import Gibbs.Dilute.Factor

/-! # Expanding a product by the exact union of its two subsets -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

def pairs (S : Finset α) := (S.powerset ×ˢ S.powerset).filter fun p => p.1 ∪ p.2 = S

lemma mem_pairs {P : Finset α × Finset α} : P ∈ pairs S ↔ P.1 ∪ P.2 = S := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => ?_⟩
  rw [← h]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr subset_union_left,
    mem_powerset.mpr subset_union_right⟩,rfl⟩

lemma pairs_fiber (u : T ⊆ S) :
    pairs T = (S.powerset ×ˢ S.powerset).filter (fun p => p.1 ∪ p.2 = T) := by
  ext p
  rw [mem_pairs,mem_filter]
  refine ⟨fun e => ⟨?_,e⟩,fun e => e.2⟩
  have a : p.1 ∪ p.2 ⊆ S := e.symm ▸ u
  exact mem_product.mpr ⟨mem_powerset.mpr (subset_union_left.trans a),
    mem_powerset.mpr (subset_union_right.trans a)⟩

variable {β : Type*} [Ring β]

def fuse (u v : Finset α → β) (S : Finset α) := ∑ p ∈ pairs S, u p.1 * v p.2

lemma Z_fuse (u v : Finset α → β) (S : Finset α) :
    Z (fuse u v) S = Z u S * Z v S := by
  have j : ∀ p ∈ S.powerset ×ˢ S.powerset, p.1 ∪ p.2 ∈ S.powerset := by
    intro p i
    obtain ⟨l,r⟩ := mem_product.mp i
    exact mem_powerset.mpr (union_subset (mem_powerset.mp l) (mem_powerset.mp r))
  rw [Z,Z,Z,sum_mul_sum,← sum_product',← sum_fiberwise_of_maps_to
    (g := fun p : Finset α × Finset α => p.1 ∪ p.2) j (fun p => u p.1 * v p.2)]
  exact sum_congr rfl fun _ i => by rw [fuse,pairs_fiber (mem_powerset.mp i)]

lemma of_Z_mul {w u v : Finset α → β} (d : Disjoint A B)
    (h : ∀ U ⊆ A, ∀ V ⊆ B, Z w (U ∪ V) = Z u U * Z v V) :
    w (A ∪ B) = u A * v B := by
  let t (C : Finset α) := u (C ∩ A) * v (C ∩ B)
  have e (C : Finset α) (s : C ⊆ A ∪ B) : Z w C = Z t C := by
    have j : Disjoint (C ∩ A) (C ∩ B) := d.mono inter_subset_right inter_subset_right
    rw [← cut_join s,h _ inter_subset_right _ inter_subset_right]
    symm
    apply Z_mul j
    intro U m V n
    have a := m.trans inter_subset_right
    have b := n.trans inter_subset_right
    dsimp only [t]
    rw [join_left d a b,join_right d a b]
  exact (Z_injective e).trans (by dsimp [t];rw [join_left d (Subset.refl A) (Subset.refl B),
    join_right d (Subset.refl A) (Subset.refl B)])

lemma Factors.fuse {γ : Type*} [CommRing γ] {u v : Finset α → γ}
    (a : Factors G S u) (b : Factors G S v) : Factors G S (Dilute.fuse u v) := by
  intro A i B j d
  apply of_Z_mul d.disjoint
  intro U l V r
  have k := d.shrink l r
  rw [Z_fuse,Z_fuse,Z_fuse,a.sum _ (l.trans i) _ (r.trans j) k,b.sum _ (l.trans i) _ (r.trans j) k,
    mul_mul_mul_comm]


end Gibbs.Dilute
