import Gibbs.Crossing.Extend
import Gibbs.Conditioning.Exterior

/-! # Charge each crossing to a site just outside the cut -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

variable {X : Region d} {D : Interaction d}

lemma touch (h : X ∈ crossing Λ S) : ¬ Disjoint X S := by
  intro m
  obtain ⟨k,q⟩ := mem_sdiff.mp h
  have a := mem_supports.mp k
  exact q (mem_union_right _ (mem_supports.mpr ⟨a.1,subset_sdiff.mpr ⟨a.2,m⟩⟩))

lemma collar (h : X ∈ crossing Λ S) (p : Small X R) :
    ¬ Disjoint X (hood Λ S R \ S) := by
  obtain ⟨z,m,e⟩ := not_disjoint_iff.mp (touch h)
  obtain ⟨k,q⟩ := mem_sdiff.mp h
  have a := mem_supports.mp k
  have v : ¬ X ⊆ S := fun t => q (mem_union_left _ (mem_supports.mpr ⟨a.1,t⟩))
  obtain ⟨y,u,w⟩ := not_subset.mp v
  exact not_disjoint_iff.mpr ⟨y,u,mem_sdiff.mpr
    ⟨mem_hood.mpr ⟨a.2 u,z,e,p z m y u⟩,w⟩⟩

lemma pay (p : RangeOn Λ D R) (q : Incident Λ D J) (I : Region d) (s : ℕ) :
    cutMass Λ (hood Λ I s) D ≤
      J * (((hood Λ I (s+R)).card:ℝ) - (hood Λ I s).card) := by
  classical
  let E := crossing Λ (hood Λ I s)
  let G := E.filter (fun X => D X ≠ 0)
  have z : G ⊆ supports Λ := (filter_subset _ E).trans sdiff_subset
  have f : cutMass Λ (hood Λ I s) D = ∑ X ∈ G, ‖D X‖ := by
    apply (sum_subset (filter_subset _ E) _).symm
    intro X h j
    rw [not_ne_iff.mp (fun w => j (mem_filter.mpr ⟨h,w⟩)), norm_zero]
  rw [f,← Nat.cast_sub (card_le_card (hood_mono (Nat.le_add_right s R))),
    ← card_sdiff_of_subset (hood_mono (Nat.le_add_right s R))]
  refine q.budget (sdiff_subset.trans hood_sub) _ z ?_
  intro X u
  obtain ⟨k,w⟩ := mem_filter.mp u
  exact fun g => collar k (p X (z u) w)
    (g.mono_right (sdiff_subset_sdiff (double_hood le_rfl) Subset.rfl))

end Gibbs.Crossing
