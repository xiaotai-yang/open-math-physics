import Gibbs.Noisy.Separation

/-! # One extra layer beyond the two terminal rows -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
def outer (i : ↥(ends k)) : Site 2 := fun j =>
  if j = 1 then (if i.val 1 = 0 then -1 else (width k:ℤ)+1) else i.val j

def site (i : ↥(ends k)) : Region 2 := {i.val}
def pair (i : ↥(ends k)) : Region 2 := insert (outer i) (site i)

lemma site_inside (i : ↥(ends k)) : site i ⊆ square k :=
  singleton_subset_iff.mpr (ends_sub k i.property)

lemma site_nonempty (i : ↥(ends k)) : (site i).Nonempty := singleton_nonempty _

lemma pair_includes (i : ↥(ends k)) : site i ⊆ pair i := subset_insert _ _

lemma pair_inside (i : ↥(ends k)) : pair i ⊆ padded k := by
  apply insert_subset _ ((site_inside i).trans (inner _))
  refine mem_cube.mpr fun j => ?_
  have v := mem_cube.mp (ends_sub k i.property) j
  simp only [Pi.zero_apply] at v
  unfold outer
  split_ifs <;> omega

lemma pair_outside (i : ↥(ends k)) : ¬pair i ⊆ square k := by
  intro h
  have v := mem_cube.mp (h (mem_insert_self _ _)) 1
  simp only [outer,↓reduceIte,Pi.zero_apply] at v
  split at v <;> omega

lemma pair_near (i : ↥(ends k)) (h : x ∈ pair i) : Near 1 i.val x := by
  rcases mem_insert.mp h with rfl|h
  · intro j
    unfold outer
    split
    · subst j
      have y := width_grows k
      rcases mem_union.mp i.property with l|l <;> rw [heights l] <;> simp
      omega
    omega
  rw [mem_singleton.mp h]
  exact near_self _ _

end Gibbs.Padding
