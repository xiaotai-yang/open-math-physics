import Gibbs.Sweep.Selection

/-! # Any new crossing is close to an omitted site -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
def fringe (Λ W U : Region 2) (R : ℕ) := hood Λ (W \ U) R

lemma touches (x' : x ∈ U) (y' : y ∈ Λ) (k : y ∉ U) (d : Near R x y)
    (h : U ⊆ hood Λ I (t+width R)) (m : x ∉ fringe Λ (hood Λ I (t+width R)) U R) :
    x ∈ hood Λ I (t+width R) \ hood Λ I t ∧ Disjoint (hood Λ I t) (patch U R x) := by
  have w : y ∉ hood Λ I (t+width R) :=
    fun i => m (mem_hood.mpr ⟨hood_sub (h x'),y,mem_sdiff.mpr ⟨i,k⟩,d.symm⟩)
  have e : Disjoint (hood Λ I t) (patch U R x) := by
    apply disjoint_left.mpr
    intro z z' l
    obtain ⟨-,a,u,v⟩ := mem_hood.mp z'
    have r := (near_patch.mp l).2
    exact w (mem_hood.mpr ⟨y',a,u,((v.trans r.symm).trans d).mono
      (by unfold width;omega)⟩)
  exact ⟨mem_sdiff.mpr ⟨h x',fun q =>
    disjoint_left.mp e q (near_patch.mpr ⟨x',near_self _ _⟩)⟩,e⟩

lemma edge (h : U ⊆ hood Λ I (t+width R)) :
    Edge Λ U R ((hood Λ I (t+width R) \ hood Λ I t) ∪
      fringe Λ (hood Λ I (t+width R)) U R) := by
  intro x x' y y' k d
  by_cases v : x ∈ fringe Λ (hood Λ I (t+width R)) U R
  · exact mem_union_right _ v
  · exact mem_union_left _ (touches x' y' k d h v).1

end Gibbs.Sweep
