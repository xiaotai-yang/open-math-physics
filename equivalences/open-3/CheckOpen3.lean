import Gibbs.Open3

/-!
# Statement checks for the two Open 3 cells

Use the exact predicates in the project’s CheckTables.lean. Both existential
statements are projections of the same theorem. The additional checks
keep the sample-level noncommutativity and physical field visible.
-/

namespace Gibbs

-- 1.11.2  higher dimensions, global
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust F ∧ ¬ZeroFree F := by
  obtain ⟨F,u,g,_⟩ := robust_not_zeroFree hd
  exact ⟨F,u,g⟩

-- 1.11.3  higher dimensions, local
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust (localize F) ∧ ¬ZeroFree (localize F) := by
  obtain ⟨F,u,_,l⟩ := robust_not_zeroFree hd
  exact ⟨F,u,l⟩

open Open3

-- A single intrinsically noncommuting family. Here the range-zero
-- perturbation can even be required to be skew-adjoint.
example {d : ℕ} (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust (localize F) ∧
      (∀ S ∈ F, Noncommuting S) ∧ ¬ UniformCommuting F ∧
      ∀ δ : ℝ, 0 < δ → ∃ S ∈ F, ∃ V : Interaction d,
        RangeOn S.sites V 0 ∧ Incident S.sites V δ ∧
        star (total S.sites V) = -total S.sites V ∧
        ¬ Commute S.energy.mat (total S.sites V) ∧
        partition (S.energy.mat + total S.sites V) = 0 := by
  obtain ⟨F,r,_,⟨l,_⟩,i,_,z⟩ := Verified.open_three hd
  refine ⟨F,r,l,i.each,i.unbounded,?_⟩
  intro δ p
  obtain ⟨S,k,P,w,h,a,b⟩ := z δ p
  exact ⟨S,k,_,field_range,h.size.mpr a,h.skew b,h.commutator,h.zero⟩

#print axioms robust_not_zeroFree
#print axioms Verified.open_three
#print axioms Open3.Construction.uniform
#print axioms Open3.intrinsic_counterexamples
#print axioms Open3.generic_counterexamples
#print axioms Open3.multiplicities

end Gibbs
