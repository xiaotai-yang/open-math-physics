import Gibbs.Open3.Centers
import Gibbs.Open3.Implement

/-! # Row 11, global and local counterexamples for all d ≥ 3 -/
noncomputable section
namespace Gibbs.Open3
variable {d : ℕ} {c : Scales d} {ε : ℝ}
open Slab

/-- Only the original cubes, with one fixed positive transverse field strength. -/
def slabs (c : Scales d) (ε : ℝ) : Family d :=
  {L | ∃ (S : Slab d) (n : ℕ) (C : Region d),
    Slab.Instance c.e c.α S n C ∧ L = S.sample C c ε}

lemma slabs_center (h : 0 < ε) : slabs c ε ⊆ centers c ε := by
  rintro _ ⟨S,n,C,v,rfl⟩
  exact ⟨S,n,C,transverse S.edges ε,v,transverse_herm _ _,field_range,two_transverse h,rfl,rfl⟩

theorem realized (hd : 3 ≤ d) (a : Steady d (limitCost c) (density c) ε) :
    CofinalComparison (slabs c ε) := by
  refine ⟨c.t,c.e.K,growth,c.t_pos,c.t_lt,c.e.Kpos,growth_ge,?_⟩
  intro N Q
  obtain ⟨S,n,C,v,i,b⟩ := c.window.cofinal (Loop.frame hd) N Q
  obtain ⟨box,g⟩ := cover S.cube_sites 2
  obtain ⟨L,A,Γ,Φ,k,f⟩ := (v.layout.implement a g).compare v b
  exact ⟨_,⟨S,n,C,v,rfl⟩,v.layout.paths,S.m,L,A,Γ,Φ,i,k,f⟩

/-- The perturbations causing zeros have range zero. Each has a nonzero
commutator with the unperturbed Hamiltonian of its original sample. -/
theorem transverse_counterexample (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ Robust (localize F) ∧ OnsiteZeros F := by
  obtain ⟨c⟩ := scales d
  obtain ⟨ε,a⟩ := steady d (limitCost c) (density_pos c)
  obtain ⟨h,r⟩ := protected_family a (slabs_center a.pos)
  exact ⟨slabs c ε,h,r,(realized hd a).zeros⟩

end Gibbs.Open3

namespace Gibbs
variable {d : ℕ}

/-- Table 1 row 11. The same regular family refutes both implications. -/
theorem robust_not_zeroFree (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ (Robust F ∧ ¬ZeroFree F) ∧
      Robust (localize F) ∧ ¬ZeroFree (localize F) := by
  obtain ⟨F,h,r,n⟩ := Open3.transverse_counterexample hd
  exact ⟨F,h,Open3.two_columns r n⟩

end Gibbs
