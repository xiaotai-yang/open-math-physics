import Gibbs.Padding.Zeros

/-! # Planar zero-freeness need not survive open restriction -/
namespace Gibbs
/-- Table 2 row 6, in dimension two. In the full systems the original
weak condition holds at every finite perturbation range. On the cuts
it fails already at range zero. -/
theorem Verified.planar_zero_local :
    ∃ F : Family 2, Regular F ∧ ZeroFree F ∧ ¬ZeroFree (localize F) := by
  obtain ⟨K,t⟩ := Terminals.large_penalty
  exact ⟨Padding.family K,Padding.regular t.1.1,Padding.global t.1,Padding.fails t⟩

end Gibbs
