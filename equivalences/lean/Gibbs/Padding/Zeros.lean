import Gibbs.Padding.Energy

/-! # Arbitrarily weak complex onsite perturbations give a zero on an open cut -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
theorem zeros (s : Strong K) (p : 0 < δ) :
    ∃ S ∈ localize (family K), ∃ V : Interaction 2, RangeOn S.sites V 0 ∧
      Incident S.sites V δ ∧ partition (S.energy.mat + total S.sites V) = 0 := by
  by_contra h
  apply obstruction s (half_pos p)
  intro k r A t l u v b j
  have e := field_incident (Λ := square k) (r := r) p.le
    (show ∀ i, ‖v i‖ ≤ δ from fun i => (b i).trans_eq (mul_div_cancel₀ _ two_ne_zero))
  apply h
  refine ⟨exposed K r A t,exposed_mem l u,direct r v,field_range,e,?_⟩
  exact (partition_value K r A t v).trans j

theorem fails (s : Strong K) : ¬ZeroFree (localize (family K)) := by
  intro a
  obtain ⟨δ,p,u⟩ := a 0
  obtain ⟨S,i,V,r,b,e⟩ := zeros s p
  exact u S i V r b e

end Gibbs.Padding
