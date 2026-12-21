import ThermalSeparability.Model
import ThermalSeparability.Separation

/-!
# Theorems in physical variables

Here the operators in H are the original interactions, β is a separate
input, and the state is the normalized matrix exponential by
`Interaction.matrix`. The infimum in `sepDistance` is attained by
`distance_minimum`. The constants are chosen before all physical data.
-/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {D d R r k : ℕ} {Λ : Box D d} {β J b : ℝ} {A C G : Λ.Region}

/-- Theorem 1, with the minimum, both exact marginal constraints and
the unhalved trace-norm cap. -/
theorem separation (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Λ : Box D d) (H : Interaction Λ) (β J : ℝ), H.finiteRange R →
        H.strength J → 0 ≤ β*J →
        ∀ (A C : Λ.Region) (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
        sepDistance (joint Λ (H.thermal β) dis) ≤
          min 2 (K * √(area Λ A C) * ((β*J)/(1+β*J))^(c*r:ℝ)) := by
  obtain ⟨K,c,hK,hc,f⟩ := thermal_separation D d R hR
  refine ⟨K,c,hK,hc,?_⟩
  intro Λ H β J hD hs hb A C r dis gap
  exact distance_iff.mpr (f _ hb _ (H.scaled hD hs hb) A C _ dis gap)

/-- Theorem 2, joint and scalar estimates with a common pair of constants. -/
theorem canonical (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Λ : Box D d) (H : Interaction Λ) (β J : ℝ), H.finiteRange R →
        H.strength J → 1 ≤ β*J →
        ∀ (A G : Λ.Region) (r : ℕ) (dis : Disjoint A G), Λ.Gap A G r →
        let ρ := ends Λ (H.thermal β) dis
        kms ρ ≤ min 2 (K * √(area Λ A G) * exp (-c*r/(β*J))) ∧
        ∀ M : Op (Λ.Basis A), ‖M‖ ≤ 1 → 0 ≤ kmsLoss ρ M ∧ kmsLoss ρ M ≤ kms ρ := by
  obtain ⟨K,c,hK,hc,f⟩ := canonical_comparison D d R hR
  refine ⟨K,c,hK,hc,?_⟩
  intro Λ H β J hD hs hb A G r dis gap
  let E := H.scaled hD hs (zero_le_one.trans hb)
  exact ⟨f _ hb _ E A G _ dis gap,scalar_comparison (faithful_relabel E.E.faithful _)⟩

/-- A sufficient separation for any strictly positive target accuracy. -/
theorem sufficient_distance (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Λ : Box D d) (H : Interaction Λ) (β J : ℝ), H.finiteRange R →
        H.strength J → 1 ≤ β*J →
        ∀ (A C : Λ.Region) (r : ℕ) (dis : Disjoint A C), Λ.Gap A C r →
        ∀ ε : ℝ, 0 < ε → (β*J)/c * log (K * √(area Λ A C)/ε) ≤ r →
        sepDistance (joint Λ (H.thermal β) dis) ≤ ε := by
  obtain ⟨K,c,hK,hc,f⟩ := low_temperature D d R hR
  refine ⟨K,c,hK,hc,?_⟩
  intro Λ H β J hD hs hb A C r dis gap ε he hr
  have h := zero_lt_one.trans_le hb
  have a := area_pos dis gap
  apply (distance_iff.mpr (f _ hb _ (H.scaled hD hs h.le) A C _ dis gap)).trans
  have t : log (K * √(area Λ A C)/ε) ≤ c*r/(β*J) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hr
    rw [le_div_iff₀ h];linarith only [hr]
  rw [neg_mul,neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  exact (div_le_iff₀ he).mp ((log_le_iff_le_exp (by positivity)).mp t) |>.trans_eq (mul_comm _ _)

/-- Exact fixed-marginal error at high temperature with the improved cutoff. -/
theorem exact_zero (H : Interaction Λ) (hs : H.strength J) (hb : 0 ≤ β*J)
    (hk : 1 ≤ k) (h : H.supportSize k) (ht : 4*k*(4*(d:ℝ))^k*(β*J) ≤ 1)
    (dis : Disjoint A C) : sepDistance (joint Λ (H.thermal β) dis) = 0 :=
  distance_zero.mpr ((H.fully_separable hs hb hk h ht).restrict dis)

end ThermalSeparability
