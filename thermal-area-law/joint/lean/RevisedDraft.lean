import JointAreaLaws
import ThermalSeparability.Theorems

/-!
Optional link to the later revision of the short draft. Its new fourth
theorem is proved in the neighboring ThermalSeparability project, which
counts inner boundary sites. Here we convert the estimate to crossing
edges and use the same physical Hamiltonian as Theorems 1–3.
-/
noncomputable section
namespace JointAreaLaws.Manuscript
open Gibbs Real Finset
open ThermalSeparability
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Every inner boundary site is the initial vertex of a crossing edge. -/
theorem inner_le_edges {D d : ℕ} (Λ : Box D d) (A : Λ.Region) :
    (ThermalSeparability.inner Λ A).card ≤ Λ.boundary A := by
  classical
  let E := univ.filter fun e : Λ.Point × Λ.Point =>
    e.1 ∈ A ∧ e.2 ∉ A ∧ Λ.distance e.1 e.2 = 1
  have he : ThermalSeparability.inner Λ A ⊆ E.image Prod.fst := by
    intro x hx
    obtain ⟨ha,y,hy,hd⟩ := mem_filter.mp hx
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,ha,hy,hd⟩,rfl⟩
  exact (card_le_card he).trans card_image_le

/-- Theorem 4 of the revised TeX. The distance is a minimum with both
marginals fixed, measured in the full trace norm. -/
theorem theorem4 (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ K c : ℝ,0 < K ∧ 0 < c ∧ ∀ β J : ℝ,∀ hβ : 0 < β,0 < J →
    ∀ (Λ : Box D d) (H : Λ.Local R J) (A C : Λ.Region) (r : ℕ) (dis : Disjoint A C),
      Λ.Gap A C r →
      sepDistance (joint Λ (H.atBeta hβ).σ dis) ≤
        min 2 (K * √(min (Λ.boundary A) (Λ.boundary C):ℕ) *
          (β*J/(1+β*J))^(c*r:ℝ)) := by
  obtain ⟨K,c,hK,hc,h⟩ := thermal_separation D d R hR
  refine ⟨K,c,hK,hc,?_⟩
  intro β J hβ hJ Λ H A C r dis gap
  have hh := distance_iff.mpr (h _ (mul_pos hβ hJ).le Λ (H.atBeta hβ) A C r dis gap)
  apply hh.trans
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_right _ (by unfold ratio;positivity)
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr
    (min_le_min (inner_le_edges Λ A) (inner_le_edges Λ C)))) hK.le

/-- The additional claim can be used alongside every original result. -/
theorem revised : Results ∧ ThermalSeparability.SeparationLaw :=
  ⟨paper,thermal_separation⟩

end JointAreaLaws.Manuscript
