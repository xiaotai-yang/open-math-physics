import ThermalSeparability.Separable.Minimax
import ThermalSeparability.Receivers.Panel

/-! The dual test formulation is equivalent to approximation in the
PPT measurement norm by a single convex combination of product states. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem admissible_convex (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Convex ℝ {M : Op (A × B) | Admissible M} := by
  intro X hX Y hY a b ha hb he
  have h₁ : Admissible X := hX
  have h₂ : Admissible Y := hY
  have hbnd (P Q : Op (A × B)) (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) :
      ‖a • P + b • Q‖ ≤ 1 := by
    apply (norm_add_le _ _).trans
    erw [← Complex.coe_smul a P,← Complex.coe_smul b Q]
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb]
  exact ⟨(h₁.1.smul (show IsSelfAdjoint a from star_trivial _)).add
    (h₂.1.smul (show IsSelfAdjoint b from star_trivial _)),
    hbnd _ _ h₁.2.1 h₂.2.1,hbnd _ _ h₁.2.2 h₂.2.2⟩

theorem eval_mean (M : Op A) (ρ : State A) :
    evaluation M ρ.mat = (ρ.mean M).re := eval_swap _ _

theorem top_product (ρ : State (A × B)) (M : Op (A × B)) :
    ∃ (α : State A) (β : State B), productBound M ((α.prod β).mean M).re := by
  have hne : (products A B).Nonempty := ⟨_,left ρ,right ρ,rfl⟩
  obtain ⟨_,⟨α,β,rfl⟩,h⟩ := (compact_products A B).exists_isMaxOn hne
    (evaluation M).continuous_of_finiteDimensional.continuousOn
  refine ⟨α,β,fun τ η => ?_⟩
  rw [← eval_mean,← eval_mean]
  exact h (show (τ.prod η).mat ∈ products A B from ⟨_,_,rfl⟩)

theorem upper_from_products {ρ : State (A × B)} {ε : ℝ}
    (h : ∀ M : Op (A × B), Admissible M → ∀ t : ℝ, productBound M t →
      (ρ.mean M).re - t ≤ ε) : PPTApprox ρ ε := by
  let S := {X : Op (A × B) | Separable X}
  have cv : Convex ℝ S := convex_convexHull ℝ (products A B)
  have ne : S.Nonempty := ⟨_, product_separable (left ρ) (right ρ)⟩
  have he (M : Op (A × B)) (hm : Admissible M) :
      ∃ X ∈ S, evaluation M (ρ.mat - X) ≤ ε := by
    obtain ⟨α,β,hb⟩ := top_product ρ M
    exact ⟨_,product_separable α β,by rw [map_sub,eval_mean,eval_mean]; exact h M hm _ hb⟩
  obtain ⟨X,hX,hall⟩ := minimax S _ cv (compact_sep _ _) ne (admissible_convex _ _) _ _ he
  obtain ⟨γ,rfl⟩ := Separable.state hX
  exact ⟨γ,hX,hall⟩

theorem productBound.on_sep {M : Op (A × B)} {h : ℝ} (hm : productBound M h) {X : Op (A × B)}
    (hx : Separable X) : evaluation M X ≤ h := by
  have hs : products A B ⊆ evaluation M ⁻¹' Set.Iic h := by
    rintro _ ⟨α,β,rfl⟩
    change evaluation M (α.prod β).mat ≤ h
    rw [eval_mean];exact hm _ _
  exact convexHull_min hs ((convex_Iic h).linear_preimage _) hx

theorem PPTApprox.test {ρ : State (A × B)} {ε : ℝ} (hp : PPTApprox ρ ε)
    {M : Op (A × B)} (hm : Admissible M) {h : ℝ} (hb : productBound M h) :
    (ρ.mean M).re - h ≤ ε := by
  obtain ⟨γ,hs,he⟩ := hp
  have hh : evaluation M (ρ.mat - γ.mat) ≤ ε := he M hm
  rw [map_sub,eval_mean] at hh
  linarith [hb.on_sep hs]

theorem upper_two {ρ : State (A × B)} {M : Op (A × B)} (hm : Admissible M)
    {h : ℝ} (hb : productBound M h) : (ρ.mean M).re - h ≤ 2 := by
  have he (ν : State (A × B)) : |(ν.mean M).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((ν.mean_bound _).trans hm.2.1)
  linarith [(abs_le.mp (he ρ)).2,(abs_le.mp (he ((left ρ).prod (right ρ)))).1,
    hb (left ρ) (right ρ)]

end ThermalSeparability
