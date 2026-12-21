import ThermalSeparability.Bridge.Scale

/-! The full conclusion of the trace separation argument for strips.
The width need not be minimal and neither end must fill its segment. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

theorem sqrt_negative (x : ℝ) : √(exp (-x)) = exp (-x/2) := by
  rw [show -x = -x/2 + -x/2 by ring,exp_add,←sq,sqrt_sq (exp_pos _).le]
  congr 1
  ring

open Bridge in
theorem strip_separation (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region) (l p : ℕ),
        Strip Λ A C l p → A.Nonempty → C.Nonempty → ∀ (dis : Disjoint A C),
          Approx (joint Λ H.σ dis) (M*(1+p)*exp (-c*l/b)) := by
  by_cases hd : 1 ≤ d
  · obtain ⟨K,hK,k⟩ := strip_any D d R hR
    obtain ⟨U,c,hU,hc,u⟩ := canonical_comparison D d R hR
    let M := max (2*exp 1) (finalCost * budget D d R K U)
    let W := scale D d R c
    have hw : 0 < W := scale_pos D hd hc
    refine ⟨M,1/(2*W),lt_max_of_lt_left (by positivity),by positivity,?_⟩
    intro b hb Λ H A C l p P ha hc' dis
    have h₀ := zero_lt_one.trans_le hb
    let T := (l:ℝ)/(W*b)
    have ht : W*b*T = l := mul_div_cancel₀ _ (by positivity)
    rw [show -(1/(2*W))*(l:ℝ)/b = -T/2 by unfold T;ring]
    rcases le_total T 1 with small|large
    · apply (approx_two _).mono
      have t : 1 ≤ exp 1 * exp (-T/2) := by rw [←exp_add,one_le_exp_iff];linarith
      have v : 2*exp 1 ≤ M*(1+p) :=
        (le_max_left _ _).trans (le_mul_of_one_le_right
          (lt_max_of_lt_left (by positivity : 0 < 2*exp 1)).le (by simp))
      exact (show 2 ≤ 2*exp 1*exp (-T/2) by linarith only [t]).trans
        (mul_le_mul_of_nonneg_right v (exp_pos _).le)
    have hi : Canonical.EntropyBound Λ H.σ (K*b) := fun A C l p P hl => k b hb Λ H A C l p P hl
    have hdec : Decay H.σ b U c := fun A C r dis gap =>
      (u _ hb _ H A C r dis gap).trans (min_le_right _ _)
    have w := zone (p:=p) hR hb hc hK hU hi hdec large ht
    apply (halves P w (by omega) ha hc' dis).mono
    rw [sqrt_negative,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (exp_pos _).le
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro _ _ Λ
    exact (hd Λ.size_pos).elim

end ThermalSeparability
