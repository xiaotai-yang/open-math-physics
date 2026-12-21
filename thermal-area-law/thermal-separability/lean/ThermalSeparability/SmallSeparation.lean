import ThermalSeparability.Small.Conclusion

/-! Separation for a small physical end. The prefactor is linear in
its volume and the exponent is uniform in the temperature. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

theorem separation_small_left (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ N : ℕ, ∃ M c : ℝ, D ≤ N ∧ 0 < M ∧ 0 < c ∧
      ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ)
        (dis : Disjoint A C), Λ.Gap A C r → N*A.card ≤ r →
        Approx (joint Λ H.σ dis) (M*A.card*exp (-c*r/b)) := by
  obtain ⟨N,hN⟩ := Small.remote D d hR
  by_cases hd : 1 ≤ d
  · obtain ⟨U,c,hU,hc,k⟩ := canonical_comparison D d R hR
    let W := Bridge.scale D d R c
    let M := max (2*exp 1) (64 * Small.factor d U)
    have hw : 0 < W := Bridge.scale_pos D hd hc
    refine ⟨N,M,1/(4*W),hN.dim,lt_max_of_lt_left (by positivity),by positivity,?_⟩
    intro b hb Λ H A C r dis gap far
    have h₀ := zero_lt_one.trans_le hb
    let T := (r:ℝ)/(W*b)
    have e : W*b*T = r := mul_div_cancel₀ _ (by positivity)
    rw [show -(1/(4*W))*(r:ℝ)/b = -T/4 by unfold T;ring]
    rcases le_total T 1 with small|large
    · apply (approx_two _).mono
      obtain ⟨x,hx,_,_,_⟩ := gap.1
      have a : (1:ℝ) ≤ A.card := by exact_mod_cast (card_pos.mpr ⟨x,hx⟩ : 1 ≤ A.card)
      have t : 1 ≤ exp 1 * exp (-T/4) := by rw [←exp_add,one_le_exp_iff];linarith
      have v : 2*exp 1 ≤ M*A.card :=
        (le_max_left _ _).trans (le_mul_of_one_le_right
          (lt_max_of_lt_left (by positivity : 0 < 2*exp 1)).le a)
      exact (show 2 ≤ 2*exp 1*exp (-T/4) by linarith only [t]).trans
        (mul_le_mul_of_nonneg_right v (exp_pos _).le)
    have he : Bridge.Decay H.σ b U c := fun A C r dis gap =>
      (k _ hb _ H A C r dis gap).trans (min_le_right _ _)
    apply (Small.outside H hb hR hN hc hU he dis gap far large e).mono
    rw [neg_div, sqrt_negative,show -(T/2)/2= -T/4 by ring,
      ←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (exp_pos _).le
  · refine ⟨N,1,1,hN.dim,zero_lt_one,zero_lt_one,?_⟩
    intro _ _ Λ
    exact (hd Λ.size_pos).elim

theorem small_separation (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ N : ℕ, ∃ M c : ℝ, D ≤ N ∧ 0 < M ∧ 0 < c ∧
      ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region) (r : ℕ)
        (dis : Disjoint A C), Λ.Gap A C r → N*min A.card C.card ≤ r →
        Approx (joint Λ H.σ dis) (M*(min A.card C.card:ℕ)*exp (-c*r/b)) := by
  obtain ⟨N,M,c,hN,hM,hc,k⟩ := separation_small_left D d R hR
  refine ⟨N,M,c,hN,hM,hc,?_⟩
  intro b hb Λ H A C r dis gap far
  rcases le_total A.card C.card with e|e
  · rw [min_eq_left e] at far ⊢
    exact k _ hb _ H A C _ dis gap far
  rw [min_eq_right e] at far ⊢
  exact (k _ hb _ H C A _ dis.symm (gap_flip gap) far).flip.congr (Bridge.joint_swap _ dis)

end ThermalSeparability
