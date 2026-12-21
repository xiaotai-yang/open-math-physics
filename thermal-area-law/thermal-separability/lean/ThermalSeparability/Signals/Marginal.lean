import ThermalSeparability.Bridge.Scale

/-! The two estimates used in Section 7, stated for an arbitrary pair
of ends and the actual three-register reduction of the full purification.
The strip can be short, and neither region has to fill a level. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Signals
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {ε δ : ℝ}

theorem Comparison.mono {Z : Op (X × Y)} (h : Comparison Z ε) (k : ε ≤ δ) :
    Comparison Z δ := by
  obtain ⟨D,g,a,b,c⟩ := h
  exact ⟨D,g,a.trans k,b,c⟩

theorem simple_pair (ρ : State (X × Y)) (h : 2 ≤ ε) :
    PPTApprox ρ ε ∧ Comparison ρ.mat ε := by
  refine ⟨upper_from_products (fun _ hm _ hb => (upper_two hm hb).trans h),?_⟩
  have hz : trNorm (0:Op (X × Y)) ≤ 1 :=
    ((trNorm_eq_zero_iff _).mpr rfl).trans_le zero_le_one
  exact ⟨0,isHermitian_zero,by rw [sub_zero,trNorm_state];linarith,hz,hz⟩

/-- The canonical marginal on A, its mirror, and the physical C. -/
def mirrored {D d : ℕ} {Λ : Box D d} {A C : Λ.Region}
    (ρ : State Λ.Config) (dis : Disjoint A C) :=
  flipState (Bridge.external ρ dis.symm)

theorem strip_marginals (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧
      ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d) (H : Λ.Local R b) (A C : Λ.Region) (l p : ℕ),
        Strip Λ A C l p → A.Nonempty → C.Nonempty → ∀ (dis : Disjoint A C),
        let τ := mirrored H.σ dis
        let e := M*(1+p)*exp (-c*l/b)
        PPTApprox τ e ∧ Comparison τ.mat e := by
  by_cases hd : 1 ≤ d
  · obtain ⟨K,hK,k⟩ := strip_any D d R hR
    obtain ⟨U,c,hU,hc,u⟩ := canonical_comparison D d R hR
    let B := Bridge.budget D d R K U
    let M := max (2*exp 1) ((pptConstant+58)*B)
    let W := Bridge.scale D d R c
    have hw : 0 < W := Bridge.scale_pos D hd hc
    have hM : 0 < M := lt_max_of_lt_left (by positivity)
    refine ⟨M,1/W,hM,by positivity,?_⟩
    intro b hb Λ H A C l p P ha hc' dis τ e
    have h₀ := zero_lt_one.trans_le hb
    let T := (l:ℝ)/(W*b)
    have ht : W*b*T = l := mul_div_cancel₀ _ (by positivity)
    have he : e = M*(1+p)*exp (-T) := by unfold e T;congr 2;ring
    rw [he]
    rcases le_total T 1 with small|large
    · have t : 1 ≤ exp 1 * exp (-T) := by rw [←exp_add,one_le_exp_iff];linarith
      have v : 2*exp 1 ≤ M*(1+p) := (le_max_left _ _).trans
        (le_mul_of_one_le_right hM.le (by simp))
      exact simple_pair _ ((show 2 ≤ 2*exp 1*exp (-T) by linarith only [t]).trans
        (mul_le_mul_of_nonneg_right v (exp_pos _).le))
    have hi : Canonical.EntropyBound Λ H.σ (K*b) := fun A C l p P hl => k b hb Λ H A C l p P hl
    have hdec : Bridge.Decay H.σ b U c := fun A C r dis gap =>
      (u _ hb _ H A C r dis gap).trans (min_le_right _ _)
    have w := Bridge.zone (p:=p) hR hb hc hK hU hi hdec large ht
    obtain ⟨a,t⟩ := Signals.both P w (by omega) ha hc' (Bridge.external_reference H.σ dis.symm)
    have hB : 0 ≤ B*(1+p) := zero_le_one.trans w.large
    have m : (pptConstant+58)*(B*(1+p))*exp (-T) ≤ M*(1+p)*exp (-T) := by
      rw [←mul_assoc (pptConstant+58)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (exp_pos _).le
    refine ⟨a.mono (le_trans ?_ m),(t.to_comparison (by positivity)).mono (le_trans ?_ m)⟩
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hB) (exp_pos _).le
    · have h := mul_nonneg (mul_nonneg Bridge.ppt_pos.le hB) (exp_pos (-T)).le
      unfold B at h ⊢
      linarith only [h]
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intro _ _ Λ
    exact (hd Λ.size_pos).elim

end ThermalSeparability
