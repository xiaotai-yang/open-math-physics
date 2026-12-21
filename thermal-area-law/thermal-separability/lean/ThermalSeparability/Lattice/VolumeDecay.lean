import ThermalSeparability.Lattice.Volume

/-! A volume version of the global CMI estimate. We use the ordered
real-time bound, the same finite rectangle and the same tilted cutoff as
in JointAreaLaws. Only the estimate on its horizontal sides changes. -/
noncomputable section
namespace ThermalSeparability
open Matrix Gibbs JointAreaLaws CkgGap Real Finset
open JointAreaLaws.Box JointAreaLaws.Box.Window
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {D d R r K : ℕ} {Λ : Box D d} {b L : ℝ} {A G : Λ.Region}

theorem volume_far (H : Λ.Local R b) (gap : Λ.Gap A G r)
    (hR : 0 < R) (hb : 0 < b) (hd : R < r)
    (hK : 0 < K) (hk : 2*exp 2*velocity D d R ≤ K)
    (hL : 0 < L) (hl : volumeCost D R * (3:ℝ)^D ≤ L) (hm : 2*log d ≤ L)
    (hT : 1 ≤ cutoff K R r b) :
    Λ.cmi H.σ A G ≤ 136 * L * A.card * exp (-cutoff K R r b) := by
  let T := cutoff K R r b
  let B := 136 * L * A.card * exp (-T)
  let W := window H A G gap hd 0
  have hp := pd_state H.E.faithful
  have he : (W.slopeValue H.σ).re = Λ.cmi H.σ A G := by
    rw [slope_value]
    change Λ.cmi H.σ A G - H.σ.entropy H.σ = _
    rw [State.entropy_self,sub_zero]
  rw [← he]
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hB : 0 ≤ B := by unfold B; positivity
  apply rectangle_derivative ht hB (W.witness_diff H.σ hp) (W.witness_zero H.σ hp)
    (W.witness_deriv H.σ hp)
  intro z hz
  obtain ⟨hmem,hedge⟩ := rect_frontier hz
  have hc : 0 ≤ cosh z.im-1 := by
    nlinarith [cosh_growth z.im, sq_nonneg (exp (z.im/2)-1)]
  rcases hedge with h|h|h
  · have ez : z = z.im*Complex.I := by simpa [h] using (Complex.re_add_im z).symm
    conv_lhs => rw [ez]
    rw [witness]
    apply (ordered_locality H hR hb gap hd z.im (weight_ge_one hK hb) _
      (W.ell_ordered H.σ hp z.im)).trans
    apply exp_le_exp.mpr
    have h₁ : tailBudget (steps R r) (velocity D d R) b (JointAreaLaws.weight K b) z.im ≤
        exp (-T) * (128*(cosh z.im-1)) := by
      have e := time_weight hK (velocity_pos D R Λ.size_pos).le hk hb (abs_nonneg z.im) hT hmem.2.2
      rw [cosh_abs] at e
      exact e
    have h₂ : volumeCost D R * Λ.boundary A ≤ L * (A.card:ℝ) := by
      have harea : Λ.boundary A ≤ A.card * 3^D :=
        (edges_le_inner Λ A).trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))
      have harea' : (Λ.boundary A:ℝ) ≤ A.card * (3:ℝ)^D := by exact_mod_cast harea
      have h₃ := mul_le_mul_of_nonneg_left harea'
        (zero_le_one.trans (volume_one D R))
      linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg A.card)]
    calc
      _ ≤ L * A.card * (exp (-T) * (128*(cosh z.im-1))) :=
        mul_le_mul h₂ h₁ (tail_nonneg (weight_ge_one hK hb) _ _) (mul_nonneg hL.le (Nat.cast_nonneg _))
      _ ≤ _ := by
        change _ ≤ 136 * L * A.card * exp (-T) * (cosh z.im - 1)
        linarith only [mul_nonneg (mul_nonneg (mul_nonneg hL.le (Nat.cast_nonneg A.card)) (exp_pos (-T)).le) hc]
  · have ez : z = 1 + z.im*Complex.I := by simpa [h] using (Complex.re_add_im z).symm
    conv_lhs => rw [ez]
    exact (W.vertical_one H.σ hp _).trans (one_le_exp_iff.mpr (mul_nonneg hB hc))
  · apply (witness_dim W z hmem.1 hmem.2.1).trans
    apply exp_le_exp.mpr
    change 2 * log d * A.card ≤ _
    apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans
    have h₁ := le_mul_of_one_le_right
      (show 0 ≤ L*A.card by positivity) (exp_cosh_barrier hT h)
    change _ ≤ 136 * L * A.card * exp (-cutoff K R r b) * (cosh z.im - 1)
    linarith only [h₁,mul_nonneg (show 0 ≤ L*A.card*exp (-(cutoff K R r b)) by positivity) hc]

theorem volume_decay (D d R : ℕ) (hR : 1 ≤ R) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ ∀ b ≥ (1:ℝ), ∀ (Λ : Box D d)
      (H : Λ.Local R b) (A G : Λ.Region) (r : ℕ), Disjoint A G → Λ.Gap A G r →
      Λ.cmi H.σ A G ≤ M * A.card * exp (-c*r/b) := by
  let C := velocity D (max d 1) R
  have hc : 0 < C := velocity_pos _ _ (le_max_right _ _)
  obtain ⟨K,hk⟩ := exists_nat_gt (2*exp 2*C)
  have hK : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 2*exp 2*C).trans hk)
  let L := max (volumeCost D R * (3:ℝ)^D) (2*log d)
  have hL : 0 < L := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le (volume_one D R))
    (by positivity)) (le_max_left _ _)
  have hl : 2*log d ≤ L := le_max_right _ _
  have hrate : 0 < rate K R := by unfold rate; positivity
  refine ⟨(136+exp 1)*L*K,rate K R/2,by positivity, by positivity, ?_⟩
  intro b hb Λ H A G r dis gap
  have hb' := zero_lt_one.trans_le hb
  have haux : Λ.cmi H.σ A G ≤ (136+exp 1)*L*A.card*exp (-cutoff K R r b) := by
    by_cases hx : R < r ∧ 1 ≤ cutoff K R r b
    · have hv : 2*exp 2*velocity D d R ≤ K := by
        unfold C at hk
        rw [max_eq_left Λ.size_pos] at hk
        exact hk.le
      exact (volume_far H gap hR hb' hx.1 hK hv hL (le_max_left _ _) hl hx.2).trans (by
        gcongr; linarith [exp_pos 1])
    have ht : cutoff K R r b ≤ 1 := by
      rcases le_or_gt r R with hr|hr
      · have hs : steps R r ≤ 1 := by
          rw [steps,Nat.ceil_le,Nat.cast_one,div_le_one (by positivity)]
          exact_mod_cast hr
        have he := (cutoff_time hK R r hb').trans (show (steps R r:ℝ) ≤ 1 by exact_mod_cast hs)
        have hk' : (1:ℝ) ≤ K := by exact_mod_cast hK
        by_contra! h
        exact he.not_gt (one_lt_mul_of_le_of_lt (one_le_mul_of_one_le_of_one_le hk' hb) h)
      · exact le_of_not_ge fun h => hx ⟨hr,h⟩
    have ht' : 1 ≤ exp 1 * exp (-cutoff K R r b) := by
      rw [← exp_add,one_le_exp_iff]
      linarith
    apply ((Λ.cmi_le_mi H.σ dis).trans (mi_volume H.σ A)).trans
    apply (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg A.card)).trans
    calc
      _ ≤ L*A.card * (exp 1 * exp (-cutoff K R r b)) :=
        le_mul_of_one_le_right (by positivity) ht'
      _ ≤ _ := by linarith [show 0 ≤ L*A.card*exp (-cutoff K R r b) by positivity]
  apply haux.trans
  have hcut := (cutoff_decay hK hR r hb').trans
    (mul_le_mul_of_nonneg_left (decay_low hb hrate r) (Nat.cast_nonneg K))
  exact (mul_le_mul_of_nonneg_left hcut
    (show 0 ≤ (136+exp 1)*L*A.card by positivity)).trans_eq (by ring)

end ThermalSeparability
