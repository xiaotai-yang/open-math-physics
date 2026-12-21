import JointAreaLaws.Simultaneous.Uniform

/-!
The simultaneous lower bound of Appendix A, equation (110) of
`joint-area-laws-revised.pdf`. For each temperature and maximum
distance the same box, same square and same Hamiltonian work for all
the canonical exterior regions. The line bound can use the very same
dimension bound and coefficient.
-/
noncomputable section
namespace JointAreaLaws
open Real Simultaneous

def SimultaneousLowerBounds : Prop :=
  ∃ (d R : ℕ) (c C p l u b₀ : ℝ),
    0 < d ∧ 0 < R ∧ 0 < c ∧ 0 < C ∧ 0 < p ∧ 0 < l ∧ 0 < u ∧ 0 < b₀ ∧
    ∀ b ≥ b₀, LineExample d R b c ∧
      ∀ rMax : ℕ,1 ≤ rMax → SimultaneousPlane d b c C p l u rMax

theorem SimultaneousPlane.lower {d n : ℕ} {b c C p l u c' : ℝ}
    (h : SimultaneousPlane d b c C p l u n) (hb : 0 < b) (hc : c' ≤ c) :
    SimultaneousPlane d b c' C p l u n := by
  obtain ⟨Λ,H,A,sq,lo,hi,hr⟩ := h
  refine ⟨Λ,H,A,sq,lo,hi,fun r h₁ h₂ => ?_⟩
  obtain ⟨Z,hz,hg,he⟩ := hr r h₁ h₂
  refine ⟨Z,hz,hg,le_trans ?_ he⟩
  unfold planeRate
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (sqrt_nonneg _)) (Real.rpow_nonneg (log_nonneg (by linarith)) _)) (exp_pos _).le

theorem simultaneous_lower_bounds : SimultaneousLowerBounds := by
  let c := min (1/1000000000000) prefactor
  have hc : 0 < c := lt_min (by norm_num) prefactor_pos
  have hb : 0 < 3*minimum := mul_pos (by norm_num) minimum_pos
  have hd : 128 ≤ dimension := by
    exact Scales.dimension_le.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_right _ (by decide)))
  refine ⟨dimension,2,c,velocity,Scales.power,1/2,6,
    max (3*minimum) (Lower.Tape.budgetFor 8),positive_dimension,by decide,hc,velocity_pos,
    Scales.power_pos,by norm_num,by norm_num,hb.trans_le (le_max_left _ _),?_⟩
  intro b h
  obtain ⟨hl,hu⟩ := max_le_iff.mp h
  exact ⟨(matching_line b hu).weaken hd (min_le_left _ _),
    fun n _ => (physical hl n).lower (hb.trans_le hl) (min_le_right _ _)⟩

theorem SimultaneousLowerBounds.specialize (h : SimultaneousLowerBounds) : MatchingLowerBounds := by
  obtain ⟨d,R,c,C,p,l,u,b₀,hd,hR,hc,hC,hp,hl,hu,hb,he⟩ := h
  exact ⟨d,R,c,C,p,l,u,b₀,hd,hR,hc,hC,hp,hl,hu,hb,fun b h =>
    ⟨(he b h).1,fun r hr => ((he b h).2 r hr).specialize hr le_rfl⟩⟩

/-- A second derivation of the lower bound of the short TeX, by
specialization from the stronger quantifier order. -/
theorem matching_from_simultaneous : MatchingLowerBounds :=
  simultaneous_lower_bounds.specialize

end JointAreaLaws
