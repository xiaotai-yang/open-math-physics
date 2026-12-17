import Magnets.Coins.Project

/-! # Strict subcriticality supplies exponential slack -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

lemma finite_moment_deriv (p : ℝ) (K : Finset α) (f : Finset α → ℝ) :
    HasDerivAt (fun t => expect p K (fun F => exp (t*f F))) (expect p K f) 0 := by
  unfold expect
  apply HasDerivAt.fun_sum
  intro F _
  simpa only [zero_mul,exp_zero,one_mul] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (f F)).exp.const_mul (mass p K F))

lemma moment_small (k : expect p K f < 1) :
    ∃ b : ℝ, 0 < b ∧ expect p K (fun F => exp (b*f F)) < exp b := by
  have h := (Real.hasDerivAt_exp 0).sub (finite_moment_deriv p K f)
  rw [exp_zero] at h
  have u := (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (eventually_gt_nhds (sub_pos.mpr k))
  obtain ⟨b,p₀,e⟩ := ((show ∀ᶠ b in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < b from
    self_mem_nhdsWithin).and u).exists
  rw [slope_def_field] at e
  simp only [Pi.sub_apply,zero_mul,exp_zero,expect_const,sub_self,sub_zero] at e
  exact ⟨b,p₀,sub_pos.mp ((div_pos_iff_of_pos_right p₀).mp e)⟩

lemma moment_choice (k : expect p K f < 1) (M : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      exp (a*M) * expect p K (fun F => exp (b*f F)) ≤ exp b := by
  obtain ⟨b,h,q⟩ := moment_small k
  let z := expect p K (fun F => exp (b*f F))
  have c : ContinuousAt (fun t : ℝ => exp (t*M)*z) 0 := by fun_prop
  have v : exp (0*M)*z < exp b := by rwa [zero_mul,exp_zero,one_mul]
  have u := (c.continuousWithinAt (s := Set.Ioi 0)).eventually (eventually_lt_nhds v)
  obtain ⟨a,r,y⟩ := ((show ∀ᶠ a in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < a from
    self_mem_nhdsWithin).and u).exists
  exact ⟨a,b,r,h,y.le⟩

end Magnets
