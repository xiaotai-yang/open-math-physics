import Gibbs.Decay.Barrier

/-! # Exponential decay by the supporting-function test -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {f g : ℝ → ℝ}

lemma compare (p : 0 ≤ u) (c : ContinuousOn f (Icc 0 u)) (h : Supported f u) :
    f u ≤ f 0 := by
  have k : Tendsto (fun x : ℝ => f u - x*u) (𝓝[>] 0) (𝓝 (f u)) := by
    simpa using (tendsto_const_nhds (x := f u) |>.sub
      ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).mul_const u))
  exact le_of_tendsto k (eventually_mem_nhdsWithin.mono fun _ r => barrier p c h r)

lemma integrating (p : 0 ≤ u) (c : ContinuousOn f (Icc 0 u))
    (h : ∀ t ∈ Ioc 0 u, ∃ (g : ℝ → ℝ) (a : ℝ), HasDerivAt g a t ∧
      α * f t ≤ -a ∧ g t = f t ∧ ∀ s ∈ Icc 0 u, g s ≤ f s) :
    f u ≤ exp (-α*u) * f 0 := by
  let w := fun s => exp (α*s)
  have b (s : ℝ) : HasDerivAt w (w s * α) s := by
    simpa only [w,mul_one] using (((hasDerivAt_id' s).const_mul α).exp)
  have a : Continuous w := continuous_iff_continuousAt.mpr fun s => (b s).continuousAt
  have l : Supported (w*f) u := by
    intro t i
    obtain ⟨g,r,d,l,e,q⟩ := h t i
    refine ⟨_,_,(b t).mul d,?_,by simp only [Pi.mul_apply,e],fun s j => ?_⟩
    · rw [e,mul_assoc,←mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (le_neg_iff_add_nonpos_right.mp l)
    · exact mul_le_mul_of_nonneg_left (q s j) (exp_pos _).le
  have m := compare p (a.continuousOn.mul c) l
  rw [neg_mul,Real.exp_neg,←div_eq_inv_mul,le_div_iff₀' (exp_pos _)]
  simpa only [Pi.mul_apply,w,mul_zero,exp_zero,one_mul] using m

end Gibbs.Decay
