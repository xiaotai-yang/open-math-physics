import Gibbs.Production.Sampler

/-! # A maximum principle with lower supports -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {f g : ℝ → ℝ}

lemma left_max (p : 0 < t) (q : t ≤ u) (h : HasDerivAt f a t)
    (m : ∀ s ∈ Icc 0 u, f s ≤ f t) : 0 ≤ a := by
  apply ge_of_tendsto h.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (neg_lt_zero.mpr p))] with s l k
  change s < 0 at l
  change -t < s at k
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr l.le)
    (sub_nonpos.mpr (m _ ⟨by linarith,by linarith⟩))

def Supported (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 u, ∃ (g : ℝ → ℝ) (a : ℝ), HasDerivAt g a t ∧
    a ≤ 0 ∧ g t = f t ∧ ∀ s ∈ Icc 0 u, g s ≤ f s

lemma barrier (p : 0 ≤ u) (c : ContinuousOn f (Icc 0 u)) (h : Supported f u)
    (r : 0 < x) : f u - x*u ≤ f 0 := by
  let w := fun t => f t - x*t
  have cw : ContinuousOn w (Icc 0 u) := c.sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨t,k,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p) cw
  have i : t = 0 := by
    by_contra j
    have l := lt_of_le_of_ne k.1 (Ne.symm j)
    obtain ⟨g,a,b,d,e,v⟩ := h t ⟨l,k.2⟩
    have y := b.sub ((hasDerivAt_id' t).const_mul x)
    have z : 0 ≤ a-x*1 := left_max l k.2 y fun s q => by
      change g s - x*s ≤ g t - x*t
      rw [e]
      exact (sub_le_sub_right (v s q) (x*s)).trans (m q)
    linarith
  have y : w u ≤ w t := m (right_mem_Icc.mpr p)
  simpa [w,i] using y

end Gibbs.Decay
