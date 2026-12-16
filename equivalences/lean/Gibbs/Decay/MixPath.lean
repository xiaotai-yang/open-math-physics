import Gibbs.Decay.Regularize
import Gibbs.Decay.Evolution
import Gibbs.CKG.Output

/-! # Adding a fixed faithful equilibrium to the whole trajectory -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

lemma station_mem (h : Stationary L B) (T : State κ) :
    Stationary (amplify L κ) (B.prod T) := by
  intro A
  induction A using Remote.tensor_induction with
  | zero => simp
  | add A C x y => rw [map_add,State.mean_add,x,y,zero_add]
  | tensor X Y => rw [amplify_tensor,State.prod_mean,h,zero_mul]

lemma mix_mem (S : State μ) (T : State κ) (g : ρ.Marginal η) (p : a ∈ Icc (0:ℝ) 1) :
    (mix (S.prod T) ρ a).Marginal (mix T η a) := by
  intro X
  rw [is_mix _ _ p _,is_mix T η p X,State.prod_marginal,g]

lemma mix_run {R : ℝ → State μ} (g : Run L S R) (h : Stationary L B)
    (p : a ∈ Icc (0:ℝ) 1) :
    Run L (mix B S a) (fun t => mix B (R t) a) := by
  refine ⟨by rw [g.start],fun t i A => ?_⟩
  rw [is_mix B (R t) p A,is_mix B S p _,g.map t i,flow_stationary _ h]

lemma standard (η : State κ) : ∃ T : State κ, T.Faithful := by
  letI : Nonempty κ := η.has_index
  let Q : Energy κ := Energy.ofHermitian 0 isHermitian_zero
  exact ⟨Q.gibbs,Q.faithful⟩

end Gibbs.Decay
