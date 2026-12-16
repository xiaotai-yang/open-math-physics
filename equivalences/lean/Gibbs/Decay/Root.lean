import Gibbs.Decay.Evolution
import Gibbs.Ordered.Approximation

/-! # Continuity of canonical amplitudes at the boundary of state space -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

open Ordered CkgGap

def unflat (μ : Type) [Fintype μ] : E (μ × μ) →L[ℂ] Op μ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => Matrix.of fun i j => u (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma root_norm (S : State μ) : ‖S.eval sqrt‖ ≤ ‖unflat μ‖ := by
  have h := (unflat μ).le_opNorm (flat (S.eval sqrt))
  rw [flat_norm,lhs_root,mul_one] at h
  exact h

lemma root_limit {ι : Type} {l : Filter ι} {δ : ι → ℝ} {R : ι → State μ}
    (e : Tendsto δ l (𝓝 0))
    (p : ∀ᶠ i in l, ∀ A, ‖(R i).mean A - S.mean A‖ ≤ δ i*‖A‖) :
    Tendsto (fun i => (R i).eval sqrt) l (𝓝 (S.eval sqrt)) := by
  have v : Tendsto (fun i => flat ((R i).eval sqrt)) l (𝓝 (flat (S.eval sqrt))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have q : Tendsto (fun i => sqrt (δ i)) l (𝓝 0) := by simpa using e.sqrt
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ q
    filter_upwards [p] with i k
    change ‖flat ((R i).eval sqrt - S.eval sqrt)‖ ≤ _
    rw [flat_norm]
    exact Real.sqrt_le_sqrt ((R i).sqrt_distance S k)
  exact ((unflat μ).continuous.tendsto _).comp v

end Gibbs.Decay
