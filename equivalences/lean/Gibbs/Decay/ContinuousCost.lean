import Gibbs.Decay.Root
import Gibbs.Production.Idle

/-! # The block energy is continuous with fixed finite systems -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

open Rows Production

lemma cost_cont {ι : Type} [Fintype ι] (v : ι → ℝ) {f : Op μ → ι → Op μ}
    (p : ∀ i, Continuous (fun Y => f Y i)) :
    Continuous (fun Y => cost v (f Y)) := by
  simp_rw [cost_eval]
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  apply continuous_const.mul
  exact Complex.continuous_re.comp ((tr μ).continuous.comp ((p i).star.mul (p j)))

lemma seed_cont (D : Energy μ) (A : Op μ) :
    Continuous (energy D A) := by
  apply cost_cont D.freq (f := modes D A)
  intro i
  unfold modes Rows.residual
  fun_prop

lemma patch_cont {d : ℕ} (H : Sample d) :
    Continuous (patch H.energy H.sites) := by
  change Continuous (fun Y => patch H.energy H.sites Y)
  simp_rw [patch_full]
  exact continuous_finset_sum _ fun _ _ => seed_cont _ _

omit [DecidableEq κ] in
theorem memory_cont {d : ℕ} (H : Sample d) :
    Continuous (fun A : Op (H.Space × κ) => withMemory H A) := by
  unfold withMemory
  exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    (patch_cont H).comp (blockMap _ _).continuous

end Gibbs.Decay
