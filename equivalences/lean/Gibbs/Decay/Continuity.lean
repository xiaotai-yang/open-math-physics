import Gibbs.Entropy.MemoryCost
import Gibbs.Production.Sampler

/-! # A modulus for varying memory states and ranks -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ}

def modulus (D : Energy μ) (x : ℝ) :=
  2 * x * log (Fintype.card μ) + (1+x) * CkgGap.binEntropy (x/(1+x)) + 2*x*‖D.mat‖

lemma modulus_zero (D : Energy μ) : modulus D 0 = 0 := by
  simp [modulus,CkgGap.binEntropy,CkgGap.xlogx]

lemma tends (D : Energy μ) (e : Tendsto δ l (𝓝 0)) :
    Tendsto (fun i => modulus D (δ i)) l (𝓝 0) := by
  have h : Continuous CkgGap.binEntropy :=
    (CkgGap.continuous_xlogx.add
      (CkgGap.continuous_xlogx.comp (continuous_const.sub continuous_id))).neg
  have c : ContinuousAt (modulus D) 0 := by
    unfold modulus
    fun_prop (disch := norm_num)
  simpa only [modulus_zero,Function.comp_def] using c.tendsto.comp e

lemma memory_limit [Nonempty μ] (D : Energy μ) {R : ι → State (μ × κ)}
    {M : ι → State κ} (g : ρ.Marginal η) (e : Tendsto δ l (𝓝 0))
    (p : ∀ᶠ i in l, 0 ≤ δ i ∧ (R i).Marginal (M i) ∧
      ∀ A, ‖(R i).mean A - ρ.mean A‖ ≤ 2*δ i*‖A‖) :
    Tendsto (fun i => (R i).entropy (D.gibbs.prod (M i))) l
      (𝓝 (ρ.entropy (D.gibbs.prod η))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (tends D e)
  filter_upwards [p] with i k
  rw [Real.norm_eq_abs]
  exact D.complete_continuity k.2.1 g k.2.2 k.1

end Gibbs.Decay
