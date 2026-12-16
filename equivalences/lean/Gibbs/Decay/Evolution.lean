import Gibbs.Decay.Support
import Gibbs.Insertion.Compact
import Gibbs.Decay.Continuity

/-! # Continuity of the relative entropy along a physical trajectory -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

lemma flow_cont (L : Generator μ) : Continuous (flow L) := by
  exact (Insertion.exp_cont L).comp Complex.continuous_ofReal

lemma variation {R : ℝ → State μ} (g : Run L S R) (i : 0 ≤ t) (j : 0 ≤ u)
    (A : Op μ) : ‖(R t).mean A - (R u).mean A‖ ≤ 2*‖flow L t-flow L u‖*‖A‖ := by
  rw [g.map t i,g.map u j,←State.mean_diff,←ContinuousLinearMap.sub_apply]
  exact ((S.mean_bound _).trans ((flow L t-flow L u).le_opNorm _)).trans
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)) (norm_nonneg _))

lemma diff_lim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E →L[ℂ] E) (c : Continuous f) (u t : ℝ) :
    Tendsto (fun s => ‖f s - f u‖) (𝓝[Icc 0 t] u) (𝓝 0) := by
  have h : Continuous (fun s => ‖f s - f u‖) := (c.sub continuous_const).norm
  simpa using (h.tendsto u).mono_left (nhdsWithin_le_nhds (s := Icc 0 t))

lemma run_cont [Nonempty μ] (D : Energy μ) {K : Generator (μ × κ)}
    {R : ℝ → State (μ × κ)} (g : Run K ρ R) (m : ∀ s, 0 ≤ s → (R s).Marginal η) :
    ContinuousOn (fun s => (R s).entropy (D.gibbs.prod η)) (Icc 0 t) := by
  intro u i
  have c := diff_lim (flow K) (flow_cont K) u t
  exact memory_limit D (R := R) (M := fun _ => η) (m u i.1) c
    (eventually_mem_nhdsWithin.mono fun s k =>
      ⟨(flow K s-flow K u).opNorm_nonneg,m s k.1,variation g k.1 i.1⟩)

end Gibbs.Decay
