import Gibbs.Entropy.Convexity
import Gibbs.Decay.Continuity

/-! # Full-rank regularization by a fixed faithful state -/
noncomputable section
open Real Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Decay
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S T : State μ} {L : Generator μ} {a t u v x y z α : ℝ}
  {D : Energy μ} {η ζ : State κ} {ρ σ : State (μ × κ)}

lemma mix_exists (S T : State μ) (p : 0 ≤ a) (q : a ≤ 1) :
    ∃ B : State μ, B.Mixture a S T := by
  let M := (a:ℂ) • S.mat + ((1-a:ℝ):ℂ) • T.mat
  have h : M.PosSemidef :=
    (psd_real_smul p S.psd).add (psd_real_smul (sub_nonneg.mpr q) T.psd)
  have m : M.trace = 1 := by
    simp only [M,trace_add,trace_smul,State.trace_mat,smul_eq_mul,mul_one,←Complex.ofReal_add,
      add_sub_cancel,Complex.ofReal_one]
  refine ⟨State.ofMatrix M h m,fun A => ?_⟩
  simp only [State.mean,State.ofMatrix_mat,M,Matrix.add_mul,Matrix.smul_mul,trace_add,
    trace_smul,smul_eq_mul]

def mix (S T : State μ) (a : ℝ) : State μ :=
  if h : a ∈ Icc (0:ℝ) 1 then (mix_exists S T h.1 h.2).choose else T

lemma is_mix (S T : State μ) (p : a ∈ Icc (0:ℝ) 1) : (mix S T a).Mixture a S T := by
  rw [mix,dif_pos p]
  exact (mix_exists S T p.1 p.2).choose_spec

lemma change (S T : State μ) (p : a ∈ Icc (0:ℝ) 1) (A : Op μ) :
    ‖(mix S T a).mean A - T.mean A‖ ≤ 2*a*‖A‖ := by
  have h := p.1
  have e : (mix S T a).mean A - T.mean A = (a:ℂ)*(S.mean A-T.mean A) := by
    rw [is_mix S T p A,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg h]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le_of_le (S.mean_bound A) (T.mean_bound A)) h).trans
  exact le_of_eq (by ring)

end Gibbs.Decay
