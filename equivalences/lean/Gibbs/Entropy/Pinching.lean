import Gibbs.Entropy.Unitary
import Gibbs.Locality.Pinch

/-!
# Pinching is a reset

The identity part has weight one half. An invariant state commutes with the
reflection, hence its logarithm is fixed as well.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L T : Generator ι} {ρ σ τ υ : State ι}
variable {U : Op ι}

lemma pinch_blend (h : U.IsHermitian) : pinch U = blend (1/2) 1 (conjugation U) := by
  apply ContinuousLinearMap.ext
  intro X
  rw [pinch_apply,blend_apply,ContinuousLinearMap.one_apply,conjugation_apply,
    h.eq, show (1:ℝ)-1/2 = 1/2 by norm_num,← smul_add]
  norm_num

lemma push_pinch_log (h : U.IsHermitian) (u : U ∈ unitary (Op ι))
    (k : Push (pinch U) ρ ρ) :
    pinch U (ρ.eval log) = ρ.eval log := by
  rw [pinch_blend h] at k ⊢
  have m := (Push.ident ρ).mixture (push_conjugation u) k
  have z : ρ.mat = (ρ.conjBy u).mat := by
    apply State.mat_ext
    intro X
    have a := m X
    norm_num at a
    linear_combination 2 * a
  have e := ρ.eval_congr (ρ.conjBy u) z log
  rw [State.eval_conjBy, h.eq] at e
  rw [blend_apply,ContinuousLinearMap.one_apply,conjugation_apply,h.eq,← e,
    ← add_smul,← Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one,one_smul]

lemma pinch_retains (h : U.IsHermitian) : Retains (pinch U) := by
  refine ⟨1/2,by norm_num,fun μ X hx => ?_⟩
  have k := (Complex.nonneg_iff.mp
    (μ.mean_nonneg (hx.conjTranspose_mul_mul_same U))).1
  rw [pinch_blend h,blend_apply,State.mean_add,State.mean_smul,ContinuousLinearMap.one_apply,
    State.mean_smul,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,conjugation_apply]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) k)

theorem pinch_reset (h : U.IsHermitian) (u : U*U = 1) : Reset (pinch U) := by
  have e : U ∈ unitary (Op ι) := by
    rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,h.eq]
    exact ⟨u,u⟩
  refine ⟨?_,?_,pinch_retains h,fun _ => push_pinch_log h e⟩
  · rw [pinch_blend h]
    exact Processes.blend ⟨by norm_num,by norm_num⟩ Processes.id (conjugation_process e)
  · exact ContinuousLinearMap.ext fun A => pinch_self u (commute_pinched u A)

lemma commute_pinches {V : Op ι} (h : Commute U V ∨ U * V = -(V * U)) :
    Commute (pinch U) (pinch V) := by
  show pinch U * pinch V = pinch V * pinch U
  apply ContinuousLinearMap.ext
  intro A
  have e : U * (V * A * V) * U = V * (U * A * U) * V := by
    simp only [← Matrix.mul_assoc]
    rw [mul_assoc (_ * _ * _),mul_assoc (V * U * A)]
    rcases h with h|h
    · rw [h.eq]
    · rw [h,neg_mul,neg_mul,mul_neg]
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, pinch_apply U, pinch_apply V,
    pinch_apply V, pinch_apply U]
  simp only [mul_smul_comm,smul_mul_assoc,Matrix.mul_add,Matrix.add_mul,e,smul_add]
  abel

end Gibbs
