import JointAreaLaws.Distill.SampleRate

/-! Evaluate the change in screened score on a signed spectral
decomposition. The identity is linear in the density matrix. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

open Gibbs Matrix
variable {X Y Z E : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype E]

theorem signed_sq (T : (E → ℂ) →ₗ[ℂ] (Unit → ℂ))
    {p : X → ℝ} {v : X → E → ℂ} {q : Y → ℝ} {w : Y → E → ℂ}
    {r : Z → ℝ} {u : Z → E → ℂ}
    (h : ∀ a b,moment r u a b = moment p v a b - moment q w a b) :
    ∑ z,r z * ‖T (u z) ()‖^2 =
      (∑ x,p x * ‖T (v x) ()‖^2) - ∑ y,q y * ‖T (w y) ()‖^2 := by
  classical
  have he : moment r (fun i => T (u i)) () () =
      moment p (fun i => T (v i)) () () - moment q (fun i => T (w i)) () () := by
    rw [moment_linear,moment_linear,moment_linear]
    simp only [h,sub_mul,sum_sub_distrib]
  have formula {A : Type} [Fintype A] (s : A → ℝ) (f : A → E → ℂ) :
      (∑ i,s i * ‖T (f i) ()‖^2) = (moment s (fun i => T (f i)) () ()).re := by
    simpa [mass] using mean_sq s (fun i => T (f i))
  rw [formula r,formula p,formula q,he,Complex.sub_re]

namespace Decoder
variable {A B I U V : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  [Fintype U] [Fintype V] (W : Decoder A B U V I)

def linearBell (t : U × V) (e : Label I) : (Vec A B) →ₗ[ℂ] (Unit → ℂ) :=
  Instrument.linear (fun v _ => br (bell e) (branch W.fst W.snd v t)) (by
    intro v w c
    funext j
    simp only [← read_both,Instrument.both_add,br_add,br_scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul])

theorem weighted (p : X → ℝ) (v : X → Vec A B) :
    (∑ i,p i * W.reward (v i)) =
      ∑ t,∑ e,(∑ i,p i * ‖W.linearBell t e (v i) ()‖^2) *
        (Screen.average (Screen.fraction I) (W.keep t) e / (size I:ℝ)) := by
  simp only [reward,prob,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change p i * (‖W.linearBell t e (v i) ()‖^2 / _ * _) = _
  ring

theorem difference (M : Mix A B X) (N : Mix A B Y)
    (r : Z → ℝ) (u : Z → Vec A B)
    (h : ∀ a b,moment r u a b = M.mat a b - N.mat a b) :
    ∑ z,r z * W.reward (u z) = W.expected M - W.expected N := by
  have hm : ∀ a b,moment r u a b = moment M.p M.ket a b - moment N.p N.ket a b := h
  rw [expected,expected,weighted,weighted,weighted]
  simp only [signed_sq (W.linearBell _ _) hm,sub_mul,sum_sub_distrib]

variable [DecidableEq A] [DecidableEq B]

theorem spectral (M : Mix A B X) (N : Mix A B Y) (H : Energy (A × B))
    (he : H.mat = M.mat - N.mat) :
    ∑ i,H.E i * W.reward (fun a => H.U a i) = W.expected M - W.expected N := by
  apply W.difference
  intro a b
  change moment H.E _ a b = (M.mat-N.mat) a b
  rw [← he,Energy.mat,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => by
    rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,mul_comm (H.E i:ℂ)]

end Decoder
end JointAreaLaws.Distill
