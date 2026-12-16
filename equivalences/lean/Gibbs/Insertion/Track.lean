import Gibbs.Insertion.Transfer

/-! # Moving to a local Hermitian evolution -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}

variable {z ζ : ℂ} {φ : Op μ →L[ℂ] ℂ} {H₀ D₀ : Energy μ}


def vertical (x : ℝ) : ℂ := (x:ℂ)*Complex.I

lemma vertical_norm (x : ℝ) : ‖vertical x‖ = |x| := by
  rw [vertical,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma vertical_sub (x u t : ℝ) :
    vertical x * u - vertical x * t = vertical (x*(u-t)) := by
  unfold vertical
  push_cast
  ring

def track (φ : Op μ →L[ℂ] ℂ) (G : Energy μ) (H : Op μ) (x u t : ℝ) :=
  (φ.comp (run H (vertical x*t))).comp (run G.mat (vertical (x*(u-t))))

lemma track_zero (φ : Op μ →L[ℂ] ℂ) (G : Energy μ) (H : Op μ) (x u : ℝ) (A : Op μ) :
    track φ G H x u 0 A = φ (G.rotate (x*u) A) := by
  rw [track,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Complex.ofReal_zero,mul_zero,run_zero,sub_zero,vertical,run_rotate]

lemma track_end (φ : Op μ →L[ℂ] ℂ) (G : Energy μ) (H : Op μ) (x u : ℝ) (A : Op μ) :
    track φ G H x u u A = φ (run H (vertical x*u) A) := by
  rw [track,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    sub_self,mul_zero,show vertical 0=0 by simp [vertical],run_zero]

lemma track_deriv (φ : Op μ →L[ℂ] ℂ) (G : Energy μ) (H : Op μ) (x u t : ℝ) (A : Op μ) :
    HasDerivAt (fun r => track φ G H x u r A)
      (vertical x • track φ G H x u t
        (brack (run G.mat (vertical (-(x*(u-t)))) (H-G.mat)) A)) t := by
  have h := path_deriv H G.mat A φ (vertical x*u) (vertical x) t
  simp only [vertical_sub] at h
  simp only [track,ContinuousLinearMap.comp_apply,vertical,run_rotate,rotate_back]
  simp only [vertical,run_rotate] at h
  exact h

end Gibbs.Insertion

