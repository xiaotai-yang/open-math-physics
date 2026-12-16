import Gibbs.Insertion.Choice

/-! # The two endpoints of a complex-time insertion -/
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


def halfGibbs (H : Op μ) := NormedSpace.exp ((-(1/2):ℂ) • H)

lemma exchange (H A : Op μ) :
    halfGibbs H * run H (1/2) A = A * halfGibbs H := by
  let f (z : ℂ) := NormedSpace.exp ((z-1/2) • H) * run H (1/2-z) A *
    NormedSpace.exp ((-z) • H)
  have h (z : ℂ) : HasDerivAt f 0 z := by
    have a := (hasDerivAt_exp_smul_const H (z-1/2)).scomp z
      ((hasDerivAt_id' z).sub_const (1/2))
    have b := (orbit_complex_deriv (brack H) A (1/2-z)).scomp z
      ((hasDerivAt_id' z).const_sub (1/2))
    have c := (hasDerivAt_exp_smul_const' H (-z)).scomp z (hasDerivAt_id' z).neg
    have t := (a.mul b).mul c
    simp only [Function.comp_def,neg_one_smul,one_smul,brack_apply,Pi.mul_apply] at t
    convert t using 1
    noncomm_ring
  have k := is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) 0 (1/2)
  simpa only [f,zero_sub,sub_zero,neg_zero,zero_smul,NormedSpace.exp_zero,
    mul_one,sub_self,one_mul,run_zero] using k

lemma half_sq (H : Op μ) : halfGibbs H * halfGibbs H = NormedSpace.exp (-H) := by
  unfold halfGibbs
  rw [←Matrix.exp_add_of_commute _ _ (Commute.refl _),←add_smul,
    show (-(1/2):ℂ) + -(1/2) = -1 by norm_num,neg_one_smul]

def start (φ : Op μ →L[ℂ] ℂ) (H : Op μ) : Op μ →L[ℂ] ℂ :=
  φ.comp (LinearMap.mulLeft ℂ (halfGibbs H)).toContinuousLinearMap

lemma start_apply (φ : Op μ →L[ℂ] ℂ) (H A : Op μ) :
    start φ H A = φ (halfGibbs H * A) := rfl

lemma start_end (φ : Op μ →L[ℂ] ℂ) (H A : Op μ) :
    start φ H (run H (1/2) A) = φ (A * halfGibbs H) := by rw [start_apply,exchange]

end Gibbs.Insertion

