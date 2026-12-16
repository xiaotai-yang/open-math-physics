import Gibbs.Insertion.Orbit

/-! # Differentiating between two commutator evolutions -/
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


lemma transfer_deriv (H D A : Op μ) (z w : ℂ) :
    HasDerivAt (fun u : ℂ => run H u (run D (w-u) A))
      (run H z (brack (H-D) (run D (w-z) A))) z := by
  have y := duhamel_complex_deriv (brack D) (brack H) (ContinuousLinearMap.id ℂ (Op μ))
    A w (w-z)
  have t := y.scomp z ((hasDerivAt_id' z).const_sub w)
  simp only [Function.comp_def,sub_sub_cancel,ContinuousLinearMap.id_apply,neg_smul,one_smul,
    defect,←map_neg,neg_sub] at t
  have g (B : Op μ) : brack H B - brack D B = brack (H-D) B := by
    rw [brack_apply,brack_apply,brack_apply,Matrix.sub_mul,Matrix.mul_sub]
    abel
  simp only [g] at t
  exact t

lemma run_deriv (H A : Op μ) (z : ℂ) :
    HasDerivAt (fun u : ℂ => run H u A) (run H z (brack H A)) z := by
  have t := orbit_complex_deriv (brack H) A z
  have y := exp_intertwine (brack H)
    (L := z • brack H) (M := z • brack H) (by intro X; simp) A
  rw [y] at t
  exact t

lemma path_deriv (H D A : Op μ) (φ : Op μ →L[ℂ] ℂ) (w a : ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => φ (run H (a*t) (run D (w-a*t) A)))
      (a • φ (run H (a*u) (brack (H-D) (run D (w-a*u) A)))) u := by
  have p := (φ.hasFDerivAt.comp_hasDerivAt _ (transfer_deriv H D A (a*u) w)).scomp (u:ℂ)
    ((hasDerivAt_id' (u:ℂ)).const_mul a)
  simpa only [Function.comp_def,mul_one] using p.comp_ofReal

end Gibbs.Insertion

