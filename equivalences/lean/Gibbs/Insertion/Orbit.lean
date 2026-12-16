import Gibbs.Insertion.Dressing
import Gibbs.Recovery.ComplexTime
import Gibbs.Analysis.Duhamel

/-! # The commutator exponential and its two time directions -/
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


lemma clm_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (z v : ℂ) :
    Rows.exponential ((z+v) • L) = Rows.exponential (z • L) * Rows.exponential (v • L) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl L).smul_left _).smul_right _)

lemma run_add (P : Op μ) (z v : ℂ) (A : Op μ) :
    run P (z+v) A = run P z (run P v A) := by
  rw [run,clm_add,ContinuousLinearMap.mul_apply]
  rfl

lemma clm_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] E) (A : E) : Rows.exponential ((0:ℂ) • L) A = A := by
  rw [zero_smul,Rows.exponential,NormedSpace.exp_zero,ContinuousLinearMap.one_apply]

lemma run_zero (P A : Op μ) : run P 0 A = A := clm_zero _ _

lemma run_rotate (D : Energy μ) (u : ℝ) (A : Op μ) :
    run D.mat ((u:ℂ)*Complex.I) A = D.rotate u A := by
  have h : ham 1 D.mat = Complex.I • brack D.mat := by
    ext X : 1
    rw [ham_apply,Complex.ofReal_one,one_mul]
    rfl
  rw [Energy.rotate,h,flow,evolution,smul_smul]
  rfl

lemma rotate_back (D : Energy μ) (u : ℝ) (A B : Op μ) :
    D.rotate u (brack (D.rotate (-u) A) B) = brack A (D.rotate u B) := by
  have t (X Y : Op μ) : D.rotate u (X*Y) = D.rotate u X * D.rotate u Y := by
    rw [D.rotor_action,D.rotor_action,D.rotor_action]
    have g : (D.rotor u)ᴴ * D.rotor u = 1 := (D.rotor_unit u).1
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (D.rotor u)ᴴ (D.rotor u),g,one_mul]
  have m (X Y : Op μ) : D.rotate u (X-Y) = D.rotate u X - D.rotate u Y :=
    map_sub (flow (ham 1 D.mat) u) _ _
  rw [brack_apply,m,t,t,Ordered.back,brack_apply]

end Gibbs.Insertion

