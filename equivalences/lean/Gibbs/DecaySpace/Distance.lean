import Gibbs.DecaySpace.Far
import Gibbs.Weight.Product

/-! # Uniform decay including neighboring supports -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DecaySpace
open Alignment Double CKG Register Direct Sandwich Weight Reach
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {A B : Op (G.V Λ)}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

def fee (p : ℕ) (a b : ℝ) := 6*a*b*12^p

lemma small (h : Tiny G x p a A) (k : Tiny G y p b B) :
    ‖Lift.bracket A B‖ ≤ fee p a b*w p x y := by
  let m := max 1 (sep x y/5)
  have z : 1 ≤ m := le_max_left _ _
  have i := Moment.nonneg h
  have j := Moment.nonneg k
  have t : ‖Lift.bracket A B‖*(m:ℝ)^p ≤ 6*a*b := by
    by_cases o : 4*m < sep x y
    · exact separated h k z o
    have : m=1 := by unfold m at *;omega
    rw [this,Nat.cast_one,one_pow,mul_one]
    exact (basic h.1 k.1).trans (by nlinarith [mul_nonneg i j])
  have e : Weight.width x y ≤ (m:ℝ)*12 := by
    unfold Weight.width
    exact_mod_cast (show sep x y+3 ≤ m*12 by unfold m;omega)
  rw [Weight.w,←div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (Weight.pos _ _) _)).mpr
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Weight.pos _ _).le e p)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,←mul_assoc,fee]
  exact mul_le_mul_of_nonneg_right t (by positivity)


end Gibbs.DecaySpace
