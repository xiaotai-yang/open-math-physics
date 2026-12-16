import Gibbs.DecaySpace.Distance

/-! # Trade spatial regularity for separation of two centers -/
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

def order (p q : ℕ) := (p+p)+(q+q)

lemma balance (p q : ℕ) (x y : Site d) (a : ℝ) :
    a*Weight.width x y^(p+p)*Weight.w (p+p+q) x y^2 =
      a*Weight.w (order p q) x y := by
  rw [sq,←w_add,mul_assoc,mul_comm (Weight.width x y ^ _),
    show p+p+q+(p+p+q) = p+p+order p q by unfold order;omega,cancel]

theorem bracket (h : Tiny G x (order p q) a A) (k : Tiny G y (order p q) b B) :
    Tiny G x p (fee (order p q) a b * Weight.w q x y) (Lift.bracket A B) := by
  have t : p+p ≤ order p q := Nat.le_add_right _ _
  have v : 6*a*b ≤ fee (order p q) a b := by
    have i := Moment.nonneg h
    have j := Moment.nonneg k
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have s := Moment.mono (coarse (Moment.lower h t) (Moment.lower k t))
    (mul_le_mul_of_nonneg_right v (pow_nonneg (Weight.pos _ _).le _))
  have m := transfer s (w_pos (p+p+q) x y).le ((small h k).trans_eq
    (balance p q x y _).symm)
  rwa [mul_assoc,mul_comm (Weight.width x y ^ _),cancel] at m


end Gibbs.DecaySpace
