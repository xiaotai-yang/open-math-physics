import Gibbs.DecaySpace.Action

/-! # Summable moments of the gain acting at another site -/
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

def need (p q : ℕ) := order p (p+q)

lemma enough (p q : ℕ) : p ≤ need p q := by unfold need order;omega

lemma fee_pos (n : ℕ) (i : 0 < a) (j : 0 < b) : 0 < fee n a b := by
  unfold fee
  positivity

lemma pricing (h : 0 < a) (k : 0 < b) (l : 0 < r) (u : ℝ)
    (x y : Site d) (p q : ℕ) :
    3*(a*envelope r u * Weight.width x y ^ p)*
      (fee (need p q) b (a*envelope r u) * Weight.w (p+q) x y) ≤
    6*a*(fee (need p q) b a * Weight.w q x y)*envelope r u := by
  have m := w_pos q x y
  have i := Reach.pos r u
  have v := fee_pos (need p q) k h
  have z : fee (need p q) b (a*envelope r u) = fee (need p q) b a * envelope r u := by
    unfold fee
    ring
  rw [z,←cancel p q x y]
  have t := w_pos (p+q) x y
  have s := Weight.pos x y
  have f : 0 ≤ 3*a*fee (need p q) b a*Weight.w (p+q) x y*
      Weight.width x y ^ p*envelope r u := by positivity
  convert mul_le_mul_of_nonneg_left (at_most l u) f using 1 <;> ring

lemma gain (h : Tiny G x (need p q) b A)
    (k : Tiny G y (need p q) (a*envelope r u) B)
    (i : 0 < a) (j : 0 < b) (l : 0 < r) :
    Tiny G x p (6*a*(fee (need p q) b a * Weight.w q x y)*envelope r u)
      (Bᴴ * Lift.bracket A B) := by
  have o := Moment.move (Moment.star (Moment.lower k (enough p q))) (Weight.near x y)
  have v := bracket (p:=p) (q:=p+q) h k
  exact Moment.mono (Moment.product o v) (pricing i j l u x y p q)


end Gibbs.DecaySpace
