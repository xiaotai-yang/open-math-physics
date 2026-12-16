import Gibbs.Insertion.Mass

/-! # Low orders only encounter the weak part of the perturbation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
open Weak
variable {D V : Interaction d} {A B H : Op (Bits Λ)} {F : Op (Bits Λ) →L[ℂ] ℂ}
  {μ : Type} [Fintype μ] [DecidableEq μ] {P U : Op μ}


lemma vol_linear (d k R : ℕ) :
    vol d (k*R) ≤ exp (2*(R:ℝ)*d)^k := by
  unfold vol
  rw [Nat.cast_mul,←exp_nat_mul,show (k:ℝ)*(2*R*d) =
    d*(2*(k*R:ℝ)) by ring,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [add_comm]
  exact add_one_le_exp _

structure Residual (Λ X : Region d) (V : Interaction d) (R : ℕ) (J ε : ℝ) : Prop where
  globalRate : 0 ≤ J
  localRate : 0 ≤ ε
  range : RangeOn Λ V R
  large : Incident Λ V J
  small : ∃ n : ℕ, J ≤ 2^n*ε ∧ Incident (hood Λ X (n*R)) V ε

lemma Residual.near (q : Residual Λ X V R J ε) (k : ℕ) :
    mass Λ V (hood Λ X (k*R)) ≤ 2^k*ε*(hood Λ X (k*R)).card := by
  obtain ⟨n,h,i⟩ := q.small
  rcases lt_or_ge k n with p|p
  · have t : k*R+R ≤ n*R := by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right R p
    exact (mass_near q.range i t).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left q.localRate (one_le_pow₀ (by norm_num))) (by positivity))
  · exact (mass_le q.large hood_sub).trans (mul_le_mul_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) p)
        q.localRate)) (by positivity))

lemma Residual.mass_bound (q : Residual Λ X V R J ε) (Y : Region d) (k : ℕ) :
    mass Λ V (hood Λ (X ∪ Y) (k*R)) ≤
      (2*exp (2*(R:ℝ)*d))^k * (ε*X.card+J*Y.card) := by
  have i := q.globalRate
  have j := q.localRate
  have h := (mass_union Λ X Y V (k*R)).trans
    (add_le_add (q.near k) (mass_le q.large hood_sub))
  have a : J ≤ 2^k*J := le_mul_of_one_le_left i (one_le_pow₀ (by norm_num))
  apply h.trans
  have t (Z : Region d) := (vol_hood Λ Z (k*R)).trans
    (mul_le_mul_of_nonneg_left (vol_linear d k R) (Nat.cast_nonneg _))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (t X) (by positivity))
    (mul_le_mul a (t Y) (by positivity) (by positivity))) ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end Gibbs.Insertion

