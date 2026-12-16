import Gibbs.Readout.Squares

/-! # The coefficient multiplying the score does not depend on its reference mean -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Readout
open CkgGap Response Separation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {D : Energy μ} {X A B : Op μ} {ρ σ : State μ}
  {d R r s n ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J c C b θ ε δ γ v t : ℝ} {x y z : Site d}

open Detector Rotation

lemma scalar_price (p : 0 < b) (a : 3*ε ≤ b) (x : ℝ) :
    x + 3*ε ≤ 2*b + b⁻¹*x^2 := by
  apply le_of_mul_le_mul_left _ p
  rw [mul_add b (2*b),←mul_assoc b b⁻¹,mul_inv_cancel₀ p.ne',one_mul]
  nlinarith [mul_le_mul_of_nonneg_left a p.le,sq_nonneg (x-b),sq_nonneg x]

abbrev Keys (I : Region d) := Bits I × Bits I

lemma read (p : 0 < C) (k : (Fintype.card (Keys I) : ℝ) ≤ C)
    (v : 0 < b) (a : 3*ε ≤ b) (i : I ⊆ H.sites) (j : Q ⊆ H.sites)
    (Y : Keys I → Op (Bits Q)) (g : ∀ k, Measures H i j (unit k) (Y k) ε)
    (E : Exterior H.sites Q) :
    trNorm ((reduce i (changed H E)).mat - (reduce i H.target).mat) ≤
      C*(2*b) + (b⁻¹*(100*C)) * wt (changed H E) (localOp j (score C Y)) := by
  let f := fun k => amp (changed H E) (localOp j (Y k))
  apply (distance _ _).trans
  rw [mul_assoc b⁻¹,read_score p,Finset.mul_sum]
  have l : (∑ _k : Keys I, (2*b)) ≤ C*(2*b) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right k (by positivity)
  apply le_trans _ (add_le_add l le_rfl)
  rw [←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [reduce_mean,reduce_mean,changed_mean]
  exact ((g x).2.2 E).trans (scalar_price v a (f x))

lemma size (h : I.card ≤ n) : (Fintype.card (Keys I):ℝ) ≤ (4:ℝ)^n := by
  unfold Keys
  rw [Fintype.card_prod,card_bits,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  norm_num
  exact pow_le_pow_right₀ (by norm_num) h

end Gibbs.Readout
