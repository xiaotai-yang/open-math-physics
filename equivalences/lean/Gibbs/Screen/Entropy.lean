import Gibbs.Screen.Isolated

/-! # Paying the Pauli expansion with separation linear in the piece size -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Screen
open Recovery Separation Remote Contraction Response
variable {d R r s m n b ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T M V P Y Z : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C K u v ε δ t : ℝ}
lemma exponent (h : 0 < c) (a : ℕ) :
    ∃ b : ℕ, a ≤ b ∧ 0 < b ∧ ∀ n l : ℕ, n ≤ a*l →
      (4:ℝ)^n * exp (-c*(↑(b*l):ℝ)) ≤ exp (-(c/2)*(↑(b*l):ℝ)) := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (a:ℝ) (a * log 4 / (c/2)))
  obtain ⟨u,v⟩ := max_lt_iff.mp hb
  have q : a < b := Nat.cast_lt.mp u
  refine ⟨b,q.le,by omega,fun n l k => ?_⟩
  have p := (div_lt_iff₀ (by positivity : 0 < c/2)).mp v
  have g : (n:ℝ) * log 4 ≤ ((a:ℝ)*l) * log 4 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast k) (log_nonneg (by norm_num))
  have r : (4:ℝ)^n = exp (n * log 4) := by rw [Real.exp_nat_mul,exp_log (by norm_num : (0:ℝ)<4)]
  rw [r,←exp_add,Nat.cast_mul]
  apply exp_le_exp.mpr
  linarith only [g,mul_le_mul_of_nonneg_right p.le (Nat.cast_nonneg (α := ℝ) l)]

lemma card_belt (Λ : Region d) (n : I.Nonempty) (y : Small I s) :
    I.card * (belt Λ I s).card ≤ (2*(5*s)+1)^(2*d) := by
  have z : Small I (5*s) := fun x i z j => (y x i z j).mono (by omega)
  have h : Small (hood Λ I (2*s)) (5*s) :=
    small_fatten (a := 1) (t := 2) (by simpa using y) (Subset.refl _)
  rw [mul_comm 2 d,pow_mul,sq]
  refine Nat.mul_le_mul (small_card z n) ?_
  by_cases p : (belt Λ I s).Nonempty
  · exact small_card (fun x i y j => h x (sdiff_subset i) y (sdiff_subset j)) p
  · simp [not_nonempty_iff_eq_empty.mp p]

end Gibbs.Screen
