import Magnets.Hull.Combine

/-! # Products on separate copies and finite sums of perturbations -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w x y z t m h r f g δ ε : ℝ}
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B X Y : Op μ} {P Q V : Op μ → Prop}

omit [Fintype μ] [Fintype κ] in
lemma Allows.tensor {F : Op κ → Prop} {G : Op (μ × κ) → Prop} {Z : Op κ}
    (k : ∀ ⦃X Y⦄, P X → F Y → G (X ⊗ₖ Y)) (h : Allows P r A) (g : Allows F b Z)
    (p : 0 < r) : Allows G (r*b) (A ⊗ₖ Z) := by
  intro t e
  have z : |t/r| ≤ b := by rw [abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm];exact e
  have y := (Cone.tensor k (h r (le_of_eq (abs_of_pos p))) (g (t/r) z)).avg
    (Cone.tensor k (h (-r) (by rw [abs_neg,abs_of_pos p])) (g (-(t/r)) (by rwa [abs_neg])))
  have j : (t:ℂ) = (r:ℂ) * ((t/r:ℝ):ℂ) := by rw [← Complex.ofReal_mul,mul_div_cancel₀ _ p.ne']
  convert y using 1
  rw [j]
  simp only [Complex.ofReal_neg,add_kronecker,kronecker_add,smul_kronecker,
    kronecker_smul,one_kronecker_one]
  module

omit [Fintype μ] [DecidableEq μ] in
lemma Cone.sum {I : Type} (S : Finset I) (n : S.Nonempty) {f : I → Op μ}
    (v : ∀ i ∈ S, Cone P (f i)) : Cone P (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (not_nonempty_empty n).elim
  | @insert i S u ih =>
    rw [sum_insert u]
    have e := v i (mem_insert_self _ _)
    rcases S.eq_empty_or_nonempty with rfl|m
    · simpa using e
    exact e.add (ih m (fun j h => v j (mem_insert_of_mem h)))

omit [Fintype μ] in
lemma Allows.sum {I : Type} [Fintype I] [Nonempty I] (f : I → Op μ)
    (v : ∀ i, Allows P r (f i)) :
    Allows P (r / Fintype.card I) (∑ i, f i) := by
  let N : ℝ := Fintype.card I
  have n : 0 < N := by unfold N;positivity
  intro t e
  have y : |t*N| ≤ r := by
    rw [abs_mul,abs_of_pos n]
    exact (le_div_iff₀ n).mp e
  have h := (Cone.sum univ univ_nonempty (fun i _ => v i _ y)).scale
    (show 0 ≤ N⁻¹ by positivity)
  rw [sum_add_distrib,sum_const,card_univ,← Finset.smul_sum,← Nat.cast_smul_eq_nsmul ℂ,
    Complex.ofReal_inv,Complex.ofReal_mul] at h
  have z : (Fintype.card I:ℂ) = (N:ℂ) := by simp [N]
  rw [z,smul_add,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr n.ne'),smul_smul,
    mul_comm (t:ℂ),inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr n.ne')] at h
  exact h

end Magnets.Lee.Flow
