import Magnets.Release.Sides

/-! # Explicit dependence on the support sizes -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}
variable {p q : Compass}

lemma sum_card {α : Type} {S : Finset α} {f : α → ℝ}
    (h : ∀ i ∈ S, f i ≤ t) : (∑ i ∈ S, f i) ≤ S.card*t := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

lemma cost_limit (w : 0 < t) (m : T.Nonempty)
    (k : ∀ i j : Λ, i.val ∈ S → j.val ∈ T → bond s ρ i j ≤ 4*t^4) :
    cost s ρ S T (4*(t^2)) (8/(t^2)) ≤ S.card*(36*T.card*t^2) := by
  have r : (1:ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr m
  unfold cost
  refine le_trans (b:=((indices Λ S).card:ℝ)*(36*T.card*t^2)) ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (indices_card Λ S)) (by positivity))
  refine sum_card fun i h => ?_
  have v := sum_card (S:=indices Λ T) (fun j n => k i j (mem_indices.mp h) (mem_indices.mp n))
  have q := v.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (indices_card Λ T))
    (by positivity))
  unfold fee
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left q (show 0 ≤ 8/t^2 by positivity))).trans
  have e : 8/t^2*(T.card*(4*t^4)) = 32*T.card*t^2 := by field_simp;ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg t)]

lemma pair_limit (b : Branch s ρ) (q : Disjoint S T) (l : S ⊆ Λ) (m : T ⊆ Λ)
    (i : S.Nonempty) (j : T.Nonempty) (a : Supported S A) (g : Supported T G)
    (e : G.IsHermitian) (h : ‖A‖ ≤ 1) (k : ‖G‖ ≤ 1) (w : 0 < t)
    (v : ∀ x y : Λ, x.val ∈ S → y.val ∈ T → bond s ρ x y ≤ 4*t^4) :
    ‖covariance ρ A G‖ ≤ 148*S.card*T.card*t := by
  have c := cost_limit w j v
  have r : (1:ℝ) ≤ S.card * (T.card:ℝ) := by
    exact_mod_cast (Nat.mul_pos (card_pos.mpr i) (card_pos.mpr j))
  apply (both_sides b q l m a g e h k (pow_pos w 2) w).trans
  apply le_of_mul_le_mul_right _ w
  rw [mul_assoc (4:ℝ),add_mul,div_mul_cancel₀ _ w.ne']
  linarith only [c,mul_le_mul_of_nonneg_right r (sq_nonneg t)]

end Magnets.Lee
