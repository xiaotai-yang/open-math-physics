import Gibbs.DecaySpace.Basic

/-! # Disjoint truncations commute exactly -/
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

lemma separated (h : Tiny G x p a A) (k : Tiny G y p b B)
    (l : 1 ≤ n) (s : 4*n < sep x y) :
    ‖Lift.bracket A B‖ * (n:ℝ)^p ≤ 6*a*b := by
  obtain ⟨U,i,o,c⟩ := Moment.approximate h l
  obtain ⟨V,j,t⟩ := k.2 n l
  have e := (i.commutes j (disjoint s)).eq
  have f : Lift.bracket A B = Lift.bracket (A-U) B + Lift.bracket U (B-V) := by
    unfold Lift.bracket
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,e]
    abel
  rw [f]
  have m := (norm_add_le (Lift.bracket (A-U) B) (Lift.bracket U (B-V))).trans (add_le_add
    (basic (le_refl ‖A-U‖) k.1) (basic o (le_refl ‖B-V‖)))
  refine (mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ (n:ℝ)^p)).trans ?_
  rw [add_mul,mul_right_comm _ b,mul_assoc 2,mul_assoc (2*(2*a)),norm_sub_rev A,norm_sub_rev B]
  have h₀ := Moment.nonneg h
  have k₀ := Moment.nonneg k
  exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c
    zero_le_two) k₀) (mul_le_mul_of_nonneg_left t (by positivity))).trans_eq (by ring)


end Gibbs.DecaySpace
