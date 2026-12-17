import Magnets.Ring.Influence

/-! # The cost of the annular test depends on the mean of the remote effect -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
variable {F H : Axis → Op (Bits Λ)}
variable {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
variable {L α : ℝ}
variable {p : Isotropic D R J E j} {W : Finset E}
variable {o : Site 2} {N : ℕ}
open scoped ComplexOrder MatrixOrder
variable {X : Stream (cuff Λ o n)} {i : S ⊆ Λ} {b₀ κ τ η : ℝ} {ρ : State (Bits Λ)}
variable {x₀ : Λ}

lemma central_mono (h : Central T Q) (i : S ⊆ T) : Central S Q :=
  fun x m => h x (i m)

lemma ball_step (o : Site 2) (w : r ≤ n) : ball o r ⊆ ball o n :=
  fun _ h => mem_ball.mpr ((mem_ball.mp h).mono w)

lemma cuff_silent (x : Λ) (a : Axis) (n : ℕ) (b τ : ℝ) :
    Central (cuff Λ x.val n) (influenceTest x a b τ) := by
  intro j m
  exact (center_support x a b τ).off j (fun v =>
    disjoint_left.mp cuff_out m (mem_ball.mpr (by rw [mem_singleton.mp v]; apply near_self)))

lemma central_product (q : Central S Q) (p : Central S P) : Central S (Q*P) :=
  fun x h => ⟨(q x h).1.mul_left (p x h).1,(q x h).2.mul_left (p x h).2⟩

lemma central_spin (w : Windowed o n z f) (q : Central (ball o (6*n)) Q) (a : Axis) :
    spin Λ a f ◃ₘ Q = 0 := by
  rw [spin_def,turn_sumL]
  refine sum_eq_zero fun i _ => ?_
  rw [turn_smulL]
  by_cases c : Near (5*n) o i.val
  · rw [turn_comm (all_axis _ (q i (mem_ball.mpr (c.mono (by omega)))) _).symm,smul_zero]
  rw [w.outside _ c,zero_smul]

lemma spin_center (w : Windowed o n z f) (x : Λ) (h : x.val = o) (a b : Axis) (v τ : ℝ) :
    spin Λ a f ◃ₘ influenceTest x b v τ =
      (τ:ℂ) • z • atSite x (pauli a ◃ₘ pauli b) := by
  rw [influenceTest,turn_addR,turn_smulR,turn_comm (Commute.one_right _),smul_zero,
    zero_add,turn_smulR,turn_single,w.inside _ (by rw [h]; apply near_self)]

lemma Influence.debt (p : Influence ρ x₀ a n b₀ κ) (k : 0 ≤ κ) (h : Q.PosSemidef)
    (c : Central (ball x₀.val (6*n)) Q) (t : |τ| ≤ 1) :
    Deficient (insertTest ρ (cuff_sub : cuff Λ x₀.val n ⊆ Λ)
      (influenceTest x₀ a b₀ τ * Q)) (κ*‖Q‖) := by
  intro B b
  let i := (cuff_sub : cuff Λ x₀.val n ⊆ Λ)
  have v := positive_product h (onFactor_psd (split i) b)
    ((central_mono c cuff_in).commutes i B)
  have w : Central (ball x₀.val n) (localOp i B) := by
    intro j m
    exact (Supported.of_local i B).off _ (disjoint_right.mp cuff_out m)
  have g := (influence_direct p (Q:=Q*localOp i B) v
    (central_product (central_mono c (ball_step _ (by omega))) w) t).1
  rw [insert_eq,Matrix.mul_assoc]
  apply le_trans _ g
  rw [mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (localOp_norm i B) (norm_nonneg _))) k)

end Magnets.Ward
