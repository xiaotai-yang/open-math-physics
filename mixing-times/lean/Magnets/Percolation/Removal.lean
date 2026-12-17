import Magnets.Percolation.Advance

/-! # Cost of one exploration step after resampling -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def population (a : ℝ) (Λ W : Region d) (F : Finset (Edge d)) :=
  exp (a * (reach Λ F W).card)

lemma after_resample (l : Internal Λ K) (m : x ∈ Q) (w : W ⊆ Λ)
    (v : F ⊆ K) (k : G ⊆ rest K Λ (cluster Q F x)) (u : 0 ≤ a) :
    population a Λ W (replacePart (rest K Λ (cluster Q F x)) F G) ≤
    exp (a * Q.card) * population a (Λ \ cluster Q F x) (pending Λ W Q x F) G := by
  have s := replace_sub inside_sub v k
  have t := advance (fun e i => l e (s i)) m w
  have c := pending_hide m k W
  have h := cluster_hide m k
  unfold rest at c h k
  rw [c,h,←inside_inter s,replace_in k] at t
  rw [population,population,←exp_add,←mul_add]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ u
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card t).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_le_card cluster_sub) _)))

lemma remaining_strict (l : Internal Λ F) (m : x ∈ Q) (i : x ∈ Λ) :
    Λ \ cluster Q F x ⊂ Λ :=
  sdiff_ssubset (fun _ h => linked_internal l i
    (linked_mono inside_sub (mem_cluster.mp h).2)) ⟨x,core F m⟩

lemma pay_children (v : 0 ≤ b) (Λ W Q : Region d) (x : Site d) (F : Finset (Edge d)) :
    exp (b * (pending Λ W Q x F).card) ≤
      exp (b * (W.erase x).card) * exp (b * children Q x F) := by
  rw [←exp_add,←mul_add,children,←Nat.cast_add]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (pending_bound ..)) v)

lemma paid_seed (p a b : ℝ) (q : exp (a*Q.card) *
    expect p K (fun F => exp (b * children Q x F)) ≤ exp b) (i : x ∈ W) :
    expect p K (fun F => exp (a*Q.card) * (exp (b*(W.erase x).card) *
      exp (b * children Q x F))) ≤ exp (b*W.card) := by
  rw [expect_scale,expect_scale,mul_left_comm,←card_erase_add_one i,Nat.cast_add,
    Nat.cast_one,mul_add,mul_one,exp_add]
  exact mul_le_mul_of_nonneg_left q (exp_nonneg _)

end Percolation
end Magnets
