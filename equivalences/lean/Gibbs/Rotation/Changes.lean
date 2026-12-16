import Gibbs.Rotation.Colors

/-! # The norm change counts only gates touching the original support -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

lemma no_touch (k : Disjoint I (wide Λ z p)) :
    touches Λ z (insert p P) I = touches Λ z P I := by
  ext x
  simp only [touches,mem_filter,mem_insert]
  by_cases e : x = p
  · subst x
    simp [k]
  simp [e]

lemma yes_touch (k : ¬Disjoint I (wide Λ z p)) (m : p ∉ P) :
    (touches Λ z (insert p P) I).card = (touches Λ z P I).card + 1 := by
  have l : touches Λ z (insert p P) I = insert p (touches Λ z P I) := by
    ext x
    simp only [touches,mem_filter,mem_insert]
    by_cases e : x = p
    · subst x
      simp [k]
    simp [e]
  rw [l,card_insert_of_notMem (by simp [touches,m])]

lemma Run.change (a : Run D Λ z b δ P U) (j : Local D i A) :
    ‖act U A - A‖ ≤ (touches Λ z P I).card * (2*δ*‖A‖) := by
  induction a with
  | start => simp [act_one,touches]
  | @step p P U V m h v _ l k =>
    rw [act_mul]
    by_cases w : Disjoint I (wide Λ z p)
    · rwa [no_touch w,act_idle v.unit (l.commutes j w.symm)]
    rw [yes_touch w m,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (act U A) _).trans
    rw [← act_sub,act_norm h.unit]
    exact add_le_add (act_change v.unit v.near A) k

lemma Run.changes (a : Run D Λ z b δ P U) (j : Local D i A) (l : 0 < z)
    (k : Small I (M*z)) (q : 0 ≤ δ) :
    ‖act U A - A‖ ≤ count d M * (2*δ*‖A‖) :=
  (a.change j).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (touch_card l k)) (by positivity))

lemma Run.total (a : Run D Λ z b δ P U) :
    ‖U-1‖ ≤ P.card * δ := by
  induction a with
  | start => simp
  | @step p P U V m h v _ _ k =>
    rw [card_insert_of_notMem m,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply (norm_sub_le_norm_sub_add_norm_sub _ U _).trans
    rw [show U*V-U = U*(V-1) by rw [Matrix.mul_sub,mul_one],
      CStarRing.norm_mem_unitary_mul _ h.unit]
    exact add_le_add v.near k

end Rotation
end Gibbs
