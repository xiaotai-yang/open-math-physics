import Gibbs.Dilute.Separate

/-! # Bounding the weight of a specified component by erasing it -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}
variable {X Y : α → Prop} {w : Finset α → ℝ} {a b c : Finset α → ℂ}
open scoped Classical
variable {p m z : α → ℝ} {t : ℝ}

omit [DecidableEq α] in
lemma Positive.total (f : Positive S w) (t : T ⊆ S) : 0 ≤ Z w T :=
  sum_nonneg fun _ i => f _ ((mem_powerset.mp i).trans t)

omit [DecidableEq α] in
lemma Positive.mono (f : Positive S w) (t : T ⊆ S) : Z w T ≤ Z w S :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr t)
    fun _ i _ => f _ (mem_powerset.mp i)

lemma erase_piece (f : Factors G S w) (l : Positive S w) (c : C ⊆ S) :
    ∑ U ∈ S.powerset, (if Piece G U C then w U else 0) ≤ w C * Z w S := by
  have u (U : Finset α) (i : U ∈ S.powerset.filter fun U => Piece G U C) :=
    (mem_filter.mp i).2
  rw [← sum_filter]
  apply le_trans (b := w C * Z w (far G S C))
    _ (mul_le_mul_of_nonneg_left (l.mono far_sub) (l C c))
  rw [Z,mul_sum]
  let W := S.powerset.filter fun U => Piece G U C
  let D (U : Finset α) := U \ C
  have k (U : Finset α) (i : U ∈ W) : D U ⊆ far G S C :=
    sub_far.mpr ⟨sdiff_subset.trans (mem_powerset.mp (mem_filter.mp i).1),(u U i).2.1.remote⟩
  have e (U : Finset α) (i : U ∈ W) : C ∪ D U = U :=
    union_sdiff_of_subset (u U i).1
  have b : W.image D ⊆ (far G S C).powerset := by
    intro V v
    obtain ⟨U,i,rfl⟩ := mem_image.mp v
    exact mem_powerset.mpr (k U i)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg b
    (fun _ i _ => mul_nonneg (l C c) (l _ ((mem_powerset.mp i).trans far_sub))))
  rw [sum_image]
  · apply le_of_eq
    exact sum_congr rfl fun U i => (congrArg w (e U i).symm).trans
      (f _ c _ ((k U i).trans far_sub) (u U i).2.1.remote)
  · intro U i V j h
    exact (e U i).symm.trans ((congrArg (C ∪ ·) h).trans (e V j))

def paths (G : Graph α) (S : Finset α) (Y : α → Prop) (x : α) :=
  (roots G S x).filter (Reaches Y)

lemma joined_sum (l : Positive S w) (f : Factors G S w) :
    ∑ U ∈ S.powerset with Joined G X Y U, w U ≤
      (∑ x ∈ S with X x, ∑ C ∈ paths G S Y x, w C) * Z w S := by
  let a (C U : Finset α) := if Piece G U C then w U else 0
  calc
    _ ≤ ∑ U ∈ S.powerset, ∑ x ∈ S with X x, ∑ C ∈ paths G S Y x, a C U := by
      rw [sum_filter]
      refine sum_le_sum fun U u => ?_
      have n := mem_powerset.mp u
      have pos (C : Finset α) : 0 ≤ a C U := by
        dsimp [a]; split; exact l _ n; exact le_rfl
      have p (x : α) : 0 ≤ ∑ C ∈ paths G S Y x, a C U := sum_nonneg (fun C _ => pos C)
      split
      next j =>
        obtain ⟨C,h,⟨x,i,r⟩,b⟩ := j
        have v := h.1.trans n
        apply le_trans _ (single_le_sum (fun x _ => p x) (mem_filter.mpr ⟨v i,r⟩))
        apply le_trans _ (single_le_sum (fun C _ => pos C)
          (mem_filter.mpr ⟨mem_roots.mpr ⟨v,h.2.2,i⟩,b⟩))
        exact (if_pos h).symm.le
      next => exact sum_nonneg fun x _ => p x
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun _ i => erase_piece f l (mem_roots.mp (mem_filter.mp i).1).1


end Gibbs.Dilute
