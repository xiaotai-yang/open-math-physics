import Gibbs.Merge.Root
import Gibbs.Merge.StepWeight

/-! # A finite substochastic kernel, uniform in volume -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}
variable {K : Site d → Site d → ℝ} {z : Site d} {l t : List α} {u : ℝ}

def fee (b k n : ℕ) (z w : Site d) :=
  if Near (reach b k n) z w then toll (base d b k) (power d k) n else 0

def fare (b k N : ℕ) (z w : Site d) := ∑ j ∈ range N, fee b k (j+1) z w

lemma fee_nonneg (b k n : ℕ) (z w : Site d) : 0 ≤ fee b k n z w := by
  unfold fee toll base
  split <;> positivity

lemma fare_nonneg (b k N : ℕ) (z w : Site d) : 0 ≤ fare b k N z w :=
  sum_nonneg fun _ _ => fee_nonneg _ _ _ _ _

omit [DecidableEq α] in
lemma pays (loc : α → Site d) (S : Finset α) (b k : ℕ) :
    Pays loc S (fare b k S.card) b k (power d k) (base d b k) := by
  intro z x _ n o m h
  cases n with
  | zero => contradiction
  | succ n =>
    apply le_trans _ (single_le_sum (f := fun j => fee b k (j+1) z (loc x))
      (fun _ _ => fee_nonneg _ _ _ _ _) (mem_range.mpr (show n < S.card from m)))
    simp only [fee,if_pos h,le_refl]

omit [DecidableEq α] in
lemma fee_bound (u : Sparse loc S) (b k : ℕ) (o : 0 < n) (z : Site d) :
    ∑ x ∈ S, fee b k n z (loc x) ≤ fraction n / 2 := by
  let T := S.filter fun x => Near (reach b k n) z (loc x)
  have h : T.image loc ⊆ ball z (reach b k n) := by
    intro w i
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    exact mem_ball.mpr (mem_filter.mp j).2
  have v := (u.shrink (filter_subset _ _)).sum h
    (fun _ => toll (base d b k) (power d k) n) (fun _ => by unfold toll base; positivity)
  rw [sum_const (s := ball _ _),nsmul_eq_mul,ball_card,← mul_assoc] at v
  simp only [fee,← sum_filter]
  exact v.trans (payment _ _ _ o)

omit [DecidableEq α] in
lemma cheap (u : Sparse loc S) (b k : ℕ) : Cheap loc S (fare b k S.card) := by
  intro z
  simp only [fare]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun j _ => fee_bound u b k (Nat.succ_pos j) z))
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right (fraction_sum _) (by norm_num)

theorem count (u : Sparse loc S) (b k : ℕ) (z : Site d) :
    ∑ A ∈ animals loc b k S with touches loc b k z A, Polymer.weight ((base d b k)^2) A ≤ 1 :=
  rooted (pays loc S b k) (base_pos _ _ _) (base_le _ _ _) (cheap u b k)
    (fare_nonneg _ _ _) _


end Gibbs.Merge
