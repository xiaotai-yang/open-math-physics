import Gibbs.Dilute.Separate

/-!
# Two copies with different backgrounds or with signed weights

The algebraic cancellation uses four factorizations, with no positivity
condition. Positivity is needed only for the majorants.
-/
noncomputable section
open Finset Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U V : Finset α}
  {X Y : α → Prop} {w v : Finset α → ℝ}
  {a b c d l r i j : Finset α → ℂ} {z p m : α → ℝ}

def Crossing (G : Graph α) (S : Finset α) (X Y : α → Prop)
    (a b c d l r i j : Finset α → ℂ) :=
  ∀ U ⊆ S, ∀ V ⊆ S, Remote G U V → ¬ Reaches X V → ¬ Reaches Y U →
    a (U ∪ V) = l U * r V ∧ b (U ∪ V) = i U * j V ∧
    c (U ∪ V) = l U * j V ∧ d (U ∪ V) = i U * r V

lemma Crossing.cancel (h : Crossing G S X Y a b c d l r i j)
    (u : T ⊆ S) (f : ¬ Joined G X Y T) : fuse a b T = fuse c d T := by
  obtain ⟨D,E,rfl,k,t,s⟩ := separate f
  apply Z_injective
  intro U g
  let L := U ∩ D
  let R := U ∩ E
  have e : L ∪ R = U := cut_join g
  have o : L ⊆ S := inter_subset_left.trans (g.trans u)
  have p : R ⊆ S := inter_subset_left.trans (g.trans u)
  have n : Remote G L R := k.shrink inter_subset_right inter_subset_right
  have cut (H : Finset α) (z : H ⊆ L) (W : Finset α) (y : W ⊆ R) :=
    h H (z.trans o) W (y.trans p) (n.shrink z y)
      (fun q => t (q.mono (y.trans inter_subset_right)))
      (fun q => s (q.mono (z.trans inter_subset_right)))
  rw [← e,Z_fuse,Z_fuse,
    Z_mul (w := a) (u := l) (v := r) n.disjoint (fun _ z _ y => (cut _ z _ y).1),
    Z_mul (w := b) (u := i) (v := j) n.disjoint (fun _ z _ y => (cut _ z _ y).2.1),
    Z_mul (w := c) (u := l) (v := j) n.disjoint (fun _ z _ y => (cut _ z _ y).2.2.1),
    Z_mul (w := d) (u := i) (v := r) n.disjoint (fun _ z _ y => (cut _ z _ y).2.2.2)]
  ring

lemma fuse_comm (w v : Finset α → ℝ) (S : Finset α) : fuse w v S = fuse v w S := by
  apply Z_injective
  intro T _
  rw [Z_fuse,Z_fuse,mul_comm]

lemma fuse_pos (h : Dilute.Positive S w) (g : Dilute.Positive S v) :
    Dilute.Positive S (fuse w v) := by
  intro U i
  exact sum_nonneg fun _ t =>
    mul_nonneg (h _ (pair_sub t i).1) (g _ (pair_sub t i).2)

lemma fuse_dom (h : Dom S a w) (g : Dom S b v) :
    Dom S (fuse a b) (fuse w v) := by
  intro U i
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun P t => ?_
  have k := pair_sub t i
  rw [norm_mul]
  exact mul_le_mul (h _ k.1) (g _ k.2) (norm_nonneg _) ((norm_nonneg _).trans (h _ k.1))

lemma Crossing.compare (h : Crossing G S X Y a b c d l r i j)
    (A : Dom S a w) (B : Dom S b v) (C : Dom S c v) (D : Dom S d w) :
    ‖Z a S * Z b S - Z c S * Z d S‖ ≤
      2 * ∑ U ∈ S.powerset with Joined G X Y U, fuse w v U := by
  rw [← Z_fuse,← Z_fuse,Z,Z,← sum_sub_distrib,sum_filter,mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun U k => ?_
  have u := mem_powerset.mp k
  by_cases t : Joined G X Y U
  · rw [if_pos t,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (fuse_dom A B _ u)
      ((fuse_dom C D _ u).trans_eq (fuse_comm v w U)))
  rw [if_neg t,h.cancel u t,sub_self,norm_zero,mul_zero]

lemma fuse_major (h : Dilute.Positive S w) (g : Dilute.Positive S v)
    (k : Major S w z) (l : Major S v z) (u : ∀ x ∈ S, z x ≤ 1) :
    Major S (fuse w v) (fun x => 3 * z x) := by
  intro T t
  have e (A : Finset α) (i : A ⊆ S) : w A ≤ ∏ x ∈ A, z x :=
    (le_abs_self _).trans (k _ i)
  have f (A : Finset α) (i : A ⊆ S) : v A ≤ ∏ x ∈ A, z x :=
    (le_abs_self _).trans (l _ i)
  have n (x : α) (i : x ∈ S) : 0 ≤ z x := by
    have j := singleton_subset_iff.mpr i
    simpa using (h _ j).trans (e _ j)
  rw [Real.norm_of_nonneg (fuse_pos h g _ t)]
  apply le_trans (b := fuse (fun C => ∏ x ∈ C, z x) (fun C => ∏ x ∈ C, z x) T)
  · refine sum_le_sum fun P i => ?_
    have q := pair_sub i t
    exact mul_le_mul (e _ q.1) (f _ q.2) (g _ q.2) ((h _ q.1).trans (e _ q.1))
  rw [doubled]
  refine prod_le_prod ?_ ?_
  · intro x i
    have j := n x (t i)
    positivity
  intro x i
  nlinarith [mul_le_mul_of_nonneg_left (u _ (t i)) (n _ (t i))]

end Gibbs.Open3
