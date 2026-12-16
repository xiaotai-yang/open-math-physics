import Gibbs.Dilute.DeleteBound

/-! # The cost of connecting two test supports -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}
variable {X Y : α → Prop} {w : Finset α → ℝ} {a b c : Finset α → ℂ}
open scoped Classical
variable {p m z : α → ℝ} {t : ℝ}

def Span (G : Graph α) (S : Finset α) (m : α → ℝ) (X Y : α → Prop) (t : ℝ) :=
  ∀ C ⊆ S, Linked G C → Reaches X C → Reaches Y C → t ≤ ∑ x ∈ C, m x

lemma Budget.paths (b : Budget G S p m) (g : Span G S m X Y t)
    (k : Major S w z) (n : ∀ x ∈ S, 0 ≤ z x) (h : ∀ x ∈ S, z x * Real.exp (2 * m x) ≤ p x)
    (i : x ∈ S) (v : X x) :
    ∑ C ∈ Dilute.paths G S Y x, w C ≤ Real.exp (-t) * p x := by
  let y (x : α) := z x * Real.exp (m x)
  have u (x : α) (i : x ∈ S) : 0 ≤ y x := mul_nonneg (n _ i) (Real.exp_pos _).le
  have e (x : α) (i : x ∈ S) : y x * Real.exp (m x) ≤ p x := by
    unfold y
    rw [mul_assoc,← Real.exp_add,← two_mul]; exact h x i
  apply le_trans _ (mul_le_mul_of_nonneg_left (b.rooted u e i) (Real.exp_pos _).le)
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (Reaches Y) _)
    (fun C j _ => mul_nonneg (Real.exp_pos _).le
      (prod_nonneg fun _ a => u _ ((mem_roots.mp j).1 a))))
  refine sum_le_sum fun C j => ?_
  obtain ⟨r,l⟩ := mem_filter.mp j
  obtain ⟨s,a,d⟩ := mem_roots.mp r
  apply le_trans ((le_abs_self _).trans (k _ s))
  dsimp only [y]
  rw [prod_mul_distrib,← Real.exp_sum,mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right (prod_nonneg fun _ i => n _ (s i))
    (Real.one_le_exp_iff.mpr (sub_nonneg.mpr (g _ s a ⟨x,d,v⟩ l) |>.trans_eq
      (by rw [sub_eq_add_neg,add_comm])))

theorem Budget.connection (b : Budget G S p m) (g : Span G S m X Y t)
    (f : Factors G S w) (l : Positive S w) (k : Major S w z)
    (n : ∀ x ∈ S, 0 ≤ z x) (h : ∀ x ∈ S, z x * Real.exp (2 * m x) ≤ p x) :
    ∑ U ∈ S.powerset with Joined G X Y U, w U ≤
      Real.exp (-t) * (∑ x ∈ S with X x, p x) * Z w S := by
  apply le_trans (joined_sum l f)
  apply mul_le_mul_of_nonneg_right _ (l.total (Subset.refl _))
  rw [mul_sum]
  exact sum_le_sum fun x i => b.paths g k n h (mem_filter.mp i).1 (mem_filter.mp i).2


end Gibbs.Dilute
