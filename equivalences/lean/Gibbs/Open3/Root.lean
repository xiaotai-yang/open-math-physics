import Gibbs.Open3.LogDecay
import Gibbs.Polymer.Reindex

/-! # Summing connected coefficients through a specified label -/
noncomputable section
open Finset Real Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U : Finset α}
  {p m : α → ℝ} {x : α} {a η : ℝ}

/-- Common majorant, independent of the values of the admissible weights. -/
def envelope (p m : α → ℝ) (η a : ℝ) (T : Finset α) :=
  η * ∏ x ∈ T, (p x * exp (-(a+1)*m x))

omit [DecidableEq α] in
lemma envelope_nonneg (e : 0 ≤ η) (b : ∀ x ∈ S, 0 ≤ p x) (i : T ⊆ S) :
    0 ≤ envelope p m η a T :=
  mul_nonneg e (prod_nonneg fun _ j => mul_nonneg (b _ (i j)) (exp_pos _).le)

omit [DecidableEq α] in
lemma pay_exp (p m : α → ℝ) (η a : ℝ) (T : Finset α) :
    envelope p m η a T * exp (a * ∑ x ∈ T, m x) =
      η * ∏ x ∈ T, (p x * exp (-m x)) := by
  rw [envelope,mul_assoc,mul_sum,exp_sum,← prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun x _ => ?_)
  rw [mul_assoc,← exp_add,show -(a+1)*m x + a*m x = -m x by ring]

theorem root_bound (b : Budget G S p m) (q : ∀ x ∈ S, 0 ≤ p x) (e : 0 ≤ η)
    (i : x ∈ S) (a : ℝ) :
    ∑ T ∈ roots G S x, envelope p m η a T * exp (a * ∑ y ∈ T, m y) ≤ η * p x := by
  simp_rw [pay_exp]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ e
  apply b.rooted (fun y j => mul_nonneg (q y j) (exp_pos _).le) _ i
  intro y _
  rw [mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

lemma thru (G : Graph α) (S : Finset α) (v : Finset α → ℝ)
    (n : ∀ T ⊆ S, 0 ≤ v T) (H : α → Prop) :
    ∑ T ∈ chunks G S with Reaches H T, v T ≤
      ∑ x ∈ S with H x, ∑ T ∈ roots G S x, v T := by
  let I := S.filter H
  calc
    _ ≤ ∑ T ∈ chunks G S, ∑ x ∈ I, if x ∈ T then v T else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun T j => ?_
      have k := (mem_chunks.mp j).1
      have q (x : α) (_ : x ∈ I) : 0 ≤ if x ∈ T then v T else 0 :=
        by split <;> first | exact n _ k | exact le_rfl
      split
      · rename_i h
        obtain ⟨x,i,l⟩ := h
        simpa only [if_pos i] using single_le_sum q (mem_filter.mpr ⟨k i,l⟩ : x ∈ I)
      exact sum_nonneg q
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter]
      congr 1
      ext T
      simp only [mem_filter,mem_chunks,mem_roots,and_assoc]

theorem incident_bound (b : Budget G S p m) (q : ∀ x ∈ S, 0 ≤ p x) (e : 0 ≤ η)
    (a : ℝ) (H : α → Prop) :
    ∑ T ∈ chunks G S with Reaches H T, envelope p m η a T * exp (a * ∑ y ∈ T, m y)
      ≤ η * ∑ x ∈ S with H x, p x := by
  apply (thru G S _ (fun _ i => mul_nonneg (envelope_nonneg e q i) (exp_pos _).le) H).trans
  rw [mul_sum]
  exact sum_le_sum fun x i => root_bound b q e (mem_filter.mp i).1 a

lemma tail_bound (b : Budget G S p m) (q : ∀ x ∈ S, 0 ≤ p x) (e : 0 ≤ η)
    (a a' n : ℝ) (k : a' ≤ a) (H : α → Prop) :
    ∑ T ∈ chunks G S with Reaches H T ∧ n ≤ ∑ y ∈ T, m y,
      envelope p m η a T * exp (a' * ∑ y ∈ T, m y)
      ≤ exp (-(a-a')*n) * (η * ∑ x ∈ S with H x, p x) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (incident_bound b q e a H) (exp_pos _).le)
  rw [mul_sum]
  let V := fun T => ∑ y ∈ T, m y
  let A := (chunks G S).filter fun T => Reaches H T ∧ n ≤ V T
  apply le_trans (b := ∑ T ∈ A, exp (-(a-a')*n) * (envelope p m η a T * exp (a * V T)))
  · refine sum_le_sum fun T j => ?_
    obtain ⟨i,_,v⟩ := mem_filter.mp j
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (envelope_nonneg e q (mem_chunks.mp i).1)
    apply exp_le_exp.mpr
    change a' * V T ≤ -(a-a')*n + a*V T
    nlinarith
  refine sum_le_sum_of_subset_of_nonneg
    (fun _ i => mem_filter.mpr ⟨(mem_filter.mp i).1,(mem_filter.mp i).2.1⟩) ?_
  intro T j _
  exact mul_nonneg (exp_pos _).le
    (mul_nonneg (envelope_nonneg e q (mem_chunks.mp (mem_filter.mp j).1).1) (exp_pos _).le)

end Gibbs.Open3.Gas
