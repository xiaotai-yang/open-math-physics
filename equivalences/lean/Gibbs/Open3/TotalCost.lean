import Gibbs.Open3.Optional

/-! # Paying for all large defects and all optional labels -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Optional
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {A U V : Finset α} {B J H : Finset β} {G : Graph (α ⊕ β)} {S T : Finset (α ⊕ β)}
  {base : Finset α → ℝ} {logTerm : β → Finset α → ℝ}
variable {m : α → ℝ} {n : β → ℝ} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}

omit [DecidableEq α] in
lemma prod_bound (h : ∀ x ∈ A, 0 ≤ f x) :
    ∏ x ∈ A, (1+f x) ≤ exp (∑ x ∈ A, f x) := by
  rw [exp_sum]
  exact prod_le_prod (fun _ j => add_nonneg zero_le_one (h _ j))
    (fun _ _ => by rw [add_comm];exact add_one_le_exp _)

omit [DecidableEq α] in
lemma sum_bound {w : Finset α → ℝ} (k : ∀ x ∈ A, 0 ≤ f x)
    (h : ∀ U ⊆ A, w U ≤ ∏ x ∈ U, f x) : Z w A ≤ exp (∑ x ∈ A, f x) := by
  refine le_trans ?_ (prod_bound k)
  rw [prod_one_add]
  exact sum_le_sum fun _ i => h _ (mem_powerset.mp i)

omit [DecidableEq β] in
omit [DecidableEq α] in
lemma optional_bound (h : ∀ x ∈ B, |logTerm x U| ≤ g x)
    (v : ∀ x ∈ B, g x ≤ 1) (J : Finset β) (k : J ⊆ B) (n : β → ℝ) :
    exp (∑ x ∈ J, n x) * |∏ x ∈ J, (exp (logTerm x U) - 1)| ≤
      ∏ x ∈ J, (2 * g x * exp (n x)) := by
  rw [exp_sum,abs_prod,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => mul_nonneg (exp_pos _).le (abs_nonneg _)) fun x i => ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact (abs_exp_sub_one_le ((h _ (k i)).trans (v _ (k i)))).trans
    (mul_le_mul_of_nonneg_left (h _ (k i)) (by norm_num))

omit [DecidableEq α] [DecidableEq β] in
theorem tilt_bound (p : ∀ x ∈ A, 0 ≤ f x)
    (q : ∀ U ⊆ A, exp (∑ x ∈ U, m x) * |base U| ≤ ∏ x ∈ U, f x)
    (h : ∀ U ⊆ A, ∀ x ∈ B, |logTerm x U| ≤ g x)
    (v : ∀ x ∈ B, g x ≤ 1) (u : ∑ x ∈ A, f x ≤ a)
    (j : ∑ x ∈ B, g x * exp (n x) ≤ b) :
    Z (Signed.tilted (Sum.elim m n) (weight base logTerm)) (A.disjSum B) ≤ exp (a+2*b) := by
  let cost := Sum.elim f (fun x => 2*g x*exp (n x))
  have k (x) (i : x ∈ A.disjSum B) : 0 ≤ cost x := by
    cases x with
    | inl x => exact p _ (inl_mem_disjSum.mp i)
    | inr x =>
      have z := (abs_nonneg _).trans (h _ (empty_subset _) _ (inr_mem_disjSum.mp i))
      change 0 ≤ 2*g x*exp (n x)
      positivity
  have r : ∑ x ∈ A.disjSum B, cost x ≤ a+2*b := by
    rw [sum_disjSum]
    simp only [cost,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
    exact add_le_add u (mul_le_mul_of_nonneg_left j (by norm_num))
  apply le_trans _ (exp_le_exp.mpr r)
  apply sum_bound k
  intro S e
  have l := left_sub e
  have y := right_sub e
  have l' := q _ l
  have b' := optional_bound (h _ l) v _ y n
  rw [Signed.tilted,Signed.mass,weight,abs_mul]
  have a' : (∑ x ∈ S, Sum.elim m n x) =
      (∑ x ∈ S.toLeft, m x) + (∑ x ∈ S.toRight, n x) := by
    conv => lhs; rw [← toLeft_disjSum_toRight (u := S),sum_disjSum]
    rfl
  have e' : (∏ x ∈ S, cost x) =
      (∏ x ∈ S.toLeft, f x) * ∏ x ∈ S.toRight, (2*g x*exp (n x)) := by
    conv => lhs; rw [← toLeft_disjSum_toRight (u := S),prod_disjSum]
    rfl
  rw [a',e',exp_add,mul_mul_mul_comm]
  exact mul_le_mul l' b' (mul_nonneg (exp_pos _).le (abs_nonneg _))
    (prod_nonneg fun _ i => p _ (l i))

omit [DecidableEq α] [DecidableEq β] in
lemma normalizer (h : 1 ≤ full base logTerm B ∅)
    (l : ∀ U ⊆ A, 0 ≤ full base logTerm B U) :
    1 ≤ Z (weight base logTerm) (A.disjSum B) := by
  rw [sum,Z]
  exact h.trans (single_le_sum (fun _ i => l _ (mem_powerset.mp i))
    (mem_powerset.mpr (empty_subset A)))

end Gibbs.Open3.Optional
