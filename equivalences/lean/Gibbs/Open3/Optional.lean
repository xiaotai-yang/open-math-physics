import Gibbs.Open3.Approximate
import Mathlib.Data.Finset.Sum

/-! # Expanding only the optional long interactions -/
noncomputable section
open Finset Real Gibbs.Dilute
open scoped Classical
namespace Gibbs.Open3.Optional
variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {A U V : Finset α} {B J H : Finset β} {G : Graph (α ⊕ β)} {S T : Finset (α ⊕ β)}
  {base : Finset α → ℝ} {logTerm : β → Finset α → ℝ}

def full (base : Finset α → ℝ) (logTerm : β → Finset α → ℝ) (B : Finset β)
    (U : Finset α) := base U * exp (∑ b ∈ B, logTerm b U)
def weight (base : Finset α → ℝ) (logTerm : β → Finset α → ℝ) (S : Finset (α ⊕ β)) :=
  base S.toLeft * ∏ b ∈ S.toRight, (exp (logTerm b S.toLeft) - 1)

omit [DecidableEq α] [DecidableEq β] in
lemma left_sub (h : S ⊆ A.disjSum B) : S.toLeft ⊆ A := by
  simpa using toLeft_subset_toLeft h
omit [DecidableEq α] [DecidableEq β] in
lemma right_sub (h : S ⊆ A.disjSum B) : S.toRight ⊆ B := by
  simpa using toRight_subset_toRight h

omit [DecidableEq α] [DecidableEq β] in
theorem sum_split {δ : Type} [AddCommMonoid δ] (A : Finset α) (B : Finset β)
    (f : Finset (α ⊕ β) → δ) :
    Z f (A.disjSum B) = ∑ U ∈ A.powerset, ∑ J ∈ B.powerset, f (U.disjSum J) := by
  rw [Z,← sum_product']
  exact sum_bij' (fun S _ => (S.toLeft,S.toRight)) (fun P _ => P.1.disjSum P.2)
    (fun _ i => mem_product.mpr ⟨mem_powerset.mpr (left_sub (mem_powerset.mp i)),
      mem_powerset.mpr (right_sub (mem_powerset.mp i))⟩)
    (fun _ i => mem_powerset.mpr (disjSum_mono (mem_powerset.mp (mem_product.mp i).1)
      (mem_powerset.mp (mem_product.mp i).2)))
    (fun _ _ => toLeft_disjSum_toRight)
    (fun _ _ => Prod.ext toLeft_disjSum toRight_disjSum)
    (fun _ _ => congrArg f toLeft_disjSum_toRight.symm)

omit [DecidableEq β] in
lemma product (g : β → ℝ) (B : Finset β) :
    (∑ J ∈ B.powerset, ∏ b ∈ J, (exp (g b) - 1)) = exp (∑ b ∈ B, g b) := by
  rw [← prod_one_add,exp_sum]
  exact prod_congr rfl fun _ _ => by ring

omit [DecidableEq α] [DecidableEq β] in
theorem sum (A : Finset α) (B : Finset β) (base : Finset α → ℝ)
    (logTerm : β → Finset α → ℝ) :
    Z (weight base logTerm) (A.disjSum B) = Z (full base logTerm B) A := by
  rw [sum_split,Z]
  simp only [weight,toLeft_disjSum,toRight_disjSum,← mul_sum,full]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (product _ _)

omit [DecidableEq α] [DecidableEq β] in
theorem test (A : Finset α) (B : Finset β) (base : Finset α → ℝ)
    (logTerm : β → Finset α → ℝ) (a : Finset α → ℂ) :
    Z (Signed.observable (weight base logTerm) (fun U => a U.toLeft)) (A.disjSum B) =
      Z (Signed.observable (full base logTerm B) a) A := by
  rw [sum_split,Z]
  simp only [Signed.observable,weight,toLeft_disjSum,toRight_disjSum,full,← mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [← Complex.ofReal_sum,← mul_sum,product (fun b => logTerm b U)]

omit [DecidableEq α] [DecidableEq β] in
theorem eval (a : Finset α → ℂ) {z : ℂ} (h : Signed.Evaluates A (full base logTerm B) a z) :
    Signed.Evaluates (A.disjSum B) (weight base logTerm) (fun U => a U.toLeft) z := by
  rw [Signed.Evaluates,test,sum]
  exact h

structure Local (G : Graph (α ⊕ β)) (A : Finset α) (B : Finset β)
    (base : Finset α → ℝ) (logTerm : β → Finset α → ℝ) : Prop where
  independent : ∀ U ⊆ A, ∀ V ⊆ A, (∀ u ∈ U, ∀ v ∈ V, ¬G.edge (.inl u) (.inl v)) →
    base (U ∪ V) = base U * base V
  unseen : ∀ b ∈ B, ∀ U ⊆ A, ∀ V ⊆ A,
    (∀ v ∈ V, ¬G.edge (.inr b) (.inl v)) → logTerm b (U ∪ V) = logTerm b U

omit [DecidableEq β] in
lemma Local.at_left (h : Local G A B base logTerm) (i : S ⊆ A.disjSum B)
    (j : T ⊆ A.disjSum B) (k : Remote G S T) :
    (∏ b ∈ S.toRight, (exp (logTerm b (S.toLeft ∪ T.toLeft)) - 1)) =
      ∏ b ∈ S.toRight, (exp (logTerm b S.toLeft) - 1) := by
  refine prod_congr rfl fun b l => ?_
  rw [h.unseen b (right_sub i l) _ (left_sub i) _ (left_sub j)
    (fun _ v => k _ (mem_toRight.mp l) _ (mem_toLeft.mp v))]

theorem Local.factors (h : Local G A B base logTerm) :
    Factors G (A.disjSum B) (weight base logTerm) := by
  intro S i T j k
  have z := h.independent _ (left_sub i) _ (left_sub j)
    (fun _ a _ b => k _ (mem_toLeft.mp a) _ (mem_toLeft.mp b))
  have d : Disjoint S.toRight T.toRight :=
    disjoint_left.mpr fun _ u v => disjoint_left.mp k.disjoint (mem_toRight.mp u) (mem_toRight.mp v)
  have t := h.at_left j i k.symm
  rw [union_comm] at t
  rw [weight,toLeft_union,toRight_union,z,prod_union d,h.at_left i j k,t,mul_mul_mul_comm];rfl

end Gibbs.Open3.Optional
