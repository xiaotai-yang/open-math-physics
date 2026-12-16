import Gibbs.Merge.Animals

/-! # Weights of finite walks and their endpoints -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}
variable {K : Site d → Site d → ℝ} {z : Site d} {l t : List α} {u : ℝ}

def cost (loc : α → Site d) (K : Site d → Site d → ℝ) : Site d → List α → ℝ
  | _,[] => 1
  | z,x::l => K z (loc x) * cost loc K (loc x) l

def stop (loc : α → Site d) : Site d → List α → Site d
  | z,[] => z
  | _,x::l => stop loc (loc x) l

omit [DecidableEq α] in
lemma cost_append (z : Site d) (l t : List α) :
    cost loc K z (l ++ t) = cost loc K z l * cost loc K (stop loc z l) t := by
  induction l generalizing z with
  | nil => simp [cost,stop]
  | cons x l ih => simp [cost,stop,ih,mul_assoc]

omit [DecidableEq α] in
lemma stop_append (z : Site d) (l t : List α) :
    stop loc z (l ++ t) = stop loc (stop loc z l) t := by
  induction l generalizing z <;> simp_all [stop]

omit [DecidableEq α] in
lemma cost_nonneg (h : ∀ z y, 0 ≤ K z y) (z : Site d) (l : List α) :
    0 ≤ cost loc K z l := by
  induction l generalizing z with
  | nil => exact zero_le_one
  | cons x l ih => exact mul_nonneg (h _ _) (ih _)

def Circuit (loc : α → Site d) (K : Site d → Site d → ℝ)
    (A : Finset α) (x : α) (u : ℝ) :=
  ∃ l : List α, stop loc (loc x) l = loc x ∧
    insert x l.toFinset = A ∧ u ≤ cost loc K (loc x) l

lemma splice_at (e : stop loc (loc y) t = loc y) (h : y ∈ insert x l.toFinset) :
    ∃ v : List α, stop loc (loc x) v = stop loc (loc x) l ∧
      insert x v.toFinset = insert x l.toFinset ∪ insert y t.toFinset ∧
      cost loc K (loc x) v = cost loc K (loc x) l * cost loc K (loc y) t := by
  rcases mem_insert.mp h with rfl|j
  · refine ⟨t ++ l,by rw [stop_append,e],?_,by rw [cost_append,e,mul_comm]⟩
    ext; simp; tauto
  obtain ⟨r,s,rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp j)
  refine ⟨r ++ y::(t ++ s),?_,?_,?_⟩
  · simp only [stop_append,stop,e]
  · ext; simp; tauto
  · simp only [cost_append,cost,e]
    ring


end Gibbs.Merge
