import Gibbs.Merge.Walk

/-! # A finite bound for choosing walks of varying lengths -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}
variable {K : Site d → Site d → ℝ} {z : Site d} {l t : List α} {u : ℝ}

def walks (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((S ×ˢ walks S n).image fun p => p.1 :: p.2)

def starts (S : Finset α) (n : ℕ) :=
  (S ×ˢ walks S n).image fun p => p.1 :: p.2

lemma listed (i : l.toFinset ⊆ S) (e : l.length ≤ n) : l ∈ walks S n := by
  induction n generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero e)]
    simp [walks]
  | succ n ih =>
    rw [walks]
    cases l with
    | nil => exact mem_insert_self _ _
    | cons x l =>
      rw [List.toFinset_cons,insert_subset_iff] at i
      exact mem_insert_of_mem (mem_image.mpr
        ⟨(x,l),mem_product.mpr ⟨i.1,ih i.2 (by simpa using e)⟩,rfl⟩)

lemma listed' (i : l.toFinset ⊆ S) (e : l.length ≤ n) (z : l ≠ []) : l ∈ starts S n := by
  cases l with
  | nil => contradiction
  | cons x l =>
    rw [List.toFinset_cons,insert_subset_iff] at i
    rw [List.length_cons] at e
    exact mem_image.mpr ⟨(x,l),mem_product.mpr ⟨i.1,listed (l := l) i.2 (by omega)⟩,rfl⟩

def Cheap (loc : α → Site d) (S : Finset α) (K : Site d → Site d → ℝ) :=
  ∀ z, ∑ x ∈ S, K z (loc x) ≤ 1/2

lemma Cheap.step (r : Cheap loc S K) (p : ∀ z y, 0 ≤ K z y)
    (c : ∀ z, ∑ l ∈ walks S n, cost loc K z l ≤ 2) (z : Site d) :
    ∑ l ∈ starts S n, cost loc K z l ≤ 1 := by
  apply le_trans (sum_image_le_of_nonneg fun _ _ => cost_nonneg p _ _)
  rw [sum_product]
  apply le_trans (b := ∑ x ∈ S, K z (loc x) * 2)
  · apply sum_le_sum
    intro x _
    simp only [cost,← mul_sum]
    exact mul_le_mul_of_nonneg_left (c _) (p _ _)
  rw [← sum_mul]
  linarith [r z]

lemma Cheap.all (r : Cheap loc S K) (p : ∀ z y, 0 ≤ K z y) (n : ℕ) (z : Site d) :
    ∑ l ∈ starts S n, cost loc K z l ≤ 1 := by
  apply r.step p _ _
  induction n with
  | zero => simp [walks,cost]
  | succ n ih =>
    intro y
    have v : [] ∉ starts S n := by simp [starts]
    change ∑ l ∈ insert [] (starts S n), cost loc K y l ≤ 2
    rw [sum_insert v,cost]
    linarith [r.step p ih y]


end Gibbs.Merge
