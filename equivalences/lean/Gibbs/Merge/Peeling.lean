import Gibbs.Merge.Packing

/-! # Factor the smallest group and repeat -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

variable {f : Finset α → ℂ}

def Peel (loc : α → Site d) (b k : ℕ) (S : Finset α) (f : Finset α → ℂ) :=
  ∀ A ∈ animals loc b k S, ∀ B ⊆ S, (∀ x ∈ A, ∀ y ∈ B, ¬Near (reach b k A.card) (loc x) (loc y)) →
    f (A ∪ B) = f A * f B

lemma away (u : Stable loc b k P) (i : A ∈ P) (l : ∀ B ∈ P, A.card ≤ B.card) :
    ∀ x ∈ A, ∀ y ∈ flat (P.erase A), ¬Near (reach b k A.card) (loc x) (loc y) := by
  intro x j y t h
  obtain ⟨B,o,w⟩ := mem_flat.mp t
  obtain ⟨e,r⟩ := mem_erase.mp o
  exact u _ i _ r e.symm ⟨x,j,y,w,by rwa [min_eq_left (l _ r)]⟩

lemma factor (v : Peel loc b k S f) (g : f ∅ = 1) (i : P ⊆ animals loc b k S)
    (a : Stable loc b k P) : f (flat P) = ∏ A ∈ P, f A := by
  induction P using strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with e|n
    · rw [e,prod_empty]
      simpa [flat] using g
    obtain ⟨A,j,l⟩ := exists_min_image P card n
    have c := erase_subset A P
    have t : flat P = A ∪ flat (P.erase A) := by
      have e : flat (insert A (P.erase A)) = A ∪ flat (P.erase A) := biUnion_insert
      rwa [insert_erase j] at e
    rw [t,v A (i j) _ (belongs (c.trans i)) (away a j l),
      ih _ (erase_ssubset j) (c.trans i) (a.sub c),mul_prod_erase _ _ j]

theorem reindex (v : Peel loc b k S f) (g : f ∅ = 1) :
    Z (series loc b k f) (animals loc b k S) = Z f S := by
  simp only [Z,series,← sum_filter]
  refine sum_bij' (fun P _ => flat P) (fun U _ => blocks loc b k U)
    (fun _ i => mem_powerset.mpr (belongs (mem_powerset.mp (mem_filter.mp i).1)))
    (fun _ j => mem_filter.mpr ⟨mem_powerset.mpr (available (mem_powerset.mp j)),stable _ _ _ _⟩)
    (fun _ i => (mem_filter.mp i).2.restore (mem_powerset.mp (mem_filter.mp i).1))
    (fun _ _ => flatten _ _ _ _) (fun _ i => ?_)
  exact (factor v g (mem_powerset.mp (mem_filter.mp i).1) (mem_filter.mp i).2).symm

theorem zero_free (u : Sparse loc S) (v : Peel loc b k S f) (g : f ∅ = 1)
    (a : ∀ A ⊆ S, ‖f A‖ ≤ Polymer.weight (activity d b k) A) : Z f S ≠ 0 := by
  rw [← reindex v g]
  exact (reserve u _ _).nonzero factors (major a) (by rw [series_empty];exact one_ne_zero)


end Gibbs.Merge
