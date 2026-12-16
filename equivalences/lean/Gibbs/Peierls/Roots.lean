import Gibbs.Peierls.Count
import Mathlib.Tactic.Choose

/-!
# Locating one bond of a separating cut

A cut of size k has at most 3k candidate roots. If it missed the two
vertical segments through height k, every row up to k would have to
contain a horizontal change. For k larger than the square, use the
bottom row alone.
-/
namespace Gibbs.Peierls
open Finset
variable {n k : ℕ} {i : Index n} {σ : Spins n}

lemma row_change (σ : Spins n) (i j : Index n) (h : σ (0,j) ≠ σ (i,j)) :
    ∃ a : Index n, a.val < i.val ∧ hor a j ∈ walls σ := by
  induction i using Fin.induction with
  | zero => exact (h rfl).elim
  | succ a ih =>
    by_cases u : σ (0,j) = σ (a.castSucc,j)
    · refine ⟨a.castSucc,by simp,(wall_iff σ _).mpr ?_⟩
      change σ (a.castSucc,j) ≠ σ (nextI a.castSucc,j)
      rw [step,← u]
      exact h
    · obtain ⟨b,v,w⟩ := ih u
      exact ⟨b, Nat.lt_succ_of_lt v,w⟩

lemma column_change (σ : Spins n) (i j : Index n) (h : σ (i,0) ≠ σ (i,j)) :
    ∃ a : Index n, a.val < j.val ∧ ver i a ∈ walls σ := by
  induction j using Fin.induction with
  | zero => exact (h rfl).elim
  | succ a ih =>
    by_cases u : σ (i,0) = σ (i,a.castSucc)
    · refine ⟨a.castSucc,by simp,(wall_iff σ _).mpr ?_⟩
      change σ (i,a.castSucc) ≠ σ (i,nextI a.castSucc)
      rw [step,← u]
      exact h
    · obtain ⟨b,v,w⟩ := ih u
      exact ⟨b, Nat.lt_succ_of_lt v,w⟩

def low (n k : ℕ) := univ.filter fun a : Index n => a.val < k

@[simp] lemma mem_low {a : Index n} : a ∈ low n k ↔ a.val < k := by simp [low]

lemma card_low (n k : ℕ) : (low n k).card ≤ k := by
  simpa only [card_range] using
    (card_le_card_of_injOn (s := low n k) (t := range k) Fin.val
      (fun _ h => mem_range.mpr (mem_low.mp h)) (Fin.val_injective.injOn))

def roots (i : Index n) (k : ℕ) : Finset (Bond n) :=
  ((low n k).image (ver 0) ∪ (low n k).image (ver i)) ∪
    (low n k).image (fun a => hor a 0)

lemma roots_size (i : Index n) (k : ℕ) : (roots i k).card ≤ 3*k := by
  have q (f : Index n → Bond n) : ((low n k).image f).card ≤ k :=
    card_image_le.trans (card_low n k)
  refine (card_union_le _ _).trans ?_
  have h := (card_union_le _ _).trans (Nat.add_le_add (q (ver 0)) (q (ver i)))
  exact (Nat.add_le_add h (q (fun a => hor a 0))).trans (by omega)

lemma Separates.positive (h : Separates i σ) : 0 < (walls σ).card := by
  obtain ⟨a,_,b⟩ := row_change σ i 0 h
  exact card_pos.mpr ⟨_,b⟩

lemma rows_exceed (h : k ≤ n)
    (u : ∀ j : Index n, j.val ≤ k → σ (0,j) ≠ σ (i,j)) :
    k < (walls σ).card := by
  let v (j : Index k) : Index n := ⟨j.val,by omega⟩
  have a (j : Index k) := row_change σ i (v j) (u _ (by unfold v;dsimp;omega))
  choose x _ g using a
  have p : (univ : Finset (Index k)).card ≤ (walls σ).card := by
    apply card_le_card_of_injOn (fun j => hor (x j) (v j)) (fun j _ => g j)
    intro j _ l _ e
    exact Fin.ext (congrArg (fun d : Bond n => d.2.2.val) e)
  simpa [Index] using p

lemma Separates.root (h : Separates i σ) (s : (walls σ).card = k) :
    ∃ e ∈ roots i k, e ∈ walls σ := by
  by_cases b : n < k
  · obtain ⟨a,v,w⟩ := row_change σ i 0 h
    exact ⟨_,mem_union_right _ (mem_image.mpr ⟨a,mem_low.mpr (by omega),rfl⟩),w⟩
  by_contra! t
  have q (l : Index n) (z : l = 0 ∨ l = i) (j : Index n) (v : j.val ≤ k) :
      σ (l,0) = σ (l,j) := by
    by_contra w
    obtain ⟨a,c,m⟩ := column_change σ l j w
    apply t _ _ m
    have g : ver l a ∈ (low n k).image (ver l) :=
      mem_image.mpr ⟨a,mem_low.mpr (by omega),rfl⟩
    apply mem_union_left
    rcases z with rfl|rfl
    · exact mem_union_left _ g
    · exact mem_union_right _ g
  have u : k < (walls σ).card := by
    apply rows_exceed (i := i) (by omega)
    intro j v
    rw [← q 0 (Or.inl rfl) j v,← q i (Or.inr rfl) j v]
    exact h
  omega

end Gibbs.Peierls
