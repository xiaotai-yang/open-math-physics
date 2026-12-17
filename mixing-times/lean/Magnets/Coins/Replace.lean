import Magnets.Coins.Project

/-! # Resampling unrevealed edges

A random set of edges may be resampled if changing their states cannot
change the set itself. The proof conditions on each possible value.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

variable {T : Finset α → Finset α}

def replacePart (L F G : Finset α) := F \ L ∪ G

lemma replace_sub (k : L ⊆ K) (u : F ⊆ K) (v : G ⊆ L) :
    replacePart L F G ⊆ K := union_subset (sdiff_subset.trans u) (v.trans k)

lemma replace_out (v : G ⊆ L) :
    replacePart L F G \ L = F \ L := by
  rw [replacePart,union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr v,union_empty,
    sdiff_sdiff_left,sup_idem]

lemma replace_in (v : G ⊆ L) : replacePart L F G ∩ L = G := by
  rw [replacePart,union_comm]
  exact (inter_split v (Subset.refl _)).1

lemma replace_back (v : G ⊆ L) :
    replacePart L (replacePart L F G) (F ∩ L) = F := by
  rw [replacePart,replace_out v,sdiff_union_inter]

lemma resample_fixed (p : ℝ) (k : L ⊆ K) (f : Finset α → ℝ) :
    expect p K f =
    expect p K (fun F => expect p L (fun G => f (replacePart L F G))) := by
  have e (g : Finset α → ℝ) :
      expect p K g = expect p (K \ L) (fun F => expect p L (fun G => g (F ∪ G))) := by
    rw [←expect_union sdiff_disjoint,sdiff_union_of_subset k]
  rw [e f,e (fun F => expect p L (fun G => f (replacePart L F G)))]
  apply expect_congr
  intro F h
  conv_lhs => rw [← expect_const p L (expect p L (fun G => f (F ∪ G)))]
  refine expect_congr p fun G m => ?_
  have w : (F ∪ G) \ L = F := by rw [union_comm];exact (inter_split m h).2
  simp only [replacePart,w]

def Fresh (K : Finset α) (T : Finset α → Finset α) :=
  (∀ F ⊆ K, T F ⊆ K) ∧
  ∀ F ⊆ K, ∀ G ⊆ T F, T (replacePart (T F) F G) = T F

lemma Fresh.stable (k : Fresh K T) (u : F ⊆ K) (a : L ⊆ K) (v : G ⊆ L) :
    T (replacePart L F G) = L ↔ T F = L := by
  constructor
  · intro e
    have r := k.2 _ (replace_sub a u v) (F ∩ L) (by rw [e]; exact inter_subset_right)
    rwa [e,replace_back v] at r
  intro e
  subst L
  exact k.2 _ u _ v

end Magnets
