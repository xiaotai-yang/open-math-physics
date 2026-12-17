import Magnets.Spin.Geometry

/-! # Two-color cuts and the volume on the smaller side -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

def walls (Λ : Region d) (σ : Site d → Bool) :=
  (axial Λ).filter fun e => σ e.1 ≠ σ e.2

lemma mem_walls : e ∈ walls Λ σ ↔ e ∈ axial Λ ∧ σ e.1 ≠ σ e.2 := mem_filter

lemma wall_sub : walls Λ σ ⊆ axial Λ := filter_subset _ _

def toggle (σ τ : Site d → Bool) := fun x => σ x ^^ τ x

lemma difference (h : walls Λ τ ⊆ walls Λ σ) :
    walls Λ (toggle σ τ) = walls Λ σ \ walls Λ τ := by
  ext e
  simp only [mem_sdiff,mem_walls,toggle]
  have v := fun (a : e ∈ axial Λ) (b : τ e.1 ≠ τ e.2) =>
    (mem_walls.mp (h (mem_walls.mpr ⟨a,b⟩))).2
  revert v
  cases σ e.1 <;> cases σ e.2 <;> cases τ e.1 <;> cases τ e.2 <;> simp

def side (Λ : Region d) (σ : Site d → Bool) (b : Bool) :=
  Λ.filter fun x => σ x ≠ b

def minority (Λ : Region d) (σ : Site d → Bool) :=
  min (side Λ σ false).card (side Λ σ true).card

lemma minority_le (Λ : Region d) (σ : Site d → Bool) (b : Bool) :
    minority Λ σ ≤ (side Λ σ b).card := by
  cases b
  · exact min_le_left _ _
  exact min_le_right _ _

lemma minor_color (Λ : Region d) (σ : Site d → Bool) :
    ∃ b, (side Λ σ b).card = minority Λ σ := by
  rcases le_total (side Λ σ false).card (side Λ σ true).card with h|h
  · exact ⟨false,(min_eq_left h).symm⟩
  exact ⟨true,(min_eq_right h).symm⟩

lemma minority_sub (Λ : Region d) (σ τ : Site d → Bool) :
    minority Λ σ ≤ minority Λ τ + minority Λ (toggle σ τ) := by
  obtain ⟨b,h⟩ := minor_color Λ τ
  obtain ⟨c,k⟩ := minor_color Λ (toggle σ τ)
  have s : side Λ σ (b ^^ c) ⊆ side Λ τ b ∪ side Λ (toggle σ τ) c := by
    intro x m
    obtain ⟨i,w⟩ := mem_filter.mp m
    by_cases j : τ x = b
    · refine mem_union_right _ (mem_filter.mpr ⟨i,?_⟩)
      simp only [toggle,j]
      revert w
      cases σ x <;> cases b <;> cases c <;> decide
    exact mem_union_left _ (mem_filter.mpr ⟨i,j⟩)
  rw [← h,← k]
  exact (minority_le _ _ _).trans ((card_le_card s).trans (card_union_le _ _))

lemma total_sides (Λ : Region d) (σ : Site d → Bool) (b : Bool) :
    (side Λ σ b).card + (side Λ σ (!b)).card = Λ.card := by
  have a : (side Λ σ (!b)) = Λ.filter (fun x => ¬ σ x ≠ b) := by
    ext x
    simp only [side,mem_filter]
    cases σ x <;> cases b <;> simp
  rw [a,side,card_filter_add_card_filter_not]

end Contour
end Magnets
