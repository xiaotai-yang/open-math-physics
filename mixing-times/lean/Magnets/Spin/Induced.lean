import Magnets.Width.Cut
import Magnets.Spin.Model

/-! # The Hamiltonian on an induced subgraph -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

variable {w : Coupling d} {h m C : ℝ}

def inside (E : Finset (Edge d)) (I : Region d) := E.filter (fun e => ends e ⊆ I)
def Sealed (E : Finset (Edge d)) (I : Region d) := ∀ e ∈ E, e.1 ∈ I ↔ e.2 ∈ I

lemma inside_sub : inside E I ⊆ E := filter_subset _ _
lemma inside_ok : Internal I (inside E I) := fun _ m => (mem_filter.mp m).2
lemma inside_eq (h : Internal I E) : inside E I = E := filter_true_of_mem h

lemma exchange_sum (I : Region d) (E : Finset (Edge d)) (w : Coupling d) :
    total I (exchange E w) =
      ∑ e ∈ E, total I (Assembly.single (ends e) (pairTerm w e)) := by
  rw [exchange,Assembly.decompose,← Finset.sum_coe_sort E]

lemma field_sum (I Λ : Region d) (h : ℝ) :
    total I (field Λ h) =
      ∑ x ∈ Λ, total I (Assembly.single {x} (transverse x h)) := by
  rw [field,Assembly.decompose,← Finset.sum_coe_sort Λ]

lemma on_inside (E : Finset (Edge d)) (w : Coupling d) (h : ℝ) (i : I ⊆ Λ) :
    total I (exchange E w + field Λ h) =
    total I (exchange (inside E I) w + field I h) := by
  rw [total_add,total_add,exchange_sum,exchange_sum,field_sum,field_sum]
  congr 1
  · symm
    apply sum_subset inside_sub
    exact fun e m n => Assembly.outside (fun b => n (mem_filter.mpr ⟨m,b⟩)) _
  symm
  apply sum_subset i
  exact fun x _ n => Assembly.outside (fun b => n (singleton_subset_iff.mp b)) _

lemma sub_inside (i : I ⊆ Λ) : inside E I ⊆ inside E Λ := by
  intro e m
  exact mem_filter.mpr ⟨inside_sub m,(inside_ok _ m).trans i⟩

lemma inside_axial (i : I ⊆ Λ) : inside (axial Λ) I = axial I := by
  ext e
  constructor
  · intro m
    exact mem_axial.mpr ⟨⟨inside_ok _ m (left_in _),inside_ok _ m (right_in _)⟩,
      (mem_axial.mp (inside_sub m)).2⟩
  exact fun m => mem_filter.mpr ⟨axial_mono i m,axial_internal _ _ m⟩
end Magnets
