import Magnets.Spin.Induced
import Magnets.Chance.Retention

/-! # Finite clusters and their closed cuts -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

lemma edgeEnds (m : e ∈ F) : stepIn F e.1 e.2 := .inl m

lemma step_symm : Symmetric (stepIn F) := fun _ _ h => h.symm

lemma step_internal (k : Internal Λ F) (a : stepIn F x y) : y ∈ Λ := by
  rcases a with h|h
  · exact k _ h (right_in _)
  · exact k _ h (left_in _)

lemma linked_symm : Symmetric (linked F) :=
  Relation.ReflTransGen.symmetric step_symm

lemma linked_mono (k : F ⊆ G) (h : linked F x y) : linked G x y :=
  Relation.ReflTransGen.mono (fun _ _ a => a.imp (@k _) (@k _)) h

lemma linked_internal (k : Internal Λ F) (a : x ∈ Λ) (h : linked F x y) : y ∈ Λ := by
  induction h with
  | refl => exact a
  | tail _ e _ => exact step_internal k e

lemma step_closed (s : Sealed F Q) (a : x ∈ Q) (b : stepIn F x y) : y ∈ Q := by
  rcases b with h|h
  · exact (s _ h).mp a
  exact (s _ h).mpr a

lemma linked_closed (s : Sealed F Q) (a : x ∈ Q) (b : linked F x y) : y ∈ Q := by
  induction b with
  | refl => exact a
  | tail _ e l => exact step_closed s l e

open Classical in
def reach (Λ : Region d) (F : Finset (Edge d)) (B : Region d) :=
  Λ.filter fun y => ∃ x ∈ B, linked F x y

lemma mem_reach : y ∈ reach Λ F W ↔ y ∈ Λ ∧ ∃ x ∈ W, linked F x y := by
  classical
  exact mem_filter

lemma reach_sub : reach Λ F W ⊆ Λ := fun _ m => (mem_reach.mp m).1

lemma seeds (a : W ⊆ Λ) (F : Finset (Edge d)) : W ⊆ reach Λ F W :=
  fun y m => mem_reach.mpr ⟨a m,y,m,.refl⟩

lemma spread (v : y ∈ Λ) (u : x ∈ reach Λ F W) (h : stepIn F x y) :
    y ∈ reach Λ F W := by
  obtain ⟨_,a,m,k⟩ := mem_reach.mp u
  exact mem_reach.mpr ⟨v,a,m,.tail k h⟩

lemma reach_sealed (m : Internal Λ F) (W : Region d) : Sealed F (reach Λ F W) :=
  fun e j => ⟨fun u => spread (m e j (right_in _)) u (.inl j),
    fun u => spread (m e j (left_in _)) u (.inr j)⟩

lemma reach_min (s : Sealed F Q) (k : W ⊆ Q) (Λ : Region d) : reach Λ F W ⊆ Q := by
  intro i m
  obtain ⟨_,a,u,e⟩ := mem_reach.mp m
  exact linked_closed s (k u) e

def cluster (Q : Region d) (F : Finset (Edge d)) (x : Site d) := reach Q (inside F Q) {x}

lemma mem_cluster : y ∈ cluster Q F x ↔ y ∈ Q ∧ linked (inside F Q) x y := by
  simp [cluster,mem_reach]

lemma cluster_sub : cluster Q F x ⊆ Q := reach_sub

lemma core (F : Finset (Edge d)) (u : x ∈ Q) : x ∈ cluster Q F x :=
  mem_cluster.mpr ⟨u,.refl⟩

lemma cluster_sealed (Q : Region d) (F : Finset (Edge d)) (x : Site d) :
    Sealed (inside F Q) (cluster Q F x) := reach_sealed inside_ok _

lemma cluster_mono (m : F ⊆ G) (Q : Region d) (x : Site d) : cluster Q F x ⊆ cluster Q G x :=
  fun _ k => mem_cluster.mpr ⟨cluster_sub k,linked_mono
    (filter_subset_filter _ m) (mem_cluster.mp k).2⟩

end Percolation
end Magnets
