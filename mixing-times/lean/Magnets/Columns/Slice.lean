import Magnets.Columns.Project
import Magnets.Percolation.Tail
import Magnets.Coins.Projected

/-! # Each layer of a retained column cluster fits inside one base component -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Columns
variable {n : ℕ} {F : Finset (Edge (d+1))} {G : Finset (Edge d)}
  {z y' : Site (d+1)} {p a : ℝ}

open Percolation Grid

def label (n : ℕ) (G : Finset (Edge d)) (z : Site (d+1)) :=
  reach (box d n) G {base z}

lemma equal_label (k : linked G (base z) (base y')) (n : ℕ) :
    label n G z = label n G y' := by
  ext x
  simp only [label,mem_reach,mem_singleton,exists_eq_left]
  exact and_congr_right fun _ => ⟨(linked_symm k).trans,k.trans⟩

lemma in_label (h : z ∈ box (d+1) n) (G : Finset (Edge d)) :
    base z ∈ label n G z := seeds (singleton_subset_iff.mpr (on_box h)) G (mem_singleton_self _)

lemma slice_count (n : ℕ) (G : Finset (Edge d)) (z : Site (d+1)) :
    (layer (box (d+1) n) (label n G) (Fin.last d) z).card ≤ (label n G z).card := by
  apply card_le_card_of_injOn base
  · intro x h
    obtain ⟨u,v,_⟩ := in_layer.mp h
    exact v ▸ in_label u G
  intro x h y k b
  exact site_ext b ((in_layer.mp h).2.2.trans (in_layer.mp k).2.2.symm)

lemma thin (m : F ∩ (axial (box d n)).image liftEdge ⊆ G.image liftEdge)
    (s : Sparse (box d n) G a) :
    Thin (box (d+1) n) (retained (box (d+1) n) .column F) a := by
  refine ⟨label n G,Fin.last d,fun e h => equal_label (projected m h) _,?_⟩
  intro z h
  obtain ⟨I,_,u,v,t⟩ := s _ (on_box h)
  have r : label n G z ⊆ I := reach_min v (singleton_subset_iff.mpr u) _
  exact (Nat.cast_le.mpr ((slice_count n G z).trans (card_le_card r))).trans t

theorem failure (h : p ∈ Set.Icc (0:ℝ) 1) (d n : ℕ) (a : ℝ) :
    chance p (keys (box (d+1) n) .column)
      (fun F => ¬Thin (box (d+1) n) (retained (box (d+1) n) .column F) a) ≤
    chance p (axial (box d n)) (fun G => ¬Sparse (box d n) G a) :=
  projected_le h (liftEdge_inj d).injOn fun _ _ _ _ m b s => b (thin m s)

end Columns
end Magnets
