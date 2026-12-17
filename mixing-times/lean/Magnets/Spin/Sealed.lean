import Magnets.Spin.Induced
import Magnets.Islands.Cover

/-! # A sealed set really has the isolated CKG dynamics -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

variable {w : Coupling d} {h m C : ℝ}

open Islands
variable {X : Region d}

lemma crossing_not (r : X ∈ crossing Λ I) :
    ¬(X ⊆ I ∨ Disjoint X I) := by
  obtain ⟨k,m⟩ := mem_sdiff.mp r
  obtain ⟨u,v⟩ := mem_supports.mp k
  rintro (b|b)
  · exact m (mem_union_left _ (mem_supports.mpr ⟨u,b⟩))
  exact m (mem_union_right _ (mem_supports.mpr
    ⟨u,fun x w => mem_sdiff.mpr ⟨v w,disjoint_left.mp b w⟩⟩))

lemma Sealed.vanish (s : Sealed E I) (r : X ∈ crossing Λ I) :
    (exchange E w + field Λ h) X = 0 := by
  have a : exchange E w X = 0 := by
    rw [exchange,Assembly.make,Finset.sum_apply]
    refine sum_eq_zero fun e _ => Assembly.away (fun b => ?_) _
    apply crossing_not r
    rw [b]
    exact not_cut (not_not.mpr (s _ e.property))
  have b : field Λ h X = 0 := by
    rw [field,Assembly.make,Finset.sum_apply]
    refine sum_eq_zero fun i _ => Assembly.away (fun b => ?_) _
    apply crossing_not r
    rw [b,singleton_subset_iff,disjoint_singleton_left]
    exact Classical.em _
  rw [Pi.add_apply,a,b,add_zero]

lemma Sealed.separate (s : Sealed E I) (q : IsCube Λ) (w : Coupling d) (h : ℝ) (i : I ⊆ Λ) :
    Separate (magnet q E w h) i := by
  rw [Separate,Sample.energy_mat,Sample.sever_mat]
  dsimp only [magnet]
  rw [crossing_decomp i]
  rw [sum_eq_zero,zero_add]
  · rfl
  intro X k
  rw [term_eq (mem_supports.mp (mem_sdiff.mp k).1).2]
  rw [s.vanish k,map_zero]

lemma piece_energy (q : IsCube Λ) (E : Finset (Edge d)) (w : Coupling d) (h : ℝ)
    (i : I ⊆ Λ) :
    ((magnet q E w h).piece i).mat = total I (exchange (inside E I) w + field I h) :=
  ((magnet q E w h).piece_mat i).trans (on_inside E w h i)

end Magnets
