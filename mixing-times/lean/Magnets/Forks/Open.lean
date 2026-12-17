import Magnets.Forks.Count
import Magnets.Contour.Corners

/-! # Joining a tested box by opening only its internal edges -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

namespace Forks
variable {z w : Site d} {P : Region d}

open Contour
variable {o : Site d}

lemma corner_path {x : Site d} (m : x ∈ cube o n) : linked (axial (cube o n)) o x := by
  by_cases e : x = o
  · subst x; exact .refl
  have r : ∃ i, o i < x i := by
    by_contra! v
    exact e (funext fun i => le_antisymm (v i) (mem_cube.mp m i).1)
  obtain ⟨i,h⟩ := r
  have j : down x i ∈ cube o n := by
    refine mem_cube.mpr fun a => ?_
    have k := mem_cube.mp m a
    unfold down
    split_ifs with l
    · subst a;omega
    omega
  have k : (down x i,x) ∈ axial (cube o n) :=
    mem_axial.mpr ⟨⟨j,m⟩,i,(step_down x i).symm⟩
  have b := prior k
  exact (corner_path j).tail (.inl k)
termination_by Contour.rise o x
decreasing_by omega

lemma cube_path (h : IsCube Q) (m : x ∈ Q) (l : y ∈ Q) : linked (axial Q) x y := by
  obtain ⟨a,n,rfl⟩ := h
  exact (linked_symm (corner_path m)).trans (corner_path l)

lemma joined_open (h : IsCube Q) (m : axial Q ⊆ F) : Joined F Q :=
  fun _ u _ v => linked_mono (fun _ k => mem_filter.mpr ⟨m k,axial_internal _ _ k⟩)
    (cube_path h u v)

lemma away_open (F : Finset (Edge d)) (Q : Region d) :
    away (F ∪ axial Q) Q = away F Q := by
  apply Finset.ext
  intro e
  rw [mem_away,mem_away,mem_union]
  exact ⟨fun m => ⟨m.1.resolve_right (fun g => m.2.1 (mem_axial.mp g).1.1),m.2⟩,
    fun m => ⟨.inl m.1,m.2⟩⟩

end Forks
end Percolation
end Magnets
