import Gibbs.Contraction.Condition

/-! # Geometry of the annulus from three to four radii -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}

def annulus (Λ I : Region d) (r : ℕ) :=
  (Λ \ hood Λ I (3*r)) \ (Λ \ hood Λ I (4*r))

lemma annulus_sub : annulus Λ I r ⊆ hood Λ I (4*r) := by
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  exact not_not.mp fun h => b (mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,h⟩)

lemma annulus_off : Disjoint (annulus Λ I r) (hood Λ I (3*r)) :=
  disjoint_left.mpr fun _ h u => (mem_sdiff.mp (mem_sdiff.mp h).1).2 u

lemma from_outside :
    hood Λ (Λ \ hood Λ I (4*r)) r ⊆ Λ \ hood Λ I (3*r) := by
  intro x hx
  obtain ⟨a,y,p,q⟩ := mem_hood.mp hx
  refine mem_sdiff.mpr ⟨a,fun u => (mem_sdiff.mp p).2 ?_⟩
  obtain ⟨_,z,h,k⟩ := mem_hood.mp u
  exact mem_hood.mpr ⟨(mem_sdiff.mp p).1,z,h,(k.trans q.symm).mono (by omega)⟩

lemma outside_sub :
    Λ \ hood Λ I (4*r) ⊆ Λ \ hood Λ I (3*r) := by
  intro _ hx
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun k => (mem_sdiff.mp hx).2
    (hood_mono (by omega : 3*r ≤ 4*r) k)⟩

variable {H : Sample d} {F : Family d} {l w η : ℝ}

lemma close_whole {i : I ⊆ H.sites} {B C : Exterior H.sites S}
    (h : S = H.sites) (p : 0 ≤ η) : CloseOn H B C i η := by
  subst S
  intro X _ _
  rw [Difference,whole_value,whole_value,sub_self,zero_div,norm_zero]
  exact p

def predictionError (H : Sample d) (I : Region d) (R : ℕ) (J : ℝ) (r : ℕ) :=
  4 * Real.sqrt (recoveryError d R J (cutMass H.sites (hood H.sites I (4*r)) H.D) r)

lemma annular (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ H.sites)
    (B C : Exterior H.sites (hood H.sites I (4*r)))
    (e : Post H i (hood H.sites I (4*r)) (hood H.sites I r)
      (annulus_sub.trans hood_sub : annulus H.sites I r ⊆ H.sites) η)
    (h : Diameter H i (hood H.sites I r) l)
    (k : CloseOn H B C (annulus_sub.trans hood_sub : annulus H.sites I r ⊆ H.sites) w)
    (u : 0 ≤ η) (g : 0 ≤ l) (j : 0 ≤ w) :
    CloseOn H B C i (l*w + predictionError H I R J r + 2*η) := by
  rcases (H.sites \ hood H.sites I (4*r)).eq_empty_or_nonempty with p|p
  · exact close_whole (Subset.antisymm hood_sub (sdiff_eq_empty_iff_subset.mp p))
      (by unfold predictionError;positivity)
  have o : Disjoint I (annulus H.sites I r) :=
    Disjoint.mono_left (sub_hood i : I ⊆ hood H.sites I (3*r)) annulus_off.symm
  exact (predict b v hood_sub p outside_sub sdiff_subset from_outside B C).apply
    e h k (sub_hood i) o u

end Contraction
end Gibbs
