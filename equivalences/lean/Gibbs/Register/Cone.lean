import Gibbs.Register.Parallel

/-! # A full parallel layer propagates by at most one gate diameter -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}
open Grid
variable {D : Layout d} {U V : Op (D.V Λ)} {z : ℕ} {p : Site d} {P : Region d}

lemma zone_in (i : I ⊆ Λ) : zone Λ z P I ⊆ Λ := (zone_sub i).trans hood_sub

theorem Parallel.cone (b : Parallel D Λ z P U) (j : Separate Λ z P)
    {i : I ⊆ Λ} (h : Local D i V) :
    Local D (zone_in i : zone Λ z P I ⊆ Λ) (back U V) := by
  induction b generalizing I V with
  | start =>
    rw [back_one]
    exact h.up subset_union_left _
  | @step p P U W g _ u l k =>
    rw [back_mul]
    have a := j.sub (subset_insert p P)
    by_cases t : Disjoint I (wide Λ z p)
    · rw [back_fixed u (l.commutes h t.symm)]
      exact (k a h).up (zone_mono (subset_insert p P)) _
    · have y := union_subset i (wide_sub : wide Λ z p ⊆ Λ)
      have m := (l.up subset_union_right y).back (h.up subset_union_left y)
      exact (k a m).up (j.cone g t (Subset.refl _)).1 _

theorem Parallel.travels (b : Parallel D Λ z P U) (j : Separate Λ z P) :
    Travels D U (6*z) :=
  fun _ i _ h => (b.cone j h).up (zone_sub i) _

theorem Parallel.range (b : Parallel D Λ z P U) (j : Separate Λ z P) :
    Range D U (6*z) :=
  ⟨b.unit,b.travels j,(b.adjoint j).travels j⟩

end Register
end Gibbs
