import Magnets.Planar.Tiling

/-!
# The finite-arm threshold of the square lattice is at least one half

Only this direction is needed for the subcritical mixing theorem.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

variable {c : Port} {σ : Pt → Bool} {f : Marks}

open Percolation.ReachOut
variable {M : ℕ} {ε δ : ℝ}

theorem no_half : ¬ percolates 2 half := by
  intro h
  obtain ⟨n,t⟩ := compare_sizes h
  have p := floor_pos n
  obtain ⟨M,m⟩ := exists_nat_gt (max (1:ℝ) ((4*(n+2:ℝ)+8) / floorProb n))
  obtain ⟨l,r⟩ := max_lt_iff.mp m
  rw [div_lt_iff₀ p] at r
  have j := mul_lt_mul_of_pos_left r (zero_lt_one.trans l)
  linarith only [l,j,t M]

theorem half_le_pc : (1:ℝ)/2 ≤ pc 2 := by
  apply le_csInf (Set.insert_nonempty ..)
  rintro p (rfl|⟨k,h⟩)
  · norm_num
  by_contra! e
  obtain ⟨δ,y,u⟩ := h
  apply no_half
  refine ⟨δ,y,fun r => le_trans (u r) (chance_p k fair (show p ≤ half from e.le) ?_)⟩
  rintro F G m ⟨x,h,z⟩
  exact ⟨x,linked_mono m h,z⟩

end Planar
end Magnets
