import Magnets.Planar.Density

/-! # A quadratic number of disjoint candidate boxes and a linear boundary -/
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

def corner (n : ℕ) (i : ℕ × ℕ) := atXY (i.1*(n+2):ℕ) (i.2*(n+2):ℕ)

def grid (M : ℕ) := range M ×ˢ range M

lemma placed_box (n : ℕ) (i : ℕ × ℕ) (p : i ∈ grid M) :
    cube (corner n i) (n+1) ⊆ cube 0 (M*(n+2)) := by
  obtain ⟨a,b⟩ := mem_product.mp p
  have x := Nat.mul_le_mul_right (n+2) (mem_range.mp a)
  have y := Nat.mul_le_mul_right (n+2) (mem_range.mp b)
  rw [Nat.succ_mul] at x y
  intro z k
  simp only [xy_cube,corner,first_coord,last_coord,Pi.zero_apply] at k ⊢
  omega

lemma distinct_box (n : ℕ) (i j : ℕ × ℕ) (k : i ≠ j) :
    Disjoint (cube (corner n i) (n+1)) (cube (corner n j) (n+1)) := by
  refine disjoint_left.mpr fun x b c => ?_
  simp only [xy_cube,corner,first_coord,last_coord] at b c
  have g : i.1 < j.1 ∨ j.1 < i.1 ∨ i.2 < j.2 ∨ j.2 < i.2 := by
    by_contra! h
    exact k (Prod.ext (by omega) (by omega))
  rcases g with p|p|p|p <;>
    have t := Nat.mul_le_mul_right (n+2) p <;> rw [Nat.succ_mul] at t <;> omega

lemma thicken (n : ℕ) : Thick (cube (0 : Pt) n) (pad 0 n 1) := by
  refine ⟨pad_base ..,?_⟩
  intro x h y l
  exact mem_pad.mpr fun i => by have := mem_cube.mp h i; have := l i; omega

lemma boundary_size (n : ℕ) : (pad (0 : Pt) n 1 \ cube 0 n).card = 4*n+8 := by
  rw [card_sdiff_of_subset (pad_base ..),pad,cube_card,cube_card,
    Nat.sub_eq_iff_eq_add (by gcongr; omega)]
  ring

theorem compare_sizes (h : percolates 2 half) :
    ∃ n : ℕ, ∀ M : ℕ, (M:ℝ)^2 * floorProb n ≤ 4*(M*(n+2:ℝ))+8 := by
  obtain ⟨n,g⟩ := many_forks h
  refine ⟨n,fun M => ?_⟩
  let a := M*(n+2)
  have q : IsCube (pad (0:Pt) a 1) := ⟨_,_,rfl⟩
  have i := area_bound (s:=grid M) fair (fun i _ j _ => distinct_box n i j)
    (fun i p => g q (thicken a) (placed_box n i p))
  rw [grid,card_product,card_range,boundary_size] at i
  unfold a at i
  push_cast at i
  rw [sq]
  exact i

end Planar
end Magnets
