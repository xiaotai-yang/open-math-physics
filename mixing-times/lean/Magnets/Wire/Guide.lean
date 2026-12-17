import Magnets.Wire.Lines

/-! # The logical cell assigned to a tile lies within one step of its nominal location -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

variable {i j : Two} {l l' : ℕ}

def CoversPoint (x t : Site 2) := ∀ j, 10*x j ≤ t j ∧ t j ≤ 10*x j+19

def guide (n : ℕ) (t : Site 2) : Site 2 := fun j => min (t j/10) (n:ℤ)
def base (x : Site 2) : Site 2 := fun j => 10*x j

lemma logical (h : x ∈ box 2 n) (j : Fin 2) : 0 ≤ x j ∧ x j ≤ (n:ℤ) := by
  simpa using mem_cube.mp h j

lemma base_mem (h : x ∈ box 2 n) : base x ∈ tiles n := by
  refine mem_cube.mpr fun j => ?_
  have u := logical h j
  simp [base];omega

lemma base_inj : Function.Injective base := by
  intro x y h
  funext j
  have v := congrFun h j
  unfold base at v;omega

lemma guided (u : t ∈ tiles n) : guide n t ∈ box 2 n ∧ CoversPoint (guide n t) t := by
  constructor
  · refine mem_cube.mpr fun j => ?_
    have k := tile_range u j
    simp [guide];omega
  intro j
  have k := tile_range u j
  unfold guide;omega

lemma CoversPoint.near (v : CoversPoint x t) (w : CoversPoint y t) : Near 1 x y := by
  intro j
  have a := v j
  have k := w j
  omega

lemma lies (x : Site 2) (i : Two) (k : l < width b) : CoversPoint x (lineAt x i b l) := by
  have u := margin i (x 0)
  have v := margin i (x 1)
  intro j
  cases b <;> fin_cases j <;> simp [lineAt,width] at * <;> omega

lemma line_in (v : x ∈ box 2 n) (i : Two) (k : l < width b) : lineAt x i b l ∈ tiles n := by
  refine mem_cube.mpr fun j => ?_
  have r := lies x i k j
  have h := logical v j
  simp only [Pi.zero_apply,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

lemma stepH (x : Site 2) (i : Two) (l : ℕ) :
    step (lineAt x i false l) 0 = lineAt x i false (l+1) := by
  apply same <;> simp [step,lineAt]
  omega

lemma stepV (x : Site 2) (i : Two) (l : ℕ) :
    step (lineAt x i true l) 1 = lineAt x i true (l+1) := by
  apply same <;> simp [step,lineAt]
  omega

end Chart
end Tile
end Chiral
end Magnets
