import Magnets.Contour.Sign

/-! # The two predecessors of a lattice point complete an elementary square -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

def rise (a x : Site d) := ∑ i, (x i - a i).toNat

lemma prior (v : (x,y) ∈ axial (cube a n)) : rise a y = rise a x + 1 := by
  obtain ⟨⟨u,_⟩,i,h⟩ := mem_axial.mp v
  change y = step x i at h
  rw [h,rise,rise]
  have e (j : Fin d) : (step x i j - a j).toNat =
      (x j - a j).toNat + if i = j then 1 else 0 := by
    have b := mem_cube.mp (show x ∈ cube a n from u) j
    unfold step
    split <;> omega
  simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

def down (y : Site d) (i : Fin d) : Site d := fun j => y j - if i = j then 1 else 0

lemma step_down (y : Site d) (i : Fin d) : step (down y i) i = y := by
  funext j; exact sub_add_cancel _ _

lemma down_step (x : Site d) (i : Fin d) : down (step x i) i = x := by
  funext j; exact add_sub_cancel_right _ _

lemma down_down (x : Site d) (i j : Fin d) : down (down x i) j = down (down x j) i := by
  funext k;exact sub_right_comm _ _ _

lemma square (p : (x,y) ∈ axial (cube a n)) (q : (z,y) ∈ axial (cube a n)) :
    x = z ∨ ∃ w, (w,x) ∈ axial (cube a n) ∧ (w,z) ∈ axial (cube a n) := by
  obtain ⟨⟨l,_⟩,i,u⟩ := mem_axial.mp p
  obtain ⟨⟨r,_⟩,j,v⟩ := mem_axial.mp q
  change y = step x i at u
  change y = step z j at v
  have h : x = down y i := by rw [u,down_step]
  have k : z = down y j := by rw [v,down_step]
  by_cases b : i = j
  · exact .inl (by rw [h,k,b])
  let w := down x j
  have e : w = down z i := by rw [k,←down_down y i j,←h]
  have s : w ∈ cube a n := by
    refine mem_cube.mpr fun t => ?_
    by_cases t' : j = t
    · rw [e,down,if_neg (by omega : i ≠ t),sub_zero]
      exact mem_cube.mp r t
    rw [show w = down x j from rfl,down,if_neg t',sub_zero]
    exact mem_cube.mp l t
  refine .inr ⟨w,mem_axial.mpr ⟨⟨s,l⟩,j,(step_down x j).symm⟩,
    mem_axial.mpr ⟨⟨s,r⟩,i,?_⟩⟩
  change z = step w i
  rw [e,step_down]

end Contour
end Magnets
