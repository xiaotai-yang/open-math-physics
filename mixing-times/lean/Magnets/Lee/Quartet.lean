import Magnets.Lee.Cross
import Magnets.Lee.Wire

/-! # The two-qubit symbol of the exchange interaction -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {u v a b c d r s t : ℝ} {z w : ℂ}
variable {x y h k : Bool → ℂ} {A B C D : Op Bool}

lemma fierz (A B : Op Bool) :
    ∑ a, trace (pauli a*A) * trace (pauli a*B) = 2*trace (A*B)-trace A * trace B := by
  simp [Fin.sum_univ_three,trace,Matrix.mul_apply,pauli]
  ring_nf
  simp only [Complex.I_sq]
  ring

def pairWeight (r s : ℝ) (A B : Op Bool) : ℂ :=
  (1/2:ℂ)*(trace A * trace B + (r:ℂ)*s*∑ a, trace (pauli a*A)*trace (pauli a*B))

lemma pairWeight_ne (u : UnitSign r) (v : UnitSign s) (p : Pure r A) (q : Pure s B)
    (h : 0 ≤ t) :
    trace A * trace B + (t:ℂ) * pairWeight r s A B ≠ 0 := by
  obtain ⟨x,y,a,b,rfl⟩ := p
  obtain ⟨z,w,c,d,rfl⟩ := q
  rw [pairWeight,fierz,outer_trace,trace_vecMulVec,trace_vecMulVec,
    dotProduct_comm x,dotProduct_comm z]
  have e : s = r ∨ s = -r := by
    rcases u.cases with rfl|rfl <;> rcases v.cases with rfl|rfl <;> simp
  have f : (r:ℂ)*r = 1 := by exact_mod_cast (show r*r = 1 from u)
  rcases e with e | e
  · subst s;rw [f]
    convert cross_ne a b c d h using 1
    ring
  subst s
  rw [Complex.ofReal_neg,mul_neg,f]
  rw [neg_neg] at c
  convert cross_flip a b c d h using 1
  ring

end Magnets.Lee
