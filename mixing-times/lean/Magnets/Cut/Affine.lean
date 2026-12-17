import Magnets.Cut.Path

/-! # All changes are supported on the crossing edges -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward
open Interpolate
variable {H W : Op (Bits Λ)} {K δ b m : ℝ}
variable {n N c : ℕ} {a : Aligned D R J E j s}

def crossing (E : Finset (Edge 2)) (S : Region 2) := univ.filter fun e : E => cut S e.val

lemma mem_crossing {e : E} : e ∈ crossing E S ↔ cut S e.val := by simp [crossing]

namespace Aligned
variable (p : Aligned D R J E j s)

def drift (S : Region 2) := ∑ e ∈ crossing E S, ((-j e:ℝ):ℂ) • dot (p.left e) (p.right e)

include p
lemma along_mat (S : Region 2) (h : r ∈ Set.Icc (0:ℝ) 1) :
    (path Λ E j S r).mat =
      ∑ e : E, (weaken j S r e:ℂ) • dot (p.left e) (p.right e) := (p.along S h).mat

lemma affine (S : Region 2) (h : r ∈ Set.Icc (0:ℝ) 1) :
    -(path Λ E j S r).mat = -(path Λ E j S 0).mat + r • p.drift S := by
  have eq : r • p.drift S = (r:ℂ) • p.drift S := (Complex.coe_smul r _).symm
  rw [eq,p.along_mat S h,p.along_mat S (by simp : (0:ℝ) ∈ Set.Icc (0:ℝ) 1),
    drift,crossing,Finset.sum_filter,Finset.smul_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases w : cut S e.val
  · simp only [weaken,if_pos w,zero_mul,Complex.ofReal_zero,zero_smul,neg_zero,zero_add,
      smul_smul,Complex.ofReal_mul,Complex.ofReal_neg,smul_neg,neg_smul]
  simp [weaken,w]

end Aligned
end Magnets.Lee
