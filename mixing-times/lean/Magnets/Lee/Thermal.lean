import Magnets.Lee.Power
import Magnets.Current.Bonds

/-! # Unfrustrated exchange with arbitrary missing bonds and site signs -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {Λ S T : Region 2} {x y z w : Λ} {A B C : Op (Bits Λ)} {s : Site 2 → ℝ}
  {u v r t : ℝ} {D : Energy (Bits Λ)} {R : ℕ} {J : ℝ}
  {p q : Direction} {e : Edge 2} {E : Finset (Edge 2)} {j : Edge 2 → ℝ}
open Ward

structure Aligned (D : Energy (Bits Λ)) (R : ℕ) (J : ℝ)
    (E : Finset (Edge 2)) (j : Edge 2 → ℝ) (s : Site 2 → ℝ) : Prop
    extends Isotropic D R J E j where
  signs : Signs s
  diff : ∀ e ∈ E, e.1 ≠ e.2
  ferro : ∀ e ∈ E, j e = -|j e| * s e.1 * s e.2

namespace Aligned
variable (a : Aligned D R J E j s)

def left (e : E) : Λ := ⟨e.val.1, a.inc e (left_in _)⟩
def right (e : E) : Λ := ⟨e.val.2, a.inc e (right_in _)⟩

include a
lemma distinct (e : E) : a.left e ≠ a.right e :=
  fun h => a.diff e e.property (congrArg Subtype.val h)

lemma term (e : E) :
    localOp (a.inc e) (bondOp j e) = (j e:ℂ) • dot (a.left e) (a.right e) := by
  simp only [bondOp,pairTerm,two,uniformBond,map_sum,map_smul,map_mul,raise_site,dot,
    Finset.smul_sum]
  rfl

lemma mat : D.mat = ∑ e : E, (j e:ℂ) • dot (a.left e) (a.right e) := by
  rw [a.decompose]
  exact sum_congr rfl fun e _ => a.term e

theorem generator : Generator s (-D.mat) := by
  rw [a.mat,← Finset.sum_neg_distrib]
  apply Generator.sum a.signs
  intro e _
  have h := (Generator.edge a.signs (a.distinct e)).scale (abs_nonneg (j e))
  have g (Y : Op (Bits Λ)) : |j e| • Y = ((|j e|:ℝ):ℂ) • Y := (Complex.coe_smul _ Y).symm
  rw [g,smul_smul,← Complex.ofReal_mul] at h
  have k : |j e| * (s (a.left e).val * s (a.right e).val) = -j e := by
    change |j e| * (s e.val.1 * s e.val.2) = _
    linarith only [a.ferro e e.property]
  rwa [k,Complex.ofReal_neg,neg_smul] at h

theorem thermal (h : 0 ≤ t) : Network s (D.power (-t)) := a.generator.thermal h

end Aligned
end Magnets.Lee
