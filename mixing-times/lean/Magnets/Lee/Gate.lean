import Magnets.Lee.Quartet
import Magnets.Lee.Rayleigh

/-! # Embedding the two-qubit computation in an arbitrary finite system -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y : Λ} {A B C D : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}

def dot (x y : Λ) := ∑ a : Axis, onsite Λ (x,a) * onsite Λ (y,a)
def bridge (s : ι → ℝ) (x y : Λ) :=
  ((1/2:ℝ):ℂ) • ((1:Op (Bits Λ)) + ((s x.val*s y.val:ℝ):ℂ) • dot x y)

def rest (F : Λ → Op Bool) (x y : Λ) :=
  ∏ i ∈ (univ.erase x).erase y, trace (F i)

lemma two_trace (h : x ≠ y) (F : Λ → Op Bool) :
    trace (weave F) = trace (F x) * trace (F y) * rest F x y := by
  rw [weave_trace,← mul_prod_erase _ _ (mem_univ x),← mul_prod_erase _ _
    (mem_erase.mpr ⟨h.symm,mem_univ y⟩),← mul_assoc]
  rfl

lemma two_contract (h : x ≠ y) (F : Λ → Op Bool) (P Q : Op Bool) :
    trace (atSite x P * atSite y Q * weave F) =
      trace (P*F x) * trace (Q*F y) * rest F x y := by
  rw [← weave_site,← weave_site,weave_mul,weave_mul,two_trace h]
  simp only [ite_true,if_neg h,if_neg h.symm,mul_one,one_mul]
  congr 1
  unfold rest
  exact prod_congr rfl fun i m => by
    simp only [if_neg (mem_erase.mp (mem_erase.mp m).2).1,if_neg (mem_erase.mp m).1,one_mul]

lemma bridge_contract (h : x ≠ y) (s : ι → ℝ) (F : Λ → Op Bool) :
    trace (bridge s x y * weave F) = pairWeight (s x.val) (s y.val) (F x) (F y) * rest F x y := by
  simp only [bridge,dot,Matrix.smul_mul,Matrix.add_mul,one_mul,Finset.sum_mul,trace_smul,
    trace_add,trace_sum,onsite,two_contract h,two_trace h,smul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_mul,pairWeight]
  rw [← Finset.sum_mul]
  ring

theorem gate (g : Signs s) (h : x ≠ y) (v : 0 ≤ t) :
    Stable s (1 + (t:ℂ) • bridge s x y) := by
  intro F w
  rw [test_apply,Matrix.add_mul,one_mul,Matrix.smul_mul,trace_add,trace_smul,two_trace h,
    bridge_contract h,smul_eq_mul,← mul_assoc,← add_mul]
  exact mul_ne_zero (pairWeight_ne (g _) (g _) (w x) (w y) v)
    (prod_ne_zero_iff.mpr fun i _ => (w i).ne)

end Magnets.Lee
