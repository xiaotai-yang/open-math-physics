import Magnets.Cut.Reflect

/-! # Quotient rule for a thermal two-point function -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
namespace Interpolate
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q X Y H W A B C : Op κ}
  {x y t u v r Z K : ℝ}

lemma value_deriv {F : ℝ → Op κ} (e : HasDerivAt F A x) :
    HasDerivAt (fun y => value (F y)) (value A) x := by
  let L := Complex.reCLM.comp (traceLinearMap κ ℝ ℂ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt x e

def readout (P Q A B : Op κ) := value (A*P*B*Q) / value (A*B)

lemma readout_deriv {F G : ℝ → Op κ} (f : HasDerivAt F X x) (g : HasDerivAt G Y x)
    (P Q : Op κ) (m : value (F x * G x) = Z) (n : 0 < Z) :
    HasDerivAt (fun y => readout P Q (F y) (G y))
      (diffL Z (F x) (G x) P Q X + diffR Z (F x) (G x) P Q Y) x := by
  have a := value_deriv (((f.mul_const P).fun_mul g).mul_const Q)
  have b := value_deriv (f.fun_mul g)
  convert a.div b (by rw [m];exact n.ne') using 1
  have e (U V : Op κ) : value (U+V) = value U + value V := by simp [value]
  rw [diffL_value,diffR_value]
  simp only [av,Matrix.add_mul,e,m]
  field_simp
  ring

def observe (P Q H : Op κ) (t : ℝ) := readout P Q (flow H (1-t)) (flow H t)

def changeRate (P Q H W : Op κ) (t Z : ℝ) :=
  diffL Z (flow H (1-t)) (flow H t) P Q (variation H W (1-t)) +
    diffR Z (flow H (1-t)) (flow H t) P Q (variation H W t)

lemma observe_deriv (P Q H W : Op κ) (t x : ℝ)
    (m : value (flow (H+x • W) (1-t) * flow (H+x • W) t) = Z) (n : 0 < Z) :
    HasDerivAt (fun y : ℝ => observe P Q (H+y • W) t)
      (changeRate P Q (H+x • W) W t Z) x :=
  readout_deriv (derivative H W (1-t) x) (derivative H W t x) P Q m n

end Interpolate
end Magnets.Lee
