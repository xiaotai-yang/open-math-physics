import JointAreaLaws.Code.TraverseFin

/-! Exact Gaussian rational arithmetic. Multiplication is complex multiplication, while addition is the componentwise sum of the two rational coordinates. -/
namespace JointAreaLaws.Code
open Bits
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Finset
namespace Gaussian
def times (x y : Bits.Gaussian) : Bits.Gaussian :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def conj (x : Bits.Gaussian) : Bits.Gaussian := (x.1,-x.2)
def real (x : ℚ) : Bits.Gaussian := (x,0)

@[simp] theorem zero : value (0:Bits.Gaussian) = 0 := by simp [value]
@[simp] theorem add (x y : Bits.Gaussian) : value (x+y) = value x+value y := by
  simp [value];ring
@[simp] theorem value_times (x y : Bits.Gaussian) :
    value (times x y) = value x * value y := by
  apply Complex.ext <;> simp [times,value,Complex.mul_re,Complex.mul_im]
@[simp] theorem value_conj (x : Bits.Gaussian) :
    value (conj x) = star (value x) := by simp [conj,value]
@[simp] theorem value_real (x : ℚ) : value (real x) = (x:ℂ) := by simp [real,value]

def addHom : Bits.Gaussian →+ ℂ := ⟨⟨value,zero⟩,add⟩
@[simp] theorem sum {X : Type} (s : Finset X) (F : X → Bits.Gaussian) :
    value (∑ x ∈ s,F x) = ∑ x ∈ s,value (F x) := map_sum addHom F s

end Gaussian

variable {I : Type} {C : Context I} {x y : I → Bits.Gaussian} {r : I → ℚ}

theorem Calc.gtimes (h : Calc C x) (g : Calc C y) :
    Calc C fun i => Gaussian.times (x i) (y i) :=
  ((h.fst.qmul g.fst).qsub (h.snd.qmul g.snd)).pair
    ((h.fst.qmul g.snd).qadd (h.snd.qmul g.fst))
theorem Calc.gadd (h : Calc C x) (g : Calc C y) : Calc C fun i => x i+y i :=
  (h.fst.qadd g.fst).pair (h.snd.qadd g.snd)
theorem Calc.gconj (h : Calc C x) : Calc C fun i => Gaussian.conj (x i) := h.fst.pair h.snd.qneg
theorem Calc.greal (h : Calc C r) : Calc C fun i => Gaussian.real (r i) := h.pair (Calc.const _ 0)

theorem Calc.fixedSum {A : Type} (F : I → A → Bits.Gaussian) (s : Finset A)
    (h : ∀ a,Calc C (fun i => F i a)) :
    Calc C fun i => ∑ a ∈ s,F i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const _ 0).congr fun _ => by simp
  | insert a s ha ih => exact ((h a).gadd ih).congr fun _ => (sum_insert ha).symm


end JointAreaLaws.Code
