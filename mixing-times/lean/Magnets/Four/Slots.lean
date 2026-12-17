import Magnets.Four.Pair

/-!
# Four cyclically ordered positions

Positions three and four are the endpoints of the varied bond and
therefore have no intervening evolution. All other intervals can also
have length zero.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
variable {ι : Type} [DecidableEq ι] {Λ S T : Finset ι}
  {x y i j : Λ} {A B C D U V X Y : Op (Bits Λ)} {s : ι → ℝ} {z w : ℂ} {u v r t : ℝ}
open Filter Topology
variable {F G : Λ → Op Bool}
variable {p q : Direction}
variable {Z : ℝ} {K L M N : Op (Bits Λ)}

def slots (Z : ℝ) (A B C U V X Y : Op (Bits Λ)) := av Z (A*U*B*V*C*X*Y)

structure Circle (s : ι → ℝ) (Z : ℝ) (A B C : Op (Bits Λ)) : Prop where
  a : Layer s A
  b : Layer s B
  c : Layer s C
  mass : av Z (A*B*C) = 1

def Weight (U : Op (Bits Λ)) (z : ℂ) := action (height Λ) U = z • U

lemma Fixed.wt (a : Fixed A) : Weight A 0 := by rw [Weight,action_zero a.high,zero_smul]

lemma Weight.one : Weight (1:Op (Bits Λ)) 0 := Fixed.one.wt

lemma Weight.plus (s : ι → ℝ) (x : Λ) : Weight (Lee.plus s x) 2 := height_plus s x
lemma Weight.minus (s : ι → ℝ) (x : Λ) : Weight (Lee.minus s x) (-2) := height_minus s x

lemma Weight.mul (a : Weight A z) (b : Weight B w) : Weight (A*B) (z+w) := by
  rw [Weight,action_prod,a,b,Matrix.smul_mul,Matrix.mul_smul,add_smul]

lemma Weight.vanish (a : Weight A z) (h : z ≠ 0) (Z : ℝ) : av Z A = 0 := by
  have e := action_trace (height Λ) A
  rw [a,trace_smul,smul_eq_mul] at e
  simp [av,value,(mul_eq_zero.mp e).resolve_left h]

namespace Circle
variable (d : Circle s Z A B C)
include d

lemma empty : slots Z A B C 1 1 1 1 = 1 := by simpa [slots] using d.mass

lemma zero {k l m n : ℂ} (p : Weight U k) (q : Weight V l) (r : Weight X m)
    (v : Weight Y n) (h : k+l+m+n ≠ 0) : slots Z A B C U V X Y = 0 :=
  ((((((d.a.wt.mul p).mul d.b.wt).mul q).mul d.c.wt).mul r).mul v).vanish
    (by simpa using h) Z

lemma act (U V X Y : Op (Bits Λ)) :
    slots Z A B C (action (shift Λ) U) V X Y + slots Z A B C U (action (shift Λ) V) X Y +
    slots Z A B C U V (action (shift Λ) X) Y + slots Z A B C U V X (action (shift Λ) Y) = 0 := by
  have h := av_action Z (shift Λ) (A*U*B*V*C*X*Y)
  simpa only [slots,action_prod,action_zero d.a.raise,action_zero d.b.raise,action_zero d.c.raise,
    zero_mul,zero_add,add_zero,mul_zero,Matrix.add_mul,av_add] using h

end Circle
end Magnets.Lee
