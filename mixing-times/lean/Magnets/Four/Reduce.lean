import Magnets.Four.Polynomial

/-!
# Eliminate the two longitudinal insertions

Apply the same raising generator to three choices of the last three
components and solve the resulting three linear equations.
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

namespace Circle
variable (d : Circle s Z A B C)
include d

lemma solve (x y i j : Λ) :
    slots Z A B C (plus s x) (minus s y) (pole s i) (pole s j) =
    slots Z A B C (plus s x) (plus s y) (minus s i) (minus s j) -
    slots Z A B C (plus s x) (minus s y) (plus s i) (minus s j) -
    slots Z A B C (plus s x) (minus s y) (minus s i) (plus s j) := by
  have e := d.act (plus s x) (minus s y) (minus s i) (pole s j)
  have f := d.act (plus s x) (minus s y) (pole s i) (minus s j)
  have h := d.act (plus s x) (pole s y) (minus s i) (minus s j)
  simp only [shift_plus,shift_minus,shift_pole,slots,mul_zero,zero_mul,av_zero,zero_add,
    neg_smul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_smul,Matrix.smul_mul,av_neg,av_two] at e f h
  unfold slots
  linarith only [e,f,h]

lemma exchange (x y i j : Λ) :
    av Z (A*plus s x*B*minus s y*C*(((s i.val*s j.val:ℝ):ℂ) • dot i j)) =
    slots Z A B C (plus s x) (plus s y) (minus s i) (minus s j) -
    3*slots Z A B C (plus s x) (minus s y) (plus s i) (minus s j) -
    3*slots Z A B C (plus s x) (minus s y) (minus s i) (plus s j) := by
  rw [signed_dot,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,av_sub,av_two,av_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have e := d.solve x y i j
  unfold slots at e ⊢
  linarith only [e]

end Circle
end Magnets.Lee
