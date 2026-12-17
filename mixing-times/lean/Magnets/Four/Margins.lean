import Magnets.Four.Slots

/-! # The two-point marginals of the four positions -/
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

omit d in
lemma pm12 (x y : Λ) :
    slots Z A B C (plus s x) (minus s y) 1 1 = -g Z s (C*A) B x y := by
  rw [g,neg_neg]
  simp only [slots,mul_one,Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc]
  rw [av_cycle]
  simp only [Matrix.mul_assoc]

omit d in
lemma pm13 (x i : Λ) :
    slots Z A B C (plus s x) 1 (minus s i) 1 = -g Z s A (B*C) x i := by
  rw [g,neg_neg]
  simp only [slots,mul_one,Matrix.mul_assoc]

omit d in
lemma pm14 (x j : Λ) :
    slots Z A B C (plus s x) 1 1 (minus s j) = -g Z s A (B*C) x j := by
  rw [g,neg_neg]
  simp only [slots,mul_one,Matrix.mul_assoc]

omit d in
lemma pm23 (y i : Λ) :
    slots Z A B C 1 (plus s y) (minus s i) 1 = -g Z s (A*B) C y i := by
  rw [g,neg_neg]
  simp only [slots,mul_one,Matrix.mul_assoc]

lemma mp23 (y i : Λ) :
    slots Z A B C 1 (minus s y) (plus s i) 1 = -g Z s (A*B) C y i := by
  rw [← g_alt (d.a.mul d.b).toFixed d.c.toFixed]
  simp only [slots,mul_one,Matrix.mul_assoc]

omit d in
lemma pm24 (y j : Λ) :
    slots Z A B C 1 (plus s y) 1 (minus s j) = -g Z s (A*B) C y j := by
  rw [g,neg_neg]
  simp only [slots,mul_one,Matrix.mul_assoc]

lemma mp24 (y j : Λ) :
    slots Z A B C 1 (minus s y) 1 (plus s j) = -g Z s (A*B) C y j := by
  rw [← g_alt (d.a.mul d.b).toFixed d.c.toFixed]
  simp only [slots,mul_one,Matrix.mul_assoc]

omit d in
lemma pm34 (i j : Λ) :
    slots Z A B C 1 1 (plus s i) (minus s j) = -g Z s (A*B*C) 1 i j := by
  rw [g,neg_neg]
  simp only [slots,mul_one,Matrix.mul_assoc]

lemma mp34 (i j : Λ) :
    slots Z A B C 1 1 (minus s i) (plus s j) = -g Z s (A*B*C) 1 i j := by
  rw [← g_alt ((d.a.mul d.b).mul d.c).toFixed Fixed.one]
  simp only [slots,mul_one,Matrix.mul_assoc]

end Circle
end Magnets.Lee
