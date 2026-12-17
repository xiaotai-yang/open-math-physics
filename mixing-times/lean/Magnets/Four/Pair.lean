import Magnets.Four.Average

/-! # Two signed spin insertions -/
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

def g (Z : ℝ) (s : ι → ℝ) (A B : Op (Bits Λ)) (x y : Λ) :=
  -av Z (A*plus s x*B*minus s y)

lemma g_zero (a : Fixed A) (Z : ℝ) (s : ι → ℝ) (x : Λ) :
    av Z (A*plus s x) = 0 ∧ av Z (A*minus s x) = 0 := by
  have p := av_action Z (height Λ) (A*plus s x)
  have q := av_action Z (height Λ) (A*minus s x)
  simp only [action_prod,action_zero a.high,zero_mul,zero_add,height_plus,height_minus,
    neg_smul,Matrix.mul_neg,Matrix.mul_smul,av_neg,av_two] at p q
  constructor <;> linarith only [p,q]

lemma g_nonneg (a : Layer s A) (b : Layer s B) (z : av Z (A*B) = 1) (x y : Λ) :
    0 ≤ g Z s A B x y := by
  have h := rayleigh_av Z a.toNetwork b.toNetwork x y north south
  change _ * av Z (A*plus s x*B*minus s y) ≤ av Z (A*plus s x*B)*av Z (A*B*minus s y) at h
  rw [z,one_mul,(g_zero (a.mul b).toFixed Z s y).2,mul_zero] at h
  exact neg_nonneg.mpr h

lemma zz (a : Fixed A) (b : Fixed B) (Z : ℝ) (s : ι → ℝ) (x y : Λ) :
    av Z (A*pole s x*B*pole s y) = 2*g Z s A B x y := by
  have h := av_action Z (shift Λ) (A*pole s x*B*minus s y)
  simp only [action_prod,action_zero a.raise,action_zero b.raise,shift_pole,shift_minus,
    zero_mul,mul_zero,add_zero,zero_add,neg_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_neg,Matrix.neg_mul,av_add,av_neg,av_two] at h
  unfold g
  linarith only [h]

lemma g_alt (a : Fixed A) (b : Fixed B) (Z : ℝ) (s : ι → ℝ) (x y : Λ) :
    av Z (A*minus s x*B*plus s y) = -g Z s A B x y := by
  have h := av_action Z (shift Λ) (A*minus s x*B*pole s y)
  simp only [action_prod,action_zero a.raise,action_zero b.raise,shift_pole,shift_minus,
    zero_mul,mul_zero,add_zero,zero_add,neg_smul,Matrix.mul_smul,
    Matrix.mul_neg,Matrix.neg_mul,av_add,av_neg,av_two] at h
  linarith only [h,zz a b Z s x y]

lemma g_swap (a : Fixed A) (b : Fixed B) (Z : ℝ) (s : ι → ℝ) (x y : Λ) :
    g Z s A B x y = g Z s B A y x := by
  rw [g,Matrix.mul_assoc (A*_),av_cycle,← Matrix.mul_assoc,g_alt b a,neg_neg]

lemma dot_avg (a : Fixed A) (Z : ℝ) (s : ι → ℝ) (x y : Λ) :
    av Z (A*(((s x.val*s y.val:ℝ):ℂ) • dot x y)) = 6*g Z s A 1 x y := by
  rw [signed_dot,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,av_sub,av_two,av_add,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc]
  have k := zz a Fixed.one Z s x y
  have h := g_alt a Fixed.one Z s x y
  simp only [g,mul_one] at h k ⊢
  linarith only [k,h]

end Magnets.Lee
