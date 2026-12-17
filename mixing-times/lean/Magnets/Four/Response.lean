import Magnets.Four.Test

/-!
# Connected four-spin estimate for one exchange bond

No sign assumption on the covariance is used. Each segment may have
length zero, and endpoints may coincide with an observed spin.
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

def response {κ : Type} [Fintype κ] (Z : ℝ) (A B C X Y H : Op κ) :=
  av Z (A*X*B*Y*C*H) - av Z (A*X*B*Y*C) * av Z (A*B*C*H)

section
variable {κ : Type} [Fintype κ] (Z : ℝ) (U V W X Y H : Op κ)

lemma response_scale (t : ℝ) :
    response Z U V W X Y ((t:ℂ) • H) = t * response Z U V W X Y H := by
  simp only [response,Matrix.mul_smul,av_smul]
  ring

lemma response_sum {α : Type} (S : Finset α) (f : α → Op κ) :
    response Z U V W X Y (∑ i ∈ S, f i) = ∑ i ∈ S, response Z U V W X Y (f i) := by
  simp only [response,Finset.mul_sum,av_sum,Finset.sum_sub_distrib]
end

namespace Circle
variable (d : Circle s Z A B C) {δ b : ℝ}
include d

theorem bound (h : 0 < δ) (k : δ ≤ 1) (l : 0 < b)
    (xy : |g Z s (C*A) B x y| ≤ b) (ij : |g Z s (A*B*C) 1 i j| ≤ 1)
    (xi : |g Z s A (B*C) x i| ≤ δ^2) (xj : |g Z s A (B*C) x j| ≤ δ^2)
    (yi : |g Z s (A*B) C y i| ≤ b) (yj : |g Z s (A*B) C y j| ≤ b) :
    |response Z A B C (plus s x) (minus s y) (dot i j)| ≤ 22*δ*b := by
  have e := abs_le.mp ((d.cross12 x y i j).adjacent xi xj yi yj)
  have f := abs_le.mp ((d.cross13 x y i j).separated h k l xy xj yi ij)
  have r := abs_le.mp ((d.cross14 x y i j).separated h k l xy xi yj ij)
  have u : |s i.val*s j.val| = 1 := by
    rw [abs_mul]
    rcases (d.a.signs i.val).cases with m|m <;> rcases (d.a.signs j.val).cases with n|n <;>
      simp [m,n]
  have m := pm12 (A:=A) (B:=B) (C:=C) (Z:=Z) (s:=s) x y
  simp only [slots,mul_one] at m
  rw [← one_mul |response _ _ _ _ _ _ _|,← u,← abs_mul,← response_scale,response,
    d.exchange,m,dot_avg ((d.a.mul d.b).mul d.c).toFixed,abs_le]
  have t := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith) l.le
  constructor <;> linarith only [e,f,r,t]

end Circle
end Magnets.Lee
