import Magnets.Cut.Test

/-!
# Reflecting one arc of the thermal circle

Adjunction and raising symmetry put the same observed site first for
both differential terms. Thus the small correlations can always be
taken from the same side of the cut.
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

lemma plus_star (s : ι → ℝ) (x : Λ) : (plus s x)ᴴ = -minus s x := by
  have e : (north.mark 1)ᴴ = -south.mark 1 := by
    ext i j : 1
    cases i <;> cases j <;> simp [north,south,Direction.mark,Direction.perp,Direction.vec,
      rot,vecMulVec_apply]
  rw [plus,minus,insert_mark,insert_mark,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,← embed_star,e,map_neg,smul_neg]

lemma minus_star (s : ι → ℝ) (x : Λ) : (minus s x)ᴴ = -plus s x := by
  have h := congrArg Matrix.conjTranspose (plus_star s x)
  rw [conjTranspose_conjTranspose,conjTranspose_neg] at h
  rw [h];exact (neg_neg _).symm

lemma av_star (Z : ℝ) (A : Op (Bits Λ)) : av Z Aᴴ = av Z A := by
  simp [av,value,trace_conjTranspose]

lemma reflect_pair (a : Fixed A) (b : Fixed B) (Z : ℝ) (s : ι → ℝ) (x y : Λ) :
    av Z (A*plus s x*B*minus s y) = av Z (Bᴴ*plus s x*Aᴴ*minus s y) := by
  have f := g_alt a b Z s x y
  rw [g,neg_neg] at f
  rw [← f,← av_star]
  simp only [conjTranspose_mul,minus_star,plus_star,Matrix.neg_mul,Matrix.mul_neg,av_neg,neg_neg]
  rw [av_cycle]
  simp only [Matrix.mul_assoc]

lemma reflect (a : Fixed A) (b : Fixed B) (c : Fixed C) (w : Fixed U)
    (e : A.IsHermitian) (f : B.IsHermitian) (g : C.IsHermitian) (k : U.IsHermitian)
    (Z : ℝ) (s : ι → ℝ) (x y : Λ) :
    Interpolate.diffR Z B (A*C) (plus s x) (minus s y) (A*U*C) =
      response Z A B C (plus s x) (minus s y) U := by
  rw [← Interpolate.diffL_cyclic,Interpolate.diffL_value,Interpolate.diffR_value,
    reflect_pair b ((a.mul w).mul c),reflect_pair b (a.mul c),← av_star Z (B*(A*U*C))]
  simp only [conjTranspose_mul,e.eq,f.eq,g.eq,k.eq,Matrix.mul_assoc]

end Magnets.Lee
