import Magnets.Ward.Band

/-!
# Transport by the column of a packet matrix

For a vector observable the constant part of the second rotation
vanishes. The two remaining linear terms give a rotation on each axis.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S T U : Region 2} {x y : Site 2} {a b c : Axis}
  {A B C P Q : Op (Bits Λ)} {z w : ℂ}
variable {f g h k : Profile} {r s t n : ℕ} {u v M K δ ε : ℝ}
variable {X : Stream Λ} {m : Test (Bits Λ)}
variable {e : Term Λ} {α β γ : ℝ} {D : Op (Bits Λ) →ₗ[ℂ] Op (Bits Λ)}

variable {Y : Axis → Op (Bits Λ)} (W : Band h n t K)

def rotateTwice (a b : Axis) (f : Profile) (A : Op (Bits Λ)) :=
  spin Λ b (star f) ◃ₘ spin Λ a f ◃ₘ A

def transport (Y : Axis → Op (Bits Λ)) (a b c : Axis) (f : Profile) :=
  spin Λ a f ◃ₘ Y a - spin Λ b (star f) ◃ₘ Y b - spin Λ c f ◃ₘ Y c

def value (Y : Axis → Op (Bits Λ)) (a b c : Axis) (h : Profile) :=
  spin Λ c h ◃ₘ Y c - spin Λ a h ◃ₘ Y a - spin Λ b h ◃ₘ Y b

lemma Polar.shift (p : Polar Y) (v : Frame a b c z) (f : Profile) (x : Site 2) :
    rotateTwice a b f (Y c) = rotateTwice a b (offset f x) (Y c) +
      z • transport Y a b c (conj (f x) • f) := by
  rw [rotateTwice,rotateTwice,offset_star,offset,offset]
  simp only [map_sub,map_smul,turn_subL,turn_subR,turn_smulL,turn_smulR]
  have w : spin Λ b 1 ◃ₘ spin Λ a f ◃ₘ Y c =
      (-z) • (spin Λ c f ◃ₘ Y c) + z • (spin Λ a f ◃ₘ Y a) := by
    rw [jacobi,v.flip.rotate,p.other v.cycle,turn_smulL,turn_smulR]
  have g : star (conj (f x) • f) = f x • star f := by
    funext y
    simp
  rw [w,p.other v.flip.cycle,turn_smulR,turn_smulR,p.same,smul_zero,transport,g]
  simp only [map_smul,turn_smulL,Pi.star_apply,Complex.star_def]
  module

lemma transport_add (Y : Axis → Op (Bits Λ)) (a b c : Axis) (f g : Profile) :
    transport Y a b c (f+g) = transport Y a b c f + transport Y a b c g := by
  simp only [transport,star_add,map_add,turn_addL]
  module

lemma transport_value (Y : Axis → Op (Bits Λ)) (a b c : Axis) (p : star h = h) :
    transport Y a b c (Complex.I • h) = -(Complex.I • value Y a b c h) := by
  have w : star (Complex.I • h) = (-Complex.I) • h := by
    have e : star (Complex.I • h) = (-Complex.I) • star h := by
      funext i
      simp
    rw [e,p]
  rw [transport,value,w]
  simp only [map_smul,turn_smulL]
  module

lemma Band.push (W : Band h n t K) (Y : Axis → Op (Bits Λ)) (a b c : Axis) (x : Site 2) :
    transport Y a b c (W.col x) = ∑ i ∈ W.all, (W.weight:ℂ) •
      transport Y a b c (conj (W.field i x) • W.field i) := by
  have v : W.col x =
      ∑ i ∈ W.all, (W.weight:ℂ) • (conj (W.field i x) • W.field i) := by
    simp only [col,column,smul_smul]
  have s (f : Profile) : star ((W.weight:ℂ) • f) = (W.weight:ℂ) • star f := by
    funext i
    simp only [Pi.star_apply,Pi.smul_apply,smul_eq_mul,Complex.star_def,map_mul,Complex.conj_ofReal]
  rw [transport,v]
  simp only [transport,star_sum,s,map_sum,map_smul,turn_sumL,turn_smulL,sum_sub_distrib,
    smul_sub]

lemma Band.transfer (p : Polar Y) (v : Frame a b c z) (x : Site 2) (l : star h = h) :
    (∑ i ∈ W.all, (W.weight:ℂ) • rotateTwice a b (W.field i) (Y c)) -
        z • (Complex.I • value Y a b c h) =
      (∑ i ∈ W.all, (W.weight:ℂ) • rotateTwice a b (offset (W.field i) x) (Y c)) +
        z • transport Y a b c (W.col x + Complex.I • h) := by
  rw [transport_add,transport_value _ _ _ _ l,W.push]
  conv_lhs =>
    enter [1,2,i,2]
    rw [p.shift v (W.field i) x]
  simp only [smul_add,sum_add_distrib,Finset.smul_sum,smul_neg]
  rw [←sub_eq_add_neg,←add_sub_assoc]
  congr 2
  exact sum_congr rfl fun i _ => smul_comm _ _ _

end Magnets.Ward
