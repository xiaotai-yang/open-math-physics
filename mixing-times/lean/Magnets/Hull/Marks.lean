import Magnets.Hull.Mixture

/-! # Four directions with uniformly bounded norm -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee.Flow
open scoped Kronecker
open Filter Topology
variable {a b c d u v w z t m h r f g δ ε : ℝ}
variable {Λ S T U V : Region 2} {L : Finset Λ} {i j k x y : Λ}
    {A G H P Q K M : Op (Bits Λ)} {s : Site 2 → ℝ} {ρ σ τ : State (Bits Λ)}
    {B : Λ → Λ → ℝ} {C : ℝ} {n ℓ : ℕ}
open Ward (rad rad_symm rad_diff nearby)
variable {X Y Z : Doubled Λ}

def east : Direction := ⟨1,1,by norm_num⟩
def west : Direction := ⟨1,-1,by norm_num⟩

lemma allow_mark (g : Signs s) {v : Direction} (e : r ≤ δ)
    (k : ‖atSite i (v.mark 1)‖ ≤ 4) : Allows (Local s δ {i.val}) r (atSite i (v.mark 1)) := by
  have p : Point s i (insert s i v) := ⟨⟨_,rfl⟩,by
    rw [insert_mark,norm_smul,Complex.norm_real,Real.norm_eq_abs,sign_abs _ g,one_mul]
    exact k⟩
  have h := (p.allows e).sign (sign_abs _ g i.val)
  rw [insert_mark,smul_smul,← Complex.ofReal_mul,show s i.val*s i.val = 1 from g _,
    Complex.ofReal_one,one_smul] at h
  exact h

lemma jp (i : Λ) : ‖J i‖ ≤ 1 := by
  apply (norm_mul_le (σZ i) (σX i)).trans
  rw [norm_x,norm_z,one_mul]

lemma split_east (i : Λ) : atSite i (east.mark 1) = J i + σZ i := by
  have h : east.mark 1 = pauli 2 * pauli 0 + pauli 2 := by
    ext x y : 1
    cases x <;> cases y <;> norm_num [east,Direction.mark,Direction.perp,Direction.vec,
      rot,vecMulVec_apply,pauli,Matrix.mul_apply,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  rw [h,map_add,map_mul];rfl

lemma split_west (i : Λ) : atSite i (west.mark 1) = J i - σZ i := by
  have h : west.mark 1 = pauli 2 * pauli 0 - pauli 2 := by
    ext x y : 1
    cases x <;> cases y <;> norm_num [west,Direction.mark,Direction.perp,Direction.vec,
      rot,vecMulVec_apply,pauli,Matrix.mul_apply,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  rw [h,map_sub,map_mul];rfl

lemma allow_z (g : Signs s) (e : r ≤ δ) (i : Λ) :
    Allows (Local s δ {i.val}) r (σZ i) := by
  have x := allow_mark (i:=i) (v:=east) g e (by
    rw [split_east]
    linarith only [norm_add_le (J i) (σZ i),jp i,norm_z i])
  have y := allow_mark (i:=i) (v:=west) g e (by
    rw [split_west]
    linarith only [norm_sub_le (J i) (σZ i),jp i,norm_z i])
  have z := x.avg y.neg
  rw [split_east,split_west] at z
  convert z using 1
  module

end Magnets.Lee.Flow
