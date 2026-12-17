import Magnets.Hull.Marks
import Gibbs.Copy.Blocks

/-! # Every real matrix unit is accessible at a single spin -/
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

lemma square_unit (u : Bool) :
    Matrix.single u u (1:ℂ) = (1/2:ℂ) • ((1:Op Bool) + if u then -pauli 2 else pauli 2) := by
  ext i j : 1
  cases u <;> cases i <;> cases j <;> norm_num [single_apply,pauli,one_apply,
    show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]

lemma allow_diag (g : Signs s) (e : r ≤ δ) (k : r ≤ 1) (i : Λ) (u : Bool) :
    Allows (Local s δ {i.val}) r (atSite i (Matrix.single u u 1)) := by
  rw [square_unit,map_smul,map_add,map_one]
  apply (allows_one k).avg
  cases u
  · exact allow_z g e i
  · simp only [ite_true,map_neg];exact (allow_z g e i).neg

lemma allow_unit (g : Signs s) (e : r ≤ δ) (k : r ≤ 1) (i : Λ) (u v : Bool) :
    Allows (Local s δ {i.val}) r (atSite i (Matrix.single u v 1)) := by
  cases u <;> cases v
  · exact allow_diag g e k i _
  · have z : north.mark 1 = Matrix.single false true 1 := by
      ext x y : 1
      cases x <;> cases y <;> simp [north,Direction.mark,Direction.perp,Direction.vec,
        rot,vecMulVec_apply]
    rw [← z]
    apply allow_mark g e
    rw [z]
    exact (embed_norm _ _).trans ((Copy.single_norm _ _).trans (by norm_num))
  · have z : south.mark 1 = -Matrix.single true false 1 := by
      ext x y : 1
      cases x <;> cases y <;> simp [south,Direction.mark,Direction.perp,Direction.vec,
        rot,vecMulVec_apply]
    have y := allow_mark (v:=south) (i:=i) g e (by
      rw [z,map_neg,norm_neg]
      exact (embed_norm _ _).trans ((Copy.single_norm _ _).trans (by norm_num)))
    rw [z,map_neg] at y
    exact (congrArg (Allows (Local s δ {i.val}) r) (neg_neg (atSite i (Matrix.single true false 1)))).mp y.neg
  · exact allow_diag g e k i _

end Magnets.Lee.Flow
