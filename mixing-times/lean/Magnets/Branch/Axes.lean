import Magnets.Cut.Exponential
import Gibbs.Detector.Selection
import Gibbs.Tables.Spatial

/-! # The real two-dimensional spin plane -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Gibbs.Purity
open scoped MatrixOrder ComplexOrder
variable {ι : Type} [DecidableEq ι] {Λ S T U V W : Finset ι}
  {i j k x y : Λ} {A B C D P Q R G F : Op (Bits Λ)}
  {ρ σ τ ν : State (Bits Λ)} {s : ι → ℝ}
  {a b c d r t u v ε δ : ℝ} {z w : ℂ}

def σX (i : Λ) := onsite Λ (i,0)
def σZ (i : Λ) := onsite Λ (i,2)
def J (i : Λ) := σZ i * σX i

lemma xx (i : Λ) : σX i * σX i = 1 := onsite_square _ _
lemma zz_id (i : Λ) : σZ i * σZ i = 1 := onsite_square _ _
lemma xz (i : Λ) : σX i * σZ i = -J i := by rw [J,σX,σZ,onsite_anti];exact (neg_neg _).symm
lemma zx (i : Λ) : σZ i * σX i = J i := rfl
lemma jx (i : Λ) : J i * σX i = σZ i := by rw [J,Matrix.mul_assoc,xx,mul_one]
lemma zj (i : Λ) : σZ i * J i = σX i := by rw [J,← Matrix.mul_assoc,zz_id,one_mul]
lemma xj (i : Λ) : σX i * J i = -σZ i := by
  rw [J,← Matrix.mul_assoc,xz,Matrix.neg_mul,jx]
lemma jz (i : Λ) : J i * σZ i = -σX i := by
  rw [J,Matrix.mul_assoc,xz,Matrix.mul_neg,zj]
lemma jj (i : Λ) : J i * J i = -1 := by
  rw [show J i * J i = J i * (σZ i * σX i) from rfl,← Matrix.mul_assoc,jz,Matrix.neg_mul,xx]

lemma herm_x (i : Λ) : (σX i)ᴴ = σX i := (onsite_hermitian _ _).eq
lemma herm_z (i : Λ) : (σZ i)ᴴ = σZ i := (onsite_hermitian _ _).eq
lemma skew_j (i : Λ) : (J i)ᴴ = -J i := by rw [J,conjTranspose_mul,herm_x,herm_z,xz];rfl
lemma norm_x (i : Λ) : ‖σX i‖ = 1 := onsite_norm _ _
lemma norm_z (i : Λ) : ‖σZ i‖ = 1 := onsite_norm _ _

lemma plain_x (i : Λ) : Plain (σX i) := by
  apply Plain.site
  intro u v; simp [pauli]
lemma plain_z (i : Λ) : Plain (σZ i) := by
  apply Plain.site
  intro u v; simp [pauli,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide]
  split_ifs <;> simp
lemma plain_j (i : Λ) : Plain (J i) := (plain_z i).mul (plain_x i)

lemma center (p : Supported S A) (h : i.val ∉ S) :
    Commute A (σX i) ∧ Commute A (σZ i) := p.off i h

lemma center_j (p : Supported S A) (h : i.val ∉ S) : Commute A (J i) :=
  (center p h).2.mul_right (center p h).1

lemma supp_x (h : i.val ∈ S) : Supported S (σX i) := Supported.onsite _ h _
lemma supp_z (h : i.val ∈ S) : Supported S (σZ i) := Supported.onsite _ h _
lemma supp_j (h : i.val ∈ S) : Supported S (J i) := (supp_z h).mul (supp_x h)

end Magnets.Lee
