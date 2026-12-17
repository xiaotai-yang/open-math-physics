import Magnets.Branch.Select

/-!
# Freeing a previously measured bit

The two matrices U and JU span the real spin plane. Consequently an
operator commuting with J and one measurement commutes with the full
one-site algebra.
-/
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
variable {p q : Compass}

lemma inverse_x (p : Compass) (i : Λ) :
    (p.u:ℂ) • p.axis i - (p.v:ℂ) • (J i * p.axis i) = σX i := by
  have e := congrArg (fun z : ℂ => z • σX i) p.normal
  simp only [one_smul] at e
  refine Eq.trans ?_ e
  simp only [Compass.axis,Matrix.mul_add,Matrix.mul_smul,jx,jz]
  module

lemma inverse_z (p : Compass) (i : Λ) :
    (p.v:ℂ) • p.axis i + (p.u:ℂ) • (J i * p.axis i) = σZ i := by
  have e := congrArg (fun z : ℂ => z • σZ i) p.normal
  simp only [one_smul] at e
  refine Eq.trans ?_ e
  simp only [Compass.axis,Matrix.mul_add,Matrix.mul_smul,jx,jz]
  module

lemma central_spin (a : Commute A (p.test i)) (b : Commute A (J i)) : CentralAt i A := by
  have k : (2:ℂ) • p.test i - 1 = p.axis i := by rw [Compass.test];module
  have v : Commute A (p.axis i) := by
    rw [← k];exact (a.smul_right _).sub_right (Commute.one_right _)
  have f := b.mul_right v
  constructor
  · change Commute A (σX i)
    rw [← inverse_x p]
    exact (v.smul_right _).sub_right (f.smul_right _)
  change Commute A (σZ i)
  rw [← inverse_z p]
  exact (v.smul_right _).add_right (f.smul_right _)

def release (i : Λ) (P : Op (Bits Λ)) := P-J i*P*J i

lemma release_herm (p : P.IsHermitian) (i : Λ) : (release i P).IsHermitian := by
  rw [IsHermitian,release,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    p.eq,skew_j,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_neg]
  simp only [Matrix.mul_assoc]
  congr 1
  exact neg_neg _

lemma release_comm (i : Λ) (P : Op (Bits Λ)) : Commute (release i P) (J i) := by
  rw [Commute,SemiconjBy,release,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_assoc (J i * P),← Matrix.mul_assoc (J i) (J i * P),
    ← Matrix.mul_assoc (J i) (J i),jj,Matrix.mul_neg,Matrix.neg_mul,mul_one,one_mul,Matrix.neg_mul]
  abel

lemma release_other (a : Commute A P) (b : Commute A (J i)) : Commute A (release i P) :=
  a.sub_right ((b.mul_right a).mul_right b)

end Magnets.Lee
