import Gibbs.Production.Dissipation
import Gibbs.CKG.Positive

/-! # Expanding the generator square for a finite jump representation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

variable {ι : Type} [Fintype ι] {F : ι → Op μ} {G : Op μ}

def Jumps (L : Generator μ) (G : Op μ) (F : ι → Op μ) : Prop :=
  ∀ A, L A = (∑ i, (F i)ᴴ * A * F i) - Gᴴ * A - A * G

lemma Jumps.star (h : Jumps L G F) (A : Op μ) : (L A)ᴴ = L Aᴴ := by
  simp only [h A,h Aᴴ,conjTranspose_sub,conjTranspose_sum,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.mul_assoc]
  abel

lemma Jumps.expand (h : Jumps L G F) (A : Op μ) :
    L (Aᴴ*A) - (L A)ᴴ*A - Aᴴ*L A =
      ∑ i, (A*F i - F i*A)ᴴ * (A*F i - F i*A) - Aᴴ*L 1*A := by
  rw [h.star,h _,h _,h _,h _]
  simp only [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc,one_mul,mul_one,sum_sub_distrib]
  abel

lemma Jumps.square (h : Jumps L G F) (u : L 1 = 0) : Square L := by
  intro A
  rw [h.expand,u,mul_zero,zero_mul,sub_zero,←Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun i _ => (posSemidef_conjTranspose_mul_self _).nonneg

end Gibbs.Production
