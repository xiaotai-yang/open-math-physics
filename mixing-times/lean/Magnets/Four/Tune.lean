import Magnets.Four.Compare

/-! # Coefficients of two real pulses -/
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

def CrossBound (H a b c d : ℝ) :=
  ∀ u v : ℝ, u*v*H ≤ (u*a+v*b)*(u*c+v*d)

lemma tune12 (Z : ℝ) (A B C U V X Y : Op (Bits Λ)) (u v : ℝ) :
    slots Z A B C U V (1+(u:ℂ) • X) (1+(v:ℂ) • Y) =
    slots Z A B C U V 1 1 + u*slots Z A B C U V X 1 +
    v*slots Z A B C U V 1 Y + u*v*slots Z A B C U V X Y := by
  simp only [slots,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,av_add,av_smul]
  ring

lemma tune13 (Z : ℝ) (A B C U V X Y : Op (Bits Λ)) (u v : ℝ) :
    slots Z A B C U (1+(u:ℂ) • X) V (1+(v:ℂ) • Y) =
    slots Z A B C U 1 V 1 + u*slots Z A B C U X V 1 +
    v*slots Z A B C U 1 V Y + u*v*slots Z A B C U X V Y := by
  simp only [slots,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,av_add,av_smul]
  ring

lemma tune14 (Z : ℝ) (A B C U V X Y : Op (Bits Λ)) (u v : ℝ) :
    slots Z A B C U (1+(u:ℂ) • X) (1+(v:ℂ) • Y) V =
    slots Z A B C U 1 1 V + u*slots Z A B C U X 1 V +
    v*slots Z A B C U 1 Y V + u*v*slots Z A B C U X Y V := by
  simp only [slots,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,av_add,av_smul]
  ring

end Magnets.Lee
