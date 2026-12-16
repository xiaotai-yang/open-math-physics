import Gibbs.Production.Positive
import Gibbs.Direct.Reference

/-! # Detailed balance in the bilinear form for the path -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

open CKG

omit [DecidableEq μ] in
lemma cyclic (A C U : Op μ) : trace (U*A*U*C) = trace (A*(U*C*U)) := by
  rw [Matrix.mul_assoc U,Matrix.mul_assoc U,trace_mul_comm U]
  simp only [Matrix.mul_assoc]

lemma unnormalized {ι : Type} [Fintype ι] (D : Energy μ)
    {P : ι → Op μ} (p : ∀ i, (P i).IsHermitian) (A C : Op μ) :
    trace (D.root*A*D.root * generator D P C) =
      trace (D.root*C*D.root * generator D P A) := by
  have k := balance D P p Aᴴ C
  rw [kms,kms,conjTranspose_conjTranspose,ckg_star,conjTranspose_conjTranspose,
    trace_mul_comm (generator D P A)] at k
  rw [cyclic]
  exact k

theorem ckg_balance {ι : Type} [Fintype ι] [Nonempty μ] (D : Energy μ)
    {P : ι → Op μ} (p : ∀ i, (P i).IsHermitian) : Balanced (generator D P) D.gibbs := by
  intro A C
  simp only [tilt,Direct.canon_root,Matrix.smul_mul,Matrix.mul_smul,trace_smul]
  rw [unnormalized D p A C]

end Gibbs.Production
