import Gibbs.Shift.Lower

/-! # Sum of the squared row norms in any basis -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

lemma probe_diag (L : Energy μ) (i : μ) (X : Op μ) :
    Envelope.mass (probe L i * X * (probe L i)ᴴ) = (L.toBasis X i i).re := by
  rw [Envelope.mass,scalar_entry,probe,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_single,star_one,←Matrix.mul_assoc,Matrix.mul_single_apply_same,
    mul_one,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.single_mul_apply_same,one_mul,
    ←Matrix.mul_assoc]
  rfl

lemma norm_row (L : Energy μ) (i : μ) (Z : Matrix μ κ ℂ) :
    ‖probe L i * Z‖^2 = (L.toBasis (Z*Zᴴ) i i).re := by
  let M := probe L i * Z
  have p := posSemidef_self_mul_conjTranspose M
  have e : ‖M*Mᴴ‖ = Envelope.mass (M*Mᴴ) := by
    apply le_antisymm (Envelope.norm_bound p.nonneg)
    rw [Envelope.mass,scalar_entry]
    exact (Complex.re_le_norm _).trans (entry_le_norm _ _ _)
  rw [←squared,e,←probe_diag]
  simp only [M,conjTranspose_mul,Matrix.mul_assoc]

lemma rows (L : Energy μ) (Z : Matrix μ κ ℂ) :
    ∑ i, ‖probe L i * Z‖^2 = matHsNorm Z ^ 2 := by
  simp_rw [norm_row]
  rw [←Envelope.square,Envelope.mass,←L.trace_toBasis,Matrix.trace,Complex.re_sum]
  rfl

end Gibbs.Shift
