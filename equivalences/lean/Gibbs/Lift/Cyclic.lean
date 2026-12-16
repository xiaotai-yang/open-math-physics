import Gibbs.Binning.Kernel
import Gibbs.Production.Kraus

/-! # Every vector is a left multiple of the Gibbs purification -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Lift
open Alignment CkgGap Double Production Binning
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν]
  {D : Energy μ} {L : Generator μ} {A B C P X Y G : Op μ} {V : ι → Op μ}
  {M N Z : Op (μ × μ)}

variable [Nonempty μ]

def ket (D : Energy μ) (X : Op μ) := vec (X * D.gibbs.eval sqrt)

lemma inverse (D : Energy μ) :
    ((√D.Z : ℂ) • D.power (1/2)) * D.gibbs.eval sqrt = 1 := by
  rw [Direct.canon_root,←Energy.power_root,Matrix.smul_mul,Matrix.mul_smul,Energy.power_mul,
    add_neg_cancel,Energy.power_zero,Complex.ofReal_inv,smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr D.Z_pos).ne'),one_smul]

lemma onto (D : Energy μ) (v : Ket (μ × μ)) : ∃ X, ket D X = v := by
  let Y : Op μ := Matrix.of (fun i j => v (i,j) ())
  refine ⟨Y*((√D.Z : ℂ) • D.power (1/2)),?_⟩
  rw [ket,Matrix.mul_assoc,inverse,Matrix.mul_one]
  ext ⟨i,j⟩ k : 1
  cases k; rfl

lemma inner (D : Energy μ) (X Y : Op μ) :
    trace ((ket D X)ᴴ * ket D Y) = D.gibbs.mean (Xᴴ * Y) := by
  rw [ket,ket,vec_inner,conjTranspose_mul,D.gibbs.sqrt_hermitian.eq,
    ←Matrix.mul_assoc,trace_mul_cycle,←Matrix.mul_assoc,D.gibbs.sqrt_square,State.mean]
  simp only [Matrix.mul_assoc]

end Gibbs.Lift
