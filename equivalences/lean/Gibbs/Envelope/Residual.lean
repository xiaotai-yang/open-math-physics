import Gibbs.Envelope.Family
import Gibbs.Envelope.Squares

/-! # Pay only for the residual, with the partner charged to the input -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

def dif (C : ι → Op μ) (D : ι → Op κ) (Y : Matrix μ κ ℂ) (i : ι) :=
  C i * Y - Y * D i

def defect (C : ι → Op μ) (D : ι → Op κ) (w : ι → ℝ) (Y : Matrix μ κ ℂ) :=
  ∑ i, (w i:ℂ) • (dif C D Y i * (dif C D Y i)ᴴ)

omit [DecidableEq μ] [DecidableEq κ] in
lemma defect_mass (C : ι → Op μ) (D : ι → Op κ) (w : ι → ℝ) (Y : Matrix μ κ ℂ) :
    mass (defect C D w Y) = ∑ i, w i * matHsNorm (dif C D Y i)^2 := by
  rw [defect,map_mass (fun i => dif C D Y i * (dif C D Y i)ᴴ)]
  exact sum_congr rfl fun i _ => by rw [square]

omit [DecidableEq μ] [Fintype ι] in
lemma term (C : ι → Op μ) (D : ι → Op κ) (Y : Matrix μ κ ℂ) (i : ι) :
    C i * (Y*Yᴴ) * (C i)ᴴ ≤
      (2:ℂ) • (dif C D Y i * (dif C D Y i)ᴴ + ((‖D i‖^2:ℝ):ℂ) • (Y*Yᴴ)) := by
  have u := two (dif C D Y i) (Y * D i)
  rw [show dif C D Y i + Y * D i = C i * Y from sub_add_cancel _ _,
    conjTranspose_mul,←Matrix.mul_assoc,Matrix.mul_assoc (C i) Y Yᴴ] at u
  have e := positive (show (0:ℝ) ≤ 2 by norm_num)
    (add_le_add (le_refl (dif C D Y i * (dif C D Y i)ᴴ)) (right Y (D i)))
  rw [Complex.ofReal_ofNat] at e
  exact u.trans e

end Gibbs.Envelope
