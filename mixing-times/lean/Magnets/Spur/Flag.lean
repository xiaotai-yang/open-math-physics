import Magnets.Spur.Signal
import Magnets.Device.Embed

/-! # The decoded flags have a gap and a product ground state -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double

namespace Spur
variable {m : Bool} {l : Option Bool} {a : Axis}

def delta := mat (diag levels)
def vac := mat (diag flag)
def scale (f : Two) : ℝ := (Real.sqrt (weight f))⁻¹
def normal : Op Two := diagonal fun f => scale f

lemma scaling (f : Two) : (scale f:ℂ) * weight f * scale f = 1 := by
  have p : (0:ℝ) < (weight f:ℝ) := by
    rcases f with ⟨_|_,_|_⟩ <;> norm_num [weight]
  have h : scale f * (weight f:ℝ) * scale f = 1 := by
    unfold scale
    rw [mul_comm _ (weight f:ℝ),mul_assoc,←sq,inv_pow,Real.sq_sqrt p.le,mul_inv_cancel₀ p.ne']
  exact_mod_cast h

lemma mat_diag (w : Two → ℤ) : mat (diag w) = diagonal fun f => (w f:ℂ) := by
  ext i k : 1
  simp [entry,diag,diagonal_apply]

lemma no_energy : delta * vac = 0 := by
  rw [delta,vac,mat_diag,mat_diag,diagonal_mul_diagonal,← diagonal_zero]
  congr 1
  funext f
  rcases f with ⟨_|_,_|_⟩ <;> norm_num [levels,flag]

lemma vac_ne : vac ≠ 0 := by
  intro h
  have t := congrArg (fun M : Op Two => M a₀ a₀) h
  simp [vac,entry,diag,flag] at t

lemma flag_gap : Gap delta vac 1 := by
  rw [delta,vac,mat_diag,mat_diag]
  constructor
  · rw [posSemidef_diagonal_iff]
    rintro ⟨_|_,_|_⟩ <;> norm_num [levels]
  · constructor
    · ext i k : 1
      simp [diagonal_apply,eq_comm]
      split <;> simp_all
    rw [diagonal_mul_diagonal]
    congr 1
    funext f
    simp [flag]
  · exact zero_lt_one
  simp only [one_pow,Complex.ofReal_one,one_smul]
  rw [←diagonal_one,diagonal_sub,diagonal_sub,posSemidef_diagonal_iff]
  rintro ⟨_|_,_|_⟩ <;> norm_num [levels,flag]

end Spur
end Chiral.Tiny
end Magnets
