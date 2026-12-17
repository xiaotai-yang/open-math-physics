import Magnets.Spur.Rotation

/-! # Response of the decoded ground space to a physical spin -/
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

def socket : Option Bool → Socket Three
  | none => leftOp Bool Two
  | some j => aux.comp (finger j)

lemma read_site (l : Option Bool) (A : Sq Bool) : mat (site l A) = socket l (mat A) := by
  cases l with
  | none => exact mat_left A
  | some i => rw [site,mat_right,mat_leg];rfl

lemma hamiltonian (m : Bool) :
    mat (chain m) = (4:ℂ) • 1 +
      (couple (socket none) (socket (some false)) +
        couple (socket (if m then none else some false)) (socket (some true))) := by
  rw [chain,mat_plus,mat_plus,mat_times,mat_id,mat_dot _ _ _ _ (read_site _) (read_site _),
    mat_dot _ _ _ _ (read_site _) (read_site _)]
  norm_num

lemma low_rot (m : Bool) : aux vac * rot m = (scale a₀:ℂ) • mat (low m) := by
  have p : vac * normal = (scale a₀:ℂ) • vac := by
    rw [normal,vac,mat_diag,diagonal_mul_diagonal,←diagonal_smul]
    congr 1
    funext f
    by_cases h : f = a₀ <;> simp [flag,h]
  rw [rot,←Matrix.mul_assoc,←map_mul,p,map_smul,Matrix.smul_mul,low_eq,mat_mul,big,mat_right]
  rfl

lemma low_signal (m : Bool) (l : Option Bool) (a : Axis) :
    mat (low m) * socket l (pauli a) * (mat (low m))ᴴ =
      (coefficient m l:ℂ) • (pauli a ⊗ₖ vac) := by
  have h := congrArg mat (signal m l a)
  rw [mat_mul,mat_mul,mat_adj,read_site,mat_times,mat_kron,mat_axis,map_smul,Matrix.mul_smul,
    Matrix.smul_mul,smul_kronecker,smul_comm] at h
  exact smul_right_injective (Op Three)
    (show (if a=1 then Complex.I else 1) ≠ 0 by split <;> simp) h

lemma extract (m : Bool) (l : Option Bool) (a : Axis) :
    aux vac * ((gain m l:ℂ) • (rot m * socket l (pauli a) * (rot m)ᴴ)) * aux vac =
      aux vac * socket none (pauli a) * aux vac := by
  have t : (aux vac)ᴴ = aux vac := (flag_gap.proj.embed aux).herm.eq
  have s : (scale a₀:ℂ) * 6 * scale a₀ = 1 := by
    simpa only [weight,Int.cast_ofNat, Bool.false_eq_true,if_false,a₀] using scaling a₀
  have h : aux vac * socket none (pauli a) * aux vac = pauli a ⊗ₖ vac := by
    rw [aux,socket,left_test,right_test,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      ←mul_kronecker_mul,Matrix.mul_one,flag_gap.proj.sq]
  rw [h,Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
    Matrix.mul_assoc _ (rot m)ᴴ,←show (aux vac * rot m)ᴴ = (rot m)ᴴ * aux vac by
      rw [conjTranspose_mul,t],low_rot,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,low_signal,smul_smul,smul_smul,smul_smul]
  have g : (gain m l:ℂ) * (scale a₀ * ((scale a₀:ℂ) * coefficient m l)) = 1 := by
    rw [show (gain m l:ℂ) * (scale a₀ * ((scale a₀:ℂ) * coefficient m l)) =
      (scale a₀:ℂ) * ((gain m l:ℂ)*coefficient m l) * scale a₀ by ring,(normalization m l).1,s]
  simp only [_root_.mul_assoc,g,one_smul]

end Spur
end Chiral.Tiny
end Magnets
