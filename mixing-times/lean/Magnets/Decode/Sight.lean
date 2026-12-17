import Magnets.Decode.Real
import Magnets.Block.Complete

/-! # Measuring the imaginary Pauli axis -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {d : ℕ} {Λ I J T V Q : Region d} {x y : Site d}
  {ρ σ τ ω : State (Bits Λ)} {D : Energy (Bits Λ)}
  {A B F G U H : Op (Bits Λ)} {z b a p q : ℝ}

open Lee AxisOrder

def rows : Op Bool := Matrix.of fun i j => if j then if i then Complex.I else -Complex.I else 1

def eye : Op Bool := ((√2:ℝ)⁻¹:ℂ) • rows

lemma eye_unit : eye * eyeᴴ = 1 := by
  have e : rows * rowsᴴ = (2:ℂ) • (1:Op Bool) := by
    ext i j : 1
    cases i <;> cases j <;> norm_num [rows,mul_apply,Fintype.sum_bool,one_apply,Complex.I_mul_I]
  rw [eye,conjTranspose_smul,Complex.star_def, map_inv₀,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,e,smul_smul,smul_smul]
  have t : ((√2:ℝ)⁻¹:ℂ) * (((√2:ℝ)⁻¹:ℂ) * 2) = 1 := by
    rw [←mul_assoc,←mul_inv,←Complex.ofReal_mul,←sq,sq_sqrt (by norm_num)]
    norm_num
  rw [mul_assoc,t,one_smul]

def sight (Λ : Region d) : Gate (Bits Λ) :=
  ⟨weave fun _ : Λ => eye, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    have e : (weave (fun _ : Λ => eye))ᴴ = weave (fun _ : Λ => eyeᴴ) := by
      ext s t : 1
      simp only [conjTranspose_apply,weave_entry,Complex.star_def,map_prod]
    rw [Matrix.star_eq_conjTranspose,e,weave_mul]
    simp only [eye_unit,weave_one]⟩

lemma sight_on (x : Λ) (a b : Axis) (h : rows * pauli a = pauli b * rows) :
    turn (sight Λ) (onsite Λ (x,a)) = onsite Λ (x,b) := by
  have t : (sight Λ).val * onsite Λ (x,a) = onsite Λ (x,b) * (sight Λ).val := by
    change weave (fun _ : Λ => eye) * atSite x (pauli a) =
      atSite x (pauli b) * weave (fun _ : Λ => eye)
    rw [←weave_site,←weave_site,weave_mul,weave_mul]
    congr 1
    funext i
    split
    · rw [eye,Matrix.smul_mul,h,Matrix.mul_smul]
    simp
  rw [turn_eq,t,Matrix.mul_assoc,←star_eq_conjTranspose,(sight Λ).property.2,Matrix.mul_one]

lemma sight_X (x : Λ) : turn (sight Λ) (X x) = Y x := by
  apply sight_on
  ext i j : 1
  cases i <;> cases j <;> norm_num [rows,pauli,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,mul_apply,Fintype.sum_bool,Complex.I_mul_I]

lemma sight_Y (x : Λ) : turn (sight Λ) (Y x) = Z x := by
  apply sight_on
  ext i j : 1
  cases i <;> cases j <;> norm_num [rows,pauli,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,mul_apply,Fintype.sum_bool,Complex.I_mul_I]

lemma sight_Z (x : Λ) : turn (sight Λ) (Z x) = X x := by
  apply sight_on
  ext i j : 1
  cases i <;> cases j <;> norm_num [rows,pauli,show (2:Axis) ≠ 0 by decide,show (2:Axis) ≠ 1 by decide,mul_apply,Fintype.sum_bool,Complex.I_mul_I]

end Chiral
end Magnets
