import Magnets.AxisOrder.Majority

/-! # Simultaneous reversal of all spins -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open scoped ComplexOrder
namespace AxisOrder
variable {E' I L : Finset (Edge d)} {K g h u₀ q : ℝ}
  {i j : Λ} {A B U V : Op (Bits Λ)}

variable [Nonempty Λ]

variable {D : Energy (Bits Λ)} {r : Anisotropy} {a : Site d} {n : ℕ} {Q : Region d}

variable {s s' : Bits Λ} {W : Region d} {ε : ℝ}
open Contour

omit [Nonempty Λ] in
def invert (Λ : Region d) : Bits Λ ≃ Bits Λ where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

omit [Nonempty Λ] in
lemma invert_X (i : Λ) : renameOp (invert Λ) (X i) = X i := by
  have e (s : Bits Λ) : flipBit i (invert Λ s) = invert Λ (flipBit i s) := by
    funext j
    simp only [flipBit,Function.update_apply,invert,Equiv.coe_fn_mk]
    split <;> simp_all
  ext s t : 1
  change onsite Λ (i,0) (invert Λ s) (invert Λ t) = onsite Λ (i,0) s t
  simp only [onsite_x,e,(invert Λ).injective.eq_iff]

omit [Nonempty Λ] in
lemma invert_Z (i : Λ) : renameOp (invert Λ) (Z i) = -Z i := by
  ext s t : 1
  change onsite Λ (i,2) (invert Λ s) (invert Λ t) = -onsite Λ (i,2) s t
  simp only [onsite_z,diagonal_apply,(invert Λ).injective.eq_iff]
  change (if s = t then if !s i then (-1:ℂ) else 1 else 0) = _
  cases h : s i <;> simp <;> split <;> simp

omit [Nonempty Λ] in
lemma invert_Y (i : Λ) : renameOp (invert Λ) (Y i) = -Y i := by
  rw [complex_axis,map_smul,map_mul,invert_X,invert_Z,Matrix.mul_neg,smul_neg]

lemma invert_pin (Λ : Region d) [Nonempty Λ] (e : Edge d) :
    renameOp (invert Λ) (pin Λ e) = pin Λ e := by
  rw [pin,bond,map_add,map_one,map_mul,invert_Z,invert_Z,neg_mul_neg]

lemma invert_cross (Λ : Region d) [Nonempty Λ] (e : Edge d) :
    renameOp (invert Λ) (cross Λ e) = cross Λ e := by
  rw [cross,perm,map_add,map_add,map_mul,map_mul,invert_X,invert_X,invert_Y,invert_Y,
    neg_mul_neg,bond,map_add,map_one,map_mul,invert_Z,invert_Z,neg_mul_neg]

lemma invert_ham (p : E ⊆ axial Λ) (r : Anisotropy) (K g : ℝ) :
    renameOp (invert Λ) (total Λ (interaction Λ E r K g)) = total Λ (interaction Λ E r K g) := by
  have l (z : ℝ) := congrArg (renameOp (invert Λ)) (edges (sub_internal p) K z)
  have i (z : ℝ) := congrArg (renameOp (invert Λ)) (fields Λ z)
  simp only [map_add,map_one,map_sum,map_smul,invert_pin,invert_cross] at l
  simp only [map_add,map_one,map_sum,map_smul,reset,invert_X] at i
  have f (z : ℝ) : renameOp (invert Λ) (total Λ (field Λ (-z))) = total Λ (field Λ (-z)) :=
    add_left_cancel ((i z).trans (fields Λ z).symm)
  have b (z : ℝ) : renameOp (invert Λ) (total Λ (exchange E (anisotropic K z))) =
      total Λ (exchange E (anisotropic K z)) := add_left_cancel ((l z).trans (edges (sub_internal p) K z).symm)
  rw [interaction,total_add,map_add]
  have j := f 0
  rw [neg_zero] at j
  cases r <;> simp [coupling,fieldValue,j,f,b]

end AxisOrder
end Magnets
