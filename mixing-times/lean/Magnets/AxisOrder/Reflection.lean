import Magnets.AxisOrder.TwoBases
import Magnets.Spin.Model

/-! # Changing between the X and Z bases on an arbitrary set of qubits -/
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

def X (i : Λ) := onsite Λ (i,0)
def Z (i : Λ) := onsite Λ (i,2)
def Y (i : Λ) := onsite Λ (i,1)
def mirror (i : Λ) := X i + Z i
def back (i : Λ) := (2:ℂ)⁻¹ • mirror i

lemma anti (i : Λ) : Z i * X i = -(X i * Z i) := by
  have h : pauli 2 * pauli 0 = -(pauli 0 * pauli 2) := by
    ext a b : 1
    cases a <;> cases b <;> simp [pauli,Matrix.mul_apply]
  simp only [X,Z,onsite,←map_mul,h,map_neg]

lemma complex_axis (i : Λ) : Y i = Complex.I • (X i * Z i) := by
  have h : pauli 1 = Complex.I • (pauli 0 * pauli 2) := by
    ext a b : 1
    cases a <;> cases b <;> simp [pauli,Matrix.mul_apply]
  simp only [X,Y,Z,onsite,←map_mul,h,map_smul]

lemma X_sq (i : Λ) : X i * X i = 1 := onsite_square _ _
lemma Z_sq (i : Λ) : Z i * Z i = 1 := onsite_square _ _

lemma mirror_X (i : Λ) : mirror i * X i = Z i * mirror i := by
  rw [mirror,Matrix.add_mul,X_sq,Matrix.mul_add,Z_sq,add_comm]

lemma mirror_Z (i : Λ) : mirror i * Z i = X i * mirror i := by
  rw [mirror,Matrix.add_mul,Z_sq,Matrix.mul_add,X_sq,add_comm]

lemma mirror_back (i : Λ) : mirror i * back i = 1 := by
  have h : mirror i * mirror i = (2:ℂ) • (1 : Op (Bits Λ)) := by
    rw [mirror,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,X_sq,Z_sq,anti,two_smul]
    abel
  rw [back,Matrix.mul_smul,h,inv_smul_smul₀ (by norm_num)]

lemma mirror_off (p : i ≠ j) (a : Axis) : Commute (mirror i) (onsite Λ (j,a)) :=
  (onsite_commute (x:=i) (y:=j) (mt Subtype.ext p) 0 a).add_left
    (onsite_commute (x:=i) (y:=j) (mt Subtype.ext p) 2 a)

lemma reflect (S : Finset Λ) : ∃ U V : Op (Bits Λ), U * V = 1 ∧
    (∀ j : Λ, U * X j = (if j ∈ S then Z j else X j) * U) ∧
    (∀ j : Λ, U * Z j = (if j ∈ S then X j else Z j) * U) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,1,by simp,by simp,by simp⟩
  | @insert i S n ih =>
    obtain ⟨U,V,a,b,c⟩ := ih
    refine ⟨mirror i * U,V * back i,?_,?_,?_⟩
    · rw [Matrix.mul_assoc,←Matrix.mul_assoc U,a,one_mul,mirror_back]
    · intro j
      rw [Matrix.mul_assoc,b,←Matrix.mul_assoc,←Matrix.mul_assoc]
      by_cases h : i = j
      · subst j; rw [if_neg n,if_pos (mem_insert_self i S),mirror_X]
      simp only [mem_insert,or_iff_right (Ne.symm h)]
      split
      · rw [show mirror i * Z j = Z j * mirror i from (mirror_off h 2).eq]
      rw [show mirror i * X j = X j * mirror i from (mirror_off h 0).eq]
    intro j
    rw [Matrix.mul_assoc,c,←Matrix.mul_assoc,←Matrix.mul_assoc]
    by_cases h : i = j
    · subst j; rw [if_neg n,if_pos (mem_insert_self i S),mirror_Z]
    simp only [mem_insert,or_iff_right (Ne.symm h)]
    split
    · rw [show mirror i * X j = X j * mirror i from (mirror_off h 0).eq]
    rw [show mirror i * Z j = Z j * mirror i from (mirror_off h 2).eq]

end AxisOrder
end Magnets
