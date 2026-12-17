import Magnets.AxisOrder.Reflection

/-! # Two positive representations of the bond terms -/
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

structure Walsh (Λ : Region d) extends Frame (Bits Λ) where
  to_X : ∀ i : Λ, view (Z i) = X i
  to_Z : ∀ i : Λ, view (X i) = Z i

theorem walsh (Λ : Region d) : Nonempty (Walsh Λ) := by
  obtain ⟨U,V,a,b,c⟩ := reflect (Λ:=Λ) univ
  refine ⟨Frame.ofPair U V a (_root_.mul_eq_one_comm.mp a),?_,?_⟩
  · intro j
    change U * Z j * V = X j
    rw [c,if_pos (mem_univ j),Matrix.mul_assoc,a,mul_one]
  intro j
  change U * X j * V = Z j
  rw [b,if_pos (mem_univ j),Matrix.mul_assoc,a,mul_one]

def bond (i j : Λ) := 1 + Z i * Z j
def perm (i j : Λ) := bond i j + X i * X j + Y i * Y j
def reset (i : Λ) := 1 + X i

lemma Y_pair (p : i ≠ j) : Y i * Y j = -(X i * X j * (Z i * Z j)) := by
  have c : Z i * X j = X j * Z i :=
    (onsite_commute (x:=i) (y:=j) (mt Subtype.ext p) 2 0).eq
  rw [complex_axis,complex_axis,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.I_mul_I,neg_one_smul,Matrix.mul_assoc,←Matrix.mul_assoc (Z i),c]
  simp only [Matrix.mul_assoc]

lemma ZZ_XX (p : i ≠ j) : Z i * Z j * (X i * X j) = X i * X j * (Z i * Z j) := by
  have c : Z i * X j = X j * Z i :=
    (onsite_commute (x:=i) (y:=j) (mt Subtype.ext p) 2 0).eq
  have b : Z j * X i = X i * Z j :=
    (onsite_commute (x:=j) (y:=i) (mt Subtype.ext p.symm) 2 0).eq
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (Z j),b,←Matrix.mul_assoc,←Matrix.mul_assoc,
    anti,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,anti,
    Matrix.mul_neg,Matrix.mul_neg]
  erw [neg_neg,←Matrix.mul_assoc (Z i),c]
  simp only [Matrix.mul_assoc]

lemma perm_formula (p : i ≠ j) :
    perm i j = (1+Z i*Z j) + X i*X j*(1-Z i*Z j) := by
  rw [perm,bond,Y_pair p,Matrix.mul_sub,mul_one];abel

lemma perm_view (W : Walsh Λ) (p : i ≠ j) : W.view (perm i j) = perm i j := by
  simp only [perm,bond,Y_pair p,map_add,map_one,map_mul,map_neg,W.to_Z,W.to_X,ZZ_XX p]
  abel

end AxisOrder
end Magnets
