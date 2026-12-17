import Magnets.Tiny.Ports

/-! # The exchange as a transposition on two tensor factors -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Double
variable [Fintype α] [DecidableEq α]

abbrev Socket (α : Type) [Fintype α] [DecidableEq α] := Op Bool →⋆ₐ[ℂ] Op α

def couple (i k : Socket α) := ∑ a : Axis, i (pauli a) * k (pauli a)

lemma mat_dot [Scan α] (i k : Socket α) (f g : Sq Bool → Sq α)
    (h : ∀ A, mat (f A) = i (mat A)) (l : ∀ A, mat (g A) = k (mat A)) :
    mat (dot f g) = couple i k := by
  rw [dot,mat_plus,mat_sub,mat_mul,mat_mul,mat_mul,h,h,h,l,l,l,mat_x,mat_j,mat_z,
    map_smul,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul,
    sub_neg_eq_add,couple,Fin.sum_univ_three]

lemma at_couple {d : ℕ} {Λ : Region d} (i k : Λ) :
    couple (atSite i) (atSite k) = Lee.dot i k := rfl

def leftTap (i : Two) : Socket Eight := (leftOp Four Four).comp (tap i)
def rightTap (i : Two) : Socket Eight := (rightOp Four Four).comp (tap i)
def link (i k : Two) : Op Eight := couple (leftTap i) (rightTap k)

lemma row_cross (i k : Two) (a : Axis) (u : Eight) (B : Matrix Eight β ℂ) (b : β) :
    (leftTap i (pauli a) * rightTap k (pauli a) * B) u b =
      ∑ t, pauli a (read i u.1) t * ∑ r, pauli a (read k u.2) r *
        B (put i u.1 t,put k u.2 r) b := by
  rw [Matrix.mul_assoc]
  simp only [leftTap,rightTap,StarAlgHom.comp_apply,
    Matrix.mul_apply,row_left,row_right,row_tap]

lemma two_cross (p q : Bool) (f : Bool → Bool → ℂ) :
    (∑ a : Axis, ∑ t, pauli a p t * ∑ r, pauli a q r * f t r) =
      2*f q p - f p q := by
  cases p <;> cases q <;>
    simp [Fin.sum_univ_three,pauli,show (2:Axis) ≠ 0 by decide,
      show (2:Axis) ≠ 1 by decide,← mul_assoc,Complex.I_mul_I] <;> ring

lemma put_self (i : Two) (v : Four) : put i v (read i v) = v := by
  rcases i with ⟨_|_,_|_⟩ <;> rfl

lemma link_action (i k : Two) (u : Eight) (B : Matrix Eight β ℂ) (b : β) :
    (link i k * B) u b = 2*B (cross i k u) b - B u b := by
  have h := two_cross (read i u.1) (read k u.2)
    (fun t r => B (put i u.1 t,put k u.2 r) b)
  rw [put_self,put_self] at h
  rw [link,couple,Matrix.sum_mul,Matrix.sum_apply]
  simp only [row_cross]
  exact h

end Chiral.Tiny
end Magnets
