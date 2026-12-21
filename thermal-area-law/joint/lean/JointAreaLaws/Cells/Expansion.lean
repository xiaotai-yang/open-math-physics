import JointAreaLaws.Cells.Mirror

/-! An exact expansion of a Hermitian two-cell coupling into real
multiples of products of local Hermitian involutions. -/
noncomputable section
namespace JointAreaLaws.Cells
open Matrix Gibbs Wire Equiv Finset
open scoped Matrix.Norms.L2Operator Kronecker
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def rightOp (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] :=
  onFactor (prodComm X Y)

theorem right_eq (X : Type) [Fintype X] [DecidableEq X] (M : Op Y) :
    rightOp X Y M = (1:Op X) ⊗ₖ M := by
  ext ⟨x,i⟩ ⟨y,j⟩
  exact mul_comm (M i j) ((1:Op X) x y)

theorem left_eq (Y : Type) [Fintype Y] [DecidableEq Y] (M : Op X) :
    leftOp X Y M = M ⊗ₖ (1:Op Y) := rfl

theorem cross (M : Op X) (N : Op Y) : leftOp X Y M * rightOp X Y N = M ⊗ₖ N := by
  rw [left_eq,right_eq,← mul_kronecker_mul,mul_one,one_mul]

def both (A : Control X) (B : Control Y) : Ends (X × Y) where
  A := A.lift (leftOp _ _)
  B := B.lift (rightOp _ _)
  commute := by
    change leftOp _ _ A.op * rightOp _ _ B.op = rightOp _ _ B.op * leftOp _ _ A.op
    rw [cross,right_eq,left_eq,← mul_kronecker_mul,one_mul,mul_one]

abbrev Channel (X Y : Type) := (X × Y) × (X × Y) × Phase × Phase

def controls (k : Channel X Y) :=
  both (mirror k.1.1 k.2.1.1 k.2.2.1) (mirror k.1.2 k.2.1.2 k.2.2.2)

def scalar (M : Op (X × Y)) (k : Channel X Y) :=
  M k.1 k.2.1 * (coefficient k.1.1 k.2.1.1 k.2.2.1 * coefficient k.1.2 k.2.1.2 k.2.2.2)

theorem scalar_norm (M : Op (X × Y)) (k : Channel X Y) : |(scalar M k).re| ≤ ‖M‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [scalar,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (mul_le_one₀ (coefficient_norm _ _ _) (norm_nonneg _) (coefficient_norm _ _ _))).trans
      (entry_le_norm M _ _)

omit [Fintype X] [Fintype Y] in
theorem singles (p q : X × Y) :
    (Matrix.single p q (1:ℂ)) =
      (Matrix.single p.1 q.1 (1:ℂ)) ⊗ₖ (Matrix.single p.2 q.2 (1:ℂ)) := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩
  ext ⟨x,y⟩ ⟨z,w⟩
  simp only [kroneckerMap_apply,Matrix.single_apply,Prod.mk.injEq]
  split_ifs <;> first | (simp;done) | tauto

theorem one_entry (M : Op (X × Y)) (p q : X × Y) :
    ∑ a : Phase,∑ b : Phase,scalar M (p,q,a,b) •
      ((controls (p,q,a,b)).A.op * (controls (p,q,a,b)).B.op) =
      M p q • (Matrix.single p q 1) := by
  rw [singles,← mirror_sum,← mirror_sum,sum_kron]
  simp only [kron_sum,Finset.smul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  change (M p q * (coefficient p.1 q.1 a * coefficient p.2 q.2 b)) •
    (leftOp _ _ (mirror p.1 q.1 a).op * rightOp _ _ (mirror p.2 q.2 b).op) = _
  rw [cross,smul_kronecker,kronecker_smul,smul_smul,smul_smul,mul_assoc]

theorem all_entries (M : Op (X × Y)) :
    (∑ k,scalar M k • ((controls k).A.op * (controls k).B.op)) = M := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := X × Y) (α₂ := Phase × Phase),
    Fintype.sum_prod_type (α₁ := Phase) (α₂ := Phase),one_entry]
  ext x y
  simp [Matrix.sum_apply,Matrix.single_apply,ite_and]

theorem expand (M : Op (X × Y)) (h : M.IsHermitian) :
    ∑ k,(controls k).target (scalar M k).re = M := by
  let U k := scalar M k • ((controls k).A.op * (controls k).B.op)
  have he (k) : (controls k).target (scalar M k).re = (1/2:ℂ) • (U k + (U k)ᴴ) := by
    have hh (z : ℂ) : (1/2:ℂ)*(z + star z) = (z.re:ℂ) := by
      rw [Complex.star_def,Complex.add_conj];push_cast;ring
    simp only [U,Ends.target,conjTranspose_smul,conjTranspose_mul,Control.adj,
      ← (controls k).commute.eq,← add_smul,smul_smul,hh]
  have ht : ∑ k,U k = M := all_entries M
  simp only [he,← Finset.smul_sum,sum_add_distrib,← conjTranspose_sum,ht,h.eq]
  module

end JointAreaLaws.Cells
