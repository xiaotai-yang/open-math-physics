import JointAreaLaws.Wire.Controls

/-! Attach a pure ancillary state controlled by a joint spectral
projection. The attachment is isometric and nearly preserves all input
observables. It preserves commuting observables exactly. -/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Gibbs Lower Real Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def insertVec (M : Op X) (u : Y → ℂ) : Matrix (X × Y) X ℂ :=
  Matrix.of fun x y => M x.1 y * u x.2

omit [DecidableEq X] [DecidableEq Y] in
theorem insert_pair (M N : Op X) (u v : Y → ℂ) :
    (insertVec M u)ᴴ * insertVec N v = pair u v • (Mᴴ * N) := by
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,insertVec,of_apply,Fintype.sum_prod_type,
    Matrix.smul_apply,smul_eq_mul,pair,dotProduct,Pi.star_apply,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [StarMul.star_mul];ring

omit [DecidableEq X] [DecidableEq Y] in
theorem insert_mul (M N : Op X) (B : Op Y) (u : Y → ℂ) :
    (M ⊗ₖ B) * insertVec N u = insertVec (M*N) (B *ᵥ u) := by
  ext ⟨i,j⟩ k
  simp only [insertVec,Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,of_apply,
    mulVec,dotProduct,Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace Ends

variable (F : Ends X) (u : Index → Y → ℂ)

def attach := ∑ i, insertVec (F.P i) (u i)

omit [DecidableEq Y] in
theorem attach_isometry (h : ∀ i, mass (u i) = 1) :
    (F.attach u)ᴴ * F.attach u = 1 := by
  simp only [attach,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,insert_pair,F.adjP,F.orth,
    smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true,pair_self,h,Complex.ofReal_one,one_smul,F.total]

omit [DecidableEq Y] in
theorem compression (M : Op X) (N : Op Y) :
    (F.attach u)ᴴ * (M ⊗ₖ N) * F.attach u =
    ∑ i, ∑ j, pair (u i) (N *ᵥ u j) • (F.P i*M*F.P j) := by
  rw [Matrix.mul_assoc,attach,conjTranspose_sum,Matrix.mul_sum]
  simp only [Matrix.sum_mul,Matrix.mul_sum,insert_mul,insert_pair,F.adjP,Matrix.mul_assoc]
  rw [sum_comm]

omit [DecidableEq Y] in
theorem compressed_block (i : Index) {N : Op Y} (h : N.IsHermitian) :
    (F.attach u)ᴴ * (F.P i ⊗ₖ N) * F.attach u = (form N (u i):ℂ) • F.P i := by
  rw [compression,form_hermitian h]
  rw [sum_eq_single i]
  · rw [sum_eq_single i,F.proj,F.proj]
    · intro j _ hj;rw [F.proj,F.orth,if_neg (Ne.symm hj),smul_zero]
    · simp
  · intro j _ hj
    exact sum_eq_zero fun k _ => by rw [F.orth,if_neg hj,Matrix.zero_mul,smul_zero]
  simp

theorem commute_attach {M : Op X} (hA : Commute M F.A.op) (hB : Commute M F.B.op)
    (h : ∀ i,mass (u i) = 1) :
    (F.attach u)ᴴ * (M ⊗ₖ (1:Op Y)) * F.attach u = M := by
  rw [F.compression]
  have he (i j : Index) : F.P i*M*F.P j = M*(F.P i*F.P j) := by
    have hc : Commute M (F.P i) := (F.A.commute hA i.1).mul_right (F.B.commute hB i.2)
    rw [hc.eq.symm,Matrix.mul_assoc]
  simp only [he,F.orth,mul_ite,Matrix.mul_zero,smul_ite,smul_zero,sum_ite_eq,
    mem_univ,if_true,one_mulVec,pair_self,h,Complex.ofReal_one,one_smul,← Matrix.mul_sum,
    F.total,mul_one]

theorem disturbance (M : Op X) {δ : ℝ} (h : ∀ i j, ‖pair (u i) (u j) - 1‖ ≤ δ) :
    ‖(F.attach u)ᴴ * (M ⊗ₖ (1:Op Y)) * F.attach u - M‖ ≤ 16*δ*‖M‖ := by
  have he : (∑ i, ∑ j,F.P i*M*F.P j) = M := by
    simp only [← Matrix.mul_sum,F.total,mul_one,← Matrix.sum_mul,one_mul]
  rw [compression]
  conv_lhs => arg 1; rhs;rw [← he]
  have hm (z : ℂ) (T : Op X) : z • T - T = (z - 1) • T := by rw [sub_smul,one_smul]
  simp only [← sum_sub_distrib,one_mulVec,hm]
  have hn (i j : Index) : ‖(pair (u i) (u j) - 1) • (F.P i*M*F.P j)‖ ≤ δ * ‖M‖ := by
    rw [norm_smul]
    have ht : ‖F.P i*M‖ ≤ ‖M‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (F.norm i))
    exact (mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (F.norm j)).trans ht))
      ((norm_nonneg _).trans (h i j)))
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : Index, ∑ _ : Index, δ*‖M‖)
  · exact sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => hn i j)
  simp only [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Index = 4 by decide]
  norm_num;exact le_of_eq (by ring)

end Ends
end JointAreaLaws.Wire
