import JointAreaLaws.Port.Physical

/-! A distinguished nonzero transfer entry. With both local histories absent it contains the full buffer evolution and an idle physical core. -/
noncomputable section
namespace JointAreaLaws.Port
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Kernel Loop Boundary
variable {I J X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] {n d : ℕ} [NeZero d]
    {W : Op X} {x c : ℝ}

def Inverse (W : Op X) (c : ℝ) := ∃ D : Op X,D*W = 1 ∧ ‖D‖ ≤ c

theorem invert (h : ‖1-W‖ ≤ x) (hx : x ≤ 1/2) (n : ℕ) :
    Inverse (W^n) (exp (2*n*x)) := by
  have he := isUnit_one_sub_of_norm_lt_one (h.trans_lt (by linarith : x < 1))
  rw [sub_sub_cancel] at he
  obtain ⟨U,rfl⟩ := he
  let V : Op X := ↑U⁻¹
  have hv : V * (U:Op X) = 1 := U.inv_mul
  have hu : ‖V‖ ≤ 1 + ‖V‖*x := by
    have h0 := norm_add_le (1:Op X) (V*(1-(U:Op X)))
    rw [show 1 + V*(1-(U:Op X)) = V by rw [Matrix.mul_sub,Matrix.mul_one,hv,add_sub_cancel],
      norm_one] at h0
    exact h0.trans (add_le_add le_rfl ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
  have hh : ‖V‖ ≤ exp (2*x) := by
    apply le_trans _ (add_one_le_exp _)
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1-x)
    nlinarith [(norm_nonneg _).trans h]
  refine ⟨V^n,?_,?_⟩
  · change ((↑U⁻¹:Op X)^n)*_ = _
    rw [← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,inv_pow,Units.inv_mul]
  apply (norm_pow_le _ _).trans
  rw [show 2*n*x=(n:ℝ)*(2*x) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hh _

theorem Inverse.lower (h : Inverse W c) : 1 ≤ c * matHsNorm W := by
  obtain ⟨D,hd,hc⟩ := h
  calc
    1 = ‖D*W‖ := by rw [hd,norm_one]
    _ ≤ c * matHsNorm W := (norm_mul_le _ _).trans
      (mul_le_mul hc (op_le_hs _) (norm_nonneg _) ((norm_nonneg _).trans hc))

omit [Nonempty X] in
theorem Inverse.lift (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (h : Inverse W c) : Inverse (matKron (1:Op Y) W) c := by
  obtain ⟨D,hd,hc⟩ := h
  exact ⟨matKron (1:Op Y) D,by rw [matKron_mul,hd,Matrix.one_mul,matKron_one],
    (op_kron_le _ _).trans (by rw [opNorm_one,one_mul];exact hc)⟩

omit [Fintype J] [Fintype X] [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem idle_value (n : ℕ) (B : Op (Z × Y)) (j : J) :
    localTable n B (Data.absent d j : Data d J X Y Z) (Data.absent d j) j j =
      matKron (1:Op X) (B ^ ticks n) := by
  have he := Leg.pair B (Leg.idle d Z) (Leg.idle d Y) n
  rw [Leg.backward_idle,Leg.forward_idle,← tensor_one,← tensor_one,bridge_pure] at he
  simp only [matKron_one,Matrix.mul_one,List.ofFn_const,List.prod_replicate] at he
  rw [localTable,site,Data.joinGate]
  simp only [Data.absent,if_true,← he]

omit [Fintype I] [DecidableEq I] [Fintype J] in
theorem idle_inverse (n : ℕ) (p : Perm I) {B : I → Op (Z × Y)}
    (P : I → Data d J X Y Z) (j : J) (i : I) (h : ‖1-B i‖ ≤ x) (hx : x ≤ 1/2) :
    Inverse (Port.raw (tables n p B P j i) (true,j) (true,j)) (exp (2*ticks n*x)) := by
  change Inverse (localTable n (B i) (Data.absent d j : Data d J X Y Z) (Data.absent d j) j j) _
  rw [idle_value];exact (invert h hx _).lift X


end JointAreaLaws.Port
