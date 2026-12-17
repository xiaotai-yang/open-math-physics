import Magnets.Current.Kernel

/-! # The filter preserves infinitesimal symmetries, including degeneracies -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {D : Energy ι} {K u t : ℝ}

omit [DecidableEq ι] in
lemma turn_eq_zero_iff : A ◃ₘ B = 0 ↔ Commute A B := by
  rw [turn,smul_eq_zero,or_iff_right (by simp),sub_eq_zero]
  exact Iff.rfl

lemma same_energy (h : U ◃ₘ D.mat = 0) {i j : ι} (k : D.toBasis U i j ≠ 0) :
    D.E i = D.E j := by
  have g := congrArg (fun A => D.toBasis A i j) (turn_eq_zero_iff.mp h).symm.eq
  simp only [Energy.toBasis_mul,Energy.toBasis_mat,diagonal_mul,mul_diagonal] at g
  exact Complex.ofReal_inj.mp (mul_right_cancel₀ k (g.trans (mul_comm _ _)))

lemma smear_turn (h : U ◃ₘ D.mat = 0) (u : ℝ) (A : Op ι) :
    U ◃ₘ smear D u A = smear D u (U ◃ₘ A) := by
  rw [turn,turn,map_smul,map_sub]
  congr 1
  apply D.toBasis_injective
  ext i j : 1
  simp only [smear_eq,Energy.toBasis_sub,Energy.toBasis_mul,Energy.multiplier_coord,
    sub_apply,Matrix.mul_apply,Finset.mul_sum,Energy.freq]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    by_cases q : D.toBasis U i k = 0
    · simp [q]
    rw [same_energy h q,mul_left_comm]
  · refine sum_congr rfl fun k _ => ?_
    by_cases q : D.toBasis U k j = 0
    · simp [q]
    rw [same_energy h q,mul_assoc]

end Magnets.Ward
