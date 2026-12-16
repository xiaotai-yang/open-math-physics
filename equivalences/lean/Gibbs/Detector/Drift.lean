import Gibbs.Detector.Defect

/-! # The mean is nearly conserved whenever the local energy is small -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Detector
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
open Remote Direct
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {f : Op ι →⋆ₐ[ℂ] Op μ}
  {a b c x y δ ε : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
open Averaging
variable {T : ℝ} {K J : Op μ}

lemma commutator (ρ : State μ) (p : 0 < T) (j : J.IsHermitian)
    (b : B.IsHermitian) :
    ‖ρ.mean (ham T J B)‖ ≤ 2*T*‖B‖*amp ρ J := by
  have k := cauchy ρ J B
  have l := cauchy ρ B J
  rw [j.eq] at k
  rw [b.eq] at l
  rw [ham_apply,State.mean_smul,State.mean_diff,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos p,Complex.norm_I,mul_one]
  have u := bound ρ B
  have y := nn ρ J
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (k.trans (mul_le_mul_of_nonneg_left u y))
      (l.trans (mul_le_mul_of_nonneg_right u y)))) p.le).trans
  exact le_of_eq (by ring)

lemma drift (ρ : State μ) (p : 0 < T) (j : J.IsHermitian)
    (b : B.IsHermitian) (h : B - ham T K B = A) :
    ‖ρ.mean B - ρ.mean A‖ ≤ ‖ham T K B - ham T J B‖ + 2*T*‖B‖*amp ρ J := by
  have y : B-A = ham T K B := by rw [←h,sub_sub_cancel]
  rw [←State.mean_diff,y]
  refine (norm_le_norm_sub_add _ (ρ.mean (ham T J B))).trans
    (add_le_add ?_ (commutator ρ p j b))
  rw [←State.mean_diff]
  exact ρ.mean_bound _

lemma centered (p : 0 < T) (g : K.IsHermitian) (u : amp σ K = 0)
    (b : B.IsHermitian) (h : B - ham T K B = A) (k : σ.mean A = 0) :
    σ.mean B = 0 := by
  have e := drift σ p g b h
  rw [k,sub_zero,sub_self,norm_zero,u,mul_zero,add_zero] at e
  exact norm_le_zero_iff.mp e

end Gibbs.Detector
