import Gibbs.Detector.Everywhere
import Gibbs.Averaging.Resolvent

/-! # Relating a Hamiltonian commutator to the local energy -/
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

lemma add (ρ : State μ) (A B : Op μ) : amp ρ (A+B) ≤ amp ρ A + amp ρ B := by
  rw [amp,Matrix.add_mul]
  exact Ordered.hs_add _ _

lemma sub (ρ : State μ) (A B : Op μ) : amp ρ (A-B) ≤ amp ρ A + amp ρ B := by
  rw [amp,Matrix.sub_mul]
  exact Ordered.hs_sub _ _

lemma smul (ρ : State μ) (z : ℂ) (A : Op μ) : amp ρ (z • A) = ‖z‖ * amp ρ A := by
  rw [amp,Matrix.smul_mul,←Ordered.flat_norm,amp,←Ordered.flat_norm]
  exact norm_smul z (Ordered.flat (A * ρ.eval sqrt))

lemma energy (ρ : State μ) (p : 0 < T) (J B : Op μ) :
    T * amp ρ (J*B) ≤ amp ρ (ham T J B) + T*‖B‖*amp ρ J := by
  have h := (add ρ (J*B - B*J) (B*J)).trans (add_le_add le_rfl (amp_mul ρ B J))
  rw [sub_add_cancel] at h
  rw [ham_apply,smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    Complex.norm_I,mul_one,mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left h p.le

lemma compare_energy (ρ : State μ) (p : 0 < T) (h : B - ham T K B = A) (J : Op μ) :
    T * amp ρ (J*B) ≤ amp ρ B + amp ρ A + ‖ham T K B - ham T J B‖ +
      T*‖B‖*amp ρ J := by
  apply (energy ρ p J B).trans
  have g := triangle ρ (ham T J B) (ham T K B)
  rw [norm_sub_rev] at g
  have y : ham T K B = B-A := by rw [←h,sub_sub_cancel]
  exact add_le_add (g.trans (add_le_add (show amp ρ (ham T K B) ≤ _ by rw [y];exact sub ρ B A) le_rfl)) le_rfl

end Gibbs.Detector
