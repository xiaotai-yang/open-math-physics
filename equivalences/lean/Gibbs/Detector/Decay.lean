import Gibbs.Detector.Drift

/-! # Contraction of the centered observable in the reference state -/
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

def time (δ : ℝ) := 9/δ

lemma time_pos (p : 0 < δ) : 0 < time δ := div_pos (by norm_num) p

lemma times (p : 0 < δ) : time δ * δ = 9 := div_mul_cancel₀ _ p.ne'

def Coercive (σ : State μ) (K : Op μ) (δ : ℝ) :=
  ∀ B : Op μ, σ.mean B = 0 → amp σ B ≤ δ⁻¹ * amp σ (K*B)

lemma Coercive.decays (g : Coercive σ K δ) (p : 0 < δ) (u : amp σ K = 0)
    (h : B - ham (time δ) K B = A) (k : σ.mean B = 0) :
    8*amp σ B ≤ amp σ A := by
  have a := compare_energy σ (time_pos p) h K
  rw [sub_self,norm_zero,u,mul_zero,add_zero,add_zero] at a
  have v := mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ p).mp (g B k)) (time_pos p).le
  rw [←mul_assoc,times p] at v
  linarith only [a,v]

lemma Controls.decays (u : Controls J σ f δ) (p : 0 < δ) (h : B - ham (time δ) K B = A)
    (e : Approx f B ε) (ρ : State μ) :
    8*amp ρ B ≤ amp ρ A + ‖ham (time δ) K B - ham (time δ) J B‖ +
      time δ * ‖B‖ * amp ρ J + 72*(amp σ B + ε) := by
  have a := compare_energy ρ (time_pos p) h J
  have k := sub_le_iff_le_add.mpr (u.local_bound p e ρ)
  have v := mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ p).mp k) (time_pos p).le
  rw [←mul_assoc,times p] at v
  linarith only [a,v]

end Gibbs.Detector
