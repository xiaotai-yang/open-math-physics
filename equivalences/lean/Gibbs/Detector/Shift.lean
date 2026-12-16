import Gibbs.Detector.Decay
import Gibbs.Averaging.Iteration

/-! # A common quantity decays by a factor of two up to a controlled error -/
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

def score (ρ σ : State μ) (A : Op μ) := amp ρ A + 32*amp σ A

lemma small_energy (p : 0 < T) (h : ‖B‖ ≤ 2) (k : T * amp ρ J ≤ ε) :
    T*‖B‖*amp ρ J ≤ 2*ε := by
  rw [mul_comm T, mul_assoc]
  exact mul_le_mul h k (mul_nonneg p.le (nn _ _)) zero_le_two

lemma drops (u : Controls J σ f δ) (g : Coercive σ K δ) (p : 0 < δ)
    (x₀ : amp σ K = 0) (k : σ.mean B = 0) (h : B - ham (time δ) K B = A)
    (e : Approx f B ε) (l : ‖ham (time δ) K B - ham (time δ) J B‖ ≤ ε)
    (m : ‖B‖ ≤ 2) (t : time δ * amp ρ J ≤ ε) :
    score ρ σ B ≤ 1/2 * score ρ σ A + 10*ε := by
  have y := g.decays p x₀ h k
  have z := u.decays p h e ρ
  have a := small_energy (time_pos p) m t
  have b := (norm_nonneg _).trans l
  unfold score
  linarith only [a,b,y,z,l,nn ρ A,nn σ A]

lemma slow_mean (p : 0 < δ) (j : J.IsHermitian) (b : B.IsHermitian)
    (h : B - ham (time δ) K B = A)
    (l : ‖ham (time δ) K B - ham (time δ) J B‖ ≤ ε)
    (m : ‖B‖ ≤ 2) (t : time δ * amp ρ J ≤ ε) :
    ‖ρ.mean B - ρ.mean A‖ ≤ 5*ε := by
  have y := drift ρ (time_pos p) j b h
  have a := small_energy (time_pos p) m t
  linarith only [a,y,l]

end Gibbs.Detector
