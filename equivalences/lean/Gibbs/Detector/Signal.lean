import Gibbs.Detector.History

/-! # A measurable signal is exponentially small or controlled by a boundary error -/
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

variable {g : K.IsHermitian}

lemma Trial.trajectory (h : Trial g J σ ρ f A δ ε) (n : ℕ) :
    score ρ σ (run g (time δ) A n) ≤ 66*(1/2:ℝ)^n + 16*(2^n*ε) ∧
    ‖ρ.mean A - ρ.mean (run g (time δ) A n)‖ ≤ 10*(2^n*ε) := by
  have b := (mul_nonneg (time_pos h.pos).le (nn _ _)).trans h.small
  induction n with
  | zero =>
    rw [Averaging.start,sub_self,norm_zero,pow_zero,pow_zero,score]
    constructor
    · linarith only [b,(bound ρ A).trans h.size,(bound σ A).trans h.size]
    · positivity
  | succ n ih =>
    obtain ⟨k,l⟩ := h.step n
    obtain ⟨u,v⟩ := ih
    rw [norm_sub_rev] at l
    have r := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add v l)
    rw [pow_succ] at r k
    rw [pow_succ,pow_succ]
    constructor
    · linarith only [k,u,show (0:ℝ) ≤ 2^n*ε by positivity]
    · linarith only [r]

theorem Trial.signal (h : Trial g J σ ρ f A δ ε) (n : ℕ) :
    ‖ρ.mean A‖ ≤ 66*(1/2:ℝ)^n + 26*(2^n*ε) := by
  let B := run g (time δ) A n
  obtain ⟨u,v⟩ := h.trajectory n
  unfold score at u
  have q := (norm_le_norm_sub_add (ρ.mean A) (ρ.mean B)).trans (add_le_add v (value ρ B))
  unfold B at q
  linarith only [u,q,nn σ (run g (time δ) A n)]

end Gibbs.Detector
