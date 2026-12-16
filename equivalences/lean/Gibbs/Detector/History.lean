import Gibbs.Detector.Shift

/-! # The local hypotheses required for iterating the energy bound -/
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

structure Trial (g : K.IsHermitian) (J : Op μ) (σ ρ : State μ)
    (f : Op ι →⋆ₐ[ℂ] Op μ) (A : Op μ) (δ ε : ℝ) : Prop where
  shell : J.IsHermitian
  observed : A.IsHermitian
  size : ‖A‖ ≤ 2
  start : σ.mean A = 0
  pos : 0 < δ
  small : time δ * amp ρ J ≤ ε
  fixed : amp σ K = 0
  coercive : Coercive σ K δ
  tests : Controls J σ f δ
  tail : ∀ n : ℕ, let B := run g (time δ) A n
    ‖ham (time δ) K B - ham (time δ) J B‖ ≤ 2^n * ε
  localTest : ∀ n : ℕ, Approx f (run g (time δ) A n) (2^n * ε)

variable {g : K.IsHermitian}

lemma Trial.no_mean (h : Trial g J σ ρ f A δ ε) (n : ℕ) :
    σ.mean (run g (time δ) A n) = 0 := by
  induction n with
  | zero => exact h.start
  | succ n k =>
    exact centered (time_pos h.pos) g h.fixed
      (selfadjoint g _ h.observed _) (equation g _ _ _) k

lemma Trial.enough (h : Trial g J σ ρ f A δ ε) (n : ℕ) :
    time δ * amp ρ J ≤ 2^n * ε :=
  h.small.trans (le_mul_of_one_le_left ((mul_nonneg (time_pos h.pos).le (nn _ _)).trans
    h.small) (one_le_pow₀ one_le_two))

lemma Trial.step (h : Trial g J σ ρ f A δ ε) (n : ℕ) :
    score ρ σ (run g (time δ) A (n+1)) ≤
        1/2 * score ρ σ (run g (time δ) A n) + 10*(2^(n+1)*ε) ∧
    ‖ρ.mean (run g (time δ) A (n+1)) - ρ.mean (run g (time δ) A n)‖ ≤ 5*(2^(n+1)*ε) := by
  have b := (bounded g (time δ) A (n+1)).trans h.size
  have v := equation g (time δ) A n
  exact ⟨drops h.tests h.coercive h.pos h.fixed (h.no_mean _) v (h.localTest _)
    (h.tail _) b (h.enough _),slow_mean h.pos h.shell
    (selfadjoint g _ h.observed _) v (h.tail _) b (h.enough _)⟩

end Gibbs.Detector
