import Gibbs.ReverseCell.Growth

/-! # The row and column corrections share a trace bound -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ReverseCell
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}

def cost (S : Setup F p q) := 16 * cap S.bins d S.cutoff * S.C ^ 2 + 4

lemma cost_nn (S : Setup F p q) : 0 ≤ cost S := by
  have := cap_nn S.bins d S.cutoff
  unfold cost
  positivity

lemma sqrt_add (l : 0 ≤ a) (r : 0 ≤ b) :
    (√a+√b)^2 ≤ 2*(a+b) := by
  nlinarith only [sq_nonneg (√a-√b),Real.sq_sqrt l,Real.sq_sqrt r]

lemma trace [Nonempty κ] (l : S.Valid t₀ h f g x ε X N) (e : 0 ≤ ε) :
    (√(Envelope.mass X)+√(Envelope.mass N))^2 ≤
      cost S * (S.profile t₀ h f g x ^ 2+ε) := by
  have t := l.tests.mass l.shape l.order l.cost_nn l.row
  have u := l.tests.adjoint.mass l.shape l.order l.cost_nn l.col
  rw [show Envelope.mass (0 : Op μ) = 0 by simp [Envelope.mass]] at t
  rw [Envelope.noise_trace] at u
  apply (sqrt_add (Envelope.nonneg l.row.lower)
    (Envelope.nonneg (l.col.base.trans l.col.lower))).trans
  refine (mul_le_mul_of_nonneg_left (add_le_add t u) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have k := cap_nn S.bins d S.cutoff
  unfold cost
  nlinarith only [sq_nonneg (S.profile t₀ h f g x),
    mul_nonneg (mul_nonneg k (sq_nonneg S.C)) e]

end Gibbs.ReverseCell
