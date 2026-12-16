import Gibbs.ReverseCell.Letter

/-! # Separate the error at the center from the cost at the source -/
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
open FilteredList
variable {I : ↥H.sites × Index S.bins}

def localFee (S : Setup F p q) := (2*FilteredList.bound S.cutoff)^2 * cost S

def remoteFee (S : Setup F p q) := factor (size S) p q * S.C^2

lemma here [Nonempty κ] (l : S.Valid t₀ h f g x ε X N) (e : 0 ≤ ε)
    (I : ↥H.sites × Index S.bins) :
    ((‖f (list S.bins S.cutoff H I)‖+‖g (right S.bins S.cutoff H I)‖)*
      (√(Envelope.mass X)+√(Envelope.mass N)))^2 ≤
      localFee S * (S.profile t₀ h f g x ^ 2+ε) := by
  rw [mul_pow,localFee,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (sizes S.bins l.cutoff f g I) _) (trace l e) (sq_nonneg _) (sq_nonneg _)

lemma there (l : S.Valid t₀ h f g x ε X N) (s : 1 ≤ q)
    (I : ↥H.sites × Index S.bins) :
    (3+log (slack S x I.1.val))*matHsNorm (residual S H f g Y I)^2 ≤
      (width x I.1.val^q)^2 * (remoteFee S * S.profile t₀ h f g I.1.val ^ 2) := by
  have a := (size_pos S).le
  have t := control a s x I.1.val p
  exact (mul_le_mul t (pow_le_pow_left₀ (matHsNorm_nonneg _)
    (initial (l.tests I)) 2) (sq_nonneg _)
    (mul_nonneg (factor_nn a _ _) (sq_nonneg _))).trans_eq (by unfold remoteFee;ring)

end Gibbs.ReverseCell
