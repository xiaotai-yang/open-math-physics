import Gibbs.ApplyWeight.Average

/-! # Budget the two error terms by one sum of profiles -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ApplyWeight
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information ReverseCell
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
  {D W : Op (μ × κ)}

def overhead (S : Setup F p q) := remoteFee S + localFee S

lemma overhead_nn (S : Setup F p q) : 0 ≤ overhead S := add_nonneg (remote_nn S) (local_nn S)

def total (S : Setup F p q) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ) (E ε : ℝ) :=
  Start.potential S.bins H f g Y R + (∑ j, Envelope.mass (R j)) +
    overhead S * Weighted.amount S H E ε

lemma profile (s : step d ≤ q) (e : 0 ≤ ε) :
    (∑ i, source S H f g Y R (S.profile t₀ h f g) i) +
      (∑ i : H.sites, center S (S.profile t₀ h f g) i.val ε) ≤
      total S H f g Y R (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε := by
  simp only [ReverseCell.source,center,Finset.sum_add_distrib,←Finset.mul_sum,sum_const,
    nsmul_eq_mul,card_univ,ReverseCell.total]
  have o : 0 ≤ Fintype.card H.sites * ε := mul_nonneg (by positivity) e
  have l := S.budget t₀ h s f g
  have a := mul_le_mul_of_nonneg_left l (remote_nn S)
  have u := mul_le_mul_of_nonneg_left (add_le_add_left l (Fintype.card H.sites * ε)) (local_nn S)
  unfold total overhead Weighted.amount Weighted.coeff
  linarith only [a,u,mul_nonneg (remote_nn S) o]

end Gibbs.ApplyWeight
