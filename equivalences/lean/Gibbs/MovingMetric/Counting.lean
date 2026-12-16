import Gibbs.MovingMetric.Mass

/-! # Count the cell and frequency contributions at one site -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingMetric
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted TraceDual
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
variable {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)} {T : H.sites → Op (H.Space × ν)}
  {B : Binning.Bins r δ} {M₀ : Op (Block H × κ)}
  {χ : Site d → ℝ}

def count (B : Binning.Bins r δ) := 3 * (B.points.card : ℝ)

lemma count_nn (B : Binning.Bins r δ) : 0 ≤ count B := by unfold count;positivity

lemma axes {f : Axis → ℝ} (k : ∀ j, f j ≤ a) :
    (∑ j, f j) ≤ 3 * a := by
  simpa only [Axis,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using sum_le_sum (s:=univ) fun j _ => k j

lemma listing {f : Axis → ℝ → ℝ} (k : ∀ j, ∀ u ∈ B.points, f j u ≤ a) :
    (∑ j, ∑ u ∈ B.points, f j u) ≤ count B * a := by
  rw [count,mul_assoc]
  apply axes
  intro j
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=B.points) (k j)

lemma batch (z : Lift.Amplitude R P) (h : Reads H (leftOp H.Space κ) (leftOp H.Space ν) P q χ)
    (f : Op (Block H) → Op (Block H))
    (t : ∀ j u, Tiny (Layout.data d) i.val q a (f (cell B H i j u)))
    (w : ∀ j u, f (cell B H i j u) * (reference H).mat = 0) :
    Envelope.mass (squares B H κ f i R.mat) ≤ count B * a^2 * χ i.val^2 := by
  simp only [squares,ContinuousLinearMap.sum_apply,mass_sum]
  rw [mul_assoc]
  exact listing fun j u _ => square_bound z h (t j u) (w j u)

lemma frequencies (e : Reach.Estimates F p r a) (k : H ∈ F) (w : q ≤ p)
    (z : Lift.Amplitude R P) (h : Reads H (leftOp H.Space κ) (leftOp H.Space ν) P q χ)
    (i : H.sites) :
    Envelope.mass (Deposit.atSite H κ i R.mat) ≤
      3 * ApplyWeight.integralFee r a * χ i.val^2 := by
  rw [Deposit.atSite,ContinuousLinearMap.sum_apply,mass_sum,mul_assoc]
  exact axes (gain_bound e k w z h i)

end Gibbs.MovingMetric
