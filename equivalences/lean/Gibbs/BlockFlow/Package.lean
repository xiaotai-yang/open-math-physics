import Gibbs.BlockFlow.Local

/-! # Apply the local estimate to the frequency gain and grouped cells -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.BlockFlow
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError TraceDual MovingMetric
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
  {B₁ B₂ : Op (Block H)}

lemma change_sum {α : Type} (s : Finset α) (f : α → Transfer H.Space κ) :
    change H M₀ (∑ i ∈ s, f i) = ∑ i ∈ s, change H M₀ (f i) := by
  simp only [change,delta,ContinuousLinearMap.sum_apply,map_sum,sum_sub_distrib]

lemma change_add (f g : Transfer H.Space κ) :
    change H M₀ (f+g) = change H M₀ f + change H M₀ g := by
  simp only [change,delta,ContinuousLinearMap.add_apply,map_add]
  abel

lemma frequency [Nonempty κ] (e : Reach.Estimates F (depth d q) v a) (k : H ∈ F)
    (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ) (i : H.sites) (j : Axis) :
    trNorm (change H R.mat (Deposit.gain κ H.energy (onsite H.sites (i,j)))) ≤
      ApplyWeight.integralFee v a * (squareCost d q v a * χ i.val^2) := by
  rw [Deposit.gain,change_sum]
  exact integrated e.rate (mul_nonneg (squareCost_nn _ _ _ e.coef) (sq_nonneg _))
    (fun A => change H R.mat (block κ A A)) (sum_delta _ _ _ _ _)
    (fun u => square e k z s h (e.jump k i j u) (Weighted.kills H _ u))

lemma batch_cost [Nonempty κ] (e : Reach.Estimates F (depth d q) v a) (k : H ∈ F)
    (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ)
    (f : Op (Block H) → Op (Block H))
    (t : ∀ j u, Tiny (Layout.data d) i.val (depth d q) b (f (cell B H i j u)))
    (w : ∀ j u, f (cell B H i j u) * (reference H).mat = 0) :
    trNorm (change H R.mat (squares B H κ f i)) ≤
      count B * b^2 * (squareCost d q v a * χ i.val^2) := by
  simp only [squares,change_sum]
  rw [mul_assoc]
  apply (sum_norm _ _).trans
  apply (sum_le_sum (fun j _ => sum_norm _ _)).trans
  exact listing fun j u _ => square e k z s h (t j u) (w j u)


end Gibbs.BlockFlow
