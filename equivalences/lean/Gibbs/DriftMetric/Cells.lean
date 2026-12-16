import Gibbs.DriftMetric.Remove

/-! # Bound each drift square by the correction at its own site -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DriftMetric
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
open MovingMetric
variable {X₀ I₀ : H.sites → Op μ} {N₀ : H.sites → Op κ} {V : H.sites → Op (Block H)}

lemma dominated (f : Op (Block H) → Op (Block H))
    (l : MovingMetric.squares B H κ f i R.mat ≤ pad B H R.mat i) (j : Axis) (u : ℝ) (t : u ∈ B.points) :
    block κ (f (cell B H i j u)) (f (cell B H i j u)) R.mat ≤ pad B H R.mat i := by
  refine le_trans ?_ l
  simp only [MovingMetric.squares,ContinuousLinearMap.sum_apply]
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg (fun _ _ =>
    TraceDual.positive R _)) (mem_univ j))
  exact single_le_sum (fun _ _ => TraceDual.positive R _) t

def driftLoad (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) :=
  ∑ j : H.sites × Axis, ∑ u ∈ B.points, atIndex B H M j.1 (MovingMetric.push H (cell B H j.1 j.2 u))

lemma rearrange (B : Binning.Bins r δ) (H : Sample d)
    (f : H.sites → Axis → ℝ → ℝ) (l : ∀ j, ∀ u ∈ B.points, ∑ i, f i j u ≤ b) :
    (∑ j : H.sites × Axis, ∑ u ∈ B.points, f j.1 j.2 u) ≤ count B * b := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine le_trans ?_ (listing (f:=fun j u => ∑ i, f i j u) l)
  exact le_of_eq (sum_congr rfl fun j _ => Finset.sum_comm)

end Gibbs.DriftMetric
