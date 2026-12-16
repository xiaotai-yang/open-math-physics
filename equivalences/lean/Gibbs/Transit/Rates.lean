import Gibbs.Transit.Parameters

/-! # Assemble the derivatives at a single time -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transit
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
variable {J₀ : Op (Block H × κ)} {j : Axis}
variable {Ξ : ℝ → State (Block H × κ)} {l : Data S}

abbrev Rates (l : Data S) (L : H.sites → Op (Block H)) (σ : State κ)
    (M : Op (Block H × κ)) (t : ℝ) :=
  ChangeLevel.Rates (fun s => entropy H σ (path H M s))
    (fun s => DriftMetric.extra S.bins H (path H M s))
    (fun s => value S.bins H (path H M s))
    (fun s => meter H L (path H M s)) l.clock t

theorem Data.rates [Nonempty κ] (l : Data S)
    (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (w : path H M₀ t = R.mat) (j : (Lift.physical R).Faithful) (o : σ.Faithful) :
    Rates l L σ M₀ t := by
  have m := exact_rate w j o
  have n := DriftMetric.upper l.weighted l.first k c j o
  obtain ⟨⟨x,x₁,x₂⟩,⟨y,y₁,y₂⟩⟩ := derivatives l.first l.second l.weighted.order k c w j
  obtain ⟨z,z₁,z₂⟩ := growth l.grows k c w
  have g := DriftMetric.energy_nn c R
  have u := add_nonneg (MovingMetric.nonneg S.bins R j) g
  obtain ⟨a,b,d,e⟩ := l.prices
  refine ⟨_,y,x,z,PairGain.payment S.bins H R.mat,m,y₁,x₁,z₁,?_⟩
  simp only [w,measured,neg_neg]
  exact ⟨n.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right a u)),
    y₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right b g)),
    x₂.trans (mul_le_mul_of_nonneg_right d u),z₂.trans (mul_le_mul_of_nonneg_right e g)⟩


end Gibbs.Transit
