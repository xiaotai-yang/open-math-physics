import Gibbs.Turn.Branches

/-! # Instantaneous physical entropy change along a localized skew flow -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Turn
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
variable {K₀ : Generator (Block H)} {curve : ℝ → Op (Block H × κ)} {V₀ : H.sites → Op (Block H)}

lemma cost_nn (b : Skew.Rates S) : 0 ≤ b.cost :=
  mul_nonneg (Skew.constant_nn _ b.positive.le _) (sq_nonneg _)

theorem Directions.speed_bound [Nonempty κ]
    (l : Directions H p q a V₀) (b : Skew.Rates S)
    (w : step d ≤ q) (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (o : σ.Faithful) (j : (Lift.physical R).Faithful) :
    |speed H (action (∑ i, V₀ i)) σ R| ≤ 4 * (b.cost * a) * Grow.energy L R := by
  obtain ⟨P,z⟩ := Lift.purify R
  obtain ⟨U,τ,m,v⟩ := c.prepared
  have u : (P*Pᴴ).PosDef := z.physical ▸ Flux.faithful j
  rw [work o j z l.total,abs_mul,abs_of_pos (show (0:ℝ) < 4 by norm_num),
    Grow.amplitude m v z,mul_assoc]
  exact mul_le_mul_of_nonneg_left (l.estimate b w k RealForm.left z.unit u m) (by norm_num)

theorem Directions.tangent [Nonempty κ]
    (l : Directions H p q a V₀) (b : Skew.Rates S)
    (w : step d ≤ q) (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (o : σ.Faithful) (j : (Lift.physical R).Faithful)
    (v : curve t = R.mat) (g : HasDerivAt curve
      (dual (amplify (action (∑ i, V₀ i)) κ) R.mat) t) :
    ∃ r, HasDerivAt (fun s => Transit.entropy H σ (curve s)) r t ∧
      |r| ≤ 4 * (b.cost * a) * Grow.energy L R :=
  ⟨_,derivative o j v g,l.speed_bound b w k c o j⟩


end Gibbs.Turn
