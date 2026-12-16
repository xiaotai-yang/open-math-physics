import Gibbs.BlockFlow.Sites

/-! # Uniform costs with no dependence on the memory or the volume -/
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

def cost (S : Setup F p q) (v a : ℝ) :=
  count S.bins * (localCost S.bins d q v a * Weighted.coeff S)

def variation (S : Setup F p q) (v a : ℝ) :=
  padCost S.bins d q v a * Weighted.coeff S

lemma cost_nn (S : Setup F p q) (v : ℝ) (l : 0 < a) : 0 ≤ cost S v a :=
  mul_nonneg (count_nn _) (mul_nonneg (localCost_nn _ _ _ _ l) (sq_nonneg _))

lemma variation_nn (S : Setup F p q) (v : ℝ) (l : 0 < a) : 0 ≤ variation S v a :=
  mul_nonneg (padCost_nn _ _ _ _ l) (sq_nonneg _)

theorem uniform [Nonempty κ] (e : Reach.Estimates F (level d q) v a) (w : step d ≤ q)
    (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c) (R : State (Block H × κ)) :
    errors S.bins H R.mat ≤ cost S v a * Grow.energy L R ∧
    changes S.bins H R.mat ≤ variation S v a * Grow.energy L R := by
  obtain ⟨P,z⟩ := Lift.purify R
  obtain ⟨U,T,t,m⟩ := c.prepared
  let χ := S.profile t z.unit (leftOp H.Space κ) (leftOp H.Space _)
  have h : Reading H P q χ := LocalError.amplitude z.unit t S.good
  have l : Shape q χ := S.profile_shape t z.unit _ _
  have n : (∑ i : H.sites, χ i.val^2) ≤ Weighted.coeff S * Grow.energy L R := by
    rw [Grow.amplitude t m z]
    exact S.budget t z.unit w _ _
  constructor
  · rw [cost,mul_assoc]
    apply DriftMetric.rearrange
    intro j u _
    apply (sum_le_sum fun i _ => error_bound e k z l h S.bins i j u).trans
    rw [←Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left n (localCost_nn _ _ _ _ e.coef)
  · apply (sum_le_sum fun i _ => correction_bound e k z l h S.bins i).trans
    rw [←Finset.mul_sum,variation,mul_assoc]
    exact mul_le_mul_of_nonneg_left n (padCost_nn _ _ _ _ e.coef)


end Gibbs.BlockFlow
