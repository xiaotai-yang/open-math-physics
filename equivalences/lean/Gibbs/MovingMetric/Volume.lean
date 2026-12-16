import Gibbs.MovingMetric.Budget

/-! # The total trace of the correction costs only the failure count -/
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

def fee (S : Setup F p q) (v a : ℝ) :=
  charge S.bins d (FirstOrder.order d p q) v a * Weighted.coeff S

lemma fee_nn (S : Setup F p q) (v a : ℝ) : 0 ≤ fee S v a :=
  mul_nonneg (charge_nn _ _ _ _ _) (sq_nonneg _)

lemma volume_bound (e : Reach.Estimates F (ask d (FirstOrder.order d p q)) v a)
    (w : step d ≤ q) (k : H ∈ F) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (m : ∀ i : H.sites, Direct.Readout w₀ U τ i.val (L i)) (z : Lift.Amplitude R P) :
    volume S.bins H R.mat ≤ fee S v a * Grow.energy L R := by
  have h : Reads H (leftOp H.Space κ) (leftOp H.Space ν) P q
      (S.profile t₀ z.unit (leftOp H.Space κ) (leftOp H.Space ν)) :=
    LocalError.amplitude z.unit t₀ S.good
  have y := sum_le_sum (s:=univ) fun i _ => at_site e k (Skew.enough d p q) z h S.bins i
  apply y.trans
  rw [←Finset.mul_sum,fee,mul_assoc,Grow.amplitude t₀ m z]
  exact mul_le_mul_of_nonneg_left (S.budget t₀ z.unit w _ _) (charge_nn _ _ _ _ _)

theorem trace_bound [Nonempty κ] (e : Reach.Estimates F (ask d (FirstOrder.order d p q)) v a)
    (w : step d ≤ q) (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (R : State (Block H × κ)) :
    volume S.bins H R.mat ≤ fee S v a * Grow.energy L R := by
  obtain ⟨P,z⟩ := Lift.purify R
  obtain ⟨U,T,t,m⟩ := c.prepared
  exact volume_bound e w k t m z

end Gibbs.MovingMetric
