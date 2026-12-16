import Gibbs.DriftMetric.Readout

/-! # Remove the auxiliary noise and use the trace estimate -/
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

def rate (S : Setup F p q) (b : ℝ) := 2 * (b^2 * ApplyWeight.multiplier S)
def offset (S : Setup F p q) (v a b : ℝ) :=
  rate S b * (MovingMetric.fee S v a + ApplyWeight.overhead S * Weighted.coeff S) +
    Deposit.expense S * Weighted.coeff S

lemma rate_nn (S : Setup F p q) (b : ℝ) : 0 ≤ rate S b :=
  mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma offset_nn (S : Setup F p q) (v a b : ℝ) : 0 ≤ offset S v a b :=
  add_nonneg (mul_nonneg (rate_nn _ _) (add_nonneg (MovingMetric.fee_nn _ _ _)
    (mul_nonneg (ApplyWeight.overhead_nn _) (sq_nonneg _))))
    (mul_nonneg (Deposit.expense_nn _) (sq_nonneg _))

lemma no_noise (S : Setup F p q) (H : Sample d) {Q E V : ℝ}
    (t : V ≤ MovingMetric.fee S v a * E)
    (l : ∀ ε > 0, s ≤ cost S H b Q V E ε) :
    s ≤ rate S b * Q + offset S v a b * E := by
  have c : Continuous (fun ε => cost S H b Q V E ε) := by
    unfold cost amount
    fun_prop
  apply (Skew.at_origin c l).trans
  have m := mul_le_mul_of_nonneg_left t (rate_nn S b)
  unfold cost amount offset
  unfold rate at *
  linarith only [m]

theorem direction [Nonempty κ] (e : Reach.Estimates F (ask d (FirstOrder.order d p q)) v a)
    (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (w : step d ≤ q) (j : (Lift.physical R).Faithful)
    (t : ∀ i, Tiny (Layout.data d) i.val (FirstOrder.order d p q) b (V i))
    (u : ∀ i, V i*(reference H).mat = 0)
    (r : ∀ i, block κ (V i) (V i) R.mat ≤ pad S.bins H R.mat i) :
    (∑ i, atIndex S.bins H R.mat i (V i)) ≤
      rate S b * value S.bins H R.mat + offset S v a b * Grow.energy L R := by
  obtain ⟨P,z⟩ := Lift.purify R
  obtain ⟨U,T,t₀,m⟩ := c.prepared
  exact no_noise S H (trace_bound e w k c R) (fun _ η => fixed k t₀ m w z j t u r η)

end Gibbs.DriftMetric
