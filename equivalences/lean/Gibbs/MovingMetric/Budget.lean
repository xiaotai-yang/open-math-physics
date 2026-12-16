import Gibbs.MovingMetric.Counting

/-! # Bound the full correction by the local profile, also for singular amplitudes -/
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

def driftSize (d p : ℕ) (v a : ℝ) := pushFee d p a * size v a

def charge (B : Binning.Bins r δ) (d p : ℕ) (v a : ℝ) :=
  3 * ApplyWeight.integralFee v a + count B * size v a ^ 2 +
    count B * driftSize d p v a ^ 2

lemma charge_nn (B : Binning.Bins r δ) (d p : ℕ) (v a : ℝ) :
    0 ≤ charge B d p v a := by
  have := count_nn B
  have := ApplyWeight.integralFee_nn v a
  unfold charge
  positivity

lemma drift_tiny (e : Reach.Estimates F (ask d p) v a) (k : H ∈ F)
    (B : Binning.Bins r δ) (i : H.sites) (j : Axis) (u : ℝ) :
    Tiny (Layout.data d) i.val p (driftSize d p v a) (push H (cell B H i j u)) :=
  small_push e k (small_cell e k B i j u)

lemma at_site (e : Reach.Estimates F (ask d p) v a) (k : H ∈ F) (w : q ≤ p)
    (z : Lift.Amplitude R P) (h : Reads H (leftOp H.Space κ) (leftOp H.Space ν) P q χ)
    (B : Binning.Bins r δ) (i : H.sites) :
    Envelope.mass (pad B H R.mat i) ≤ charge B d p v a * χ i.val^2 := by
  have t := w.trans (enough d p)
  have u := frequencies e k t z h i
  have y := batch (i:=i) (B:=B) z h id
    (fun j r => Moment.lower (small_cell e k B i j r) t) (cell_vanish B H i)
  have l := batch (i:=i) (B:=B) z h (push H)
    (fun j r => Moment.lower (drift_tiny e k B i j r) w)
    (fun j r => push_vanish (cell_vanish B H i j r))
  rw [pad,correction,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    Envelope.add,Envelope.add,charge,add_mul,add_mul]
  exact add_le_add (add_le_add u y) l

end Gibbs.MovingMetric
