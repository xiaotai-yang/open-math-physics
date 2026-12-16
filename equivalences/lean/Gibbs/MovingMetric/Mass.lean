import Gibbs.MovingMetric.LocalDrift

/-! # Read the trace of a positive correction through a normalized amplitude -/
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

lemma pair_id (X : Op μ) : Skew.pair X 1 = Envelope.mass X := by
  rw [Skew.pair,Matrix.mul_one,trace_conjTranspose,Envelope.mass]
  rfl

omit [DecidableEq μ] in
lemma mass_sum {α : Type} (s : Finset α) (Y : α → Op μ) :
    Envelope.mass (∑ i ∈ s, Y i) = ∑ i ∈ s, Envelope.mass (Y i) := by
  simp only [Envelope.mass,trace_sum,Complex.re_sum]

omit [DecidableEq μ] [DecidableEq κ] in
lemma sq_le {A : Op (μ × κ)}
    (k : matHsNorm (Shift.act A Y) ≤ a*b) :
    Envelope.mass (Start.square Y A) ≤ a^2 * b^2 := by
  rw [Start.square,Envelope.square,←mul_pow]
  exact pow_le_pow_left₀ (matHsNorm_nonneg _) k 2

lemma square_bound (z : Lift.Amplitude R P)
    (h : Reads H (leftOp H.Space κ) (leftOp H.Space ν) P q χ)
    (t : Tiny (Layout.data d) x q a A) (k : A * (reference H).mat = 0) :
    Envelope.mass (block κ A A R.mat) ≤ a^2 * χ x^2 := by
  rw [TraceDual.square z]
  exact sq_le (h t k)

lemma gain_bound (e : Reach.Estimates F p r a) (k : H ∈ F) (w : q ≤ p)
    (z : Lift.Amplitude R P) (h : Reads H (leftOp H.Space κ) (leftOp H.Space ν) P q χ)
    (i : H.sites) (j : Axis) :
    Envelope.mass (Deposit.gain κ H.energy (onsite H.sites (i,j)) R.mat) ≤
      ApplyWeight.integralFee r a * χ i.val^2 := by
  rw [←pair_id,←Deposit.received z]
  apply ApplyWeight.integrate e.rate (sq_nonneg _)
  · simp_rw [←Deposit.evaluate]
    exact (Flux.sample (vec P) (vec P)).integrable_comp (Flux.finite _ _ _ _)
  intro u
  rw [pair_id]
  exact sq_le (h (Moment.lower (e.jump k i j u) w) (Weighted.kills H _ u))

end Gibbs.MovingMetric
