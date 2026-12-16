import Gibbs.Transit.Entropy

/-! # One cell contributes one metric, one drift metric and a local defect -/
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

lemma cell_rule [Nonempty κ] (w : path H M₀ t = R.mat) (p : (Lift.physical R).Faithful)
    (z : Lift.Amplitude R P) (B : Binning.Bins r δ) (i : H.sites) (j : Axis)
    (u : ℝ) (l : u ∈ B.points) :
    AtMost (fun s => DriftMetric.atIndex B H (path H M₀ s) i (cell B H i j u)) t
      (DriftMetric.atIndex B H R.mat i (cell B H i j u) +
       DriftMetric.atIndex B H R.mat i (push H (cell B H i j u)) +
       BlockFlow.error B H R.mat i j u) := by
  let A := cell B H i j u
  let Z := Shift.act (Flux.place H.Space κ ν A) P
  have v : row H (path H M₀ t) = P*Pᴴ := by rw [w,row,TraceDual.state,z.physical]
  have y : block κ A 1 (path H M₀ t) = Z*Pᴴ := by rw [w,TraceDual.cross z];rfl
  have m : Z*Zᴴ ≤ expanded B H (path H M₀ t) i := by
    rw [w,expanded,row,TraceDual.state,z.physical]
    exact DriftMetric.within B z (DriftMetric.dominated id (cells B R i) j u l)
  have g : CommonFlow.Good (amplify H.sampler κ) :=
    CommonFlow.sampler H.energy (onsite H.sites)
  obtain ⟨b,h,k⟩ := CommonFlow.moving g (both B H M₀ i t) (physical H M₀ t) (linear H M₀ A t)
    (enlarged w p B i) (interior w p) v y m
  rw [w,add_assoc (_ + _)] at k
  exact ⟨b,h,k⟩


end Gibbs.Transit
