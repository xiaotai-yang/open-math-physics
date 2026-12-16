import Gibbs.Start.Sum

/-! # Send the column regularization to zero at any faithful time -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Start
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux Weighted Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ}
  {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)}

def cost (b : Constants S) := b.cost*Weighted.coeff S + scale S

lemma cost_nn (b : Constants S) : 0 ≤ cost b :=
  add_nonneg (mul_nonneg b.nonnegative (sq_nonneg _)) (scale_nn S)

theorem pointwise [Nonempty κ] [Nonempty ν] (b : Constants S)
    (k : H ∈ F) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (m : ∀ i : H.sites, Direct.Readout w₀ U τ i.val (L i))
    (y : ρ.mat = P*Pᴴ) (j : ρ.Faithful) (o : σ.Faithful)
    (z : Lift.Amplitude R P)
    (a : Covers S.bins H (leftOp H.Space κ) (leftOp H.Space ν) P D) :
    potential S.bins H (leftOp H.Space κ) (leftOp H.Space ν) P D ≤
      production H σ ρ + cost b * Grow.energy L R := by
  let f := fun ε => production H σ ρ + b.cost * amount S H (Grow.energy L R) ε +
    scale S * Grow.energy L R
  have t : Continuous f := by unfold f amount;fun_prop
  have g : f 0 = production H σ ρ + cost b * Grow.energy L R := by
    unfold f amount cost
    ring
  rw [←g]
  apply Skew.at_origin t
  intro ε u
  obtain ⟨X,N,l,e⟩ := b.physical k t₀ m y j o z u
  have p := a.bound b.order l
  rw [←Grow.amplitude t₀ m z] at p
  exact p.trans (add_le_add_left e.lower _)

end Gibbs.Start
