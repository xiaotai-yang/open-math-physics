import Gibbs.Weighted.Sum

/-! # Physical estimates with a completely arbitrary purifying register -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Weighted
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux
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

abbrev production (H : Sample d) (σ : State κ) (ρ : State (H.Space × κ)) :=
  Production.rate (amplify H.sampler κ) (H.target.prod σ) ρ

lemma production_eq (y : ρ.mat = P*Pᴴ) (j : ρ.Faithful) (o : σ.Faithful) :
    production H σ ρ = ∑ i, eachRate H (leftOp H.Space κ) (leftOp H.Space ν) P i := by
  rw [production,Flux.total y j o,mul_add,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  rfl

theorem physical [Nonempty κ] [Nonempty ν] (y : ρ.mat = P*Pᴴ)
    (j : ρ.Faithful) (o : σ.Faithful) (z : Lift.Amplitude R P)
    (m : ∀ i : H.sites, Direct.Readout w₀ U τ i.val (L i))
    (l : ∀ i : H.sites, S.Valid t₀ z.unit (leftOp H.Space κ) (leftOp H.Space ν)
      i.val ε (D i) (T i))
    (k : H ∈ F) (e : Reach.Estimates F (Skew.demand d p q) r a)
    (w : Skew.Rates S) (η : 0 ≤ ε) (s : step d ≤ q) :
    Comparison (production H σ ρ)
      (totalSq H (leftOp H.Space κ) (leftOp H.Space ν) P D T)
      (totalExtra H (leftOp H.Space κ) (leftOp H.Space ν) P D)
      (billAt S H w a r (Grow.energy L R) ε) := by
  rw [production_eq y j o,Grow.amplitude t₀ m z]
  exact total l k RealForm.left e w η s

end Gibbs.Weighted
