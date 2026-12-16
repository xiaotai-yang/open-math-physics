import Gibbs.Weighted.Levels

/-! # The centered physical comparison for every purification and memory -/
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

theorem Constants.physical [Nonempty κ] [Nonempty ν] (b : Constants S)
    (k : H ∈ F) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (m : ∀ i : H.sites, Direct.Readout w₀ U τ i.val (L i))
    (y : ρ.mat = P*Pᴴ) (j : ρ.Faithful) (o : σ.Faithful)
    (z : Lift.Amplitude R P) (η : 0 < ε) :
    ∃ (D : H.sites → Op (H.Space × κ)) (T : H.sites → Op (H.Space × ν)),
      (∀ i : H.sites, S.Valid t₀ z.unit (leftOp H.Space κ) (leftOp H.Space ν)
        i.val ε (D i) (T i)) ∧
      Comparison (production H σ ρ)
        (totalSq H (leftOp H.Space κ) (leftOp H.Space ν) P D T)
        (totalExtra H (leftOp H.Space κ) (leftOp H.Space ν) P D)
        (b.cost * amount S H (Grow.energy L R) ε) := by
  have c := Flux.faithful j
  rw [y] at c
  obtain ⟨D,T,l⟩ := choose_levels k (RealForm.left (μ:=ν)) η c z.unit t₀ (leftOp H.Space κ)
  exact ⟨D,T,l,Weighted.physical y j o z m l k b.estimates b.skew η.le b.order⟩

end Gibbs.Weighted
