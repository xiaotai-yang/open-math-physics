import Gibbs.BlockFlow.Norm

/-! # The two-sided commutator rule for the exact sampler -/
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

def remainder (H : Sample d) (M₀ : Op (Block H × κ)) (B₁ B₂ : Op (Block H)) :=
  ∑ j, ∑ k, extra M₀ B₁ B₂ (Flux.finitePart H.energy (onsite H.sites j) k)

abbrev change (H : Sample d) (M₀ : Op (Block H × κ)) :=
  delta (Synthesis.sampler H) H.sampler M₀

lemma motion (H : Sample d) (M₀ : Op (Block H × κ)) (B₁ B₂ : Op (Block H)) :
    change H M₀ (block κ B₁ B₂) = block κ (push H B₁) B₂ M₀ +
      block κ B₁ (push H B₂) M₀ + remainder H M₀ B₁ B₂ := by
  rw [change,Synthesis.sampler,Sample.sampler,CKG.generator,sum_delta_gen,MovingMetric.push,MovingMetric.push,
    (blocks _ _ _).1,(blocks _ _ _).2,remainder,←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl fun j _ => single _ (onsite_hermitian _ _) _ _ _

lemma linear (H : Sample d) (M₀ : Op (Block H × κ)) (B₁ : Op (Block H)) :
    change H M₀ (block κ B₁ 1) = block κ (push H B₁) 1 M₀ + remainder H M₀ B₁ 1 := by
  rw [motion]
  have g : push H 1 = 0 := by simp [MovingMetric.push,Lift.bracket]
  have l : block κ B₁ 0 M₀ = 0 := by simp [strip,remove]
  rw [g,l,add_zero]

lemma lower (e : Reach.Estimates F p r a) (w : q ≤ p) :
    Reach.Estimates F q r a :=
  ⟨e.rate,e.coef,fun k i j u => Moment.lower (e.jump k i j u) w,
    fun k i j => Moment.lower (e.loss k i j) w⟩


end Gibbs.BlockFlow
