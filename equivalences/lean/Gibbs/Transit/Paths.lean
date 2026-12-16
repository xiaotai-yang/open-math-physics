import Gibbs.Transit.Calculus

/-! # Separate the common evolution from the additive defects -/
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

lemma evolve (H : Sample d) (M : Op (Block H × κ)) (f : BlockFlow.Transfer H.Space κ)
    (t : ℝ) :
    HasDerivAt (fun s => f (path H M s))
      (flowMap H κ (f (path H M t)) + BlockFlow.change H (path H M t) f) t := by
  rw [BlockFlow.change,BlockFlow.delta,flowMap,add_sub_cancel]
  exact TraceDual.follows _ _ _ _

lemma physical (H : Sample d) (M : Op (Block H × κ)) (t : ℝ) :
    HasDerivAt (fun s => row H (path H M s)) (flowMap H κ (row H (path H M t))) t := by
  have u := (Synthesis.doubled H).physical
  have e (A : Op (Block H × κ)) :
      row H A = dual (embedding (channel H.Space κ)) A := by
    rw [row,block,map_one,input_one]
  simp only [e,flowMap,BlockFlow.transport u]
  exact TraceDual.follows _ _ _ _

lemma both (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) (i : H.sites)
    (t : ℝ) :
    HasDerivAt (fun s => expanded B H (path H M s) i)
      (flowMap H κ (expanded B H (path H M t) i) +
        BlockFlow.change H (path H M t) (MovingMetric.correction B H κ i)) t := by
  simp only [expanded,map_add,add_assoc]
  exact (physical H M t).add (evolve _ _ _ _)

lemma linear (H : Sample d) (M : Op (Block H × κ)) (A : Op (Block H)) (t : ℝ) :
    HasDerivAt (fun s => block κ A 1 (path H M s))
      (flowMap H κ (block κ A 1 (path H M t)) +
        (block κ (push H A) 1 (path H M t) + BlockFlow.remainder H (path H M t) A 1)) t := by
  rw [←BlockFlow.linear]
  exact evolve _ _ _ _


end Gibbs.Transit
