import Gibbs.Transit.Physical

/-! # One volume-independent choice for the four differential inequalities -/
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

structure Data (S : Setup F p q) where
  weighted : Weighted.Constants S
  v : ℝ
  a : ℝ
  r : ℝ
  b : ℝ
  K : ℝ
  first : Reach.Estimates F (ask d (FirstOrder.order d p q)) v a
  second : Reach.Estimates F (BlockFlow.level d q) r b
  pos : 0 < K
  grows : Grow.Estimate F S.A S.c K

theorem exists_data (S : Setup F p q) (v : Regular F) (s : step d ≤ q) :
    Nonempty (Data S) := by
  obtain ⟨b⟩ := Weighted.uniform S v s
  obtain ⟨v₁,a,e⟩ := Reach.uniform v (ask d (FirstOrder.order d p q))
  obtain ⟨v₂,u,f⟩ := Reach.uniform v (BlockFlow.level d q)
  obtain ⟨K,j,g⟩ := Grow.estimate v S.positive S.decay
  exact ⟨⟨b,v₁,a,v₂,u,K,e,f,j,g⟩⟩

namespace Data
variable (l : Data S)

def clock :=
  max (max (DriftMetric.lossRate l.weighted l.v l.a) (BlockFlow.variation S l.r l.b))
    (max (rate S l.v l.a l.r l.b) l.K)

lemma prices :
    DriftMetric.lossRate l.weighted l.v l.a ≤ l.clock ∧
    BlockFlow.variation S l.r l.b ≤ l.clock ∧
    rate S l.v l.a l.r l.b ≤ l.clock ∧ l.K ≤ l.clock :=
  ⟨le_max_of_le_left (le_max_left _ _),le_max_of_le_left (le_max_right _ _),
    le_max_of_le_right (le_max_left _ _),le_max_of_le_right (le_max_right _ _)⟩

lemma clock_pos : 0 < l.clock := l.pos.trans_le l.prices.2.2.2

end Data


end Gibbs.Transit
