import Gibbs.Scatter.Seed

/-! # Conjugate a jump family while retaining its decay and kernel -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Scatter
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

variable {e : H.sites × Axis} {W : Op (Block H)} {w : W ∈ unitary _}
  {V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)} {M₁ : H.sites → Op μ}
  {M₂ : H.sites → Op κ} {α β γ cost gain shift : ℝ} {b₀ : Site d → ℝ}
  {Z₀ : H.sites → ℝ} {A₀ : Op (μ × κ)}

structure Localizes (H : Sample d) (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (p : ℕ) (b : ℝ) :
    Prop where
  nonneg : 0 ≤ b
  fixed : V (reference H).mat = (reference H).mat
  localize : ∀ {x : Site d} {a : ℝ} {A : Op (Block H)},
    Tiny (Layout.data d) x p a A → Tiny (Layout.data d) x p (a*b) (V A)

lemma Localizes.kills (m : Localizes H V p b) (v : A * (reference H).mat = 0) :
    V A * (reference H).mat = 0 := by
  rw [←m.fixed,←map_mul,v,map_zero]

def row (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (j : H.sites × Axis) :=
  Flux.jump H.energy (onsite H.sites j) ((tensorOp f g).comp V)

theorem bound [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (k : H ∈ F) (v : RealForm g) (y : Reach.Estimates F (Skew.demand d p q) r a)
    (m : Localizes H V (Skew.demand d p q) b) (η : 0 ≤ ε) (j : H.sites × Axis) (u : ℝ) :
    Flux.charge (field H f) (Y*Yᴴ+X) (Yᴴ*Y+N) Y (row H f g V j u) ≤
      fee S.price (a*b) * (width x j.1.val ^ power p q)^2 *
        localCost (S.profile t₀ h f g) ε x * Reach.envelope r u := by
  have z := m.localize (y.jump k j.1 j.2 u)
  rw [mul_right_comm a (Reach.envelope r u)] at z
  exact (Weighted.estimate (i:=j.1) l k v (Moment.lower z (Weighted.order_le _ _ _))
    (m.kills (Weighted.kills H _ u))).trans (major η y.rate _ _ _ _ _ _ _)


end Gibbs.Scatter
