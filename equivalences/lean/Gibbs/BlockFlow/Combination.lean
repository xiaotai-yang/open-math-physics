import Gibbs.BlockFlow.Spatial

/-! # Cancel the spatial loss in one cross term -/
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

def unitCost (d q : ℕ) := DecaySpace.fee (depth d q) 1 1

lemma unitCost_pos (d q : ℕ) : 0 < unitCost d q :=
  DecaySpace.fee_pos _ zero_lt_one zero_lt_one

lemma product_bound (q : ℕ) (x y : Site d) {L₁ L₂ : ℝ}
    (i : 0 ≤ L₁) (j : 0 ≤ L₂)
    (u : L₁ ≤ DecaySpace.fee (depth d q) b a * w (q + step d) x y * χ x)
    (v : L₂ ≤ c*(a*(width x y ^ q * χ x))) :
    L₁ * L₂ ≤ a^2 * (unitCost d q * (b*c) * χ x^2 * w (step d) x y) := by
  apply (mul_le_mul u v j (i.trans u)).trans_eq
  rw [←Weight.cancel q (step d) x y]
  unfold unitCost DecaySpace.fee
  ring

lemma both_products (s : Shape q χ) (h : Reading H P q χ)
    (t : Tiny (Layout.data d) x (depth d q) b B₁)
    (u : Tiny (Layout.data d) y (depth d q) a B₂)
    (k : B₁ * (reference H).mat = 0) (l : B₂ * (reference H).mat = 0) :
    length P (B₁*B₂) ≤ b*(a*(width x y ^ q * χ x)) ∧
    length P (B₂*B₁) ≤ b*(a*(width x y ^ q * χ x)) := by
  have e := Moment.nonneg t
  have f := Moment.nonneg u
  refine ⟨(prod h t u l).trans ?_,(prod h u t k).trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s.near _ _) f) e
  rw [mul_left_comm a b]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (nearby s _ _) f) e


end Gibbs.BlockFlow
