import Gibbs.Turn.Uniform

/-! # Cost of a jump tested away from its own center -/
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

abbrev power (p q : ℕ) := q+p+q

def fee (c a : ℝ) := (3+c^2)*a^2*4

def localCost (v : Site d → ℝ) (ε : ℝ) (x : Site d) := v x ^ 2 + ε

lemma local_nn (v : Site d → ℝ) (h : 0 ≤ ε) (x : Site d) :
    0 ≤ localCost v ε x := add_nonneg (sq_nonneg _) h

lemma fee_nn (c a : ℝ) : 0 ≤ fee c a := by unfold fee;positivity

lemma major (t₀ : 0 ≤ ε) (h : 0 < r) (b₀ : Site d → ℝ) (x y : Site d)
    (c a u : ℝ) (k : ℕ) :
    (3+c^2)*(a*Reach.envelope r u)^2 * scaleAt b₀ k x ε y ^ 2 ≤
      fee c a * (width x y^k)^2 * localCost b₀ ε x * Reach.envelope r u := by
  let w := Reach.envelope r u
  have f : w^2 ≤ 2*w := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Reach.at_most h u) (Reach.pos r u).le
  have e : (b₀ x+√ε)^2 ≤ 2*(b₀ x^2+ε) := by
    nlinarith only [sq_nonneg (b₀ x - √ε),Real.sq_sqrt t₀]
  have g := mul_le_mul f e (sq_nonneg _) (mul_nonneg (by norm_num) (Reach.pos r u).le)
  rw [scaleAt,fee,localCost]
  exact le_trans (le_of_eq (by unfold w;ring))
    ((mul_le_mul_of_nonneg_left g
      (show 0 ≤ (3+c^2)*a^2 * (width x y^k)^2 by positivity)).trans_eq (by unfold w;ring))


end Gibbs.Scatter
