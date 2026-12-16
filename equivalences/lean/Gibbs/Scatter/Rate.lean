import Gibbs.Scatter.Drift

/-! # Combine the jump and drift without assuming a sign for a single seed -/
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

def rate (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (Y : Matrix μ κ ℂ) (j : H.sites × Axis) :=
  Weighted.rate (field H f) Y (row H f g V j) + 2 * Skew.work H f g Y (V (skew H j))

def travel (w : Weighted.Constants S) (b : ℝ) := spent S (w.weight*b) w.radius

def offset (w : Weighted.Constants S) (b : ℝ) := 2 * Weighted.turning S w.skew (w.weight*b)

def charge (w : Weighted.Constants S) (b : ℝ) :=
  travel w b * (3 ^ power p q)^2 + offset w b

lemma travel_nn (w : Weighted.Constants S) (b : ℝ) : 0 ≤ travel w b := spent_nn _ _ _

lemma offset_nn (w : Weighted.Constants S) (v : 0 ≤ b) : 0 ≤ offset w b :=
  mul_nonneg (by norm_num) (Weighted.turning_nn _ _ (mul_nonneg w.estimates.coef.le v))

lemma charge_nn (w : Weighted.Constants S) (v : 0 ≤ b) : 0 ≤ charge w b :=
  add_nonneg (mul_nonneg (travel_nn w b) (sq_nonneg _)) (offset_nn _ v)

theorem compare [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (k : H ∈ F) (v : RealForm g) (w : Weighted.Constants S)
    (m : Localizes H V (Skew.demand d p q) b) (η : 0 ≤ ε) (j : H.sites × Axis) :
    2 * Weighted.squares (Y*Yᴴ+X) (Yᴴ*Y+N) Y (row H f g V j) ≤
      rate H f g V Y j + offset w b * localCost (S.profile t₀ h f g) ε j.1.val +
        travel w b * (width x j.1.val ^ power p q)^2 * localCost (S.profile t₀ h f g) ε x := by
  have h₀ := (abs_le.mp (skew_bound (f:=f) t₀ h l.positive k v w m η j)).1
  unfold rate offset travel
  refine (integrated l k v w.estimates m η j).trans (add_le_add_left ?_ _)
  linarith only [h₀]


end Gibbs.Scatter
