import Gibbs.Scatter.Rate

/-! # Correct a seed at its own site -/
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
variable {w₁ : Weighted.Constants S} {v₀ : H.sites × Axis → ℝ}
  {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}

def corrected (H : Sample d) (v : H.sites × Axis → ℝ) (w : Weighted.Constants S)
    (b : ℝ) (b₀ : Site d → ℝ) (ε : ℝ) (j : H.sites × Axis) :=
  v j + charge w b * localCost b₀ ε j.1.val

def source (H : Sample d) (v : H.sites × Axis → ℝ) (w : Weighted.Constants S)
    (b : ℝ) (b₀ : Site d → ℝ) (ε : ℝ) (i : H.sites) :=
  ∑ j, corrected H v w b b₀ ε (i,j)

def center (w : Weighted.Constants S) (b : ℝ) (b₀ : Site d → ℝ) (ε : ℝ) (i : H.sites) :=
  travel w b * localCost b₀ ε i.val

lemma center_nn (w : Weighted.Constants S) (b : ℝ) (b₀ : Site d → ℝ)
    (h : 0 ≤ ε) (i : H.sites) : 0 ≤ center w b b₀ ε i :=
  mul_nonneg (travel_nn _ _) (local_nn _ h _)

lemma squares_nn (X : Op μ) (N : Op κ) (Y : Matrix μ κ ℂ) (J : ℝ → Op (μ × κ)) :
    0 ≤ Weighted.squares X N Y J := integral_nonneg fun _ => sq_nonneg _

lemma nonnegative [Nonempty μ] [Nonempty κ]
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (k : H ∈ F) (v : RealForm g) (w : Weighted.Constants S)
    (m : Localizes H V (Skew.demand d p q) b) (η : 0 ≤ ε) (j : H.sites × Axis) :
    0 ≤ corrected H (rate H f g V Y) w b (S.profile t₀ h f g) ε j := by
  have z := compare (l j.1) k v w m η j
  rw [show width j.1.val j.1.val = 3 by simp [Weight.width,Weight.same]] at z
  rw [corrected,charge,add_mul,add_comm (_*localCost _ _ _) (offset _ _ * _),←add_assoc]
  exact (mul_nonneg (by norm_num) (squares_nn _ _ _ _)).trans z


end Gibbs.Scatter
