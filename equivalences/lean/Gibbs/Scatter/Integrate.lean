import Gibbs.Scatter.Locality

/-! # Integrate the estimate against the original continuous jump distribution -/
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

def spent (S : Setup F p q) (a r : ℝ) := fee S.price a * DecaySpace.mass r

lemma spent_nn (S : Setup F p q) (a r : ℝ) : 0 ≤ spent S a r :=
  mul_nonneg (fee_nn _ _) (DecaySpace.mass_pos _).le

theorem integrated [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (k : H ∈ F) (v : RealForm g) (y : Reach.Estimates F (Skew.demand d p q) r a)
    (m : Localizes H V (Skew.demand d p q) b) (η : 0 ≤ ε) (j : H.sites × Axis) :
    2 * Weighted.squares (Y*Yᴴ+X) (Yᴴ*Y+N) Y (row H f g V j) ≤
      Weighted.rate (field H f) Y (row H f g V j) +
        spent S (a*b) r * (width x j.1.val ^ power p q)^2 * localCost (S.profile t₀ h f g) ε x := by
  have z := Flux.seed H.energy (onsite_hermitian H.sites j) ((tensorOp f g).comp V)
  have n : (field H f).IsHermitian := Skew.herm (Skew.real_scale H.energy.hermitian (-1/2)) f
  have t : Y*Yᴴ ≤ Y*Yᴴ+X := le_add_of_nonneg_right l.row.lower
  have b₁ := z.integrated l.positive t l.right.posSemidef n
    ((Reach.finite y.rate).const_mul _) (bound l k v y m η j)
  apply b₁.1.trans
  refine add_le_add le_rfl ?_
  rw [integral_const_mul,spent]
  exact (mul_le_mul_of_nonneg_left (DecaySpace.below r)
    (mul_nonneg (mul_nonneg (fee_nn _ _) (sq_nonneg _)) (local_nn _ η _))).trans_eq (by ring)


end Gibbs.Scatter
