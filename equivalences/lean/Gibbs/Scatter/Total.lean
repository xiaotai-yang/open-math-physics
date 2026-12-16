import Gibbs.Scatter.Allowance

/-! # Sum the corrected rates exactly over the Pauli seeds -/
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

theorem square [Nonempty μ] [Nonempty κ]
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (k : H ∈ F) (v : RealForm g) (w : Weighted.Constants S)
    (m : Localizes H V (Skew.demand d p q) b) (η : 0 ≤ ε) (i : H.sites) (j : H.sites × Axis) :
    Weighted.squares (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i) Y (row H f g V j) ≤
       (width i.val j.1.val ^ power p q)^2 *
         (source H (rate H f g V Y) w b (S.profile t₀ h f g) ε j.1 +
           center w b (S.profile t₀ h f g) ε i) := by
  have c := nonnegative l k v w m η
  have z : 1 ≤ width i.val j.1.val := le_trans (by norm_num) (three _ _)
  exact scaled (upper c η j) (source_nn c j.1) (one_le_pow₀ (one_le_pow₀ z))
    (squares_nn _ _ _ _) (compare (l i) k v w m η j)

def extra (w : Weighted.Constants S) (b : ℝ) := 3 * charge w b + travel w b

lemma extra_nn (w : Weighted.Constants S) (m : 0 ≤ b) : 0 ≤ extra w b :=
  add_nonneg (mul_nonneg (by norm_num) (charge_nn w m)) (travel_nn _ _)

lemma total (H : Sample d) (v : H.sites × Axis → ℝ) (w : Weighted.Constants S) (b : ℝ)
    (b₀ : Site d → ℝ) (ε : ℝ) :
    (∑ i, source H v w b b₀ ε i) + (∑ i : H.sites, center w b b₀ ε i) =
      (∑ j, v j) + extra w b * (∑ i : H.sites, localCost b₀ ε i.val) := by
  rw [Fintype.sum_prod_type]
  simp only [source,corrected,center,Finset.sum_add_distrib,sum_const,card_univ,Axis,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←Finset.mul_sum,extra]
  ring


end Gibbs.Scatter
