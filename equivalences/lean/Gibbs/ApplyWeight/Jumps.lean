import Gibbs.ApplyWeight.Continuous

/-! # Apply the weighted estimate simultaneously to every physical jump -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ApplyWeight
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information ReverseCell
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}
  {D W : Op (μ × κ)}
variable {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}

def jumpFee (u : Weighted.Constants S) :=
  3 * integralFee u.radius u.weight * multiplier S

lemma jumpFee_nn (u : Weighted.Constants S) : 0 ≤ jumpFee u :=
  mul_nonneg (mul_nonneg (by norm_num) (integralFee_nn _ _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem jumps [Nonempty μ] [Nonempty κ]
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (k : H ∈ F) (v : RealForm g) (e : 0 ≤ ε) (u : Weighted.Constants S)
    (m : Start.Covers S.bins H f g Y R) (p₀ : (Y*Yᴴ).PosDef) :
    Weighted.totalSq H f g Y X₀ N₀ ≤ jumpFee u * total S H f g Y R
        (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε := by
  have t := sum_le_sum (s:=univ) fun j : H.sites × Axis => fun _ =>
    seed (l j.1) k v e u.order m j.2 u.estimates
  apply t.trans
  rw [Fintype.sum_prod_type]
  simp only [Axis,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.mul_sum,Nat.cast_ofNat]
  rw [jumpFee,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_allowance u.order e m p₀) (integralFee_nn _ _)) (by norm_num)

end Gibbs.ApplyWeight
