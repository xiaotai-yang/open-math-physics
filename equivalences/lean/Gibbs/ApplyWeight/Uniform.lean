import Gibbs.ApplyWeight.Allowance

/-! # The weighted estimate for all sites without any volume dependence -/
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

def multiplier (S : Setup F p q) := price S ^ 2 * Weight.budget d ^ 2

lemma sum_allowance (s : step d ≤ q) (e : 0 ≤ ε)
    (m : Start.Covers S.bins H f g Y R) (v : (Y*Yᴴ).PosDef) :
    (∑ i, allowance S H f g Y R (S.profile t₀ h f g) ε i) ≤
      multiplier S * total S H f g Y R (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε := by
  simp only [allowance,←Finset.mul_sum,multiplier,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (total_sq (source_nn m v _) (fun i => center_nn S _ i.val e)).trans
    (mul_le_mul_of_nonneg_left (profile s e) (sq_nonneg _))

theorem family [Nonempty μ] [Nonempty κ]
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (k : H ∈ F) (v : RealForm g) (e : 0 ≤ ε) (s : step d ≤ q)
    (m : Start.Covers S.bins H f g Y R) (p₀ : (Y*Yᴴ).PosDef)
    (Z : H.sites → Op (Block H))
    (t : ∀ i, Tiny (Layout.data d) i.val (order d p q) a (Z i))
    (u : ∀ i, Z i*(reference H).mat = 0) :
    (∑ i, Flux.squareAt (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i) Y (tensorOp f g (Z i))) ≤
      a^2 * multiplier S * total S H f g Y R
        (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε := by
  apply (sum_le_sum (s:=univ) (fun i _ => one (l i) k v e s m (t i) (u i))).trans
  rw [←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_allowance s e m p₀) (sq_nonneg _)

end Gibbs.ApplyWeight
