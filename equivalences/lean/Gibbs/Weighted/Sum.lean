import Gibbs.Weighted.Budget

/-! # A simultaneous estimate for all sites and all axes -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Weighted
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}

def totalSq (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (D : H.sites → Op μ) (T : H.sites → Op κ) :=
  ∑ j : H.sites × Axis, squares (Y*Yᴴ+D j.1) (Yᴴ*Y+T j.1) Y (row H f g j)

def totalExtra (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (D : H.sites → Op μ) :=
  ∑ j : H.sites × Axis, extra (Y*Yᴴ+D j.1) Y (row H f g j)

theorem total [Nonempty μ] [Nonempty κ] {D : H.sites → Op μ} {T : H.sites → Op κ}
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (D i) (T i))
    (k : H ∈ F) (v : RealForm g) (e : Reach.Estimates F (Skew.demand d p q) r a)
    (w : Skew.Rates S) (η : 0 ≤ ε) (s : step d ≤ q) :
    Comparison (∑ j, eachRate H f g Y j) (totalSq H f g Y D T) (totalExtra H f g Y D)
      (billAt S H w a r (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε) := by
  refine Comparison.weaken ?_ (budget S w s h e.coef.le)
  exact Comparison.sum (fun j : H.sites × Axis => seed (l j.1) k v e w η j.2)

end Gibbs.Weighted
