import Gibbs.Weighted.Physical

/-! # Choose every logarithmic level at once for the physical estimate -/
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

lemma choose_levels [Nonempty μ] [Nonempty κ] (k : H ∈ F) (v : RealForm g)
    (l : 0 < ε) (j : (Y*Yᴴ).PosDef) (h : unitVec (vec Y))
    (t₀ : Reduction.Ready w₀ U τ S.A S.c) (f : Op H.Space →⋆ₐ[ℂ] Op μ) :
    ∃ (X : H.sites → Op μ) (N : H.sites → Op κ),
      ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X i) (N i) := by
  choose X N a using fun i : H.sites => S.levels t₀ h k f v l j i.val
  exact ⟨X,N,a⟩

structure Constants (S : Setup F p q) where
  radius : ℝ
  weight : ℝ
  estimates : Reach.Estimates F (Skew.demand d p q) radius weight
  skew : Skew.Rates S
  order : step d ≤ q

theorem uniform (S : Setup F p q) (v : Regular F) (s : step d ≤ q) :
    Nonempty (Constants S) := by
  obtain ⟨r,a,e⟩ := Reach.uniform v (Skew.demand d p q)
  obtain ⟨w⟩ := Skew.uniform S
  exact ⟨⟨r,a,e,w,s⟩⟩

def Constants.cost (w : Constants S) := 3*price S w.skew w.weight w.radius

lemma Constants.nonnegative (w : Constants S) : 0 ≤ w.cost :=
  mul_nonneg (by norm_num) (price_nn _ _ w.estimates.coef.le _)

end Gibbs.Weighted
