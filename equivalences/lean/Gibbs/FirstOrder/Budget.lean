import Gibbs.FirstOrder.Uniform

/-! # A single center-dependent error with a summable square -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FirstOrder
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
open LocalError FilteredList
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}
  {P Q : Matrix ν ξ ℂ} {D E V : Op ν}
variable (S : Setup F p q) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
  (h : unitVec (vec Y))

def Setup.profile (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) :=
  LocalError.bound w₀ (LocalError.prepared f g h t₀) q S.u

def Setup.price : ℝ := FirstOrder.price S.bins d p q S.K S.cutoff S.C S.b

lemma Setup.price_nn : 0 ≤ S.price := by
  exact mul_nonneg (volume_nn _ _)
    (mul_nonneg (mul_nonneg (rate_pos _ _ _ _ _ S.log).le S.coeff.le)
      (rowCost_nn _ _ S.col.le S.t_pos))

lemma Setup.profile_shape (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ) :
    Shape q (S.profile t₀ h f g) :=
  LocalError.shape _ _ _ S.spread.le

lemma Setup.budget (w : step d ≤ q) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) :
    ∑ y : H.sites, S.profile t₀ h f g y.val ^ 2 ≤
      (Nearest.factor q*S.u*Weight.budget d)^2 *
        Smear.totalCost w₀ (LocalError.prepared f g h t₀) :=
  LocalError.total _ _ w _

def Setup.Valid (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (x : Site d) (ε : ℝ) (X : Op μ) (N : Op κ) :=
  LocalError.Levels S.bins S.cutoff H f g Y x q p S.C S.K ε (S.profile t₀ h f g) X N

theorem Setup.levels [Nonempty μ] [Nonempty κ] (i : H ∈ F) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (v : RealForm g) (a : 0 < ε) (l : (Y*Yᴴ).PosDef) (x : Site d) :
    ∃ X N, S.Valid t₀ h f g x ε X N :=
  LocalError.Works.prepared S.works i x v a h l t₀ S.good S.spread.le

end Gibbs.FirstOrder
