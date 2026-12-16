import Gibbs.Weighted.Drift

/-! # One seed with its drift and its continuous jumps -/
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

def price (S : Setup F p q) (w : Skew.Rates S) (a r : ℝ) :=
  spent S a r + 2 * turning S w a

lemma price_nn (S : Setup F p q) (w : Skew.Rates S) (e : 0 ≤ a) (r : ℝ) :
    0 ≤ price S w a r :=
  add_nonneg (mul_nonneg (fee_nn _ _ _ _) (DecaySpace.mass_pos _).le)
    (mul_nonneg (by norm_num) (turning_nn S w e))

def eachRate (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (Y : Matrix μ κ ℂ) (j : H.sites × Axis) :=
  rate (field H f) Y (row H f g j) + 2*Skew.work H f g Y (Flux.skew H.energy (onsite H.sites j))

lemma seed [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g i.val ε X N)
    (k : H ∈ F) (v : RealForm g) (e : Reach.Estimates F (Skew.demand d p q) r a)
    (w : Skew.Rates S) (η : 0 ≤ ε) (j : Axis) :
    Comparison (eachRate H f g Y (i,j))
      (squares (Y*Yᴴ+X) (Yᴴ*Y+N) Y (row H f g (i,j)))
      (extra (Y*Yᴴ+X) Y (row H f g (i,j)))
      (price S w a r * (S.profile t₀ h f g i.val ^ 2+ε)) := by
  rw [price,add_mul,mul_assoc 2]
  exact (jump_rate l k v e η j).correct (skew_bound l k v e w η j)

end Gibbs.Weighted
