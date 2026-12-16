import Gibbs.Weighted.Comparison
import Gibbs.Skew.Uniform

/-! # Both frequency inequalities with a size-independent coefficient -/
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

abbrev row (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (j : H.sites × Axis) := jump H.energy (onsite H.sites j) (tensorOp f g)

theorem jump_rate [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g i.val ε X N)
    (k : H ∈ F) (v : RealForm g) (e : Reach.Estimates F (Skew.demand d p q) r a)
    (η : 0 ≤ ε) (j : Axis) :
    Comparison (rate (field H f) Y (row H f g (i,j)))
      (squares (Y*Yᴴ+X) (Yᴴ*Y+N) Y (row H f g (i,j)))
      (extra (Y*Yᴴ+X) Y (row H f g (i,j)))
      (spent S a r * (S.profile t₀ h f g i.val ^ 2+ε)) := by
  have u := Flux.seed H.energy (onsite_hermitian H.sites (i,j)) (tensorOp f g)
  have m : (field H f).IsHermitian :=
    Skew.herm (Skew.real_scale H.energy.hermitian (-1/2)) f
  have p : Y*Yᴴ ≤ Y*Yᴴ+X := le_add_of_nonneg_right l.row.lower
  have t := u.integrated l.positive p l.right.posSemidef m
    ((Reach.finite e.rate).const_mul _) (frequency l k v e η j)
  exact Comparison.weaken ⟨t.1,t.2⟩ (integral_bound η S a r _)

end Gibbs.Weighted
