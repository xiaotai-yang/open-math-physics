import Gibbs.ApplyWeight.One

/-! # From one source cell to a distant annihilating direction -/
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

lemma transfer [Nonempty μ] [Nonempty κ] (l : S.Valid t₀ h f g x ε X N)
    (v : RealForm g) (e : 0 ≤ ε) (s : 1 ≤ q)
    (m : Start.Covers S.bins H f g Y R) (j : H.sites × Axis) (u : ↥S.bins.points)
    (k : Tiny (Layout.data d) x (index d p q) (a*S.b*w (q+step d) x j.1.val) A) :
    matHsNorm (root (Y*Yᴴ+X) (Yᴴ*Y+N) *
      ((tensorOp f g A*Start.cell S.bins H f g j u.val)*vec Y)) ≤
      factor S*a*(w (step d) x j.1.val *
        √(source S H f g Y R (S.profile t₀ h f g) j.1 + center S (S.profile t₀ h f g) x ε)) := by
  have z := add_nonneg (source_nn m l.positive (S.profile t₀ h f g) j.1)
    (center_nn S (S.profile t₀ h f g) x e)
  have t := ReverseCell.bound l v e s m j u
  have d₀ := Weight.pos x j.1.val
  rw [←Real.sq_sqrt z,←mul_pow] at t
  apply (product l.left l.right.posSemidef _ _ _
    (coefficient l k) t (by positivity)).trans_eq
  rw [simplify,factor]
  ring

end Gibbs.ApplyWeight
