import Gibbs.Trim.Four

/-! # The logarithm estimate for arbitrary localized directions -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Trim
open Parent Rows FinitePatch Register Purity Alignment Double Remote Sandwich
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {f : Op μ →⋆ₐ[ℂ] Op κ} {b c C K J δ ε T r : ℝ}
  {d n p q R : ℕ} {F : Family d} {H : Sample d} {x : Site d} {Λ : Region d}
variable {e : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} {g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ}
  {A : Λ → Axis → Op (Bits Λ)} {X : Op μ} {Z : Op κ}

open Axes
variable [Nonempty μ] [Nonempty κ]
  {e₀ : Op H.Space →⋆ₐ[ℂ] Op μ} {g₀ : Op H.Space →⋆ₐ[ℂ] Op κ} {y : Site d} {a : ℝ}

theorem Four.localized {B : Op (Patch.Rep H.sites)} (f : Four X Z H e₀ g₀ x q b C)
    (l : Tiny (Layout.data d) y (d+q+2) a B) :
    combined (leftOp μ κ X) (LogBound.sum X Z) (leftOp μ κ (e₀ (field H)))
      (tensorOp e₀ g₀ B) ≤ Axes.cost d q * (3*b+C) * Weight.width x y ^ q * a := by
  apply (add_le_add (add_le_add (add_le_add (f.logs.row.quasi f.pos l)
    (f.logs.joint.quasi f.pos l)) (f.logs.root.quasi f.pos l))
      (f.energy.quasi f.incident l)).trans_eq
  ring

def plus {ι : Type} [Fintype ι] [DecidableEq ι] (X Z M : Op μ) (A : Op (μ × ι)) : ℝ :=
  Axes.size (leftOp μ ι (LogBound.half X)) A + Axes.size (leftOp μ ι (LogBound.half Z)) A +
    Axes.size (leftOp μ ι (LogBound.weight X Z)) A + Axes.size (leftOp μ ι M) A

theorem Four.extended {L : Layout d} {B : Op (Patch.Rep H.sites × L.V H.sites)}
    (f : Four X Z H e₀ g₀ x q b C) (l : Tiny ((Layout.data d).pair L) y (d+q+2) a B) :
    plus (leftOp μ κ X) (LogBound.sum X Z) (leftOp μ κ (e₀ (field H)))
      (tensorOp (tensorOp e₀ g₀) (StarAlgHom.id ℂ (Op (L.V H.sites))) B) ≤
      Axes.cost d q * (3*b+C) * Weight.width x y ^ q * a := by
  apply (add_le_add (add_le_add (add_le_add (f.logs.row.aux f.pos l)
    (f.logs.joint.aux f.pos l)) (f.logs.root.aux f.pos l))
      (f.energy.aux f.incident l)).trans_eq
  ring

end Gibbs.Trim
