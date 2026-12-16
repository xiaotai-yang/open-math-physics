import Gibbs.Trim.Filtered

/-! # All three bare commutator estimates from the same cutoff -/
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

variable [Nonempty μ] [Nonempty κ]

open Axes

structure Triple (X : Op μ) (Z : Op κ) (e : Op (Bits Λ) →⋆ₐ[ℂ] Op μ)
    (g : Op (Bits Λ) →⋆ₐ[ℂ] Op κ) (x : Site d) (q : ℕ) (b : ℝ) : Prop where
  row : Bare (LogBound.half (leftOp μ κ X)) (tensorOp e g) x q b
  joint : Bare (LogBound.half (LogBound.sum X Z)) (tensorOp e g) x q b
  root : Bare (LogBound.weight (leftOp μ κ X) (LogBound.sum X Z)) (tensorOp e g) x q b

theorem lift (p : X.PosDef) (u : Z.PosDef) (l : 0 < K) (r : RealForm g)
    (y : ∀ z j, (A z j).IsHermitian) (s : Shield X Z e g A x q K) (h : Accurate A q) :
    Triple X Z e g x q (2*K) := by
  have t := tested p u l r y s
  exact ⟨recover h (fun z j => ⟨(t z j).1.row,(t z j).2.row⟩) l.le,
    recover h (fun z j => ⟨(t z j).1.joint,(t z j).2.joint⟩) l.le,
    recover h (fun z j => ⟨(t z j).1.root,(t z j).2.root⟩) l.le⟩

end Gibbs.Trim
