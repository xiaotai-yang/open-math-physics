import Gibbs.Start.Test

/-! # The moving metric needs only a positive correction containing each cell square -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Start
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux Weighted Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ}

abbrev cell (B : Binning.Bins r δ) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (j : H.sites × Axis) (u : ℝ) :=
  tensorOp f g (Binning.packet B H.energy (onsite H.sites j) u)

def cross (Y : Matrix μ κ ℂ) (A : Op (μ × κ)) :=
  Shift.act A Y * Yᴴ

def contains (Y : Matrix μ κ ℂ) (D : Op μ) (A : Op (μ × κ)) :=
  Shift.act A Y * (Shift.act A Y)ᴴ ≤ Y*Yᴴ+D

structure Covers (B : Binning.Bins r δ) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ) : Prop where
  positive : ∀ i, 0 ≤ R i
  square : ∀ j : H.sites × Axis, ∀ u ∈ B.points, contains Y (R j.1) (cell B H f g j u)

def amountAt (B : Binning.Bins r δ) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ)
    (j : H.sites × Axis) :=
  ∑ u ∈ B.points, metric (Y*Yᴴ+R j.1) (Y*Yᴴ) (cross Y (cell B H f g j u))

def potential (B : Binning.Bins r δ) (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ)
    (g : Op H.Space →⋆ₐ[ℂ] Op κ) (Y : Matrix μ κ ℂ) (R : H.sites → Op μ) :=
  ∑ j, amountAt B H f g Y R j

end Gibbs.Start
